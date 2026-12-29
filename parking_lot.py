#!/usr/bin/env python3
"""停車場核心邏輯 — 在場車輛紀錄、計費、進出場規則

純邏輯模組：不碰攝像頭、不碰欄杆，可以單獨測試，parking.py 會引用它。

資料結構：在場車輛用 dict (雜湊表) 以車牌當 key → 進場、出場、查詢都是 O(1)。
    inside: { "ABC-1235": Record(進場時間, 已繳金額, 繳費時間) }

多個程式共用：閘門程式 (parking.py) 與繳費機 (pay_station.py) 會同時使用同一份 lot_state.json。
    每次變動都是「上鎖 → 重新讀取最新資料 → 修改 → 存檔 → 解鎖」，查詢前也會檢查檔案有沒有被別的程式更新；
    收費規則也一起存在檔案裡，繳費機直接沿用閘門程式的費率，不會算出不同的金額。

持久化：每次變動都立刻寫入 lot_state.json (先寫暫存檔再替換，斷電也不會寫壞)。
    程式重開後會自動載入，不會忘記誰還在場內。
    離場的車另外追加到 history.csv (車牌、進出場時間、停車分鐘、實收金額)。

預設收費規則 (都可以調，見 FeeRules；這是假設值，不是真實場地的規定)：
    停車不超過 15 分鐘免費；超過後每 30 分鐘收 15 元 (= 30 元/小時)，不足 30 分鐘以 30 分鐘計；
    每 24 小時最高收 150 元；繳費後 15 分鐘內離場不再加收。
"""
from __future__ import annotations

import csv
import json
import logging
import math
import os
import time
from contextlib import contextmanager
from dataclasses import asdict, dataclass
from datetime import datetime, timedelta
from pathlib import Path
from typing import Callable, Optional

log = logging.getLogger("parking")


# ════════════════════ 計費 ════════════════════
@dataclass
class FeeRules:
    free_minutes: int = 15            # 停車不超過這個時間免費 (超過則從頭計費)
    block_minutes: int = 30           # 計費單位 (分鐘)，不足一單位以一單位計
    block_fee: int = 15               # 每單位金額 (元) → 預設 30 元/小時
    daily_cap: Optional[int] = 150    # 每 24 小時最高收費；None = 不設上限
    grace_minutes: int = 15           # 繳費後須在幾分鐘內離場，超過會補收差額

    def __post_init__(self):
        if self.block_minutes <= 0 or self.block_fee < 0 or self.free_minutes < 0 or self.grace_minutes < 0:
            raise ValueError("計費參數必須是正數 (block_minutes > 0)")
        if self.daily_cap is not None and self.daily_cap < 0:
            raise ValueError("daily_cap 不可為負")


def calc_fee(minutes: float, rules: FeeRules) -> int:
    """停車 minutes 分鐘的總費用 (元)。"""
    if minutes <= rules.free_minutes:
        return 0
    day = 24 * 60
    day_fee = math.ceil(day / rules.block_minutes) * rules.block_fee
    if rules.daily_cap is not None:
        day_fee = min(day_fee, rules.daily_cap)
    days, rem = divmod(minutes, day)
    rem_fee = math.ceil(rem / rules.block_minutes) * rules.block_fee if rem > 0 else 0
    return int(days) * day_fee + min(rem_fee, day_fee)


def fmt_minutes(m: float) -> str:
    """90.5 → '1小時30分'"""
    total = int(m)
    d, rem = divmod(total, 24 * 60)
    h, mi = divmod(rem, 60)
    parts = []
    if d:
        parts.append(f"{d}天")
    if h:
        parts.append(f"{h}小時")
    if mi or not parts:
        parts.append(f"{mi}分")
    return "".join(parts)


# ════════════════════ 紀錄 ════════════════════
@dataclass
class Record:
    plate: str
    entered_at: datetime
    paid_amount: int = 0
    paid_at: Optional[datetime] = None

    def to_dict(self) -> dict:
        return {"entered_at": self.entered_at.isoformat(timespec="seconds"),
                "paid_amount": self.paid_amount,
                "paid_at": self.paid_at.isoformat(timespec="seconds") if self.paid_at else None}

    @staticmethod
    def from_dict(plate: str, d: dict) -> "Record":
        return Record(plate, datetime.fromisoformat(d["entered_at"]), int(d.get("paid_amount", 0)),
                      datetime.fromisoformat(d["paid_at"]) if d.get("paid_at") else None)


@dataclass
class Quote:
    plate: str
    entered_at: datetime
    now: datetime
    minutes: float
    total: int        # 依規則算出的總費用
    paid: int         # 已繳
    due: int          # 現在還要繳多少 (0 = 可以離場)
    in_grace: bool    # 繳費後的寬限時間內

    @property
    def text(self) -> str:
        return fmt_minutes(self.minutes)


@dataclass
class ExitSummary:
    plate: str
    entered_at: datetime
    exited_at: datetime
    minutes: float
    fee: int

    @property
    def text(self) -> str:
        return fmt_minutes(self.minutes)


class LotError(Exception):
    """code: FULL | DUPLICATE | NOT_FOUND | UNPAID"""

    def __init__(self, code: str, msg: str):
        super().__init__(msg)
        self.code = code


# ════════════════════ 停車場 ════════════════════
class ParkingLot:
    HISTORY_FIELDS = ["plate", "entered_at", "exited_at", "minutes", "fee_paid", "note"]

    def __init__(self, capacity: Optional[int] = 50, rules: Optional[FeeRules] = None,
                 state_file: Optional[str] = "lot_state.json",
                 history_file: Optional[str] = "history.csv",
                 now_fn: Callable[[], datetime] = datetime.now):
        """capacity=None 表示不限車位；state_file / history_file 設 None 就不寫檔 (測試用)。"""
        self.capacity = capacity
        self._rules_given = rules is not None   # 沒指定費率時，改用檔案裡的 (繳費機用)
        self.rules = rules or FeeRules()
        self.state_file = state_file
        self.history_file = history_file
        self.now_fn = now_fn
        self.inside: dict[str, Record] = {}
        self._sig: Optional[tuple] = None       # 上次讀寫時，資料檔的 (修改時間, 大小)
        self._load()
        if self._rules_given and self.state_file:
            with self._locked():                # 把費率寫進檔案，繳費機會讀同一份 (要上鎖，避免蓋掉別人剛寫的)
                self._sync(force=True)
                self._save()

    # ── 查詢 ──
    @property
    def count(self) -> int:
        return len(self.inside)

    @property
    def is_full(self) -> bool:
        return self.capacity is not None and self.count >= self.capacity

    def quote(self, plate: str, now: Optional[datetime] = None) -> Quote:
        self._sync()
        rec = self.inside.get(plate)
        if rec is None:
            raise LotError("NOT_FOUND", f"場內沒有 {plate}")
        now = now or self.now_fn()
        minutes = max(0.0, (now - rec.entered_at).total_seconds() / 60)  # 時鐘被往回調時不出現負數
        total = calc_fee(minutes, self.rules)
        in_grace = rec.paid_at is not None and now - rec.paid_at <= timedelta(minutes=self.rules.grace_minutes)
        due = 0 if in_grace else max(0, total - rec.paid_amount)
        return Quote(plate, rec.entered_at, now, minutes, total, rec.paid_amount, due, in_grace)

    # ── 進場 ──
    def check_entry(self, plate: str):
        """可以進場就安靜返回，否則丟 LotError。"""
        self._sync()
        if plate in self.inside:
            rec = self.inside[plate]
            raise LotError("DUPLICATE", f"{plate} 已在場內 (進場 {rec.entered_at:%m/%d %H:%M})，"
                                        "可能是前次未正常出場或車牌辨識錯誤")
        if self.is_full:
            raise LotError("FULL", f"滿場 ({self.count}/{self.capacity})")

    def enter(self, plate: str, now: Optional[datetime] = None) -> Record:
        with self._locked():
            self._sync(force=True)
            self.check_entry(plate)
            rec = Record(plate, (now or self.now_fn()).replace(microsecond=0))
            self.inside[plate] = rec
            self._save()
        return rec

    # ── 繳費 / 出場 ──
    def pay(self, plate: str, now: Optional[datetime] = None) -> int:
        """收下目前應繳的金額，回傳收了多少 (0 = 不需要繳)。"""
        with self._locked():
            self._sync(force=True)
            q = self.quote(plate, now)
            if q.due <= 0:
                return 0
            rec = self.inside[plate]
            rec.paid_amount += q.due
            rec.paid_at = q.now.replace(microsecond=0)
            self._save()
        return q.due

    def exit(self, plate: str, now: Optional[datetime] = None) -> ExitSummary:
        """結算離場。還有欠費會丟 LotError('UNPAID')。"""
        with self._locked():
            self._sync(force=True)
            q = self.quote(plate, now)
            if q.due > 0:
                raise LotError("UNPAID", f"{plate} 尚欠 NT${q.due}")
            rec = self.inside.pop(plate)
            summary = ExitSummary(plate, rec.entered_at, q.now, q.minutes, rec.paid_amount)
            self._save()
            self._append_history(summary, "")
        return summary

    def void(self, plate: str, now: Optional[datetime] = None) -> Record:
        """刪除過期/錯誤的在場紀錄 (例如車子沒經過出口就離開、或進場時車牌認錯)。不收費。"""
        with self._locked():
            self._sync(force=True)
            if plate not in self.inside:
                raise LotError("NOT_FOUND", f"場內沒有 {plate}")
            now = now or self.now_fn()
            rec = self.inside.pop(plate)
            minutes = max(0.0, (now - rec.entered_at).total_seconds() / 60)
            self._save()
            self._append_history(ExitSummary(plate, rec.entered_at, now, minutes, rec.paid_amount), "VOID")
        return rec

    # ── 統計 ──
    def today_summary(self, now: Optional[datetime] = None) -> tuple[int, int]:
        """(今日離場台數, 今日實收金額)。從 history.csv 讀取。"""
        if not self.history_file or not Path(self.history_file).exists():
            return 0, 0
        today = (now or self.now_fn()).strftime("%Y-%m-%d")
        n = total = 0
        try:
            with open(self.history_file, encoding="utf-8-sig", newline="") as f:
                for row in csv.DictReader(f):
                    if row.get("exited_at", "").startswith(today) and not row.get("note"):
                        n += 1
                        total += int(row.get("fee_paid") or 0)
        except (OSError, ValueError) as e:
            log.warning("讀取 %s 失敗：%s", self.history_file, e)
        return n, total

    # ── 存檔 / 多程式共用 ──
    def _stat_sig(self) -> Optional[tuple]:
        try:
            st = os.stat(self.state_file)
            return (st.st_mtime_ns, st.st_size)
        except OSError:
            return None

    @contextmanager
    def _locked(self):
        """跨程式的鎖 (建立鎖定檔)。拿不到鎖超過 3 秒，視為對方異常結束，強制解除。"""
        path = f"{self.state_file}.lock" if self.state_file else None
        held = False
        if path:
            deadline = time.monotonic() + 3.0
            while True:
                try:
                    os.close(os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY))
                    held = True
                    break
                except FileExistsError:
                    if time.monotonic() > deadline:
                        log.warning("鎖定檔卡住超過 3 秒，視為上次程式異常結束，強制解除")
                        try:
                            os.remove(path)
                        except OSError:
                            pass
                        deadline = time.monotonic() + 3.0
                    else:
                        time.sleep(0.01)
                except OSError:
                    break  # 資料夾不存在或唯讀：沒辦法鎖，照常運作
        try:
            yield
        finally:
            if held:
                try:
                    os.remove(path)
                except OSError:
                    pass

    def _read_state(self):
        """讀資料檔。回傳 (在場字典, 檔案裡的費率或 None, 壞掉的筆數)；檔案整個壞掉會丟例外。"""
        last: Optional[Exception] = None
        for _ in range(3):  # Windows 上對方剛好在替換檔案時可能暫時讀不到
            try:
                data = json.loads(Path(self.state_file).read_text(encoding="utf-8"))
                break
            except PermissionError as e:
                last = e
                time.sleep(0.05)
        else:
            raise last
        raw = data["inside"]
        if not isinstance(raw, dict):
            raise ValueError("inside 格式不對")
        inside, bad = {}, 0
        for plate, d in raw.items():
            try:
                inside[plate] = Record.from_dict(plate, d)
            except (ValueError, KeyError, TypeError):
                bad += 1
        rules = None
        if isinstance(data.get("rules"), dict):
            try:
                rules = FeeRules(**data["rules"])
            except (TypeError, ValueError):
                rules = None
        return inside, rules, bad

    def _sync(self, force: bool = False):
        """資料檔被別的程式更新過 (或 force) 就重新讀取。讀不到就沿用記憶體中的資料。"""
        if not self.state_file:
            return
        sig = self._stat_sig()
        if sig is None or (not force and sig == self._sig):
            return
        try:
            inside, rules, _ = self._read_state()
        except (OSError, ValueError, KeyError, TypeError) as e:
            log.warning("讀取 %s 失敗，沿用記憶體中的資料：%s", self.state_file, e)
            return
        self.inside = inside
        if rules is not None and not self._rules_given:
            self.rules = rules
        self._sig = sig

    def _save(self):
        if not self.state_file:
            return
        data = {"version": 1, "rules": asdict(self.rules), "capacity": self.capacity,
                "inside": {p: r.to_dict() for p, r in self.inside.items()}}
        tmp = f"{self.state_file}.{os.getpid()}.tmp"   # 每個程式用自己的暫存檔名，不會互相踩到
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=1)
                f.flush()
                os.fsync(f.fileno())
            for attempt in range(5):  # Windows：對方正在讀檔時替換會暫時失敗
                try:
                    os.replace(tmp, self.state_file)  # 整檔一次替換，不會留下寫到一半的檔案
                    break
                except PermissionError:
                    if attempt == 4:
                        raise
                    time.sleep(0.05)
            self._sig = self._stat_sig()
        except OSError as e:
            log.error("❌ 無法儲存在場車輛資料到 %s：%s (記憶體中的資料仍有效，但重開程式會遺失)", self.state_file, e)

    def _load(self):
        if not self.state_file or not Path(self.state_file).exists():
            return
        try:
            inside, rules, bad = self._read_state()
        except (OSError, ValueError, KeyError, TypeError) as e:
            backup = f"{self.state_file}.corrupt-{datetime.now():%Y%m%d-%H%M%S}"
            try:
                os.replace(self.state_file, backup)
            except OSError:
                backup = "(備份失敗)"
            log.error("❌ 在場車輛資料損毀 (%s)，已另存為 %s，改從空白開始", e, backup)
            return
        if bad:
            log.warning("⚠️ 有 %d 筆在場紀錄格式錯誤，已略過", bad)
        self.inside = inside
        if rules is not None and not self._rules_given:
            self.rules = rules
        self._sig = self._stat_sig()
        log.info("載入在場車輛 %d 台", self.count)

    def _append_history(self, s: ExitSummary, note: str):
        if not self.history_file:
            return
        try:
            p = Path(self.history_file)
            new = not p.exists() or p.stat().st_size == 0
            # 新檔用 utf-8-sig，Excel 直接開啟中文才不會亂碼
            with open(p, "a", newline="", encoding="utf-8-sig" if new else "utf-8") as f:
                w = csv.writer(f)
                if new:
                    w.writerow(self.HISTORY_FIELDS)
                w.writerow([s.plate, s.entered_at.isoformat(sep=" ", timespec="seconds"),
                            s.exited_at.isoformat(sep=" ", timespec="seconds"),
                            round(s.minutes, 1), s.fee, note])
        except OSError as e:
            log.error("❌ 無法寫入 %s：%s", self.history_file, e)
