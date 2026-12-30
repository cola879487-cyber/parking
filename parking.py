#!/usr/bin/env python3
"""智慧停車場 v3 — 進出場 + 在場紀錄 + 計費

流程：偵測 Detect → 掃描 Scan → 判斷 Validate → 輸出 Output → 控制欄杆 Gate
      進場：記錄車牌與時間 (滿場/重複進場會擋)
      出場：查進場紀錄 → 算停車時間與費用 → 繳費 → 開欄杆並結算

執行方式：
    python parking.py                  攝像頭模式 (攝像頭/OCR 有問題會自動轉手動)
    python parking.py --manual         純手動輸入車牌 (測試用)
    python parking.py --lane out       攝像頭負責出口 (預設是入口)；另一個出入口用終端機指令操作
    python parking.py --capacity 20 --block-fee 20 --cap 200    調整車位數與收費 (見 --help)

攝像頭模式需要： pip install opencv-python easyocr
(easyocr 第一次執行會下載模型，需要網路)

終端機指令 (任何時候都能輸入，自動辨識與人工輸入可同時使用)：
    ABC-1235            用預設出入口 (--lane) 處理這台車
    in ABC-1235         進場           out ABC-1235        出場
    pay [車牌]          櫃檯人員確認已收款 (沒寫車牌＝最近一台在出口等繳費的車)
    list                目前在場車輛、停多久、目前費用
    fee 車牌            查某台車目前費用
    stats               今日離場台數與收入
    void 車牌           刪除錯誤/過期的在場紀錄 (不收費，會留紀錄)
    release [in|out]    操作員手動開閘一次 (預設出口)，會留紀錄
    help / q

繳費機：另外開一個終端機，在同一個資料夾執行  python pay_station.py
        駕駛輸入車牌、投錢付款。付款只會更新金額，不會開欄杆；車到出口被掃描、比對通過才開閘。

攝像頭視窗按鍵：  s=立刻掃描   b=重新校正空車道   q=離開
開機時車道要是空的 (程式會拍下空車道當基準)。辨識失敗只會顯示提醒，不會卡住；
同一台車不會一直自動重掃，要重掃按 s。

檔案：lot_state.json 在場車輛 (重開不會忘)；history.csv 離場紀錄與實收金額；
      decisions.csv 所有判斷與欄杆事件的稽核日誌。
"""
from __future__ import annotations

import argparse
import csv
import logging
import queue
import re
import threading
import time
from abc import ABC, abstractmethod
from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Callable, Optional

from parking_lot import FeeRules, LotError, ParkingLot

try:
    import cv2
except ImportError:  # 沒裝 OpenCV 也能跑手動模式
    cv2 = None

log = logging.getLogger("parking")
QUIT_WORDS = {"q", "quit", "exit"}


# ════════════════════════ 設定 ════════════════════════
@dataclass
class Config:
    camera_index: int = 0
    # 偵測：與「空車道基準畫面」比對，變動像素比例 > presence_ratio 連續 presence_frames 幀 → 有車
    presence_ratio: float = 0.06
    presence_frames: int = 5
    diff_threshold: int = 30
    # 掃描：連拍 scan_frames 張，同一車牌至少 min_votes 張一致才採信
    scan_frames: int = 7
    min_votes: int = 2
    min_confidence: float = 0.4
    # 欄杆
    gate_hold_sec: float = 5.0           # 放行後一直等不到車經過，最多等幾秒就關
    clear_delay_sec: float = 1.5         # 車離開後再等幾秒才開始降下
    close_time_sec: float = 1.5          # 欄杆降下需要的時間 (要和硬體實際轉動時間相近)
    cooldown_sec: float = 3.0
    blacklist_file: str = "blacklist.txt"
    audit_file: str = "decisions.csv"
    state_file: str = "lot_state.json"
    history_file: str = "history.csv"
    capacity: Optional[int] = 50         # 車位數；None = 不限


# ════════════════════ 車牌格式 ════════════════════
# 依據：維基百科「臺灣車輛牌照」、公路總局「號牌型式及編碼規則表」(經由研究文章整理)。
# 原則：只排除「確定不可能出現」的車牌，舊車牌照樣放行。
#   - 格式完全對不上任何已知樣式 → 無效
#   - 三英四數 (ABC-1235，第八代，目前新發的) 不使用英文 I、O → 出現就是辨識錯誤
#   - 數字 4：2015 年起新發的號牌才不含 4，之前發的可能有，所以不限制
#   - 舊式 (第七代) 有 2-4、4-2、3-3、2-3、3-2、2-2 等混合格式，首批可含 I、O，不限制字元
#   - 特殊車牌 (軍、使、臨、試…) 含中文字，本系統不處理，請人工確認

_L, _D = "[A-Z]", "[0-9]"
_LD = f"(?:{_L}{_L}|{_L}{_D}|{_D}{_L})"          # 短碼區：至少有一個英文字母

PLATE_RULES = [  # (規則名稱, 正規表達式)
    ("八代 3-4",       re.compile(rf"{_L}{{3}}-{_D}{{4}}")),
    ("八代一式/七代機車 3-3", re.compile(rf"{_L}{{3}}-{_D}{{3}}|{_D}{{3}}-{_L}{{3}}")),
    ("八代一式 2-3 / 七代 2-3、3-2", re.compile(rf"{_LD}-{_D}{{3}}|{_D}{{3}}-{_LD}")),
    ("七代 2-4",       re.compile(rf"{_LD}-{_D}{{4}}")),
    ("七代 4-2",       re.compile(rf"{_D}{{4}}-{_LD}")),
    ("拖車 2-2",       re.compile(rf"{_L}{{2}}-{_D}{{2}}|{_D}{{2}}-{_L}{{2}}")),
    ("租賃 同數字",    re.compile(r"(?!11|00)(\d)\1-\d{4}|\d{4}-(?!11|00)(\d)\2")),
]
_CJK = re.compile(r"[\u4e00-\u9fff]")
_THREE_FOUR = re.compile(rf"{_L}{{3}}-{_D}{{4}}")


def normalize_plate(raw: str) -> str:
    """'abc 1235' / 'ABC1235' / 'abc-1235' → 'ABC-1235'"""
    s = re.sub(r"[^A-Z0-9]", "", raw.upper())
    m = re.fullmatch(r"([A-Z]+)(\d+)", s) or re.fullmatch(r"(\d+)([A-Z]+)", s)
    return f"{m.group(1)}-{m.group(2)}" if m else s


def plate_problem(plate: str) -> Optional[str]:
    """格式可能存在回傳 None，確定不可能才回傳原因。"""
    for _, rx in PLATE_RULES:
        if rx.fullmatch(plate):
            if _THREE_FOUR.fullmatch(plate) and re.search(r"[IO]", plate):
                return "三英四數車牌不使用英文 I、O，可能是辨識錯誤"
            return None
    return "不符合任何已知的臺灣車牌格式"


def is_valid_format(plate: str) -> bool:
    return plate_problem(plate) is None


# ════════════════════ OCR 常見混淆字元 ════════════════════
# 依據：研究文章提到 B/8、D/0 被誤判；八代澳洲字體 3/5 近似、窄車牌 M/N/W、V/Y 近似。
_SIMILAR_PAIRS = ["08", "0D", "8B", "38", "35", "56", "5S", "17", "2Z", "6G",
                  "CG", "MN", "MW", "VY", "UV", "EF", "PR", "BD"]
SIMILAR: dict[str, set[str]] = defaultdict(set)
for _a, _b in _SIMILAR_PAIRS:
    SIMILAR[_a].add(_b)
    SIMILAR[_b].add(_a)


def similar_variants(plate: str):
    """把車牌中的一個字元換成 OCR 容易搞混的字元，列出所有可能的『真正車牌』。"""
    for i, ch in enumerate(plate):
        for alt in SIMILAR.get(ch, ()):
            yield plate[:i] + alt + plate[i + 1:]


# ════════════════════ 資料結構 ════════════════════
class Verdict(Enum):
    ALLOW = "允許通行"
    UNREADABLE = "無法辨識"
    INVALID = "車牌格式無效"
    BLACKLIST = "黑名單車輛"
    SUSPECT = "疑似黑名單 (需人工確認)"
    FULL = "滿場"
    DUPLICATE = "車輛已在場內"
    NOT_FOUND = "查無進場紀錄"
    PAY_DUE = "請先繳費"
    GATE_FAULT = "欄杆故障"


@dataclass
class ScanResult:
    plate: Optional[str]      # None = 沒掃到
    source: str               # "camera" | "manual"
    confidence: float = 1.0


@dataclass
class Decision:
    plate: Optional[str]
    verdict: Verdict
    source: str
    note: str = ""

    @property
    def allow(self) -> bool:
        return self.verdict is Verdict.ALLOW


# ════════════════════ 稽核日誌 (decisions.csv) ════════════════════
class AuditLog:
    """每筆判斷與欄杆事件都寫一行，事後可查。不是停車紀錄 (進出場時間/計費)。"""
    FIELDS = ["time", "event", "plate", "source", "detail"]

    def __init__(self, path: Optional[str]):
        self._lock = threading.Lock()
        self._f = None
        if not path:
            return
        try:
            p = Path(path)
            new = not p.exists() or p.stat().st_size == 0
            # 新檔用 utf-8-sig，Excel 直接開啟中文才不會亂碼
            self._f = open(p, "a", newline="", encoding="utf-8-sig" if new else "utf-8")
            self._w = csv.writer(self._f)
            if new:
                self._w.writerow(self.FIELDS)
                self._f.flush()
        except OSError as e:
            log.warning("無法寫入稽核日誌 %s：%s (本次不記錄)", path, e)
            self._f = None

    def write(self, event: str, plate: str = "", source: str = "", detail: str = ""):
        if self._f is None:
            return
        with self._lock:
            self._w.writerow([datetime.now().isoformat(sep=" ", timespec="seconds"),
                              event, plate, source, detail])
            self._f.flush()

    def close(self):
        if self._f is not None:
            with self._lock:
                self._f.close()
                self._f = None


# ════════════════════ 判斷：有效性 + 黑名單 ════════════════════
def load_blacklist(path: str) -> set[str]:
    p = Path(path)
    if not p.exists():
        log.warning("找不到黑名單檔 %s，視為空名單", path)
        return set()
    out = set()
    for line in p.read_text(encoding="utf-8").splitlines():
        line = line.split("#")[0].strip()
        if line:
            out.add(normalize_plate(line))
    return out


class Validator:
    def __init__(self, blacklist_path: str):
        self.blacklist = load_blacklist(blacklist_path)  # set → 查詢 O(1)

    def check(self, scan: ScanResult, check_blacklist: bool = True) -> Decision:
        if not scan.plate:
            return Decision(None, Verdict.UNREADABLE, scan.source)
        if _CJK.search(scan.plate):
            return Decision(scan.plate.strip(), Verdict.INVALID, scan.source,
                            "特殊車牌 (軍/使/臨/試…)，系統不處理，請人工確認")
        plate = normalize_plate(scan.plate)
        problem = plate_problem(plate)
        if problem:
            return Decision(plate, Verdict.INVALID, scan.source, problem)
        if not check_blacklist:  # 出口：黑名單車若已在場內，付清費用後仍可離開
            return Decision(plate, Verdict.ALLOW, scan.source)
        if plate in self.blacklist:
            return Decision(plate, Verdict.BLACKLIST, scan.source)
        # 攝像頭辨識可能把黑名單車牌讀錯一個字而漏網 → 相似字元也要比對。
        # 手動輸入是操作員親眼確認過的，只做完全比對，避免誤擋。
        if scan.source != "manual":
            for v in similar_variants(plate):
                if v in self.blacklist:
                    return Decision(plate, Verdict.SUSPECT, scan.source,
                                    f"與黑名單 {v} 只差一個易混淆字元")
        return Decision(plate, Verdict.ALLOW, scan.source)


# ════════════════════ 攝像頭 ════════════════════
class CameraError(Exception):
    pass


class Camera:
    def __init__(self, index: int):
        if cv2 is None:
            raise CameraError("未安裝 opencv-python")
        self.cap = cv2.VideoCapture(index)
        if not self.cap.isOpened():
            raise CameraError(f"打不開攝像頭 #{index}")

    def read(self):
        ok, frame = self.cap.read()
        if not ok or frame is None:
            raise CameraError("讀不到畫面")
        return frame

    def release(self):
        self.cap.release()


# ════════════════════ 1. 偵測 ════════════════════
class PresenceDetector:
    """和『空車道基準畫面』比對，判斷車道上有沒有東西。

    和背景相減 (MOG2) 不同：車停住不動也會一直判定『有車』，不會被學成背景，
    所以欄杆不會壓在停住的車上。基準畫面只在車道空的時候才慢慢更新 (跟著光線變化)。
    真實停車場的安全判斷應該用地感線圈或紅外線，這是只有攝像頭時的替代做法。
    """

    def __init__(self, ratio: float, frames: int, diff_threshold: int = 30,
                 warmup: int = 15, calib_frames: int = 30, adapt: float = 0.002):
        self.ratio, self.frames, self.diff_threshold = ratio, frames, diff_threshold
        self.warmup, self.calib_frames, self.adapt = warmup, calib_frames, adapt
        self.calibrate()

    def calibrate(self):
        """重新拍空車道基準。校正期間 present=True (保守：欄杆不會因此降下)。"""
        self.ready = False
        self.present = True
        self.hits = 0
        self.ref = None
        self._acc, self._n, self._first = None, 0, None
        self._skip = self.warmup   # 剛開鏡頭的自動曝光畫面不採用

    @staticmethod
    def _gray(frame):
        g = cv2.cvtColor(cv2.resize(frame, (320, 240)), cv2.COLOR_BGR2GRAY)
        return cv2.GaussianBlur(g, (7, 7), 0)

    def _changed(self, g, ref_u8) -> float:
        diff = cv2.absdiff(g, ref_u8)
        _, mask = cv2.threshold(diff, self.diff_threshold, 255, cv2.THRESH_BINARY)
        return cv2.countNonZero(mask) / mask.size

    def _calibrating(self, g):
        if self._skip > 0:
            self._skip -= 1
            return
        if self._first is None:
            self._first = g
        elif self._changed(g, self._first) > self.ratio:
            log.warning("校正時車道上有東西在動，重新校正…")
            self._first, self._acc, self._n = g, None, 0
        if self._acc is None:
            self._acc, self._n = g.astype("float32"), 1
        else:
            cv2.accumulate(g, self._acc)
            self._n += 1
        if self._n >= self.calib_frames:
            self.ref = self._acc / self._n
            self.ready, self.present = True, False
            log.info("✅ 空車道基準已建立")

    def update(self, frame) -> bool:
        """回傳 True = 有車連續出現夠久 (可以觸發掃描)。"""
        g = self._gray(frame)
        if not self.ready:
            self._calibrating(g)
            return False
        changed = self._changed(g, cv2.convertScaleAbs(self.ref))
        self.present = changed > self.ratio
        if self.present:
            self.hits += 1
        else:
            self.hits = 0
            cv2.accumulateWeighted(g, self.ref, self.adapt)  # 只在空車道時更新基準
        return self.hits >= self.frames


# ════════════════════ 2. 掃描 ════════════════════
class Scanner(ABC):
    @abstractmethod
    def scan(self) -> ScanResult: ...


class PlateRecognizer(ABC):
    """換 OCR 引擎只要實作這個介面。回傳 [(文字, 信心度)]"""

    @abstractmethod
    def read(self, frame) -> list[tuple[str, float]]: ...


class EasyOCRRecognizer(PlateRecognizer):
    def __init__(self):
        import easyocr  # 沒安裝會丟 ImportError，由呼叫端轉手動
        self.reader = easyocr.Reader(["en"], gpu=False)

    def read(self, frame):
        results = self.reader.readtext(
            frame, allowlist="ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-")
        results.sort(key=lambda r: r[0][0][0])  # 由左到右
        cands = []
        for i, (_, text, conf) in enumerate(results):
            cands.append((text, conf))
            if i + 1 < len(results):  # 車牌常被切成「ABC」「1235」兩段，合併再試
                _, t2, c2 = results[i + 1]
                cands.append((text + t2, min(conf, c2)))
        return cands


class CameraScanner(Scanner):
    """連拍多張，對辨識結果投票，避免單張 OCR 認錯就放行。"""

    def __init__(self, camera: Camera, recognizer: PlateRecognizer, cfg: Config):
        self.camera, self.recognizer, self.cfg = camera, recognizer, cfg

    def scan(self) -> ScanResult:
        votes: Counter = Counter()
        conf_sum: dict[str, float] = defaultdict(float)
        for _ in range(self.cfg.scan_frames):
            best: dict[str, float] = {}
            for text, conf in self.recognizer.read(self.camera.read()):
                plate = normalize_plate(text)
                if conf >= self.cfg.min_confidence and is_valid_format(plate):
                    best[plate] = max(best.get(plate, 0.0), conf)
            for plate, conf in best.items():  # 每張畫面每個車牌最多一票
                votes[plate] += 1
                conf_sum[plate] += conf
        if votes:
            plate, n = votes.most_common(1)[0]
            if n >= self.cfg.min_votes:
                return ScanResult(plate, "camera", conf_sum[plate] / n)
        return ScanResult(None, "camera", 0.0)


class OperatorInput:
    """背景執行緒讀終端機輸入。主迴圈用 poll() 不會被卡住，畫面和欄杆照常運作。"""
    _EOF = object()

    def __init__(self):
        self._q: queue.Queue = queue.Queue()
        threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        while True:
            try:
                line = input()
            except EOFError:
                self._q.put(self._EOF)
                return
            self._q.put(line.strip())

    def poll(self, timeout: float = 0.0) -> Optional[str]:
        """沒有輸入回傳 None；輸入串流結束時丟 EOFError。"""
        try:
            item = self._q.get(timeout=timeout) if timeout else self._q.get_nowait()
        except queue.Empty:
            return None
        if item is self._EOF:
            raise EOFError
        return item


# ════════════════════ 5. 欄杆 ════════════════════
class GateState(Enum):
    CLOSED = "關閉"
    OPEN = "開啟"
    CLOSING = "關閉中"


class Gate(ABC):
    """一次授權只放行一台車。

    open()                 授權一台車 → 升起欄杆
    車經過 (感測器:有車→無車) 並且空了 clear_delay 秒 → 開始降下
    降下途中又偵測到車        → 立刻反轉升起 (防夾) 並記錄 TAILGATE (疑似跟車)
    一直沒等到車 (或沒有感測器)  → hold_sec 秒後降下
    感測器說『有車』或感測器出錯 → 絕不降下

    感測器 sensor: () -> bool，True=欄杆下有車；None=沒有感測器 (只能用計時關閉)。
    on_event(event, detail): 欄杆事件通知 (寫稽核日誌用)。

    接真實硬體：繼承 Gate，實作 _raise_arm / _lower_arm (失敗請丟例外)。
    """

    def __init__(self, hold_sec: float = 5.0,
                 sensor: Optional[Callable[[], bool]] = None,
                 clear_delay: float = 1.5, close_time: float = 1.5,
                 on_event: Optional[Callable[[str, str], None]] = None,
                 long_open_sec: float = 60.0):
        self.hold_sec, self.sensor = hold_sec, sensor
        self.clear_delay, self.close_time = clear_delay, close_time
        self.long_open_sec = long_open_sec
        self.on_event = on_event or (lambda event, detail="": None)
        self.state = GateState.CLOSED
        self._lock = threading.Lock()
        self._watching = False
        self._closing_at = 0.0
        self._begin_pass(time.monotonic())

    # ── 內部 ──
    def _emit(self, event: str, detail: str = ""):
        try:
            self.on_event(event, detail)
        except Exception:
            log.exception("欄杆事件通知失敗")

    def _present(self) -> bool:
        if self.sensor is None:
            return False
        try:
            return bool(self.sensor())
        except Exception:
            return True  # 感測器出錯 → 保守當作有車，不降欄杆

    def _begin_pass(self, now: float):
        self._opened_at, self._seen = now, False
        self._clear_since, self._warned, self._tail_logged = None, False, False

    def _try(self, fn, what: str) -> bool:
        try:
            fn()
            return True
        except Exception as e:
            log.error("🔧 欄杆%s失敗：%s", what, e)
            self._emit("GATE_ERROR", f"{what}失敗：{e}")
            return False

    def _start_closing(self, now: float):
        if self._try(self._lower_arm, "降下"):
            self.state, self._closing_at = GateState.CLOSING, now
        else:  # 降不下去：保持開啟，稍後重試
            self._clear_since, self._opened_at = None, now

    # ── 公開 ──
    def open(self) -> bool:
        """授權放行一台車；欄杆動作失敗回傳 False。"""
        with self._lock:
            now = time.monotonic()
            if self.state is GateState.OPEN:
                self._begin_pass(now)  # 再授權一台
                return True
            reopening = self.state is GateState.CLOSING
            if not self._try(self._raise_arm, "升起"):
                return False
            self.state = GateState.OPEN
            self._begin_pass(now)
            self._emit("GATE_REOPEN" if reopening else "GATE_OPEN")
            if not self._watching:
                self._watching = True
                threading.Thread(target=self._watch, daemon=True).start()
            return True

    def _watch(self):
        while True:
            time.sleep(0.1)
            with self._lock:
                if self.state is GateState.CLOSED:
                    self._watching = False
                    return
                now, present = time.monotonic(), self._present()

                if self.state is GateState.OPEN:
                    if present:
                        gap = now - self._clear_since if self._clear_since else 0.0
                        if self._seen and gap >= 0.5 and not self._tail_logged:
                            self._tail_logged = True
                            log.warning("⚠️ 前車通過後又有車輛進入 (未經掃描)")
                            self._emit("TAILGATE", "前車通過後又有車輛進入，未經掃描")
                        self._seen, self._clear_since = True, None
                        if not self._warned and now - self._opened_at > self.long_open_sec:
                            self._warned = True
                            self._emit("OPEN_TOO_LONG", f"欄杆開啟超過 {int(self.long_open_sec)} 秒且車輛仍在")
                    elif self._seen:
                        if self._clear_since is None:
                            self._clear_since = now
                        elif now - self._clear_since >= self.clear_delay:
                            self._start_closing(now)
                    elif now - self._opened_at >= self.hold_sec:
                        self._start_closing(now)

                else:  # CLOSING
                    if present:
                        if self._try(self._raise_arm, "升起"):
                            self.state = GateState.OPEN
                            self._begin_pass(now)
                            self._seen = True
                            log.warning("⚠️ 欄杆降下途中偵測到車輛，已反轉升起 (疑似跟車)")
                            self._emit("TAILGATE", "欄杆降下途中偵測到車輛，已反轉升起 (疑似跟車，未經掃描)")
                    elif now - self._closing_at >= self.close_time:
                        self.state = GateState.CLOSED
                        self._emit("GATE_CLOSED")
                        self._watching = False
                        return

    def shutdown(self, wait_sec: float = 10.0):
        """結束程式。先等自動流程把欄杆關好；有車在下面就保持開啟，不硬關。"""
        deadline = time.monotonic() + (wait_sec if self.sensor is not None else 0.0)
        while self.state is not GateState.CLOSED and time.monotonic() < deadline:
            time.sleep(0.1)
        with self._lock:
            if self.state is GateState.CLOSED:
                return
            if self._present():
                log.warning("⚠️ 結束時車輛仍在欄杆下，欄杆保持開啟，請人工處理")
                self._emit("SHUTDOWN_LEFT_OPEN", "結束時車輛仍在欄杆下，欄杆保持開啟")
            elif self._try(self._lower_arm, "降下"):
                self.state = GateState.CLOSED
                self._emit("GATE_CLOSED", "程式結束時關閉")

    @abstractmethod
    def _raise_arm(self): ...

    @abstractmethod
    def _lower_arm(self): ...


class SimulatedGate(Gate):
    def _raise_arm(self):
        log.info("🚧 欄杆 ↑ 升起")

    def _lower_arm(self):
        log.info("🚧 欄杆 ↓ 降下")


# ════════════════════ 4. 輸出 + 整條流程 ════════════════════
IN, OUT = "IN", "OUT"
HELP_TEXT = """指令：
  ABC-1235          用預設出入口處理這台車        in 車牌 / out 車牌   指定進場 / 出場
  pay [車牌]        櫃檯人員確認已收款 (沒寫車牌＝最近在出口等繳費的車)；駕駛也可以用 pay_station.py 繳費機自己繳
  list              目前在場車輛與費用            fee 車牌            查某台車費用
  stats             今日離場台數與收入            void 車牌           刪除錯誤的在場紀錄 (不收費)
  release [in|out]  操作員手動開閘一次 (預設出口)  q                  離開"""

REMIND_VERDICTS = (Verdict.UNREADABLE, Verdict.SUSPECT, Verdict.NOT_FOUND)


def announce(d: Decision, lane: str):
    icon = "✅" if d.allow else ("💰" if d.verdict is Verdict.PAY_DUE else "⛔")
    extra = f" | {d.note}" if d.note else ""
    log.info("%s [%s] %s | 車牌=%s | 來源=%s%s", icon, lane, d.verdict.value, d.plate or "-", d.source, extra)


class ParkingSystem:
    """串起：判斷車牌 → 在場紀錄與計費 → 兩個出入口的欄杆 → 日誌。"""

    def __init__(self, validator: Validator, lot: ParkingLot, gates: dict, audit: AuditLog,
                 default_lane: str = IN):
        self.validator, self.lot, self.gates, self.audit = validator, lot, gates, audit
        self.default_lane = default_lane
        self.pending_exit: dict[str, float] = {}   # 正在出口等繳費的車牌
        self.last_quote: Optional[str] = None
        self._ready: list[str] = []                 # 剛付清、等著車輛重新掃描出場的車牌
        self.quit_requested = False

    # ── 掃描或輸入的車牌 → 進場 / 出場 ──
    def process(self, scan: ScanResult, lane: str) -> Decision:
        d = self._enter(scan) if lane == IN else self._leave(scan)
        self._log(d, lane, scan.confidence if scan.source == "camera" else None)
        return d

    def _log(self, d: Decision, lane: str, confidence: Optional[float] = None):
        announce(d, lane)
        detail = f"[{lane}] " + (f"conf={confidence:.2f} " if confidence is not None else "") + d.note
        self.audit.write(d.verdict.name, d.plate or "", d.source, detail.strip())

    def _enter(self, scan: ScanResult) -> Decision:
        d = self.validator.check(scan)
        if not d.allow:
            return d
        plate = d.plate
        try:
            self.lot.check_entry(plate)
        except LotError as e:
            return Decision(plate, Verdict.FULL if e.code == "FULL" else Verdict.DUPLICATE, d.source, str(e))
        if not self.gates[IN].open():
            return Decision(plate, Verdict.GATE_FAULT, d.source,
                            "入口欄杆沒有動作，未建立進場紀錄；排除故障後請重新輸入 in 車牌")
        rec = self.lot.enter(plate)
        cap = f"/{self.lot.capacity}" if self.lot.capacity else ""
        d.note = f"進場 {rec.entered_at:%H:%M}，場內 {self.lot.count}{cap}"
        self.audit.write("ENTRY", plate, d.source, f"[IN] {d.note}")
        return d

    def _leave(self, scan: ScanResult) -> Decision:
        d = self.validator.check(scan, check_blacklist=False)
        if not d.allow:
            return d
        plate = d.plate
        if plate not in self.lot.inside:
            # 查不到就交給人處理 (車牌可能讀錯、或根本沒有進場紀錄)：重新輸入正確車牌，或 release 手動開閘
            return Decision(plate, Verdict.NOT_FOUND, d.source, "請人工處理：重新輸入正確車牌，或 release 手動開閘")
        q = self.lot.quote(plate)
        if q.due > 0:
            self.pending_exit[plate] = time.monotonic()
            self.last_quote = plate
            return Decision(plate, Verdict.PAY_DUE, d.source,
                            f"停車 {q.text}，應繳 NT${q.due}；收款後請輸入 pay")
        return self._finish_exit(plate, d.source, q)

    def _finish_exit(self, plate: str, source: str, q=None) -> Decision:
        q = q or self.lot.quote(plate)
        if not self.gates[OUT].open():
            return Decision(plate, Verdict.GATE_FAULT, source,
                            "出口欄杆沒有動作，尚未結算離場；排除故障後請重新輸入 out 車牌")
        summary = self.lot.exit(plate, q.now)
        self.pending_exit.pop(plate, None)
        self.audit.write("EXIT", plate, source, f"[OUT] 停車 {summary.text}，實收 NT${summary.fee}")
        return Decision(plate, Verdict.ALLOW, source, f"停車 {summary.text}，實收 NT${summary.fee}，已離場")

    # ── 終端機指令 ──
    def handle_text(self, text: str) -> Optional[Decision]:
        parts = text.split()
        if not parts:
            return None
        cmd, arg = parts[0].lower(), " ".join(parts[1:])
        if cmd in QUIT_WORDS:
            self.quit_requested = True
        elif cmd == "help":
            print(HELP_TEXT)
        elif cmd == "list":
            self.show_list()
        elif cmd == "stats":
            n, total = self.lot.today_summary()
            print(f"今日離場 {n} 台，實收 NT${total}；目前在場 {self.lot.count} 台")
        elif cmd in ("fee", "void") and not arg:
            print(f"用法：{cmd} 車牌")
        elif cmd == "fee":
            self.show_fee(normalize_plate(arg))
        elif cmd == "pay":
            return self.pay(normalize_plate(arg) if arg else None)
        elif cmd == "void":
            self.void(normalize_plate(arg))
        elif cmd == "release":
            self.release(arg.upper() if arg.upper() in (IN, OUT) else OUT)
        elif cmd in ("in", "out") and arg:
            return self.process(ScanResult(arg, "manual"), cmd.upper())
        else:
            return self.process(ScanResult(text, "manual"), self.default_lane)
        return None

    def pay(self, plate: Optional[str]) -> Optional[Decision]:
        plate = plate or self.last_quote
        if not plate:
            log.warning("沒有等待繳費的車，請輸入 pay 車牌")
            return None
        try:
            amount = self.lot.pay(plate)
        except LotError as e:
            log.warning("⚠️ %s", e)
            return None
        self.audit.write("PAYMENT", plate, "manual", f"NT${amount} (櫃檯)")
        if amount:
            log.info("💰 已收款 NT$%d (%s)", amount, plate)
        else:
            log.info("%s 目前不需繳費", plate)
        # 收款只更新金額，不開欄杆。車要在出口再掃描一次、比對通過 (應繳為 0) 才會開閘。
        if plate in self.pending_exit:      # 車正停在出口等著 → 通知可以重新掃描
            self.pending_exit.pop(plate, None)
            self._ready.append(plate)
        else:
            log.info("已繳費，請於 %d 分鐘內由出口離場 (到出口會再掃描比對)", self.lot.rules.grace_minutes)
        return None

    def poll_pending(self) -> list:
        """在出口等繳費的車，如果已經付清了 (繳費機或櫃檯)，就提示可以重新掃描。

        只是通知，**不會開欄杆**：付款只改金額，車輛要在出口重新掃描、比對通過才開閘。
        回傳這次剛付清的車牌 (攝像頭模式用來讓下一次偵測重新掃描)。
        """
        ready, self._ready = self._ready, []
        for plate, since in list(self.pending_exit.items()):
            if time.monotonic() - since > 600:            # 等超過 10 分鐘，車應該已經離開了
                self.pending_exit.pop(plate, None)
                continue
            try:
                q = self.lot.quote(plate)
            except LotError:                              # 紀錄已被刪除
                self.pending_exit.pop(plate, None)
                continue
            if q.due == 0:                                # 在繳費機付清了
                self.pending_exit.pop(plate, None)
                ready.append(plate)
        for plate in ready:
            log.info("💰 %s 已付清，請讓車輛重新掃描出場 (手動模式請輸入 out %s)", plate, plate)
        return ready

    def show_fee(self, plate: str):
        try:
            q = self.lot.quote(plate)
        except LotError as e:
            print(e)
            return
        print(f"{plate} 進場 {q.entered_at:%m/%d %H:%M}，已停 {q.text}，總費用 NT${q.total}，"
              f"已繳 NT${q.paid}，目前應繳 NT${q.due}" + ("（寬限內）" if q.in_grace else ""))

    def show_list(self):
        rows = sorted(self.lot.inside.values(), key=lambda r: r.entered_at)
        cap = f"/{self.lot.capacity}" if self.lot.capacity else ""
        print(f"目前在場 {len(rows)}{cap} 台")
        for r in rows:
            q = self.lot.quote(r.plate)
            paid = f"，已繳 NT${r.paid_amount}" if r.paid_amount else ""
            print(f"  {r.plate:<9} 進場 {r.entered_at:%m/%d %H:%M}  已停 {q.text:<8} 目前總費用 NT${q.total}{paid}")

    def void(self, plate: str):
        try:
            rec = self.lot.void(plate)
        except LotError as e:
            log.warning("⚠️ %s", e)
            return
        self.pending_exit.pop(plate, None)
        self.audit.write("VOID", plate, "manual", f"刪除在場紀錄 (進場 {rec.entered_at:%m/%d %H:%M}，已繳 NT${rec.paid_amount})")
        log.info("🗑 已刪除 %s 的在場紀錄 (不收費)", plate)

    def release(self, lane: str):
        ok = self.gates[lane].open()
        self.audit.write("MANUAL_RELEASE", detail=f"[{lane}] 操作員手動開閘" + ("" if ok else " (失敗)"))
        log.warning("🔓 操作員手動開閘 [%s]%s (不會建立或結算任何紀錄)", lane, "" if ok else "，但欄杆沒有動作")


# ════════════════════ 執行模式 ════════════════════
def run_manual(system: ParkingSystem, operator: OperatorInput):
    print(f"手動模式 (預設出入口：{system.default_lane})：輸入車牌，in/out 車牌 指定進出場，help 看指令，q 離開。")
    while not system.quit_requested:
        try:
            line = operator.poll(timeout=0.5)
        except EOFError:
            break
        system.poll_pending()
        if line:
            system.handle_text(line)


def overlay(frame, status: str, color, gate: Gate, sensor: str, lane: str):
    font = cv2.FONT_HERSHEY_SIMPLEX
    cv2.putText(frame, f"[{lane}] GATE: {gate.state.name}   SENSOR: {sensor}", (10, 28), font, 0.7, (255, 255, 255), 2)
    if status:
        cv2.putText(frame, status, (10, 62), font, 0.8, color, 2)
    cv2.putText(frame, "s:scan  b:recalibrate  q:quit  | type plate in terminal",
                (10, frame.shape[0] - 12), font, 0.5, (255, 255, 255), 1)


def run_camera(cfg: Config, system: ParkingSystem, lane: str, operator: OperatorInput) -> bool:
    """攝像頭負責 lane (IN/OUT)。回傳 True = 正常結束；False = 攝像頭/OCR 無法使用，請轉手動。"""
    gate, audit = system.gates[lane], system.audit
    try:
        cam = Camera(cfg.camera_index)
    except CameraError as e:
        log.warning("攝像頭無法啟動：%s", e)
        return False
    try:
        recognizer = EasyOCRRecognizer()
    except Exception as e:  # ImportError / 模型下載失敗
        log.warning("OCR 無法啟動：%s", e)
        cam.release()
        return False

    detector = PresenceDetector(cfg.presence_ratio, cfg.presence_frames, cfg.diff_threshold)
    scanner = CameraScanner(cam, recognizer, cfg)
    gate.sensor = lambda: detector.present
    WHITE, GREEN, RED, AMBER = (255, 255, 255), (0, 200, 0), (0, 0, 255), (0, 200, 255)
    status, color, status_until = "", WHITE, 0.0
    armed = False          # 車道空過一次才允許下一次自動掃描 (同一台被擋的車不會一直重掃)
    last_scan, fails, camera_failed = 0.0, 0, False

    def show(d: Decision, hint: bool = False):
        nonlocal status, color, status_until
        status = f"{d.verdict.name} {d.plate or ''}".strip()
        color = GREEN if d.allow else (AMBER if d.verdict in REMIND_VERDICTS + (Verdict.PAY_DUE,) else RED)
        status_until = time.monotonic() + (10 if hint or d.verdict is Verdict.PAY_DUE else 4)

    log.info("攝像頭模式啟動 (負責%s出入口)：請確認車道是空的，正在建立基準畫面…", "入口" if lane == IN else "出口")
    audit.write("CAMERA_START", detail=f"[{lane}]")

    try:
        while True:
            try:
                frame = cam.read()
                fails = 0
            except CameraError:
                fails += 1
                if fails >= 30:  # 連續讀不到 → 判定故障
                    log.error("攝像頭中斷，改用手動模式")
                    camera_failed = True
                    return False
                time.sleep(0.1)
                continue

            triggered = detector.update(frame)
            if not detector.present:
                armed = True
            key = cv2.waitKey(1) & 0xFF
            if key == ord("q"):
                return True
            if key == ord("b"):
                detector.calibrate()
                armed = False
                log.info("重新校正空車道，請確認車道上沒有車…")
                audit.write("RECALIBRATE", detail=f"[{lane}]")

            now = time.monotonic()
            if system.poll_pending():      # 出口等繳費的車已付清 → 下一次偵測會重新掃描，比對通過才開閘
                armed = True
            d: Optional[Decision] = None
            try:
                typed = operator.poll()
            except EOFError:
                typed = None
            if typed:
                d = system.handle_text(typed)
                if system.quit_requested:
                    return True
                if d is not None:
                    show(d)
            elif key == ord("s") or (triggered and armed and gate.state is GateState.CLOSED
                                     and now - last_scan > cfg.cooldown_sec):
                log.info("🚗 掃描中…")
                scan = scanner.scan()
                armed = False
                d = system.process(scan, lane)
                last_scan = time.monotonic()
                hint = d.verdict in REMIND_VERDICTS
                if hint:  # 只提醒，不等待；可隨時在終端機輸入車牌，或按 s 重掃
                    log.warning("⚠️ %s：請在終端機直接輸入車牌 (Enter 送出)，或按 s 重新掃描", d.verdict.value)
                show(d, hint)

            shown, shown_color = (status, color) if time.monotonic() < status_until else ("", WHITE)
            sensor = "CALIBRATING" if not detector.ready else ("BUSY" if detector.present else "EMPTY")
            overlay(frame, shown, shown_color, gate, sensor, lane)
            cv2.imshow("Entry Camera" if lane == IN else "Exit Camera", frame)
    finally:
        if camera_failed:  # 沒有感測器了 → 欄杆只能用計時關閉
            gate.sensor = None
            log.warning("⚠️ 已失去車輛感測器，欄杆改用計時關閉，請確認欄杆下沒有車")
            audit.write("SENSOR_LOST", detail=f"[{lane}] 攝像頭中斷")
        cam.release()
        cv2.destroyAllWindows()


class NamedGate(SimulatedGate):
    """模擬欄杆，印出是哪個出入口。"""

    def __init__(self, name: str, **kw):
        super().__init__(**kw)
        self.name = name

    def _raise_arm(self):
        log.info("🚧 %s欄杆 ↑ 升起", self.name)

    def _lower_arm(self):
        log.info("🚧 %s欄杆 ↓ 降下", self.name)


def main():
    ap = argparse.ArgumentParser(description="智慧停車場 (進出場 + 計費)")
    ap.add_argument("--manual", action="store_true", help="只用手動輸入車牌")
    ap.add_argument("--lane", choices=["in", "out"], default="in",
                    help="攝像頭負責的出入口，也是直接輸入車牌時的預設出入口 (預設 in)")
    ap.add_argument("--camera", type=int, default=0, help="攝像頭編號 (預設 0)")
    ap.add_argument("--blacklist", default="blacklist.txt", help="黑名單檔")
    ap.add_argument("--log", default="decisions.csv", help="稽核日誌檔 (空字串=不記錄)")
    ap.add_argument("--state", default="lot_state.json", help="在場車輛資料檔 (空字串=不存檔)")
    ap.add_argument("--history", default="history.csv", help="離場紀錄檔 (空字串=不存檔)")
    ap.add_argument("--hold", type=float, default=5.0, help="放行後最多等車幾秒")
    ap.add_argument("--capacity", type=int, default=50, help="車位數 (0=不限)")
    g = ap.add_argument_group("收費規則 (預設值是假設，請依實際場地調整)")
    g.add_argument("--free-min", type=int, default=15, help="免費分鐘數 (預設 15)")
    g.add_argument("--block-min", type=int, default=30, help="計費單位分鐘數 (預設 30)")
    g.add_argument("--block-fee", type=int, default=15, help="每單位金額 (預設 15 元)")
    g.add_argument("--cap", type=int, default=150, help="每 24 小時最高收費 (預設 150，0=不設上限)")
    g.add_argument("--grace-min", type=int, default=15, help="繳費後須在幾分鐘內離場 (預設 15)")
    args = ap.parse_args()

    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(message)s", datefmt="%H:%M:%S")
    try:
        rules = FeeRules(args.free_min, args.block_min, args.block_fee, args.cap or None, args.grace_min)
    except ValueError as e:
        raise SystemExit(f"❌ 收費設定有誤：{e}")
    cfg = Config(camera_index=args.camera, blacklist_file=args.blacklist, gate_hold_sec=args.hold,
                 audit_file=args.log, state_file=args.state, history_file=args.history,
                 capacity=args.capacity or None)
    lane = IN if args.lane == "in" else OUT

    audit = AuditLog(cfg.audit_file)
    lot = ParkingLot(cfg.capacity, rules, cfg.state_file or None, cfg.history_file or None)

    def make_gate(name: str, tag: str) -> Gate:
        return NamedGate(name, hold_sec=cfg.gate_hold_sec, clear_delay=cfg.clear_delay_sec,
                         close_time=cfg.close_time_sec,
                         on_event=lambda ev, detail="": audit.write(ev, detail=f"[{tag}] {detail}".strip()))

    gates = {IN: make_gate("入口", IN), OUT: make_gate("出口", OUT)}
    system = ParkingSystem(Validator(cfg.blacklist_file), lot, gates, audit, default_lane=lane)
    operator = OperatorInput()
    audit.write("STARTUP", detail=("manual" if args.manual else f"camera lane={lane}") + f" 在場={lot.count}")
    log.info("車位 %s，在場 %d 台。收費：免費 %d 分，每 %d 分 NT$%d，24 小時最高 %s，繳費後 %d 分內離場。輸入 help 看指令。",
             cfg.capacity or "不限", lot.count, rules.free_minutes, rules.block_minutes, rules.block_fee,
             f"NT${rules.daily_cap}" if rules.daily_cap else "不設上限", rules.grace_minutes)

    try:
        if not args.manual and run_camera(cfg, system, lane, operator):
            return
        if not args.manual:
            log.warning("→ 切換為手動輸入模式")
            audit.write("FALLBACK_MANUAL")
        run_manual(system, operator)
    except KeyboardInterrupt:
        pass
    finally:
        for gate in gates.values():
            gate.shutdown()
        audit.write("SHUTDOWN")
        audit.close()


if __name__ == "__main__":
    main()
