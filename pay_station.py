#!/usr/bin/env python3
"""繳費機 (模擬) — 駕駛自己輸入車牌、看費用、投錢付款

使用方式：
    1. 先在一個終端機啟動閘門程式：  python parking.py --manual
    2. 另外開第二個終端機，在【同一個資料夾】執行：  python pay_station.py

繳費機和閘門程式是兩個各自執行的程式，靠同一份 lot_state.json 溝通 (parking_lot.py 負責上鎖與同步)：
    - 在場車輛、進場時間、已繳金額都從這份檔案讀
    - 繳費機付款後寫回檔案 → 閘門程式馬上看得到
    - 收費規則也從檔案讀，所以金額一定和閘門程式算的一樣
    - 付款只更新金額，不會開欄杆。車開到出口被掃描、比對 (應繳為 0) 之後，閘門程式才會開閘

付款方式 (模擬)：輸入投入的金額 (可以分次投)；c = 刷卡 (剛好扣款)；n = 取消並退錢。
"""
from __future__ import annotations

import argparse
import logging
from datetime import timedelta
from pathlib import Path
from typing import Optional

from parking import AuditLog, normalize_plate
from parking_lot import LotError, ParkingLot


def ask(prompt: str) -> Optional[str]:
    try:
        return input(prompt).strip()
    except EOFError:
        return None


def collect(lot: ParkingLot, plate: str):
    """投幣流程。回傳 (最後一次報價, 投入金額)；取消回傳 None。"""
    inserted = 0
    while True:
        q = lot.quote(plate)
        if q.due == 0 or inserted >= q.due:
            return q, inserted
        ans = ask(f"  還需投入 NT${q.due - inserted}  (輸入金額 / c=刷卡 / n=取消)：")
        if ans is None or ans.lower() in ("n", "no", "cancel"):
            if inserted:
                print(f"  已取消，退回 NT${inserted}")
            else:
                print("  已取消")
            return None
        if ans.lower() in ("c", "card"):
            inserted = q.due                      # 刷卡：剛好扣目前應繳的金額
        elif ans.isdigit() and int(ans) > 0:
            inserted += int(ans)
        elif ans:
            print("  請輸入數字金額，或 c / n")


def serve(lot: ParkingLot, audit: AuditLog, plate: str):
    try:
        q = lot.quote(plate)
    except LotError:
        print(f"  查無 {plate} 的進場紀錄。請確認車牌，或洽服務人員。")
        return
    print(f"  {plate}  進場 {q.entered_at:%m/%d %H:%M}，已停 {q.text}")
    print(f"  總費用 NT${q.total}，已繳 NT${q.paid}，應繳 NT${q.due}")

    grace = lot.rules.grace_minutes
    if q.due == 0:
        rec = lot.inside[plate]
        if rec.paid_at:
            print(f"  ✅ 已繳費，請於 {rec.paid_at + timedelta(minutes=grace):%H:%M} 前由出口離場。")
        else:
            print(f"  ✅ 目前在免費時間內，不需繳費，可直接由出口離場。")
        return

    result = collect(lot, plate)
    if result is None:
        return
    q, inserted = result
    try:
        paid = lot.pay(plate, q.now)
    except LotError as e:
        print(f"  ⚠️ {e}，已退回 NT${inserted}")
        return
    if paid == 0:                                  # 投錢的時候已經在別處繳清了
        print(f"  這台車已經繳清，已退回 NT${inserted}")
        return
    change = inserted - paid
    audit.write("PAYMENT", plate, "kiosk", f"NT${paid} (投入 NT${inserted}，找零 NT${change})")
    print(f"\n  ✅ 繳費完成：NT${paid}" + (f"，找零 NT${change}" if change else ""))
    print(f"  請於 {q.now + timedelta(minutes=grace):%H:%M} 前由出口離場。")


def main():
    ap = argparse.ArgumentParser(description="繳費機 (模擬)")
    ap.add_argument("--state", default="lot_state.json", help="在場車輛資料檔 (要和 parking.py 用同一個)")
    ap.add_argument("--log", default="decisions.csv", help="稽核日誌檔 (空字串=不記錄)")
    args = ap.parse_args()

    logging.basicConfig(level=logging.WARNING, format="%(message)s")
    if not Path(args.state).exists():
        raise SystemExit(f"❌ 找不到 {args.state}。請先啟動 parking.py，並在同一個資料夾執行本程式 (或用 --state 指定位置)。")
    lot = ParkingLot(None, None, args.state, None)  # 費率從檔案讀，和閘門程式一致
    audit = AuditLog(args.log)
    r = lot.rules
    print("═══ 繳費機 ═══")
    print(f"收費：{r.free_minutes} 分鐘內免費，之後每 {r.block_minutes} 分鐘 NT${r.block_fee}"
          + (f"，24 小時最高 NT${r.daily_cap}" if r.daily_cap else "") + f"；繳費後 {r.grace_minutes} 分鐘內離場。")

    while True:
        raw = ask("\n請輸入車牌 (q 離開)：")
        if raw is None or raw.lower() in ("q", "quit", "exit"):
            break
        if raw:
            serve(lot, audit, normalize_plate(raw))
    audit.close()


if __name__ == "__main__":
    main()
