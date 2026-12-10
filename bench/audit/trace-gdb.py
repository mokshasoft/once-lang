# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/audit/trace-gdb.py — used by round.sh (gdb -batch -x trace-gdb.py --args BIN): single-steps
# a program from once_main to its exit and writes a histogram of the executed instructions, by
# function and by class, to $TRACE_OUT (json).
import gdb, json, os, re, collections
gdb.execute("set pagination off")
gdb.execute("break once_main")
gdb.execute("run", to_string=True)
fn = collections.Counter(); cls = collections.Counter(); seq = []
arch = gdb.selected_frame().architecture()
def classify(a):
    m = a.split()[0]
    if m.startswith("call") or m.startswith("ret"): return "call/ret"
    if m.startswith("j"): return "branch"
    if m.startswith("mov") and "(%rsp)" in a: return "mov-stack"
    if m.startswith("mov") and "(%rip)" in a: return "mov-global"
    if m.startswith("mov"): return "mov-reg/heap"
    if m in ("lea", "leaq") and "%rsp" in a: return "lea-sp"
    if m in ("sub","add","subq","addq") and "%rsp" in a: return "sp-adjust"
    return "alu/other"
n = 0
while True:
    try:
        f = gdb.selected_frame()
    except gdb.error:
        break
    pc = f.pc()
    name = f.name() or hex(pc)
    a = arch.disassemble(pc)[0]["asm"]
    fn[name] += 1; cls[classify(a)] += 1; n += 1
    if os.environ.get("TRACE_SEQ") and name == os.environ.get("TRACE_SEQ"): seq.append(a)
    try:
        gdb.execute("stepi", to_string=True)
    except gdb.error:
        break
    if n > 2000000: break
json.dump({"n": n, "fn": fn, "cls": cls, "seq": seq}, open(os.environ["TRACE_OUT"], "w"))
