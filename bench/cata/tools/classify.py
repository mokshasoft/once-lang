#!/usr/bin/env python3
"""classify.py BINARY COUNTS N — attribute executed x86-64 instructions per element.

COUNTS is stepcount's output (count, hex address). Each instruction is put in one
class by its text; also per function (the symbol it is in). Prints instructions
per element (count / N) per class and per function.
"""
import re
import subprocess
import sys
from collections import defaultdict

binary, counts_path, n = sys.argv[1], sys.argv[2], int(sys.argv[3])

dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", binary],
                     capture_output=True, text=True, check=True).stdout
text, owner, nxt = {}, {}, {}
sym = "?"
prev = None
for line in dis.splitlines():
    m = re.match(r"^([0-9a-f]+) <(.+)>:", line)
    if m:
        sym = m.group(2)
        continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(.*)$", line)
    if m:
        a = int(m.group(1), 16)
        text[a] = m.group(2).strip()
        owner[a] = sym
        if prev is not None:
            nxt[prev] = a
        prev = a

def cls(a):
    t = text.get(a, "?")
    op = t.split()[0] if t != "?" else "?"
    args = t[len(op):].strip()
    if "%rsp" in args and "(" in args and op.startswith("mov"):
        return "slot load/store (frame)"
    if op in ("sub", "add") and args.endswith("%rsp"):
        return "frame adjust"
    if op.startswith("call") or op.startswith("ret") or op.startswith("push") or op.startswith("pop"):
        return "call/ret"
    if "%r15" in args and op.startswith("lea"):
        return "room check"
    if op.startswith("cmp") and "%rsp" in args:
        return "room check"
    if op.startswith("mov") and args.startswith("$"):
        n2 = nxt.get(a)
        reg = args.split(",")[-1].strip()
        if n2 is not None and text.get(n2, "").startswith("test") and reg in text[n2]:
            return "constant then test (known branch)"
        return "constant load"
    if op.startswith("test") or op.startswith("j"):
        return "test/branch"
    if op.startswith("mov") and "(" in args:
        return "heap load/store"
    if op.startswith("mov"):
        return "register move"
    return "arith/other"

by_cls = defaultdict(int)
by_fun = defaultdict(int)
total = 0
for line in open(counts_path):
    c, a = line.split()
    c, a = int(c), int(a, 16)
    total += c
    by_cls[cls(a)] += c
    by_fun[owner.get(a, "?")] += c

print(f"total {total} instructions, {total / n:.1f} per element (N={n})")
print("-- per class (per element)")
for k, v in sorted(by_cls.items(), key=lambda kv: -kv[1]):
    print(f"  {v / n:7.1f}  {k}")
print("-- per function (per element)")
for k, v in sorted(by_fun.items(), key=lambda kv: -kv[1])[:12]:
    print(f"  {v / n:7.1f}  {k}")
