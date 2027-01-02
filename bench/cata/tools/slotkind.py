#!/usr/bin/env python3
"""slotkind.py BINARY COUNTS N — split executed frame-slot loads/stores (x86-64) by cause.

area-arg : a store to the call area just before a call that passes `lea b(%rsp)` (arguments by memory, §5)
area-res : a load from the call area just after such a call (results by memory, §5)
around   : another slot access next to a call (a name live across the call: the call rule, (b))
other    : the rest (register pressure from the few colours, (a))
"Next to" means within WIN straight-line instructions, no label or jump in between.
"""
import re, subprocess, sys
from collections import defaultdict

binary, counts_path, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
WIN = 14
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", binary],
                     capture_output=True, text=True, check=True).stdout
order, text, owner, targets = [], {}, {}, set()
sym = "?"
for line in dis.splitlines():
    m = re.match(r"^([0-9a-f]+) <(.+)>:", line)
    if m:
        sym = m.group(2); continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(.*)$", line)
    if m:
        a = int(m.group(1), 16); t = m.group(2).strip()
        order.append(a); text[a] = t; owner[a] = sym
        j = re.match(r"^j\w*\s+([0-9a-f]+)", t)
        if j: targets.add(int(j.group(1), 16))
idx = {a: i for i, a in enumerate(order)}

def slot(t):
    m = re.match(r"^mov\w*\s+(.*)$", t)
    if not m or "%rsp" not in t or "(" not in t: return None
    args = m.group(1)
    mm = re.search(r"(-?0x[0-9a-f]+|)\(%rsp\)", args)
    off = int(mm.group(1), 16) if mm and mm.group(1) else 0
    store = args.rstrip().endswith("(%rsp)")
    return off, store

def area_base(i, step):
    """walk from i in direction step to the nearest call in straight line; return lea base or None, and found-call."""
    k = i
    for _ in range(WIN):
        k += step
        if k < 0 or k >= len(order): return None, False
        a = order[k]; t = text[a]
        if step > 0 and a in targets: return None, False
        if step < 0 and order[k + 1] in targets: return None, False
        if t.startswith("j") or t.startswith("ret"): return None, False
        if t.startswith("call"):
            # the call's argument pointer: the nearest `lea b(%rsp),%rax` before it
            for q in range(k - 1, max(k - 6, -1), -1):
                mm = re.match(r"^lea\s+(-?0x[0-9a-f]+|)\(%rsp\),%r(ax|di)", text[order[q]])
                if mm: return (int(mm.group(1), 16) if mm.group(1) else 0), True
            return None, True
    return None, False

tot = defaultdict(float); per_fn = defaultdict(lambda: defaultdict(float))
for line in open(counts_path):
    c, a = line.split(); c = int(c); a = int(a, 16)
    t = text.get(a)
    if t is None: continue
    s = slot(t)
    if s is None: continue
    off, store = s
    i = idx[a]
    if store:
        b, near = area_base(i, +1)
        k = "area-arg" if b is not None and b <= off < b + 64 else ("around" if near else "other")
    else:
        b, near = area_base(i, -1)
        k = "area-res" if b is not None and b <= off < b + 64 else ("around" if near else "other")
    tot[k] += c / n; per_fn[owner[a]][k] += c / n
print("  ".join(f"{k} {tot[k]:.1f}" for k in ("area-arg", "area-res", "around", "other")))
for f, d in sorted(per_fn.items(), key=lambda x: -sum(x[1].values())):
    print(f"  {sum(d.values()):6.1f}  {f}: " + "  ".join(f"{k} {v:.1f}" for k, v in sorted(d.items())))
