# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/audit/decomp.py T2.json T3.json PROG.s — used by round.sh: one round = trace 3 - trace 2;
# split by function role, read from PROG.s (a helper: a lincore function with no arithmetic
# whose calls are all to helpers, i.e. a dup, drop or no-op of a flat value).
import json, re, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
def diff(k): return {x: b[k].get(x, 0) - a[k].get(x, 0) for x in set(a[k]) | set(b[k])}
tot = b["n"] - a["n"]
print(f"per round: {tot}")
for k in ("cls", "fn"):
    for x, v in sorted(diff(k).items(), key=lambda t: -t[1]):
        if v: print(f"  {k:3} {v:5}  {x}")
body, cur = {}, None
for line in open(sys.argv[3]):
    m = re.match(r'^([A-Za-z_.][\w.$]*):\s*$', line)
    if m and line.startswith('.Lonce'): continue          # a block label inside a function
    if m: cur = m.group(1); body[cur] = []; continue      # a function, or a .L_thunk (its own body)
    if cur and line.startswith('    '): body[cur].append(line.strip())
ALU = re.compile(r'^(add|sub|imul|idiv|cmp|test|and|or|xor|neg|sar|shl|set|movzb|sbb|cqto|j)')
helper, changed = set(), True
while changed:
    changed = False
    for f, ins in body.items():
        if f in helper or 'lincore' not in f: continue
        if all((i.split()[1] in helper) if i.startswith('call') else not (ALU.match(i) and '%rsp' not in i) for i in ins):
            helper.add(f); changed = True
fn = diff("fn")
h = sum(v for f, v in fn.items() if f in helper)
ar = sum(v for f, v in fn.items() if 'arith' in f)
al = sum(v for f, v in fn.items() if 'alloc' in f)
print(f"split: helpers {h}, arith blocks {ar}, allocator {al}, rest {tot - h - ar - al}")
