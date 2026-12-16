#!/usr/bin/env python3
"""loopdiff.py OURS OURS.cnt HAND HAND.cnt N OURSYMS HANDSYMS — plan 0.159's check of a shape.

Prints the loop the compiler emits and the hand loop, each instruction with its executions per node
(count / N; COUNTS from stepcount), and compares them: the executed instructions in address order, registers
renamed by first use, labels by position among the executed instructions. Exit 0 only if they are the same
loop; a proof of a shape starts only then (plan 0.159, THE PROCESS). SYMS: comma-separated symbols (a loop
whose allocator routines are called lists them too).
"""
import re
import subprocess
import sys


def load(binary, counts, n, syms):
    dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", binary],
                         capture_output=True, text=True, check=True).stdout
    cnt = {}
    for line in open(counts):
        p = line.split()
        if len(p) >= 2 and p[0].isdigit():
            cnt[int(p[1], 16)] = int(p[0])
    sym, out = None, []
    for line in dis.splitlines():
        m = re.match(r"^[0-9a-f]+ <(.+)>:", line)
        if m:
            sym = m.group(1)
            continue
        m = re.match(r"^\s*([0-9a-f]+):\s+(.*)$", line)
        if m and sym in syms:
            a = int(m.group(1), 16)
            c = cnt.get(a, 0)
            if c:
                out.append((a, sym, re.sub(r"\s+", " ", m.group(2).split("#")[0].strip()), c / n))
    return [x for s in syms for x in out if x[1] == s and x[3] >= 0.01]


def canon(code):
    pos = {a: i for i, (a, _, _, _) in enumerate(code)}
    names = {}
    res = []
    for _, _, t, _ in code:
        t = re.sub(r"%[a-z0-9]+", lambda m: m.group(0) if m.group(0) in ("%rsp", "%r15") else names.setdefault(m.group(0), f"r{len(names)}"), t)
        m = re.match(r"^(j\w+|call) ([0-9a-f]+) ", t + " ")
        if m:
            t = f"{m.group(1)} @{pos.get(int(m.group(2), 16), 'out')}"
        res.append(t)
    return res


ours = load(sys.argv[1], sys.argv[2], int(sys.argv[5]), sys.argv[6].split(","))
hand = load(sys.argv[3], sys.argv[4], int(sys.argv[5]), sys.argv[7].split(","))
for name, code in (("OURS", ours), ("HAND", hand)):
    print(f"{name}: {len(code)} instructions, {sum(x[3] for x in code):.1f} executed per node")
    for a, _, t, c in code:
        print(f"  {c:5.2f}  {a:6x}  {t}")
same = canon(ours) == canon(hand)
print("SAME LOOP" if same else "DIFFERENT")
sys.exit(0 if same else 1)
