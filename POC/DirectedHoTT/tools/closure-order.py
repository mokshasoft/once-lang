#!/usr/bin/env python3
"""closure-order.py MOD... — print the DirectedHoTT modules MOD... depend on,
themselves included, in DEPENDENCY ORDER (each after everything it imports),
one per line as a path under DirectedHoTT/ without `.agda` — the input
tools/check-seq.sh wants:

    python3 DirectedHoTT/tools/closure-order.py Examples/Knot/Red | \\
        DirectedHoTT/tools/check-seq.sh LOG -

MOD may be a path (`Examples/Knot/Red`, `.agda` optional) or a directory
(every module under it).  `--only DIR` keeps only the modules under DIR
(e.g. check just the Knot, its closure being known green).  Run from POC/ or
DirectedHoTT/."""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # DirectedHoTT/

def path(mod):  # DirectedHoTT.X.Y -> X/Y.agda
    return os.path.join(ROOT, *mod.split(".")[1:]) + ".agda"

def main(args):
    only = None
    if "--only" in args:
        i = args.index("--only"); only = args[i + 1].rstrip("/") + "/"; del args[i:i + 2]
    roots = []
    for a in args:
        a = a[:-5] if a.endswith(".agda") else a
        a = a[len("DirectedHoTT/"):] if a.startswith("DirectedHoTT/") else a
        d = os.path.join(ROOT, a)
        if os.path.isdir(d):
            for dp, _, fs in os.walk(d):
                roots += [os.path.relpath(os.path.join(dp, f[:-5]), ROOT) for f in sorted(fs) if f.endswith(".agda")]
        else:
            roots.append(a)
    seen, out = set(), []
    def go(mod):
        if mod in seen: return
        seen.add(mod)
        p = path(mod)
        if not os.path.exists(p): return
        txt = open(p, encoding="utf-8").read()
        for d in re.findall(r"^\s*(?:open\s+)?import\s+(DirectedHoTT\.[\w.]+)", txt, re.M):
            go(d)
        out.append(os.path.relpath(p, ROOT)[:-5])
    for r in sorted(roots):
        go("DirectedHoTT." + r.replace("/", "."))
    for m in out:
        if only is None or m.startswith(only): print(m)

if __name__ == "__main__":
    main(sys.argv[1:])
