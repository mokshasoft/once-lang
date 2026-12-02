#!/usr/bin/env python3
"""compare-sweeps.py BASE.log NEW.log [--pct 12] [--abs 5] — compare two
tools/check-seq.sh logs module by module (wall seconds, the LAST green
result of each module in each log) and flag what got slower.

A module is FLAGGED when it is slower by more than PCT percent AND by more
than ABS seconds: the box's noise floor is ±12 % (agda-rss-noise-floor), and
a 3 s → 4 s change on a tiny module is +33 % of nothing.  Modules present in
only one log are listed apart (renamed, added, deleted).

Prints a table sorted by absolute change, then totals and the flagged list.
rc 0: nothing flagged · rc 1: something flagged (profile it: S6(d))."""
import re, sys

def walls(path):
    w = {}
    for l in open(path, encoding="utf-8", errors="replace"):
        m = re.match(r"^=== RESULT (\S+) rc=(\d+)\s+wall=(\d+)s", l)
        if m and m.group(2) == "0":
            w[m.group(1)] = int(m.group(3))
    return w

def main(a):
    pct = float(a[a.index("--pct") + 1]) if "--pct" in a else 12.0
    ab = float(a[a.index("--abs") + 1]) if "--abs" in a else 5.0
    files = [x for i, x in enumerate(a) if not x.startswith("--") and (i == 0 or not a[i - 1].startswith("--"))]
    base, new = walls(files[0]), walls(files[1])
    both = sorted(set(base) & set(new), key=lambda m: new[m] - base[m], reverse=True)
    flagged = []
    print("%-44s %7s %7s %7s %7s" % ("module", "base", "new", "Δs", "Δ%"))
    for m in both:
        b, n = base[m], new[m]
        d = n - b; p = (100.0 * d / b) if b else float("inf")
        mark = ""
        if d > ab and p > pct:
            flagged.append((m, b, n, p)); mark = "  ⚠"
        print("%-44s %7d %7d %+7d %+6.0f%%%s" % (m, b, n, d, p, mark))
    tb = sum(base[m] for m in both); tn = sum(new[m] for m in both)
    print("\nTOTAL over %d common modules: base %d s, new %d s (%+.1f%%)" % (len(both), tb, tn, 100.0 * (tn - tb) / tb if tb else 0))
    only_b = sorted(set(base) - set(new)); only_n = sorted(set(new) - set(base))
    if only_b: print("only in base (%d): %s" % (len(only_b), " ".join(only_b)))
    if only_n: print("only in new  (%d): %s" % (len(only_n), " ".join(only_n)))
    if flagged:
        print("\nFLAGGED (> %g %% and > %g s slower): %d" % (pct, ab, len(flagged)))
        for m, b, n, p in flagged: print("  %s  %d → %d s (%+.0f%%)" % (m, b, n, p))
        sys.exit(1)
    print("\nnothing slower beyond the noise floor")

if __name__ == "__main__":
    main(sys.argv[1:])
