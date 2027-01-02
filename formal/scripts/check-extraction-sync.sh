#!/usr/bin/env bash
# Extraction-sync check (D162).
#
# Two hand-maintained mirrors of the extraction drift silently, and only a
# build nobody had run in 84 commits ever noticed:
#
#   (1) `once.cabal`'s MAlonzo module list vs the modules the program imports.
#       On 2026-09-08 it listed two modules that no longer exist and omitted
#       one that does; adding `Once.Extract.Names` re-broke it minutes later.
#   (2) hand-written references to extracted names, which carry AGDA'S
#       INTERNAL SERIAL (`d_resolveImports_1008`). Any Agda edit renumbers
#       them; that extraction cost 24 renames by hand.
#
# Neither is a correctness question — both fail loudly at compile time. This
# turns "discover it thirty minutes into a build" into "one command, with the
# replacement listed".
set -u
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
C="$ROOT/compiler"
status=0

# (1) is by REACHABILITY: once.cabal lists exactly the MAlonzo modules (the Once modules and the
# stdlib's alike) that a Haskell import chain reaches from the library's exposed modules and the
# executables' and tests' sources. Agda extracts more (Extract.Root imports proof modules, and the
# stdlib modules they use: the ring solver alone was 19 MB), but erasure leaves them unimported, so
# they are extracted and never compiled.
reach=$(cd "$C" && python3 -I - <<'PY'
import re, os, glob
imp = re.compile(r'^import\s+(?:qualified\s+)?([A-Z][\w.]*)', re.M)
cab = open('once.cabal').read()
ex = cab[cab.index('exposed-modules:'):]
ex = ex[:ex.index('other-modules:')]
roots = re.findall(r'^\s+([A-Z][\w.]*)\s*$', ex, re.M)
for f in glob.glob('app/**/*.hs', recursive=True) + glob.glob('test/**/*.hs', recursive=True):
    roots += imp.findall(open(f, errors='ignore').read())
seen, st = set(), list(roots)
while st:
    m = st.pop()
    p = os.path.join('src', *m.split('.')) + '.hs'
    if m in seen or not os.path.exists(p):
        continue
    seen.add(m)
    st += imp.findall(open(p, errors='ignore').read())
print('\n'.join(sorted(m for m in seen if m.startswith('MAlonzo.Code.'))))
PY
)
reach=$(echo "$reach" | sort -u)
cabal=$(grep -oE "^ +MAlonzo\.Code\.[A-Za-z0-9_.]*" "$C/once.cabal" | tr -d ' ' | sort -u)
missing=$(comm -13 <(echo "$cabal") <(echo "$reach"))
stale=$(comm -23 <(echo "$cabal") <(echo "$reach"))
if [ -n "$missing" ]; then
  echo "once.cabal is MISSING modules the program imports (add to other-modules):"
  echo "$missing" | sed 's/^/    /'; status=1
fi
if [ -n "$stale" ]; then
  echo "once.cabal lists modules nothing imports (remove; an unimported stdlib .hs: git rm):"
  echo "$stale" | sed 's/^/    /'; status=1
fi

# (2) looks only in the modules the program reaches: an extracted module nothing imports may be a stale one that still
# has the old name
bad=""
files=$(echo "$reach" | grep '^MAlonzo\.Code\.Once\.' | sed "s|\.|/|g; s|^|$C/src/|; s|$|.hs|")
for ref in $(find "$C/src/Once" -name '*.hs' -exec grep -ohE "\b(d|C|T)_[A-Za-z0-9'_-]+_[0-9]+" {} + 2>/dev/null | sort -u); do
  grep -qwF -- "$ref" $files 2>/dev/null || bad="$bad $ref"
done
if [ -n "$bad" ]; then
  echo "hand-written code references extracted names that no longer exist:"
  for b in $bad; do
    base="${b%_*}"
    now=$(grep -hoE -- "${base}_[0-9]+" $files 2>/dev/null | sort -u | tr '\n' ' ')
    echo "    $b   ->  ${now:-<gone: renamed or removed>}"
  done
  status=1
fi

[ "$status" -eq 0 ] && echo "extraction sync: OK (cabal module list and extracted-name references agree)"
exit $status
