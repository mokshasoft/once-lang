#!/usr/bin/env bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
#
# decided-check.sh — plan 0.159 (D822, D924): print, for a program, the decisions that take its root theorem off every
# postulate (`VCode.Passes.Decided`, at each allocator setting), and judge those ON THE ROOT'S PATH (`judge`): exit 0 is
# a root with no postulate on its path (an arm's B, plan 0.159 THE PROCESS); each refusal is named.
#
#   noPass, mapArms, accCov     `Passes.Owed` (`ops-kept-owed`, the passes' run)
#   noArm | recArms | listArms | walkArms, walkCov, nodes      `Shape.OwedArmLands`, `Shape.WalkLands` (each arm key lands)
#   pushCovered, push           `Top.Uncovered`, `FlatCore.RunLow.low-push-owed`; clos (D925): `ZfArrive.low-clos-owed`
#
# The others (covered, listCov, lentRec) are reported only: another decision takes their place on the path.
#
# The decisions are not in the shipped compiler: `covered?` imports the emission's proof modules for its types, and
# extracting them adds ~110 modules / ~260k lines of Haskell to every build. So this script, run once per arm, applies
# `driver-report.patch` (the decisions appended to `--report`), extracts and builds the compiler in its own builddir
# (`compiler/dist-decided`), runs `--report` on each program, and restores the tree (the patch, MAlonzo, the cabal
# file). It needs a clean Driver.agda, Driver.hs and once.cabal.
#
# Usage (from formal/):  scripts/decided/decided-check.sh TARGET PROGRAM.once...   (TARGET: x86_64 | x86_32 | riscv64, or several: x86_32,riscv64)
#         scripts/decided/decided-check.sh --judge REPORT      (judge a saved report's lines)
set -uo pipefail
# judge: read report lines, name each refusal on the root's path; exit 1 where there is one, or no line at all
judge() {
  awk '/: decided push /{ n++; if ($0 !~ /: decided push [a-z.]+: yes( |$)/ || $0 ~ / clos no/) { print "ON THE PATH: " $0; bad=1 } next }
       /: decided /{ n++; miss=""
         k=split("noPass mapArms accCov walkCov nodes pushCovered", need, " ")
         for (i=1; i<=k; i++) if ($0 !~ (" " need[i] " yes( |$)")) miss=miss " " need[i]
         if ($0 !~ / (noArm|recArms|listArms|walkArms) yes( |$)/) miss=miss " walkArms"
         if (miss != "") { split($0, h, ": noPass"); print "ON THE PATH: " h[1] ":" miss; bad=1 } }
       END { if (!n) { print "decided-check: no decision reported"; bad=1 } exit bad }' "$1"
}
[ "${1:-}" = --judge ] && { judge "$2"; exit; }
HERE="$(cd "$(dirname "$0")" && pwd)"
FORMAL="$(cd "$HERE/../.." && pwd)"
ROOT="$(cd "$FORMAL/.." && pwd)"
IFS=, read -ra targets <<< "$1"; shift
progs=(); for f in "$@"; do progs+=("$(realpath "$f")"); done
cd "$ROOT" || exit 2
git diff --quiet -- formal/Once/LinCore/Compile/Driver.agda compiler/once.cabal compiler/src/MAlonzo \
  || { echo "decided-check: Driver.agda, once.cabal or MAlonzo has local changes" >&2; exit 2; }
restore() {
  cd "$ROOT" || return
  git checkout -q -- formal/Once/LinCore/Compile/Driver.agda compiler/once.cabal compiler/src/MAlonzo
  git ls-files --others --exclude-standard compiler/src/MAlonzo | grep '\.hs$' | xargs -r rm -f
}
trap restore EXIT
git apply "$HERE/driver-report.patch" || exit 2
(cd "$FORMAL" && make malonzo) > "${TMPDIR:-/tmp}/decided-malonzo.log" 2>&1 || { echo "decided-check: make malonzo failed" >&2; exit 2; }
# the extracted modules the cabal file does not list (the decisions' cone), added after the last MAlonzo entry
# (the stdlib modules a new import needs, which `make malonzo` does not copy: only Once/*)
(cd "$FORMAL/_build/malonzo" && find MAlonzo/Code -name '*.hs' -not -path 'MAlonzo/Code/Once/*') | while read -r m; do
  [ -e "compiler/src/$m" ] || { mkdir -p "compiler/src/$(dirname "$m")"; cp "$FORMAL/_build/malonzo/$m" "compiler/src/$m"; }
done
# (only what the extraction's root reaches: `_build/malonzo` keeps the files of modules no longer imported, whose names are stale)
new=$(comm -23 <(python3 "$HERE/reached.py" compiler/src MAlonzo.Code.Once.Extract.Root | sort) \
               <(grep -oE "MAlonzo\.Code[A-Za-z0-9_.']*" compiler/once.cabal | sort -u))
[ -n "$new" ] || { echo "decided-check: the extraction reaches no decision module" >&2; exit 2; }
last=$(grep -n "^ *MAlonzo\.Code\." compiler/once.cabal | head -1 | cut -d: -f1)
printf '%s\n' $new | sed 's/^/      /' | sed -i "${last}r /dev/stdin" compiler/once.cabal
(cd compiler && cabal build --builddir=dist-decided exe:once) > "${TMPDIR:-/tmp}/decided-cabal.log" 2>&1 \
  || { echo "decided-check: cabal build failed (${TMPDIR:-/tmp}/decided-cabal.log)" >&2; exit 2; }
once=$(cd compiler && cabal list-bin --builddir=dist-decided once)
work=$(mktemp -d "${TMPDIR:-/tmp}/decided.XXXXXX")
rc=0; : > "$work/lines"
for target in "${targets[@]}"; do
  # (riscv64 is assembled by the cross tools, as `tests/run-exit-tests-riscv64.sh`)
  if [ "$target" = riscv64 ]; then x=riscv64-unknown-linux-gnu; export AS=$x-as LD=$x-ld OBJCOPY=$x-objcopy; else unset AS LD OBJCOPY; fi
  for f in "${progs[@]}"; do
  for inl in "" --inline; do
    (cd "$work" && "$once" build --target "$target" --vcode --report $inl --strata "$ROOT/Strata" "$f" -o prog > log 2>&1) \
      || { echo "$target $f$inl: build failed"; rc=1; continue; }
    sed "s|^|$target $(basename "$f")${inl:+ $inl}: |" "$work/prog.report" | grep decided | tee -a "$work/lines"
  done
done; done
judge "$work/lines" || rc=1
exit $rc
