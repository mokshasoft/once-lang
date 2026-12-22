#!/usr/bin/env bash
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
#
# decided-check.sh — plan 0.159 (D821): print, for a program, the three decisions that take its root theorem off
# every postulate (`VCode.Passes.Decided`: noPass?, noArm?, covered?, at each allocator setting). `yes` on all three
# is a root with no postulate on its path (an arm's B, plan 0.159 THE PROCESS).
#
# The decisions are not in the shipped compiler: `covered?` imports the emission's proof modules for its types, and
# extracting them adds ~110 modules / ~260k lines of Haskell to every build. So this script, run once per arm, applies
# `driver-report.patch` (the decisions appended to `--report`), extracts and builds the compiler in its own builddir
# (`compiler/dist-decided`), runs `--report` on each program, and restores the tree (the patch, MAlonzo, the cabal
# file). It needs a clean Driver.agda, Driver.hs and once.cabal.
#
# Usage (from formal/):  scripts/decided/decided-check.sh TARGET PROGRAM.once...   (TARGET: x86_64 | x86_32 | riscv64)
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
FORMAL="$(cd "$HERE/../.." && pwd)"
ROOT="$(cd "$FORMAL/.." && pwd)"
target=$1; shift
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
new=$(comm -23 <(cd compiler/src && find MAlonzo/Code -name '*.hs' | sed 's/\.hs$//; s|/|.|g' | sort) \
               <(grep -oE "MAlonzo\.Code[A-Za-z0-9_.']*" compiler/once.cabal | sort -u))
last=$(grep -n "^ *MAlonzo\.Code\." compiler/once.cabal | head -1 | cut -d: -f1)
printf '%s\n' $new | sed 's/^/      /' | sed -i "${last}r /dev/stdin" compiler/once.cabal
(cd compiler && cabal build --builddir=dist-decided exe:once) > "${TMPDIR:-/tmp}/decided-cabal.log" 2>&1 \
  || { echo "decided-check: cabal build failed (${TMPDIR:-/tmp}/decided-cabal.log)" >&2; exit 2; }
once=$(cd compiler && cabal list-bin --builddir=dist-decided once)
work=$(mktemp -d "${TMPDIR:-/tmp}/decided.XXXXXX")
rc=0
for f in "${progs[@]}"; do
  for inl in "" --inline; do
    (cd "$work" && "$once" build --target "$target" --vcode --report $inl --strata "$ROOT/Strata" "$f" -o prog > log 2>&1) \
      || { echo "$f$inl: build failed"; rc=1; continue; }
    sed "s|^|$(basename "$f")${inl:+ $inl}: |" "$work/prog.report" | grep decided
    grep decided "$work/prog.report" | grep -qE " no( |$)" && rc=1
  done
done
exit $rc
