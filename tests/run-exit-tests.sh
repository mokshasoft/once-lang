#!/usr/bin/env bash
# Heap-mode runtime regression net.
#
# For every compiler/test/*.once that declares an expected exit code
# ("-- Expected: exit N"), build it for x86_64 and run the binary, checking
# the process exit code. This catches regressions that are invisible to the
# Agda proofs because the proofs are value-level while the observable is the
# SigOp trace (e.g. the optimizer's `→Unit ⇒ terminal` rule dropping
# effectful SigOps so a program silently exits 0).
#
# Each test is built once with `--no-optimize` and once without (in `Heap`,
# the compiler's only mode on the command line, D352). A test may override
# the params with a line:
#     -- params: <flags>
# A test may be skipped (not yet implemented) with a line containing:
#     -- PENDING
#
# Usage: tests/run-exit-tests.sh ["<default build flags>"]
set -u
# Each test runs twice, without and with the optimizer; both runs must exit
# with the expected code and emit the same output (the optimizer keeps the
# trace, D347). Given build flags, each test runs once with exactly those.
if [ $# -ge 1 ]; then DEFAULT_PARAMS="$1"; OPTS=(""); else DEFAULT_PARAMS=""; OPTS=("--no-optimize" ""); fi
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TESTDIR="$ROOT/compiler/test"
STRATA="$ROOT/Strata"
BUILD="$(mktemp -d)"
ONCE="${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin once 2>/dev/null)}"
[ -x "$ONCE" ] || { echo "no once binary (run: cd compiler && cabal build exe:once)"; exit 2; }

pass=0; fail=0; skip=0; declare -a failed=()
for f in "$TESTDIR"/*.once; do
  name="$(basename "$f" .once)"
  grep -qiE '^--.*\bPENDING\b' "$f" && { skip=$((skip+1)); echo "SKIP $name (PENDING)"; continue; }
  exp="$(grep -oiE 'expected.*exit (code )?[0-9]+|exit code [0-9]+' "$f" | grep -oE '[0-9]+' | head -1)"
  [ -z "$exp" ] && continue
  params="$(grep -oiE '^-- *params:.*' "$f" | sed -E 's/^-- *params: *//I' | head -1)"
  [ -z "$params" ] && params="$DEFAULT_PARAMS"
  # Link each imported interpretation that ships an x86_64 implementation.
  Iargs=()
  while read -r mod; do
    rel="${mod#I.}"; rel="${rel//.//}"
    [ -f "$STRATA/Interpretations/$rel.x86_64" ] && Iargs+=(-I:x86_64 "$mod")
  done < <(grep -oE '^import +[A-Za-z0-9_.]+' "$f" | awk '{print $2}')
  for opt in "${OPTS[@]}"; do
    tag="${opt:+-noopt}"
    timeout "${ONCE_BUILD_TIMEOUT:-5}" $ONCE build --exe --target x86_64 $params $opt "${Iargs[@]}" --strata "$STRATA" "$f" -o "$BUILD/$name$tag" >"$BUILD/$name$tag.log" 2>&1; brc=$?
    if [ ! -x "$BUILD/$name$tag" ]; then
      echo "FAIL(build) $name$tag (expected exit $exp)$([ "$brc" = 124 ] && echo " TIMEOUT: compile over ${ONCE_BUILD_TIMEOUT:-5}s") — see $BUILD/$name$tag.log"
      fail=$((fail+1)); failed+=("$name$tag"); continue
    fi
    # D220: `emit` is a REAL SigOp now, so a test that emits writes machine words
    # to stdout. Capture that output (it is kept next to the build log for
    # inspection, and the two builds' outputs are compared below) rather than
    # letting raw bytes into the terminal. The ORDERED trace is asserted by `traceCases`.
    timeout 10 "$BUILD/$name$tag" > "$BUILD/$name$tag.trace" 2>/dev/null; got=$?
    if [ "$got" -eq "$exp" ]; then
      pass=$((pass+1))
    else
      echo "FAIL $name$tag: expected exit $exp, got $got"
      fail=$((fail+1)); failed+=("$name$tag")
    fi
    # the test's `--  trace:` line, if it has one (tests/check-trace.sh)
    "$ROOT/tests/check-trace.sh" "$f" "$BUILD/$name$tag.trace" 8 "$name$tag" \
      || { fail=$((fail+1)); failed+=("$name$tag(trace)"); }
    # plan 0.159 T3b (D768): on every run, the test's `-- report:` lines (tests/check-report.sh)
    "$ROOT/tests/check-report.sh" "$ONCE" x86_64 "$STRATA" "$f" "$params $opt" "$BUILD/$name$tag-r" "${Iargs[@]}" \
      || { fail=$((fail+1)); failed+=("$name$tag(report)"); }
  done
  if [ "${#OPTS[@]}" -eq 2 ] && ! cmp -s "$BUILD/$name-noopt.trace" "$BUILD/$name.trace"; then
    echo "FAIL $name: the optimized build emits other output than --no-optimize"
    fail=$((fail+1)); failed+=("$name")
  fi
done
echo "=== exit-code tests: $pass passed, $fail failed, $skip skipped ==="
"$ROOT/tests/run-sel4-tests.sh" x86_64 || fail=$((fail+1))
[ "$fail" -eq 0 ]
