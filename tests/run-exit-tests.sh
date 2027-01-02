#!/usr/bin/env bash
# Heap-mode runtime regression net.
#
# For every compiler/test/*.once that declares its expected observable
# ("-- Expected: trace [v, …]", optionally ", end halted|exhausted"), build it
# for x86_64, run the binary, and check the trace `I.Test.Emit` writes and the
# end (`tests/check-trace.py`; plan 0.140 §3.5: the end is a kind and carries
# no value, values go in the trace). This catches regressions that are invisible to the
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

# The Host the tests run under: ONCE_TEST_HOST=linux (default) or bare.
ARCH=x86_64; LINUX_RUN=()
source "$ROOT/tests/test-host.sh"

pass=0; fail=0; skip=0; declare -a failed=()
for f in $(test_shard "$TESTDIR"/*.once); do
  name="$(basename "$f" .once)"
  grep -qiE '^--.*\bPENDING\b' "$f" && { skip=$((skip+1)); echo "SKIP $name (PENDING)"; continue; }
  if why="$(host_skip "$f")"; then skip=$((skip+1)); echo "SKIP $name ($why)"; continue; fi
  # The expected observable (plan 0.140 §3.5): "Expected: trace [v, …]", and
  # ", end halted" / ", end exhausted" when the run does not return.
  line="$(grep -iE '^--.*expected[^:]*: *trace \[' "$f" | head -1)"
  [ -z "$line" ] && continue
  exp="$(printf '%s' "$line" | grep -oE 'trace \[[^]]*\]' | sed 's/^trace //')"
  end="$(printf '%s' "$line" | grep -oE 'end (returned|halted|exhausted)' | sed 's/^end //')"
  end="${end:-returned}"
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
    timeout "${ONCE_BUILD_TIMEOUT:-5}" $ONCE build --exe --target x86_64 "${HOST_FLAGS[@]}" $params $opt "${Iargs[@]}" --strata "$STRATA" "$f" -o "$BUILD/$name$tag" >"$BUILD/$name$tag.log" 2>&1; brc=$?
    if [ ! -x "$BUILD/$name$tag" ]; then
      echo "FAIL(build) $name$tag (expected trace $exp, end $end)$([ "$brc" = 124 ] && echo " TIMEOUT: compile over ${ONCE_BUILD_TIMEOUT:-5}s") — see $BUILD/$name$tag.log"
      fail=$((fail+1)); failed+=("$name$tag"); continue
    fi
    # The trace is machine words on stdout: captured next to the build log,
    # checked against the expectation, and compared between the two builds.
    "${RUN[@]}" "$BUILD/$name$tag" > "$BUILD/$name$tag.trace" 2>/dev/null; got=$?
    if why="$(python3 "$ROOT/tests/check-trace.py" "$END_TABLE" 8 "$BUILD/$name$tag.trace" "$got" "$exp" "$end")"; then
      pass=$((pass+1))
    else
      echo "FAIL $name$tag: $why"
      fail=$((fail+1)); failed+=("$name$tag")
    fi
    # plan 0.159 T3b (D769): on every run, the test's `-- report:` lines (tests/check-report.sh)
    "$ROOT/tests/check-report.sh" "$ONCE" x86_64 "$STRATA" "$f" "$params $opt" "$BUILD/$name$tag-r" "${Iargs[@]}" \
      || { fail=$((fail+1)); failed+=("$name$tag(report)"); }
  done
  if [ "${#OPTS[@]}" -eq 2 ] && ! cmp -s "$BUILD/$name-noopt.trace" "$BUILD/$name.trace"; then
    echo "FAIL $name: the optimized build emits other output than --no-optimize"
    fail=$((fail+1)); failed+=("$name")
  fi
done
echo "=== x86_64/$HOST_LABEL exit tests (trace and end): $pass passed, $fail failed, $skip skipped ==="
# The seL4 Host has its own runner; it runs with the Linux pass.
[ "$ONCE_TEST_HOST" = linux ] && [ -z "${ONCE_TEST_SHARD:-}" ] && { "$ROOT/tests/run-sel4-tests.sh" x86_64 || fail=$((fail+1)); }
[ "$fail" -eq 0 ]
