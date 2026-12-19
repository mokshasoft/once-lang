#!/usr/bin/env bash
# Heap-mode runtime regression net — RISC-V 64 under QEMU (Plan 0.53 Phase 4).
#
# Mirror of run-exit-tests.sh, but builds each compiler/test/*.once for
# --target riscv64 with the RISC-V cross toolchain and runs the resulting
# static ELF under qemu-riscv64 (user-mode), checking the process exit code.
#
# Requires: the riscv64 cross binutils (as/ld/objcopy) and qemu-riscv64.
# The once build shells out to $AS/$LD/$OBJCOPY, so we point those at the
# cross tools. Assembly/linking is fully cross; execution is emulated.
#
# Usage: tests/run-exit-tests-riscv64.sh ["<default build flags>"]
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

# RISC-V cross toolchain + emulator.
CROSS="riscv64-unknown-linux-gnu"
QEMU="${QEMU_RISCV64:-qemu-riscv64}"
command -v "$CROSS-as" >/dev/null    || { echo "missing $CROSS-as"; exit 2; }
command -v "$CROSS-ld" >/dev/null    || { echo "missing $CROSS-ld"; exit 2; }
command -v "$CROSS-objcopy" >/dev/null || { echo "missing $CROSS-objcopy"; exit 2; }
command -v "$QEMU" >/dev/null        || { echo "missing $QEMU"; exit 2; }
export AS="$CROSS-as" LD="$CROSS-ld" OBJCOPY="$CROSS-objcopy"

pass=0; fail=0; skip=0; declare -a failed=()
for f in "$TESTDIR"/*.once; do
  name="$(basename "$f" .once)"
  grep -qiE '^--.*\bPENDING\b' "$f" && { skip=$((skip+1)); echo "SKIP $name (PENDING)"; continue; }
  exp="$(grep -oiE 'expected.*exit (code )?[0-9]+|exit code [0-9]+' "$f" | grep -oE '[0-9]+' | head -1)"
  [ -z "$exp" ] && continue
  params="$(grep -oiE '^-- *params:.*' "$f" | sed -E 's/^-- *params: *//I' | head -1)"
  [ -z "$params" ] && params="$DEFAULT_PARAMS"
  # Link each imported interpretation that ships a riscv64 implementation.
  Iargs=()
  while read -r mod; do
    rel="${mod#I.}"; rel="${rel//.//}"
    [ -f "$STRATA/Interpretations/$rel.riscv64" ] && Iargs+=(-I:riscv64 "$mod")
  done < <(grep -oE '^import +[A-Za-z0-9_.]+' "$f" | awk '{print $2}')
  for opt in "${OPTS[@]}"; do
    tag="${opt:+-noopt}"
    timeout "${ONCE_BUILD_TIMEOUT:-5}" $ONCE build --exe --target riscv64 $params $opt "${Iargs[@]}" --strata "$STRATA" "$f" -o "$BUILD/$name$tag" >"$BUILD/$name$tag.log" 2>&1; brc=$?
    if [ ! -f "$BUILD/$name$tag" ]; then
      echo "FAIL(build) $name$tag (expected exit $exp)$([ "$brc" = 124 ] && echo " TIMEOUT: compile over ${ONCE_BUILD_TIMEOUT:-5}s") — see $BUILD/$name$tag.log"
      fail=$((fail+1)); failed+=("$name$tag"); continue
    fi
    # Per-test wall-clock cap: a codegen bug can loop forever under qemu.
    # timeout exits 124 on expiry, which surfaces as a FAIL (never a hang).
    # D220: `emit` is a REAL SigOp now, so an emitting test writes machine words
    # to stdout. Capture them next to the build log rather than into the terminal;
    # the two builds' outputs are compared below.
    timeout 10 "$QEMU" "$BUILD/$name$tag" > "$BUILD/$name$tag.trace" 2>/dev/null; got=$?
    if [ "$got" -eq "$exp" ]; then
      pass=$((pass+1))
    elif [ "$got" -eq 124 ]; then
      echo "FAIL $name$tag: TIMEOUT (hang) under qemu-riscv64, expected exit $exp"
      fail=$((fail+1)); failed+=("$name$tag")
    else
      echo "FAIL $name$tag: expected exit $exp, got $got (qemu-riscv64)"
      fail=$((fail+1)); failed+=("$name$tag")
    fi
    # the test's `--  trace:` line, if it has one (tests/check-trace.sh)
    "$ROOT/tests/check-trace.sh" "$f" "$BUILD/$name$tag.trace" 8 "$name$tag" \
      || { fail=$((fail+1)); failed+=("$name$tag(trace)"); }
    # plan 0.159 T3b (D768): on every run, the test's `-- report:` lines (tests/check-report.sh)
    "$ROOT/tests/check-report.sh" "$ONCE" riscv64 "$STRATA" "$f" "$params $opt" "$BUILD/$name$tag-r" "${Iargs[@]}" \
      || { fail=$((fail+1)); failed+=("$name$tag(report)"); }
  done
  if [ "${#OPTS[@]}" -eq 2 ] && ! cmp -s "$BUILD/$name-noopt.trace" "$BUILD/$name.trace"; then
    echo "FAIL $name: the optimized build emits other output than --no-optimize"
    fail=$((fail+1)); failed+=("$name")
  fi
done
echo "=== riscv64/qemu exit-code tests: $pass passed, $fail failed, $skip skipped ==="
"$ROOT/tests/run-sel4-tests.sh" riscv64 || fail=$((fail+1))
[ "$fail" -eq 0 ]
