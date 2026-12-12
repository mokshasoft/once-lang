#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# plan 0.159 T3b (D768; docs/design/t3b/design.md §6): a test's `--report` lines, asserted.
#
# A test lists the lines it expects with `--  report: <line>` directives, written with two blanks
# after `--` so `once fmt` keeps each one whole (a comment line indented past `-- ` is kept as
# written, Format.Comment; one blank would let it wrap a long line). When the build params
# are not `--slot` (D775: the register lowering is the default; the slot path has no report), the test is built once more with `--report` (and
# its `-- report-params:` flags, e.g. `--inline`), and each listed line must be in OUTBASE.report
# verbatim; a line whose path is `?` fails it too (every fold is placed). The lines are
# arch-independent, so the three runners share one directive list. Tests never read assembly.
#
# Usage: tests/check-report.sh ONCE TARGET STRATA TEST.once "PARAMS" OUTBASE [-I:ARCH MODULE ...]
# Exit 0: nothing to check, or every line found; 1: a line missing (printed), or no report written.
set -u
ONCE="$1"; TARGET="$2"; STRATA="$3"; TEST="$4"; PARAMS="$5"; OUT="$6"; shift 6
case " $PARAMS " in *" --slot "*) exit 0 ;; esac   # D775: every build but `--slot` is the register lowering
grep -qE '^-- *report:' "$TEST" || exit 0
extra="$(grep -oiE '^-- *report-params:.*' "$TEST" | sed -E 's/^-- *report-params: *//I' | head -1)"
rm -f "$OUT.report"   # a failed build leaves none
timeout "${ONCE_BUILD_TIMEOUT:-5}" "$ONCE" build --exe --target "$TARGET" $PARAMS $extra --report "$@" \
  --strata "$STRATA" "$TEST" -o "$OUT" >"$OUT.report.log" 2>&1
if [ ! -f "$OUT.report" ]; then
  echo "FAIL(report) $(basename "$TEST" .once): no $OUT.report written — see $OUT.report.log"
  exit 1
fi
rc=0
while IFS= read -r want; do
  grep -qxF -- "$want" "$OUT.report" || { echo "FAIL(report) $(basename "$TEST" .once): missing line: $want"; rc=1; }
done < <(grep -E '^-- *report:' "$TEST" | sed -E 's/^-- *report: *//')
if grep -qE '^fold \? ' "$OUT.report"; then
  echo "FAIL(report) $(basename "$TEST" .once): a fold with no source path (?) in $OUT.report"; rc=1
fi
exit $rc
