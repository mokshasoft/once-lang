#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# plan 0.159 P1: a test's `--  trace: <words>` line, the machine words it emits (I.Test.Emit), in order.
# Comparing the two builds' outputs does not see an effect that both lose, so a test whose point is the
# order or the presence of its effects states them.
#
# Usage: tests/check-trace.sh TEST.once OUTPUT WORDBYTES NAME
# Exit 0: no such line, or the output is it; 1: another output (printed).
set -u
exp="$(grep -oE '^-- *trace:.*' "$1" | sed -E 's/^-- *trace: *//' | head -1 | xargs)"
grep -qE '^-- *trace:' "$1" || exit 0
got="$(od -An -v -td"$3" "$2" | xargs)"
[ "$got" = "$exp" ] && exit 0
echo "FAIL(trace) $4: expected '$exp', got '${got:0:200}'"
exit 1
