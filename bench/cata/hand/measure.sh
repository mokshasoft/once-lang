#!/bin/bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# measure.sh BIN...: exit, user instructions, best-of-5 user cycles, text size
for b in "$@"; do
  "./$b" </dev/null >/dev/null 2>&1; st=$?
  ins=$(perf stat -x, -e instructions:u "./$b" 2>&1 >/dev/null | awk -F, '/instructions/{print $1}')
  best=
  for _ in 1 2 3 4 5; do
    c=$(perf stat -x, -e cycles:u "./$b" 2>&1 >/dev/null | awk -F, '/cycles/{print $1}')
    if [ -z "$best" ] || [ "$c" -lt "$best" ]; then best=$c; fi
  done
  txt=$(size -A "$b" | awk '$1==".text"{print $2}')
  printf '%-22s %4s %12s %12s %8s\n' "$b" "$st" "$ins" "$best" "$txt"
done
