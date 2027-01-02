# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-foldl, fused: acc = (acc*acc + i) % 1009 for i = 1 .. N.
.include "fused-common.s"
run:
    xorl %ecx, %ecx
    movl $1, %esi
    cmpq $LIST_N, %rsi
    ja 2f
1:  imulq %rcx, %rcx
    addq %rsi, %rcx
    MOD1009 %rcx
    incq %rsi
    cmpq $LIST_N, %rsi
    jbe 1b
2:  movq %rcx, %rax
.ifdef OWNED
    ret
.else
    BTAIL
.endif
