# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-general, fused: r = (r*r + i) % 1009 for i = N .. 1.
.include "fused-common.s"
run:
    xorl %ecx, %ecx
    movq $LIST_N, %rsi
    testq %rsi, %rsi
    jz 2f
1:  imulq %rcx, %rcx
    addq %rsi, %rcx
    MOD1009 %rcx
    decq %rsi
    jnz 1b
2:  movq %rcx, %rax
.ifdef OWNED
    ret
.else
    BTAIL
.endif
