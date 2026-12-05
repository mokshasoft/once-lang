# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-sum, fused: s += i for i = N .. 1.
.include "fused-common.s"
run:
    xorl %eax, %eax
    movq $LIST_N, %rcx
    testq %rcx, %rcx
    jz 2f
1:  addq %rcx, %rax
    decq %rcx
    jnz 1b
2:
.ifdef OWNED
    ret
.else
    BTAIL
.endif
