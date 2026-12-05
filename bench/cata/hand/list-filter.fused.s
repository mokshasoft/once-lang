# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-filter, fused: chkL of the multiples of 3: r = r*31 + i for i = 3*floor(N/3) .. 3, step 3.
.include "fused-common.s"
run:
    movq $LIST_N / 3 * 3, %rcx
    xorl %eax, %eax
    testq %rcx, %rcx
    jz 2f
1:  imulq $31, %rax, %rax
    addq %rcx, %rax
    subq $3, %rcx
    jnz 1b
2:
.ifdef OWNED
    ret
.else
    BTAIL
.endif
