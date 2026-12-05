# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-filter, fused: chkL of the multiples of 3, affine forward (i = 3, 6, ..).
.include "fused-common.s"
run:
    xorl %eax, %eax
    movl $1, %ecx
    movl $3, %esi
    cmpq $LIST_N, %rsi
    ja 2f
1:  AFF %rsi
    addq $3, %rsi
    cmpq $LIST_N, %rsi
    jbe 1b
2:
.ifdef OWNED
    ret
.else
    BTAIL
.endif
