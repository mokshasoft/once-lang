# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-map, fused: chkL of [3i+1] as the affine forward sum (i = 1 .. N).
.include "fused-common.s"
run:
    xorl %eax, %eax
    movl $1, %ecx
    movl $1, %esi
    cmpq $LIST_N, %rsi
    ja 2f
1:  leaq 1(%rsi,%rsi,2), %rdx
    AFF %rdx
    incq %rsi
    cmpq $LIST_N, %rsi
    jbe 1b
2:
.ifdef OWNED
    ret
.else
    BTAIL
.endif
