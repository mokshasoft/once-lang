# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-expand, fused: chkL of [1, 2, 2, 3, ..] affine forward.
.include "fused-common.s"
run:
    xorl %eax, %eax
    movl $1, %ecx
    movl $1, %esi
    cmpq $LIST_N, %rsi
    ja 2f
1:  AFF %rsi
    leaq 1(%rsi), %rdx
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
