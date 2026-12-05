# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-mapw, fused: chkW of [(3i+1, i)]: the affine forward sum of 10i + 1.
.include "fused-common.s"
run:
    xorl %eax, %eax
    movl $1, %ecx
    movl $1, %esi
    cmpq $LIST_N, %rsi
    ja 2f
1:  leaq (%rsi,%rsi,4), %rdx
    leaq 1(%rdx,%rdx), %rdx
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
