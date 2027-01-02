# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-scan, fused: T + chkL of the suffix sums S_i = T - (1 + .. + i-1), affine forward.
.include "fused-common.s"
run:
    movq $LIST_N, %r9
    movq %r9, %r10
    incq %r10
    imulq %r9, %r10
    shrq $1, %r10                # T = N (N+1) / 2
    xorl %eax, %eax
    movl $1, %ecx
    xorl %r11d, %r11d            # the prefix
    movl $1, %esi
    cmpq $LIST_N, %rsi
    ja 2f
1:  movq %r10, %rdx
    subq %r11, %rdx
    AFF %rdx
    addq %rsi, %r11
    incq %rsi
    cmpq $LIST_N, %rsi
    jbe 1b
2:  addq %r10, %rax
.ifdef OWNED
    ret
.else
    BTAIL
.endif
