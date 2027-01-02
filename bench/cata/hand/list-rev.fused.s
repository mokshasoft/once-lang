# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-rev, fused: chkL of [N .. 1] affine forward.
.include "fused-common.s"
run:
    xorl %eax, %eax
    movl $1, %ecx
    movq $LIST_N, %rsi
    testq %rsi, %rsi
    jz 2f
1:  AFF %rsi
    decq %rsi
    jnz 1b
2:
.ifdef OWNED
    ret
.else
    BTAIL
.endif
