# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-drop, fused: owned nothing; borrowed the sum.
.include "fused-common.s"
run:
    xorl %eax, %eax
.ifdef OWNED
    ret
.else
    movq $LIST_N, %rcx
    testq %rcx, %rcx
    jz 2f
1:  addq %rcx, %rax
    decq %rcx
    jnz 1b
2:  ret
.endif
