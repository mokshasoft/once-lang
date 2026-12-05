# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-map, fused: chkL of [3i+1]: r = r*31 + 3i+1 for i = N .. 1.
.include "fused-common.s"
run:
    xorl %eax, %eax
    movq $LIST_N, %rcx
    testq %rcx, %rcx
    jz 2f
1:  imulq $31, %rax, %rax
    leaq 1(%rcx,%rcx,2), %rdx
    addq %rdx, %rax
    decq %rcx
    jnz 1b
2:
.ifdef OWNED
    ret
.else
    BTAIL
.endif
