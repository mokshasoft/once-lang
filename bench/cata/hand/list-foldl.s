# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-foldl (function carrier applied at once): fused to a forward loop carrying acc,
# acc = (acc*acc + v) % 1009; no closure per layer.
.include "list-common.s"
run:
    movq %rdi, %rbx
    xorl %ecx, %ecx              # acc
    testq %rdi, %rdi
    jz 2f
1:  imulq %rcx, %rcx
    addq (%rdi), %rcx
    MOD1009 %rcx
.ifdef OWNED
    movq 8(%rdi), %rsi
    FREE2 %rdi
    movq %rsi, %rdi
.else
    movq 8(%rdi), %rdi
.endif
    testq %rdi, %rdi
    jnz 1b
2:
.ifdef OWNED
    movq %rcx, %rax
    ret
.else
    movq %rcx, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
