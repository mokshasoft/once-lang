# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-scan (scanr (+): the payload needs the result): links reversed going down; coming
# back acc += v and the link restored. Owned rewrites each payload in place (0 alloc);
# borrowed builds the result from the end, a fresh cell per element. Then total + chkL.
.include "list-common.s"
run:
    movq %rdi, %rbx
    xorl %esi, %esi
    testq %rdi, %rdi
    jz 2f
1:  movq 8(%rdi), %rdx
    movq %rsi, 8(%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  xorl %ecx, %ecx              # acc
    xorl %edi, %edi              # the link to restore
    xorl %r12d, %r12d            # (borrowed) the result built so far
    testq %rsi, %rsi
    jz 4f
3:  addq (%rsi), %rcx
    movq 8(%rsi), %r8
    movq %rdi, 8(%rsi)
.ifdef OWNED
    movq %rcx, (%rsi)
.else
    ALLOC2 %rdx
    movq %rcx, (%rdx)
    movq %r12, 8(%rdx)
    movq %rdx, %r12
.endif
    movq %rsi, %rdi
    movq %r8, %rsi
    testq %rsi, %rsi
    jnz 3b
4:  movq %rcx, %rbp              # the total
.ifdef OWNED
                                 # %rdi: the head (restored)
.else
    movq %r12, %rdi
.endif
    call chk
    addq %rbp, %rax
.ifndef OWNED
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
.endif
    ret
