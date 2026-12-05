# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-mapw (store, the output layer does not fit: List Int -> List (Int * Int), cells
# (a, b, link) of 3 words): destination passing. Owned: the 2-word input spliced onto its free
# list at the end, whole (the payload moved, nothing else copied); borrowed: a fresh cell per element.
# chkW (r*31 + a + 7b from the end): links reversed going down, folded and freed coming back.
.include "list-common.s"
run:
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9               # the hole
    testq %rdi, %rdi
    jz 3f
1:  ALLOC3 %rdx
    movq (%rdi), %r8
    movq %r8, 8(%rdx)
    leaq 1(%r8,%r8,2), %r8
    movq %r8, (%rdx)
    movq %rdx, (%r9)
    leaq 16(%rdx), %r9
    movq 8(%rdi), %rsi
.ifdef OWNED
    movq %rdi, %r10              # the input's last cell so far
.endif
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  movq $0, (%r9)
.ifdef OWNED
    testq %rbx, %rbx
    jz 5f
    SPLICE2 %rbx, %r10           # the consumed input, whole (no 2-word cell is made meanwhile)
5:
.endif
    popq %rdi
    call chkW
.ifdef OWNED
    ret
.else
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif

chkW:
    xorl %esi, %esi
    testq %rdi, %rdi
    jz 2f
1:  movq 16(%rdi), %rdx
    movq %rsi, 16(%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  xorl %eax, %eax
    testq %rsi, %rsi
    jz 4f
3:  imulq $31, %rax, %rax
    addq (%rsi), %rax
    movq 8(%rsi), %rcx
    leaq (,%rcx,8), %rdx
    subq %rcx, %rdx
    addq %rdx, %rax
    movq 16(%rsi), %rdx
    FREE3 %rsi
    movq %rdx, %rsi
    testq %rsi, %rsi
    jnz 3b
4:  ret
