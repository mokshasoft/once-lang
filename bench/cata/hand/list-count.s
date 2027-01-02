# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-count (plan 0.159 T3b): `cons x acc = 1 + acc`, the monoid arm with g(head) = 1 and the op +:
# g(x) needs no load of the head, so the loop is the link chain and an increment. Owned: the list
# spliced at the end; borrowed: read only. No zero (+ on words has none), so no early exit.
.include "list-common.s"
run:
.ifdef OWNED
    jmp cntL
.else
    movq %rdi, %rbx
    call cntB
    movq %rax, %rbp
    movq %rbx, %rdi
    call cntL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif

cntL:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    movq %rdi, %rcx
1:  incq %rax
    movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICE2 %rcx, %rsi
2:  ret

cntB:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
1:  incq %rax
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret
