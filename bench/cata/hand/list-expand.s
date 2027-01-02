# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-expand (concatMap x -> [x, x+1]): owned reuses the cell for x and allocates one for
# x+1, linked in place; borrowed allocates two per element by destination passing.
.include "list-common.s"
run:
.ifdef OWNED
    movq %rdi, %rbx
    testq %rdi, %rdi
    jz 3f
1:  ALLOC2 %rdx
    movq (%rdi), %r8
    incq %r8
    movq %r8, (%rdx)
    movq 8(%rdi), %rsi
    movq %rsi, 8(%rdx)
    movq %rdx, 8(%rdi)
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  movq %rbx, %rdi
    jmp chk
.else
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9
    testq %rdi, %rdi
    jz 3f
1:  ALLOC2 %rdx
    movq (%rdi), %r8
    movq %r8, (%rdx)
    movq %rdx, (%r9)
    ALLOC2 %rcx
    incq %r8
    movq %r8, (%rcx)
    movq %rcx, 8(%rdx)
    leaq 8(%rcx), %r9
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
3:  movq $0, (%r9)
    popq %rdi
    call chk
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
