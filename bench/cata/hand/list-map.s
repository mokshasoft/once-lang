# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-map (store): owned in place (0 alloc, 0 free, 0 copy); borrowed destination passing.
.include "list-common.s"
run:
.ifdef OWNED
    movq %rdi, %rdx
    testq %rdx, %rdx
    jz 3f
2:  movq (%rdx), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, (%rdx)
    movq 8(%rdx), %rdx
    testq %rdx, %rdx
    jnz 2b
3:  jmp chk
.else
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9
    testq %rdi, %rdi
    jz 3f
2:  ALLOC2 %rdx
    movq (%rdi), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, (%rdx)
    movq %rdx, (%r9)
    leaq 8(%rdx), %r9
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 2b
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
