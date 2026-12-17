# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-mapb (owned): a map whose algebra BRANCHES: x < 1000 ? x - 5 : 3x + 1, each cell overwritten in place. An arm
# ends in the step itself (a round runs one jump back, no join). Then h of the checksum.
.include "list-common.s"
run:
    movq %rdi, %rdx
    testq %rdx, %rdx
    jz 3f
1:  movq (%rdx), %r8
    cmpq $1000, %r8
    jge 2f
    subq $5, %r8
    movq %r8, (%rdx)
    movq 8(%rdx), %rdx
    testq %rdx, %rdx
    jnz 1b
    jmp 3f
2:  leaq 1(%r8,%r8,2), %r8
    movq %r8, (%rdx)
    movq 8(%rdx), %rdx
    testq %rdx, %rdx
    jnz 1b
3:  call chk
    cmpq $1000, %rax
    jge 4f
    subq $5, %rax
    jmp 5f
4:  leaq 1(%rax,%rax,2), %rax
5:  cqto                          # (the program's `% 256`, signed)
    movl $256, %ecx
    idivq %rcx
    movq %rdx, %rax
    ret
