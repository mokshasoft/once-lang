# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-map, chunked: owned in place (a full chunk unrolled); borrowed a new chunk per chunk, the same occupancy, destination passing.
.include "chunk-common.s"
run:
.ifdef OWNED
    movq %rdi, %rbx
    testq %rdi, %rdi
    jz 3f
1:  IFFULL %rdi, 5f
    .set o, 16
    .rept K
    movq o(%rdi), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, o(%rdi)
    .set o, o + 8
    .endr
    jmp 2f
5:  movl 8(%rdi), %esi
    movl 12(%rdi), %edx
    cmpl %edx, %esi
    jae 2f
6:  movq 16(%rdi,%rsi,8), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, 16(%rdi,%rsi,8)
    incl %esi
    cmpl %edx, %esi
    jb 6b
2:  movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
3:  movq %rbx, %rdi
    jmp chk
.else
    movq %rdi, %rbx
    subq $8, %rsp
    movq %rsp, %r9               # the hole
    testq %rdi, %rdi
    jz 3f
1:  ALLOCC %rcx
    movq %rcx, (%r9)
    movq %rcx, %r9
    movq 8(%rdi), %rax           # s and e
    movq %rax, 8(%rcx)
    IFFULL %rdi, 5f
    .set o, 16
    .rept K
    movq o(%rdi), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, o(%rcx)
    .set o, o + 8
    .endr
    jmp 2f
5:  movl 8(%rdi), %esi
    movl 12(%rdi), %edx
    cmpl %edx, %esi
    jae 2f
6:  movq 16(%rdi,%rsi,8), %r8
    leaq 1(%r8,%r8,2), %r8
    movq %r8, 16(%rcx,%rsi,8)
    incl %esi
    cmpl %edx, %esi
    jb 6b
2:  movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
3:  movq $0, (%r9)
    popq %rdi
    call chk
    BTAIL
.endif
