# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-mapw, chunked: pair chunks [next | s | e | (a, b) x K] (their own size class, free list %r12) with the input's occupancy; owned splices the input away at the end. chkW (r*31 + a + 7b) affine: forward, Horner per chunk.
.include "chunk-common.s"
run:
.set WB, 16 + 16 * K
.macro ALLOCW dst
    movq %r12, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), %r12
    jmp 92f
91: leaq WB(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm
    movq %rdi, %rbx
    xorl %r12d, %r12d
    subq $8, %rsp
    movq %rsp, %r9               # the hole
    testq %rdi, %rdi
    jz 3f
1:  ALLOCW %rcx
    movq %rcx, (%r9)
    movq %rcx, %r9
    movq 8(%rdi), %rax
    movq %rax, 8(%rcx)
    movl 8(%rdi), %esi
    movl 12(%rdi), %edx
    cmpl %edx, %esi
    jae 2f
6:  movq 16(%rdi,%rsi,8), %r8
    movq %rsi, %r10
    shlq $4, %r10
    movq %r8, 24(%rcx,%r10)      # b = v
    leaq 1(%r8,%r8,2), %r8
    movq %r8, 16(%rcx,%r10)      # a = 3v + 1
    incl %esi
    cmpl %edx, %esi
    jb 6b
2:  movq %rdi, %r10
    movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    movq $0, (%r9)
.ifdef OWNED
    SPLICEC %rbx, %r10
.endif
    jmp 4f
3:  movq $0, (%r9)
4:  popq %rdi
    # chkW, affine forward: r += p * t, t = sum of (a_j + 7 b_j) 31^(j-s) by Horner; p *= 31^(e-s)
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 9f
    movl $1, %ecx
    movq %rdi, %r11
1:  movl 8(%rdi), %r9d
    movl 12(%rdi), %r10d
    cmpl %r9d, %r10d
    jbe 5f
    xorl %edx, %edx              # t
    movl $1, %r8d                # q
6:  decl %r10d
    imulq $31, %rdx, %rdx
    movq %r10, %rsi
    shlq $4, %rsi
    movq 24(%rdi,%rsi), %r13
    leaq (,%r13,8), %rbp
    subq %r13, %rbp
    addq 16(%rdi,%rsi), %rbp
    addq %rbp, %rdx
    imulq $31, %r8, %r8
    cmpl %r9d, %r10d
    ja 6b
    imulq %rcx, %rdx
    addq %rdx, %rax
    imulq %r8, %rcx
5:  movq %rdi, %rsi
    movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    movq %r12, (%rsi)            # the pair chunks onto their free list
    movq %r11, %r12
9:
.ifdef OWNED
    ret
.else
    BTAIL
.endif
