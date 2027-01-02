# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-filter, chunked: kept elements packed front to back. Owned: compacted into the input's own chunks (the write position never passes the read one), the rest spliced away; borrowed: new chunks filled front to back.
.include "chunk-common.s"
run:
    movq %rdi, %rbx
.ifdef OWNED
    testq %rdi, %rdi
    jz 9f
    movq %rdi, %r8               # the chunk written
    xorl %r9d, %r9d              # its count
.else
    subq $8, %rsp
    movq %rsp, %r13              # the hole
    xorl %r8d, %r8d              # the chunk written (none yet)
    xorl %r9d, %r9d
    testq %rdi, %rdi
    jz 8f
.endif
1:  movl 8(%rdi), %esi
    movl 12(%rdi), %ecx
    cmpl %ecx, %esi
    jae 2f
5:  movq 16(%rdi,%rsi,8), %r12
    DIV3 %r12
    jne 6f
.ifdef OWNED
    cmpq $K, %r9
    jne 7f
    movl $0, 8(%r8)
    movl $K, 12(%r8)
    movq (%r8), %r8
    xorl %r9d, %r9d
.else
    testq %r8, %r8
    jz 10f
    cmpq $K, %r9
    jne 7f
    movl $0, 8(%r8)
    movl $K, 12(%r8)
10: ALLOCC %r8
    movq %r8, (%r13)
    movq %r8, %r13
    xorl %r9d, %r9d
.endif
7:  movq %r12, 16(%r8,%r9,8)
    incq %r9
6:  incl %esi
    cmpl %ecx, %esi
    jb 5b
2:  movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
.ifdef OWNED
    testq %r9, %r9
    jz 8f
    movl $0, 8(%r8)
    movl %r9d, 12(%r8)
    movq (%r8), %rdi
    movq $0, (%r8)
    call freeC
    movq %rbx, %rdi
    jmp chk
8:  movq %rbx, %rdi              # nothing kept
    call freeC
9:  xorl %eax, %eax
    ret
.else
    testq %r8, %r8
    jz 8f
    movl $0, 8(%r8)
    movl %r9d, 12(%r8)
8:  movq $0, (%r13)
    popq %rdi
    call chk
    BTAIL
.endif
