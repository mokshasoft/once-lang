# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-expand, chunked: x -> x, x+1 through the chunk writer; owned frees each input chunk once read (the writer's next allocation reuses it).
.include "chunk-common.s"
run:
    movq %rdi, %rbx
    WOPEN
    testq %rdi, %rdi
    jz 3f
1:  movl 8(%rdi), %esi
    movl 12(%rdi), %ecx
    cmpl %ecx, %esi
    jae 2f
5:  movq 16(%rdi,%rsi,8), %r12
    WPUT %r12
    incq %r12
    WPUT %r12
    incl %esi
    cmpl %ecx, %esi
    jb 5b
2:  movq (%rdi), %rdx
.ifdef OWNED
    movq %r14, (%rdi)
    movq %rdi, %r14
.endif
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  WCLOSE
    call chk
.ifdef OWNED
    ret
.else
    BTAIL
.endif
