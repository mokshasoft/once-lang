# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-mape (owned), the loop only: a map whose algebra has an EFFECT (emit x, then x + 1). The fold runs the tail first,
# so the effects go from the last element to the first: links reversed going down, each cell overwritten and its link
# restored coming back. 6 + 9 an element and the effect's call; no allocation, no free, no stack.
run:
    pushq %rbx
    pushq %rbp
    xorl %ebx, %ebx
    testq %rdi, %rdi
    jz 2f
1:  movq 8(%rdi), %rdx
    movq %rbx, 8(%rdi)
    movq %rdi, %rbx
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  xorl %ebp, %ebp
    testq %rbx, %rbx
    jz 4f
3:  movq (%rbx), %rdi
    call emit
    addq $1, (%rbx)
    movq 8(%rbx), %rax
    movq %rbp, 8(%rbx)
    movq %rbx, %rbp
    movq %rax, %rbx
    testq %rbx, %rbx
    jnz 3b
4:  movq %rbp, %rax
    popq %rbp
    popq %rbx
    ret
