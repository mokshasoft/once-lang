# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-sum (associative reduce): a pre-order worklist; owned frees each node.
.include "tree-common.s"
run:
.ifdef OWNED
    jmp sumT
.else
    movq %rdi, %rbx
    call sumB
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumT
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
