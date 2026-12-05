# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-sum (associative reduce): a forward loop; owned frees each cell, borrowed reads.
.include "list-common.s"
run:
.ifdef OWNED
    jmp sumL
.else
    movq %rdi, %rbx
    call sumB
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endif
