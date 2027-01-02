# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# bool-and (all-and, plan 0.159 T3b): a fold over a list of Bool. Bool is `Unit + Unit`: one word, its
# tag (false = inl = 0, true = inr = 1), so the and/or monoids are the machine's `and`/`or` on the tag
# words. The monoid ({0,1}, and, 1) has the zero 0 (LeftZero: 0 and r = 0).
# Owned: the plain forward loop (the rest must be freed anyway), the list spliced at the end.
# Borrowed: the loop leaves at the zero. Default: the op an instruction (`andq`), its flags the exit
# test; CASE=1: the op a case on the head's tag (no accumulator in the loop); owned, the zero side
# leaves for a walk-only loop to the last cell (the rest must still be spliced away).
.set BOOL_Z, 0
.include "list-common.s"
run:
.ifdef OWNED
    jmp andL
.else
    movq %rdi, %rbx
    call andB
    movq %rax, %rbp
    movq %rbx, %rdi
    call andL
    addq %rax, %rax
    addq %rbp, %rax
    ret
.endif

# owned: acc from the unit, `acc and head` per cell, the chain spliced onto the free list
andL:
    movl $1, %eax
    testq %rdi, %rdi
    jz 2f
    movq %rdi, %rcx
.ifdef CASE
1:  cmpq $0, (%rdi)              # the head's tag: at the zero, the rest only walked (to splice it)
    je 4f
    movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICE2 %rcx, %rsi
    ret
4:  xorl %eax, %eax
3:  movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 3b
.else
1:  andq (%rdi), %rax
    movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
.endif
    SPLICE2 %rcx, %rsi
2:  ret

# borrowed: read only, out at the zero
andB:
    movl $1, %eax
    testq %rdi, %rdi
    jz 2f
.ifdef CASE
1:  cmpq $0, (%rdi)              # the head's tag: inl (false) is the zero
    je 3f
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret
3:  xorl %eax, %eax
    ret
.else
1:  andq (%rdi), %rax            # the op; ZF: acc = 0, the zero
    jz 2f
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret
.endif
