# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# bool-or (all-or, plan 0.159 T3b): bool-and.s's dual. The monoid ({0,1}, or, 0) has the zero 1
# (true = inr = 1; LeftZero: 1 or r = 1). Owned: the plain loop, the list spliced at the end.
# Borrowed: out at the zero. Default: the op an instruction (`orq`), its flags the exit test (the
# tags are 0/1, so acc /= 0 is acc = 1); CASE=1: the op a case on the head's tag (owned: the zero
# side leaves for a walk-only loop to the last cell, as bool-and.s).
.set BOOL_Z, 1
.include "list-common.s"
run:
.ifdef OWNED
    jmp orL
.else
    movq %rdi, %rbx
    call orB
    movq %rax, %rbp
    movq %rbx, %rdi
    call orL
    addq %rax, %rax
    addq %rbp, %rax
    ret
.endif

# owned: acc from the unit, `acc or head` per cell, the chain spliced onto the free list
orL:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    movq %rdi, %rcx
.ifdef CASE
1:  cmpq $0, (%rdi)              # the head's tag: at the zero, the rest only walked (to splice it)
    jne 4f
    movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICE2 %rcx, %rsi
    ret
4:  movl $1, %eax
3:  movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 3b
.else
1:  orq (%rdi), %rax
    movq %rdi, %rsi
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
.endif
    SPLICE2 %rcx, %rsi
2:  ret

# borrowed: read only, out at the zero
orB:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
.ifdef CASE
1:  cmpq $0, (%rdi)              # the head's tag: inr (true) is the zero
    jne 3f
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret
3:  movl $1, %eax
    ret
.else
1:  orq (%rdi), %rax             # the op; ZF clear: acc = 1, the zero
    jnz 2f
    movq 8(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret
.endif
