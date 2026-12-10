# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/audit/hand/loop.x86_32.s — the hand-written x86-32 target of the arithmetic loop rows of
# bench/audit (README.md; D762, `*` inline): `iter`, `mul`, `inline2`, as `hand/loop.s` (x86-64)
# writes them, at x86-32's 32-bit `Int` (wrap mod 2^32). Linked with Once's x86-32 runtime objects
# (`_start`, the exit SigOp, whose code is in %ecx). Picked by `--defsym R_<row>=1`, the round
# count by `--defsym N=...`.
#
# i (%edi) from N down to 1, acc (%ebx) := f(i, acc); the exit code is acc's low byte. The state
# lives in registers, the round's `i == 0` test is the back edge's flags (`dec; jnz`). The `iter`
# round is 4 instructions (imul, add, dec, jnz).

.ifndef R_iter
.set R_iter, 0
.endif
.ifndef R_mul
.set R_mul, 0
.endif
.ifndef R_inline2
.set R_inline2, 0
.endif

.extern once_15Interpretations_5Linux_8Syscalls_4exit

.section .text
.globl once_main
once_main:
    xorl %ebx, %ebx              # acc
    movl $N, %edi                # i
    testl %edi, %edi
    jz 9f
1:
    imull $31, %ebx, %ebx
.if R_iter
    addl %edi, %ebx
.elseif R_mul
    movl %edi, %eax              # i * i, then into acc
    imull %eax, %eax
    addl %eax, %ebx
.elseif R_inline2
    addl %edi, %ebx
    imull $31, %ebx, %ebx
    addl %edi, %ebx
.else
    .error "no row"
.endif
    decl %edi
    jnz 1b
9:
    movl %ebx, %ecx
    andl $255, %ecx
    call once_15Interpretations_5Linux_8Syscalls_4exit
