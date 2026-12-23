# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/x86_32/hylo-sum.s — the `ana` row fused with its sumL on x86_32 (../hylo-sum.s is
# the x86_64 row and says what the fusion is). The state (n, sumL acc) in %ecx, %eax; no cell.
# A round: add, dec, jnz (3). UNROLL: two rounds an iteration (lea, sub, jnz: 1.5 an element).
.set OWN_MAIN, 1
.include "list-common.s"

.globl once_main
once_main:
    movl $LIST_N, %ecx           # the state: n ...
    xorl %eax, %eax              # ... and sumL acc = 0
.ifdef UNROLL
    testb $1, %cl
    jz 3f
    addl %ecx, %eax
    decl %ecx
3:  testl %ecx, %ecx
    jz 2f
1:  leal -1(%eax,%ecx,2), %eax   # two rounds: + n + (n - 1)
    subl $2, %ecx
    jnz 1b
.else
    testl %ecx, %ecx             # the first round's case
    jz 2f
1:  addl %ecx, %eax              # inr: n + sumL acc
    decl %ecx                    # the flags: the next round's case
    jnz 1b
.endif
2:  jmp exit_a                   # inl: stop, the sum % 256
