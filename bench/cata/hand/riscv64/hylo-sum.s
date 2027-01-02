# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/riscv64/hylo-sum.s — the `ana` row fused with its sumL on riscv64 (../hylo-sum.s
# is the x86_64 row and says what the fusion is). The state (n, sumL acc) in a1, a0; no cell.
# A round: add, addi, bnez (3). UNROLL: two rounds an iteration (add, addi, add, addi, bnez: 2.5;
# RV64I has no three-operand scaled add).
.set OWN_MAIN, 1
.include "list-common.s"

.globl once_main
once_main:
    li a1, LIST_N                # the state: n ...
    li a0, 0                     # ... and sumL acc = 0
.ifdef UNROLL
    andi t0, a1, 1
    beqz t0, 3f
    add a0, a0, a1
    addi a1, a1, -1
3:  beqz a1, 2f
    addi a2, a1, -1              # n - 1, kept a step behind
1:  add a0, a0, a1
    add a0, a0, a2
    addi a1, a1, -2
    addi a2, a2, -2
    bnez a1, 1b
.else
    beqz a1, 2f                  # the first round's case
1:  add a0, a0, a1               # inr: n + sumL acc
    addi a1, a1, -1              # fst p - 1: the next round's case
    bnez a1, 1b
.endif
2:  j exit_a                     # inl: stop, the sum % 256
