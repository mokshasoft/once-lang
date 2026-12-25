# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/riscv64/build-fwd.s — the ordered unfold on riscv64 (../build-fwd.s is the x86_64
# row): [1..N] written first element first, the hole in a2, the counter i in a1, the bound in a4;
# then sumL. A round: alloc 4 (ALLOC2, the bump path), 2 stores, the hole's addi, addi, bgeu (9:
# the compare is in the branch, so the bound costs nothing over build.s's count down).
# SPLITFL: versioned on the free list (the bump-only loop 8 a round).
.set OWN_MAIN, 1
.include "list-common.s"

.globl once_main
once_main:
    li s3, 0                     # the 2-word free list
    addi sp, sp, -16
    mv a2, sp                    # the hole: 0(sp), the result's head
    li a4, LIST_N                # the bound
    li a1, 1                     # the state: i
    bltu a4, a1, 2f              # the first round's case: i > N
.ifdef SPLITFL
1:  beqz s3, 3f
    mv a3, s3
    ld s3, 8(s3)
    sd a1, 0(a3)
    sd a3, 0(a2)
    addi a2, a3, 8
    addi a1, a1, 1
    bgeu a4, a1, 1b
    j 2f
3:  mv a3, s2
    addi s2, s2, 16
    bltu sp, s2, .Lexhausted
    sd a1, 0(a3)
    sd a3, 0(a2)
    addi a2, a3, 8
    addi a1, a1, 1
    bgeu a4, a1, 3b
.else
1:  ALLOC2 a3                    # inr: emit i
    sd a1, 0(a3)                 # its head
    sd a3, 0(a2)                 # fill the hole
    addi a2, a3, 8               # the new cell's link: the next hole
    addi a1, a1, 1
    bgeu a4, a1, 1b              # the next round's case: i <= N
.endif
2:  sd zero, 0(a2)               # inl: the last hole, nil
    ld a0, 0(sp)
    addi sp, sp, 16
    call sumL                    # stop: sumL % 256
    j exit_a
