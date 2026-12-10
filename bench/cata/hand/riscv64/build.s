# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/riscv64/build.s — the `ana` row on riscv64 (../build.s is the x86_64 row and says
# what the loop is). The state (n, acc) in a1, a0; step's case the loop's branch, rotated to the
# bottom (`bnez` on n - 1 is the next round's case); `In` allocated and written in the loop.
# Default: 9 per round on the bump path (alloc 4: beqz on the free list, mv, addi, bltu; 2 stores;
# mv; addi; bnez). TOPTEST: the case at the head, a `j` back (10). SPLITFL: versioned on the free
# list, the bump-only loop 8 per round (alloc 3).
.set OWN_MAIN, 1
.include "list-common.s"

.globl once_main
once_main:
    li s3, 0                     # the 2-word free list
    li a1, LIST_N                # the state: n ...
    li a0, 0                     # ... and acc = nil
.ifdef TOPTEST
1:  beqz a1, 2f                  # step's case: fst p == 0
    ALLOC2 a2
    sd a1, 0(a2)
    sd a0, 8(a2)
    mv a0, a2
    addi a1, a1, -1
    j 1b                         # inr: back to the head
.else
    beqz a1, 2f
.ifdef SPLITFL
1:  beqz s3, 3f
    mv a2, s3
    ld s3, 8(s3)
    sd a1, 0(a2)
    sd a0, 8(a2)
    mv a0, a2
    addi a1, a1, -1
    bnez a1, 1b
    j 2f
3:  mv a2, s2
    addi s2, s2, 16
    bltu sp, s2, .Lexhausted
    sd a1, 0(a2)
    sd a0, 8(a2)
    mv a0, a2
    addi a1, a1, -1
    bnez a1, 3b
.else
1:  ALLOC2 a2
    sd a1, 0(a2)
    sd a0, 8(a2)
    mv a0, a2
    addi a1, a1, -1              # fst p - 1: the next round's case
    bnez a1, 1b                  # inr: the head again
.endif
.endif
2:  call sumL                    # inl: stop p = run (snd p) % 256
    j exit_a
