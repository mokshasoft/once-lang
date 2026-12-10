# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-map (store), riscv64: owned in place (0 alloc, 0 free, 0 copy); borrowed destination passing
# (one forward loop, the new cell's link the hole the next round fills). 3v+1 is three
# instructions on RV64I (slli, add, addi; two with Zba's sh1add, ZBA=1), so the owned loop is 7
# per element (no test: the branch compares). ../list-map-target.md is the target.
.include "list-common.s"
.macro F3 r, t
.ifdef ZBA
    sh1add \r, \r, \r
.else
    slli \t, \r, 1
    add \r, \r, \t
.endif
    addi \r, \r, 1
.endm
run:
.ifdef OWNED
    mv a1, a0
    beqz a1, 3f
2:  ld t0, 0(a1)                 # load
    F3 t0, t1                    # 3v + 1
    sd t0, 0(a1)                 # store, in place
    ld a1, 8(a1)                 # next
    bnez a1, 2b
3:  j chk                        # a0: the same list, now mapped
.else
    addi sp, sp, -32
    sd ra, 16(sp)
    sd s4, 8(sp)
    mv s4, a0                    # xs, kept for the sum
    mv a1, a0                    # the cursor
    mv a2, sp                    # the hole: 0(sp), the result's head
    beqz a1, 3f
2:  ALLOC2 a3
    ld t0, 0(a1)
    F3 t0, t1
    sd t0, 0(a3)
    sd a3, 0(a2)                 # fill the hole
    addi a2, a3, 8               # the new cell's link: the next hole
    ld a1, 8(a1)
    bnez a1, 2b
3:  sd zero, 0(a2)               # the last hole: nil
    ld a0, 0(sp)
    call chk
    sd a0, 0(sp)
    mv a0, s4
    call sumL
    li t0, 1000
    mul a0, a0, t0
    ld t0, 0(sp)
    add a0, a0, t0
    ld s4, 8(sp)
    ld ra, 16(sp)
    addi sp, sp, 32
    ret
.endif
