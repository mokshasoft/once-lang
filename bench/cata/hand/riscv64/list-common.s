# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/riscv64/list-common.s — the shared half of the hand-written list rows on riscv64
# (RV64IM, no Zba), the IDEAL LAYOUT (as ../list-common.s): nil the null pointer, a cons cell
# 2 words (payload at 0, link at 8), no tag. A row file includes this and defines `run`
# (in: a0 the list [1..N]; out: a0).
#
# Registers: s2 the heap bump (Once's riscv64 frontier, Strata/Hosts/Linux/Host.riscv64), s3 the
# 2-word free list. The helpers clobber a0-a5, t0-t2; `run` may keep values in s4-s6.
# The exit is the syscall itself (exit_group, a0), not Once's stub.

.extern once_exhausted

# dst <- a 2-word cell: the free list's head, else the bump with the room check. riscv64 has no
# flags: the check is one branch (sp below the new bump: exhausted), to an out-of-line far jump.
.macro ALLOC2 dst
    beqz s3, 91f
    mv \dst, s3
    ld s3, 8(s3)
    j 92f
91: mv \dst, s2
    addi s2, s2, 16
    bltu sp, s2, .Lexhausted
92:
.endm

.macro SPLICE2 first last
    sd s3, 8(\last)
    mv s3, \first
.endm

.section .text
.ifndef OWN_MAIN                 # build.s: a once_main of its own (the `ana` row)
.globl once_main
once_main:
    li s3, 0
    call build
    call run
.endif
exit_a:                          # exit_group(a0 % 256)
    andi a0, a0, 255
    li a7, 94                    # exit_group(a0)
    ecall

.Lexhausted:
    tail once_exhausted

# [1 .. N]: N consed first onto nil (the main's `ana` loop, fused; build.s is that row)
build:
    li a0, 0
    li a1, LIST_N
    beqz a1, 2f
1:  ALLOC2 a2
    sd a1, 0(a2)
    sd a0, 8(a2)
    mv a0, a2
    addi a1, a1, -1
    bnez a1, 1b
2:  ret

# sumL, owned: front to back; the list spliced onto the free list at the end
sumL:
    mv a1, a0
    li a0, 0
    beqz a1, 2f
    mv a2, a1
1:  ld t0, 0(a1)
    add a0, a0, t0
    mv a3, a1
    ld a1, 8(a1)
    bnez a1, 1b
    SPLICE2 a2, a3
2:  ret

# chkL, owned: r = r*31 + v from the end — links reversed going down, folded coming back, the
# reversed chain spliced whole. r*31 = (r << 5) - r (two instructions, as gcc).
chk:
    li a1, 0
    beqz a0, 2f
1:  ld a2, 8(a0)
    sd a1, 8(a0)
    mv a1, a0
    mv a0, a2
    bnez a0, 1b
2:  li a0, 0
    beqz a1, 4f
    mv a4, a1
3:  slli t0, a0, 5
    sub a0, t0, a0
    ld t1, 0(a1)
    add a0, a0, t1
    mv a3, a1
    ld a1, 8(a1)
    bnez a1, 3b
    SPLICE2 a4, a3
4:  ret
