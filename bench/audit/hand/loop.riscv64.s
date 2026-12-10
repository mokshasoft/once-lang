# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/audit/hand/loop.riscv64.s — the hand-written riscv64 target of the arithmetic loop rows of
# bench/audit (README.md; D762, `*` inline): `iter`, `mul`, `inline2`, as `hand/loop.s` (x86-64)
# writes them. Linked with Once's riscv64 runtime objects (`_start`, the exit SigOp, whose code is
# in a0). Picked by `--defsym R_<row>=1`, the round count by `--defsym N=...`.
#
# i (s4) from N down to 1, acc (s3) := f(i, acc); the exit code is acc's low byte. The state lives
# in registers; `mul` has no immediate form, so the literal 31 is in t3, formed once before the
# loop (the loop-invariant hoisted). The `iter` round is 4 instructions (mul, add, addi, bnez).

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
    li s3, 0                     # acc
    li s4, N                     # i
    li t3, 31
    beqz s4, 9f
1:
    mul s3, s3, t3
.if R_iter
    add s3, s3, s4
.elseif R_mul
    mul t0, s4, s4               # i * i, then into acc
    add s3, s3, t0
.elseif R_inline2
    add s3, s3, s4
    mul s3, s3, t3
    add s3, s3, s4
.else
    .error "no row"
.endif
    addi s4, s4, -1
    bnez s4, 1b
9:
    andi a0, s3, 255
    call once_15Interpretations_5Linux_8Syscalls_4exit
