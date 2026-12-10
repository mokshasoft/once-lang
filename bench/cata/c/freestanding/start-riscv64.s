# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# bench/cata/c/freestanding/start-riscv64.s — _start: exit_group(main()); abort: exit_group(134).
# Linked with --no-relax: gp is never set up, so no gp-relative access may be made.
.text
.globl _start
_start:
    call main
    li a7, 94
    ecall
.globl abort
abort:
    li a0, 134
    li a7, 94
    ecall
.section .note.GNU-stack,"",@progbits
