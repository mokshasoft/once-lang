# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# bench/cata/c/freestanding/start-x86_32.s — _start: exit_group(main()); abort: exit_group(134).
.text
.globl _start
_start:
    andl $-16, %esp
    call main
    movl %eax, %ebx
    movl $252, %eax
    int $0x80
.globl abort
abort:
    movl $134, %ebx
    movl $252, %eax
    int $0x80
.section .note.GNU-stack,"",@progbits
