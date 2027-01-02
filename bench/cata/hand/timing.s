# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/timing.s — CALL_RUN: `call run` (in: %rdi; out: %rax), and under TIMING the
# TSC ticks around it written to fd 3 (run.sh's row-alone column). Clobbers %rbx.
.macro CALL_RUN
.ifdef TIMING
    pushq %rdi
    lfence
    rdtsc
    lfence
    shlq $32, %rdx
    orq %rax, %rdx
    popq %rdi
    pushq %rdx
    call run
    pushq %rax
    rdtscp
    lfence
    shlq $32, %rdx
    orq %rax, %rdx
    popq %rbx
    popq %rax
    subq %rax, %rdx
    pushq %rdx
    movl $1, %eax
    movl $3, %edi
    movq %rsp, %rsi
    movl $8, %edx
    syscall
    popq %rdx
    movq %rbx, %rax
.else
    call run
.endif
.endm
