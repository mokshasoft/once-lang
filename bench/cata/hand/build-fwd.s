# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/build-fwd.s — an ordered unfold, x86_64: the list [1..N] written first element
# first by destination passing, then consumed by build.s's consumer (sumL, owned). The unfold:
#
#   step i = case (emit i) (stop) (i > N)               -- inl: stop, inr: emit i, then i + 1
#
# Each round allocates a cell, writes its head, and stores the cell into the hole (the previous
# cell's link; at first the result's head, a stack slot); the new cell's link is the next hole.
# The last hole gets nil after the loop. The list is build.s's ([1..N], 1 first), so the exit is
# build.s's: sumL [1..N] % 256. Compare list-map.s's borrowed loop (the same hole register).
# A round: alloc 8 (ALLOC2, the bump path), 2 stores, the hole's lea, inc, cmp, jbe (14; the case
# rotated to the bottom; the bound N needs the cmp that build.s's count down to 0 gets from dec).
# SPLITFL: versioned on the free list as build.s's (the bump-only loop 10 a round; gcc's shape).
# TIMING: the TSC ticks around the loop alone (not sumL), to fd 3, as run.sh reads.
.set OWN_MAIN, 1
.include "list-common.s"

# dst <- a 2-word cell from the bump alone (the free list known empty), the room check on it
.macro BUMP2 dst
    movq %r15, \dst
    addq $16, %r15
    cmpq %rsp, %r15
    ja once_exhausted
.endm

.macro TSC_START
.ifdef TIMING
    lfence
    rdtsc
    lfence
    shlq $32, %rdx
    orq %rax, %rdx
    pushq %rdx
.endif
.endm

.macro TSC_STOP                 # %rax (the loop's result) kept
.ifdef TIMING
    pushq %rax
    rdtscp
    lfence
    shlq $32, %rdx
    orq %rax, %rdx
    popq %rbx
    popq %rax
    subq %rax, %rdx
    pushq %rdx
    movl $1, %eax                # write(3, %rsp, 8)
    movl $3, %edi
    movq %rsp, %rsi
    movl $8, %edx
    syscall
    popq %rdx
    movq %rbx, %rax
.endif
.endm

.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d            # the 2-word free list (empty at entry)
    xorl %r13d, %r13d
    TSC_START
    subq $8, %rsp                # the result's head: the first hole
    movq %rsp, %r9               # the hole
    movl $1, %ecx                # the state: i
    cmpq $LIST_N, %rcx           # the first round's case: i > N
    ja 2f
.ifdef SPLITFL
1:  testq %r14, %r14             # the free list empty: the rest bump-only
    jz 3f
    movq %r14, %rdx
    movq 8(%rdx), %r14
    movq %rcx, (%rdx)
    movq %rdx, (%r9)
    leaq 8(%rdx), %r9
    incq %rcx
    cmpq $LIST_N, %rcx
    jbe 1b
    jmp 2f
3:  BUMP2 %rdx
    movq %rcx, (%rdx)
    movq %rdx, (%r9)
    leaq 8(%rdx), %r9
    incq %rcx
    cmpq $LIST_N, %rcx
    jbe 3b
.else
1:  ALLOC2 %rdx                  # inr: emit i — a cell, written in the loop
    movq %rcx, (%rdx)            # its head
    movq %rdx, (%r9)             # fill the hole
    leaq 8(%rdx), %r9            # the new cell's link: the next hole
    incq %rcx                    # i + 1
    cmpq $LIST_N, %rcx           # the next round's case
    jbe 1b                       # inr: the head again
.endif
2:  movq $0, (%r9)               # inl: the last hole, nil
    popq %rax                    # the list
    TSC_STOP
    movq %rax, %rdi              # stop: sumL % 256, then exit
    call sumL
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit
