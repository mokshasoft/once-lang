# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/x86_32/build-fwd.s — the ordered unfold on x86_32 (../build-fwd.s is the x86_64
# row): [1..N] written first element first, the hole in %ebp, the counter i in %ecx; then sumL.
# A round: alloc 7 (ALLOC2, the bump path), 2 stores, the hole's lea, inc, cmp, jbe (13).
# SPLITFL: versioned on the free list (the bump-only loop 9 a round).
.set OWN_MAIN, 1
.include "list-common.s"

.macro BUMP2 dst
    movl %esi, \dst
    addl $8, %esi
    cmpl %esp, %esi
    ja once_exhausted
.endm

.globl once_main
once_main:
    xorl %edi, %edi              # the 2-word free list
    pushl $0                     # the result's head: the first hole
    movl %esp, %ebp              # the hole
    movl $1, %ecx                # the state: i
    cmpl $LIST_N, %ecx           # the first round's case: i > N
    ja 2f
.ifdef SPLITFL
1:  testl %edi, %edi
    jz 3f
    movl %edi, %edx
    movl 4(%edx), %edi
    movl %ecx, (%edx)
    movl %edx, (%ebp)
    leal 4(%edx), %ebp
    incl %ecx
    cmpl $LIST_N, %ecx
    jbe 1b
    jmp 2f
3:  BUMP2 %edx
    movl %ecx, (%edx)
    movl %edx, (%ebp)
    leal 4(%edx), %ebp
    incl %ecx
    cmpl $LIST_N, %ecx
    jbe 3b
.else
1:  ALLOC2 %edx                  # inr: emit i
    movl %ecx, (%edx)            # its head
    movl %edx, (%ebp)            # fill the hole
    leal 4(%edx), %ebp           # the new cell's link: the next hole
    incl %ecx
    cmpl $LIST_N, %ecx           # the next round's case
    jbe 1b
.endif
2:  movl $0, (%ebp)              # inl: the last hole, nil
    popl %eax
    call sumL                    # stop: sumL % 256
    jmp exit_a
