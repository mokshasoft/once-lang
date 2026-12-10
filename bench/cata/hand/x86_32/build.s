# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/x86_32/build.s — the `ana` row on x86_32 (../build.s is the x86_64 row and says
# what the loop is). The state (n, acc) in %ecx, %eax; step's case the loop's branch, rotated to
# the bottom (`dec` sets the next round's flags); `In` allocated and written in the loop.
# Default: 12 per round (alloc 7: free list tried, then the bump mov/add/cmp/ja; 2 stores; mov;
# dec; jnz). TOPTEST: the case at the head, a `jmp` back (14). SPLITFL: versioned on the free
# list, the bump-only loop 8 per round.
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
    movl $LIST_N, %ecx           # the state: n ...
    xorl %eax, %eax              # ... and acc = nil
.ifdef TOPTEST
1:  testl %ecx, %ecx             # step's case: fst p == 0
    jz 2f
    ALLOC2 %edx                  # In (inr (n, acc)), written in the loop
    movl %ecx, (%edx)
    movl %eax, 4(%edx)
    movl %edx, %eax
    decl %ecx
    jmp 1b                       # inr: back to the head
.else
    testl %ecx, %ecx
    jz 2f
.ifdef SPLITFL
1:  testl %edi, %edi
    jz 3f
    movl %edi, %edx
    movl 4(%edx), %edi
    movl %ecx, (%edx)
    movl %eax, 4(%edx)
    movl %edx, %eax
    decl %ecx
    jnz 1b
    jmp 2f
3:  BUMP2 %edx
    movl %ecx, (%edx)
    movl %eax, 4(%edx)
    movl %edx, %eax
    decl %ecx
    jnz 3b
.else
1:  ALLOC2 %edx
    movl %ecx, (%edx)
    movl %eax, 4(%edx)
    movl %edx, %eax
    decl %ecx                    # the flags: the next round's case
    jnz 1b                       # inr: the head again
.endif
.endif
2:  call sumL                    # inl: stop p = run (snd p) % 256
    jmp exit_a
