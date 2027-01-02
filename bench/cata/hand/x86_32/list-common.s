# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/x86_32/list-common.s — the shared half of the hand-written list rows on x86_32,
# the IDEAL LAYOUT (as ../list-common.s): nil the null pointer, a cons cell 2 words of 4 bytes
# (payload at 0, link at 4), no tag. A row file includes this and defines `run`
# (in: %eax the list [1..N]; out: %eax).
#
# Registers: %esi the heap bump (Once's x86_32 frontier, Strata/Hosts/Linux/Host.x86_32), %edi the
# 2-word free list. The helpers below clobber %eax %ecx %edx %ebp; `run` may keep values in %ebx.
# The exit is the syscall itself (exit_group), not Once's stub: three instructions, once.

.extern once_exhausted

# dst <- a 2-word cell: the free list's head, else the bump with the room check (the free list
# links through offset 4, where a cons cell keeps its link, as on x86_64)
.macro ALLOC2 dst
    movl %edi, \dst
    testl \dst, \dst
    jz 91f
    movl 4(\dst), %edi
    jmp 92f
91: movl %esi, \dst
    addl $8, %esi
    cmpl %esp, %esi
    ja once_exhausted
92:
.endm

# the chain first .. last (linked through offset 4, last's link null) onto the free list
.macro SPLICE2 first last
    movl %edi, 4(\last)
    movl \first, %edi
.endm

.section .text
.ifndef OWN_MAIN                 # build.s: a once_main of its own (the `ana` row)
.globl once_main
once_main:
    xorl %edi, %edi
    call build
    call run
.endif
exit_a:                          # exit_group(%eax % 256)
    movl %eax, %ebx
    andl $255, %ebx
    movl $252, %eax
    int $0x80

# [1 .. N]: N consed first onto nil (the main's `ana` loop, fused; ../build.s is that row)
build:
    xorl %eax, %eax
    movl $LIST_N, %ecx
    testl %ecx, %ecx
    jz 2f
1:  ALLOC2 %edx
    movl %ecx, (%edx)
    movl %eax, 4(%edx)
    movl %edx, %eax
    decl %ecx
    jnz 1b
2:  ret

# sumL, owned: front to back; the list, untouched, spliced onto the free list at the end
sumL:
    movl %eax, %edx
    xorl %eax, %eax
    testl %edx, %edx
    jz 2f
    movl %edx, %ecx
1:  addl (%edx), %eax
    movl %edx, %ebp
    movl 4(%edx), %edx
    testl %edx, %edx
    jnz 1b
    SPLICE2 %ecx, %ebp
2:  ret

# chkL, owned: r = r*31 + v from the end — links reversed going down, folded coming back, the
# reversed chain spliced whole
chk:
    xorl %ecx, %ecx              # the reversed prefix
    testl %eax, %eax
    jz 2f
1:  movl 4(%eax), %edx
    movl %ecx, 4(%eax)
    movl %eax, %ecx
    movl %edx, %eax
    testl %eax, %eax
    jnz 1b
2:  xorl %eax, %eax
    testl %ecx, %ecx
    jz 4f
    pushl %ecx                   # the reversed chain's first cell (the old last)
3:  imull $31, %eax, %eax
    addl (%ecx), %eax
    movl %ecx, %ebp
    movl 4(%ecx), %ecx
    testl %ecx, %ecx
    jnz 3b
    popl %edx
    SPLICE2 %edx, %ebp
4:  ret
