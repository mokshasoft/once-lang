# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-map (store), x86_32: owned in place (0 alloc, 0 free, 0 copy; 6 instructions per element, as
# x86_64); borrowed destination passing (one forward loop, the new cell's link the hole the next
# round fills). ../list-map.s is the x86_64 row; ../list-map-target.md the target.
.include "list-common.s"
run:
.ifdef OWNED
    movl %eax, %edx
    testl %edx, %edx
    jz 3f
2:  movl (%edx), %ecx            # load
    leal 1(%ecx,%ecx,2), %ecx    # 3v + 1
    movl %ecx, (%edx)            # store, in place
    movl 4(%edx), %edx           # next
    testl %edx, %edx
    jnz 2b
3:  jmp chk                      # %eax: the same list, now mapped
.else
    movl %eax, %ebx              # xs, kept for the sum
    movl %eax, %ecx              # the cursor
    pushl $0                     # the result's head: the first hole
    movl %esp, %ebp              # the hole
    testl %ecx, %ecx
    jz 3f
2:  ALLOC2 %edx
    movl (%ecx), %eax
    leal 1(%eax,%eax,2), %eax
    movl %eax, (%edx)
    movl %edx, (%ebp)            # fill the hole
    leal 4(%edx), %ebp           # the new cell's link: the next hole
    movl 4(%ecx), %ecx
    testl %ecx, %ecx
    jnz 2b
3:  movl $0, (%ebp)              # the last hole: nil
    popl %eax
    call chk
    pushl %eax
    movl %ebx, %eax
    call sumL
    imull $1000, %eax, %eax
    popl %ecx
    addl %ecx, %eax
    ret
.endif
