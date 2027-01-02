# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/chunk-common.s — the shared half of the CHUNKED list rows (a layout variant,
# README "Chunked lists"). A cell holds up to K elements (K a defsym, 4 or 8):
#     [next | s | e | v0 .. v(K-1)]    next at 0, s (32-bit) at 8, e (32-bit) at 12, v at 16
# the live elements v[s..e) in list order; nil the null pointer. Cons onto a head chunk with
# s > 0 writes v[s-1] in place (the head is owned: linearity), else a new chunk with s = e-1 = K-1.
# The free list links through offset 0, the chunk's own link: a consumed list is a free chain
# (SPLICEC). Registers: %r15 bump, %r14 the chunk free list; `run` may keep %rbx %rbp %r12 %r13.

.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit
.include "timing.s"

.set CB, 16 + 8 * K                # a chunk's bytes

.macro ALLOCC dst
    movq %r14, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), %r14
    jmp 92f
91: leaq CB(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm

# the chain first .. last (through offset 0, last's link null) onto the free list
.macro SPLICEC first last
    movq %r14, (\last)
    movq \first, %r14
.endm

.macro MOD1009 x
    movabsq $-9086255505087856445, %rax
    imulq \x
    leaq (%rdx,\x), %rax
    movq \x, %rdx
    sarq $63, %rdx
    sarq $9, %rax
    subq %rdx, %rax
    imulq $1009, %rax, %rdx
    subq %rdx, \x
.endm

.macro DIV3 v
    movabsq $6148914691236517206, %rax
    imulq \v
    movq \v, %r10
    sarq $63, %r10
    subq %r10, %rdx
    leaq (%rdx,%rdx,2), %rdx
    cmpq %rdx, \v
.endm

# jump to \gen unless chunk \c is full (s = 0, e = K): the unrolled path follows
.macro IFFULL c gen
    cmpl $0, 8(\c)
    jne \gen
    cmpl $K, 12(\c)
    jne \gen
.endm

.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d
    call build
    movq %rax, %rdi
    CALL_RUN
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit

# [1 .. N]: N consed first onto nil, each cons into the head chunk while it has room
build:
    xorl %eax, %eax
    movq $LIST_N, %rcx
    testq %rcx, %rcx
    jz 4f
1:  testq %rax, %rax
    jz 2f
    movl 8(%rax), %edx
    testl %edx, %edx
    jz 2f
    decl %edx
    movl %edx, 8(%rax)
    movq %rcx, 16(%rax,%rdx,8)
    jmp 3f
2:  ALLOCC %rsi
    movq %rax, (%rsi)
    movl $K-1, 8(%rsi)
    movl $K, 12(%rsi)
    movq %rcx, 16+8*(K-1)(%rsi)
    movq %rsi, %rax
3:  decq %rcx
    jnz 1b
4:  ret

# sumL, owned: chunk by chunk (a full one unrolled), the list spliced away at the end
sumL:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 9f
    movq %rdi, %rcx
1:  IFFULL %rdi, 5f
    .set o, 16
    .rept K
    addq o(%rdi), %rax
    .set o, o + 8
    .endr
    jmp 2f
5:  movl 8(%rdi), %esi
    movl 12(%rdi), %edx
    cmpl %edx, %esi
    jae 2f
6:  addq 16(%rdi,%rsi,8), %rax
    incl %esi
    cmpl %edx, %esi
    jb 6b
2:  movq %rdi, %r8
    movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICEC %rcx, %r8
9:  ret

# sumL, borrowed (read)
sumB:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 9f
1:  IFFULL %rdi, 5f
    .set o, 16
    .rept K
    addq o(%rdi), %rax
    .set o, o + 8
    .endr
    jmp 2f
5:  movl 8(%rdi), %esi
    movl 12(%rdi), %edx
    cmpl %edx, %esi
    jae 2f
6:  addq 16(%rdi,%rsi,8), %rax
    incl %esi
    cmpl %edx, %esi
    jb 6b
2:  movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
9:  ret

# the list dropped: walked to its last chunk, spliced whole
freeC:
    testq %rdi, %rdi
    jz 2f
    movq %rdi, %rcx
1:  movq %rdi, %rsi
    movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICEC %rcx, %rsi
2:  ret

.ifdef AFFINE
# chkL, owned, AFFINE (see list-common.s): forward, r += p * t per chunk, where t = the sum of
# v_j * 31^(j-s) over the chunk (Horner from its last element: a chain per chunk, independent of
# the next chunk's) and p the running power, times 31^(e-s) per chunk (one imul: the only chain
# across chunks besides r's add). The list spliced away at the end.
.if K == 4
.set PK, 923521                    # 31^4
.elseif K == 8
.set PK, 852891037441              # 31^8
.elseif K == 16
.set PK, -5784055477194596863      # 31^16 mod 2^64 (as a signed 64-bit word)
.else
.set PK, 3671467063254694913       # 31^32 mod 2^64
.endif
chk:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 9f
    movl $1, %ecx                # p
    movq %rdi, %r11
    movabsq $PK, %rbp            # (callers keep nothing in %rbp across chk: BTAIL sets it after)
1:  IFFULL %rdi, 4f
    .set o, 16 + 8 * (K - 1)
    movq o(%rdi), %rdx
    .rept K - 1
    .set o, o - 8
    imulq $31, %rdx, %rdx
    addq o(%rdi), %rdx
    .endr
    imulq %rcx, %rdx
    addq %rdx, %rax
    imulq %rbp, %rcx
    jmp 5f
4:  movl 8(%rdi), %r9d
    movl 12(%rdi), %r10d
    cmpl %r9d, %r10d
    jbe 5f
    decl %r10d
    movq 16(%rdi,%r10,8), %rdx   # t
    movl $31, %r8d               # q = 31^(e-s)
6:  cmpl %r9d, %r10d
    jbe 7f
    decl %r10d
    imulq $31, %rdx, %rdx
    addq 16(%rdi,%r10,8), %rdx
    imulq $31, %r8, %r8
    jmp 6b
7:  imulq %rcx, %rdx
    addq %rdx, %rax
    imulq %r8, %rcx
5:  movq %rdi, %rsi
    movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    SPLICEC %r11, %rsi
9:  ret
.else
# chkL, owned: r = r*31 + v from the end — chunk links reversed going down; coming back each
# chunk from e-1 down to s; the reversed chain spliced whole
chk:
    xorl %esi, %esi
    testq %rdi, %rdi
    jz 2f
1:  movq (%rdi), %rdx
    movq %rsi, (%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  xorl %eax, %eax
    testq %rsi, %rsi
    jz 4f
    movq %rsi, %rcx
3:  movl 8(%rsi), %r9d
    movl 12(%rsi), %r10d
    cmpl %r9d, %r10d
    jbe 5f
6:  decl %r10d
    imulq $31, %rax, %rax
    addq 16(%rsi,%r10,8), %rax
    cmpl %r9d, %r10d
    ja 6b
5:  movq %rsi, %rdx
    movq (%rsi), %rsi
    testq %rsi, %rsi
    jnz 3b
    SPLICEC %rcx, %rdx
4:  ret
.endif

# a destination-passing chunk writer: %r13 the hole (where the next chunk's address goes),
# %r8 the chunk being filled (0: none yet), %r9 its count. Chunks filled front to back.
.macro WOPEN
    subq $8, %rsp
    movq %rsp, %r13
    xorl %r8d, %r8d
    xorl %r9d, %r9d
.endm
.macro WPUT v
    testq %r8, %r8
    jz 93f
    cmpq $K, %r9
    jne 94f
    movl $0, 8(%r8)
    movl $K, 12(%r8)
93: ALLOCC %r8
    movq %r8, (%r13)
    movq %r8, %r13
    xorl %r9d, %r9d
94: movq \v, 16(%r8,%r9,8)
    incq %r9
.endm
# closes the writer; the list's head popped into %rdi
.macro WCLOSE
    testq %r8, %r8
    jz 95f
    movl $0, 8(%r8)
    movl %r9d, 12(%r8)
95: movq $0, (%r13)
    popq %rdi
.endm

# the borrowed tail: %rax the row's result, %rbx the input; + 1000 * sumL input
.macro BTAIL
    movq %rax, %rbp
    movq %rbx, %rdi
    call sumL
    imulq $1000, %rax, %rax
    addq %rbp, %rax
    ret
.endm
