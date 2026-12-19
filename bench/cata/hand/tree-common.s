# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/tree-common.s — the shared half of the hand-written tree rows, IDEAL LAYOUT:
# a leaf the null pointer, a node 3 words (l at 0, v at 8, r at 16), no tag. A row file
# includes this and defines `run` (in: %rdi the grown tree; out: %rax).
#
# Registers: %r15 heap bump, %r14 the 3-word free list (nodes), %r13 the 2-word free list
# (list cells, tree-flatten). Helpers clobber %rax %rcx %rdx %rsi %rdi %r8–%r11; `run` may keep
# values in %rbx %rbp %r12. The worklists live on the hardware stack (the tree's height deep),
# a room check per push: %rsp must stay above the heap's bump.

# a node's children, for `build`, `copyT` and the CHAIN free: the compiler's layout (CHAIN) has the RIGHT child at the
# link's word, so the child walked first is the left, the order the trees are built in (right first: to 50 % slower)
.ifdef CHAIN
.set L, 8
.set V, 16
.set R, 0
.else
.set L, 0
.set V, 8
.set R, 16
.endif

.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit

.macro ALLOC3 dst
    movq %r14, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), %r14
    jmp 92f
91: leaq 24(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm

.macro FREE3 c
    movq %r14, (\c)
    movq \c, %r14
.endm

.macro ALLOC2 dst
    movq %r13, \dst
    testq \dst, \dst
    jz 91f
    movq (\dst), %r13
    jmp 92f
91: leaq 16(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, \dst
    movq %r11, %r15
92:
.endm

.macro FREE2 c
    movq %r13, (\c)
    movq \c, %r13
.endm

# the stack's room: %rsp must be above the heap (a word's room, so it serves before a push as after one)
.macro SCHK
    cmpq %r15, %rsp
    jbe once_exhausted
.endm

# x <- x % 1009 (clobbers %rax %rdx)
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

# ZF <- v % 3 == 0 (clobbers %rax %rdx %r10)
.macro DIV3 v
    movabsq $6148914691236517206, %rax
    imulq \v
    movq \v, %r10
    sarq $63, %r10
    subq %r10, %rdx
    leaq (%rdx,%rdx,2), %rdx
    cmpq %rdx, \v
.endm

.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d
    xorl %r13d, %r13d
    call build
    movq %rax, %rdi
.ifdef TIMING
    pushq %rdi                   # the row alone: TSC ticks around run, written to fd 3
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
    popq %rbx                    # the result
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
.else
    call run
.endif
    movq %rax, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit

# grow: (a, b) <- (node a k b, node (copy b) 2k (copy a)), TREE_D times; b dropped
build:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq $TREE_D
    xorl %ebx, %ebx              # a
    xorl %ebp, %ebp              # b
    movl $1, %r12d               # k
    cmpq $0, (%rsp)
    je 2f
1:  movq %rbp, %rdi
    call copyT
    pushq %rax                   # copy b
    movq %rbx, %rdi
    call copyT                   # copy a
    popq %rcx
    ALLOC3 %rsi
    movq %rcx, L(%rsi)
    leaq (%r12,%r12), %rcx
    movq %rcx, V(%rsi)
    movq %rax, R(%rsi)
    ALLOC3 %rdx
    movq %rbx, L(%rdx)
    movq %r12, V(%rdx)
    movq %rbp, R(%rdx)
    movq %rdx, %rbx
    movq %rsi, %rbp
    incq %r12
    decq (%rsp)
    jnz 1b
2:  popq %rax
    movq %rbp, %rdi
    call freeT
    movq %rbx, %rax
    popq %r12
    popq %rbp
    popq %rbx
    ret

.ifdef COPYLOOP
# COPYLOOP (with CHAIN): one loop, no call. A node's copy is written into the hole its parent left (%rdx the hole's address); the
# child that waits is kept in the copy's own word R until its turn, so one word is pushed a node, the copy, and only
# where that child is not null. The root's copy waits under the 0 that ends the walk.
copyT:
    testq %rdi, %rdi
    jz 5f
    ALLOC3 %rsi
    SCHK
    pushq %rsi                   # the root's copy: the result
    SCHK
    pushq $0
    jmp 2f
1:  ALLOC3 %rsi                  # %rdi the node, not null
    movq %rsi, (%rdx)
2:  movq V(%rdi), %rax
    movq %rax, V(%rsi)
    movq R(%rdi), %rax
    movq %rax, R(%rsi)           # null, or the child that waits, copied in its turn
    testq %rax, %rax
    jz 3f
    SCHK
    pushq %rsi
3:  leaq L(%rsi), %rdx
    movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    movq %rdi, (%rdx)
    popq %rdx
    testq %rdx, %rdx
    jz 4f
    movq (%rdx), %rdi            # (R = 0: the hole is the copy's first word)
    jmp 1b
4:  popq %rax
    ret
5:  xorl %eax, %eax
    ret

.else
copyT:
    testq %rdi, %rdi
    jz 2f
    pushq %rbx
    pushq %rbp
    SCHK
    movq %rdi, %rbx
    ALLOC3 %rbp
    movq V(%rbx), %rax
    movq %rax, V(%rbp)
    movq L(%rbx), %rdi
    call copyT
    movq %rax, L(%rbp)
    movq R(%rbx), %rdi
    call copyT
    movq %rax, R(%rbp)
    movq %rbp, %rax
    popq %rbp
    popq %rbx
    ret
2:  xorl %eax, %eax
    ret
.endif

# pre-order worklists: %r8 the stack's base; only non-null right children pushed
.ifdef THREAD
# THREAD: the subtrees still to visit wait in the nodes themselves, not on the stack. A node being freed is
# dead memory, so one whose right child is not null waits in a list (%rsi) through its left field, its right
# child kept in place, and is freed when it is taken. No stack, no room check, whatever the tree's depth.
freeT:
    xorl %esi, %esi              # the waiting nodes
    testq %rdi, %rdi
    jz 4f
1:  movq (%rdi), %rdx            # left
    cmpq $0, 16(%rdi)
    jz 2f
    movq %rsi, (%rdi)            # its right child waits
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
    jmp 3f
2:  FREE3 %rdi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  testq %rsi, %rsi
    jz 4f
    movq %rsi, %rdx
    movq 16(%rdx), %rdi          # never null
    movq (%rdx), %rsi
    FREE3 %rdx
    jmp 1b
4:  ret

.else
.ifdef CHAIN
# CHAIN: the form the compiler emits from what it has. A 0 pushed first ends the walk (a waiting subtree is
# never null), so no stack base is kept or compared; the freed nodes are linked to each other as they are met
# (%rcx the last one) and handed to the free list once: the root, freed first, is the chain's end and waits
# under the 0. The child that waits is the one whose word the link takes, tested and pushed from memory, so the
# other is loaded straight into %rdi: two registers in all. (The room check is made before the push, which
# writes the word.)
freeT:
    testq %rdi, %rdi
    jz 4f
    SCHK
    pushq %rdi                   # the root: the chain's last cell
    xorl %ecx, %ecx
    SCHK
    pushq %rcx
1:  movq R(%rdi), %r11             # (R = 0, the link's word)
    testq %r11, %r11
    je 2f
    SCHK
    pushq %r11
2:  movq %rcx, (%rdi)
    movq %rdi, %rcx
    movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    popq %rdi
    testq %rdi, %rdi
    jnz 1b
    popq %r8
    movq %r14, (%r8)
    movq %rcx, %r14
4:  ret

.else
freeT:
    movq %rsp, %r8
    testq %rdi, %rdi
    jz 3f
1:  movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq (%rdi), %rdx
    FREE3 %rdi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    jmp 1b
4:  ret
.endif
.endif

# sumT, owned
.ifdef CHAIN
# (CHAIN: freeT's walk, the node's value added where it is met; borrowed, nothing linked)
sumT:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 4f
    SCHK
    pushq %rdi                   # the root: the chain's last cell
    xorl %ecx, %ecx
    SCHK
    pushq %rcx
1:  addq V(%rdi), %rax
    movq R(%rdi), %r11
    testq %r11, %r11
    je 2f
    SCHK
    pushq %r11
2:  movq %rcx, (%rdi)
    movq %rdi, %rcx
    movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    popq %rdi
    testq %rdi, %rdi
    jnz 1b
    popq %r8
    movq %r14, (%r8)
    movq %rcx, %r14
4:  ret
.else
sumT:
    movq %rsp, %r8
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 3f
1:  addq 8(%rdi), %rax
    movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq (%rdi), %rdx
    FREE3 %rdi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    jmp 1b
4:  ret
.endif

# sumT, borrowed (read)
.ifdef CHAIN
sumB:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 4f
    SCHK
    pushq $0
1:  addq V(%rdi), %rax
    movq R(%rdi), %r11
    testq %r11, %r11
    je 2f
    SCHK
    pushq %r11
2:  movq L(%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
    popq %rdi
    testq %rdi, %rdi
    jnz 1b
4:  ret
.else
sumB:
    movq %rsp, %r8
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 3f
1:  addq 8(%rdi), %rax
    movq 16(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    pushq %rsi
    SCHK
2:  movq (%rdi), %rdi
    testq %rdi, %rdi
    jnz 1b
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    jmp 1b
4:  ret
.endif

# chkT, owned: a*3 + v + b*7, post-order. Recursion: the return address is the phase
# (left done / right done), predicted by the return-stack buffer; null children not called.
chkT:
    pushq %rbx
    pushq %rbp
    SCHK
    movq %rdi, %rbx
    movq L(%rdi), %rdi
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 1f
    call chkT
1:  leaq (%rax,%rax,2), %rbp
    addq V(%rbx), %rbp
    movq R(%rbx), %rdi
    FREE3 %rbx
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    call chkT
2:  imulq $7, %rax, %rax
    addq %rbp, %rax
    popq %rbp
    popq %rbx
    ret

# chkT at the root (the tree may be a leaf)
.ifdef AFFINE
# AFFINE: a*3 + v + b*7 is linear in both children's results, so chkT is the sum over the nodes
# of v * 3^(left steps) * 7^(right steps) on the path to it: a pre-order worklist of (node,
# weight), no pending results, each node freed as it is visited.
chkR:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 4f
    movq %rsp, %r8
    movl $1, %ecx                # the weight
1:  movq V(%rdi), %rdx
    imulq %rcx, %rdx
    addq %rdx, %rax
    movq R(%rdi), %rsi
    testq %rsi, %rsi
    jz 2f
    leaq (,%rcx,8), %rdx
    subq %rcx, %rdx              # w * 7
    pushq %rdx
    pushq %rsi
    SCHK
2:  movq L(%rdi), %rdx
    FREE3 %rdi
    movq %rdx, %rdi
    leaq (%rcx,%rcx,2), %rcx     # w * 3
    testq %rdi, %rdi
    jnz 1b
3:  cmpq %r8, %rsp
    je 4f
    popq %rdi
    popq %rcx
    jmp 1b
4:  ret
.else
chkR:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 1f
    jmp chkT
1:  ret
.endif

.ifdef AFFINE
# flatten's output: chkL over a 2-word list (null nil), owned, AFFINE: the forward sum of
# v_i * 31^(i-1), each cell freed as it is read; no backward pass
chkL:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
    movl $1, %ecx
1:  movq (%rdi), %rdx
    imulq %rcx, %rdx
    addq %rdx, %rax
    movq %rcx, %rdx
    shlq $5, %rcx
    subq %rdx, %rcx
    movq 8(%rdi), %rsi
    FREE2 %rdi
    movq %rsi, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  ret
.else
# flatten's output: chkL over a 2-word list (null nil), owned — links reversed, then fold + free
chkL:
    xorl %esi, %esi
    testq %rdi, %rdi
    jz 2f
1:  movq 8(%rdi), %rdx
    movq %rsi, 8(%rdi)
    movq %rdi, %rsi
    movq %rdx, %rdi
    testq %rdi, %rdi
    jnz 1b
2:  xorl %eax, %eax
    testq %rsi, %rsi
    jz 4f
3:  imulq $31, %rax, %rax
    addq (%rsi), %rax
    movq 8(%rsi), %rdx
    FREE2 %rsi
    movq %rdx, %rsi
    testq %rsi, %rsi
    jnz 3b
4:  ret
.endif
