# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/audit/hand/loop.s — the hand-written target of every loop row of bench/audit
# (README.md), in bench/cata/hand style: linked with Once's runtime objects (_start sets
# %r15, the heap bump; once_exhausted; the exit SigOp). The row is picked by
# `--defsym R_<row>=1` ('-' as '_'), the round count by `--defsym N=...`.
#
# The loop is the driver's Iter: i (%r12) from N down to 1, acc (%rbx) := f(i, acc); the exit
# code is acc mod 256, whose low byte is acc's. The state lives in registers across rounds,
# the round's `case` on `i == 0` is the back edge's flags (the loop is rotated: `dec; jnz`),
# and a construct that only moves values (id, ∘, ⟨_,_⟩, fst, snd, a known inl/case, a known
# curry/apply, terminal) costs no instruction: it is register naming. The `iter` round is
# 4 instructions (imul, add, dec, jnz).
#
# Variants (--defsym): KNOWN=1 on `nu` (the coalgebra known at the force: the seed in a
# register, fused); FUSED=1 on `in-cata-*` (cata alg ∘ In = alg ∘ F (cata alg): no cell).

# every row's symbol defaults to 0, so a row's .if sums only the one given
.ifndef R_iter
.set R_iter, 0
.endif
.ifndef R_iter_caseclo
.set R_iter_caseclo, 0
.endif
.ifndef R_id
.set R_id, 0
.endif
.ifndef R_compose
.set R_compose, 0
.endif
.ifndef R_pair
.set R_pair, 0
.endif
.ifndef R_case_known
.set R_case_known, 0
.endif
.ifndef R_case_eq
.set R_case_eq, 0
.endif
.ifndef R_const
.set R_const, 0
.endif
.ifndef R_terminal
.set R_terminal, 0
.endif
.ifndef R_add
.set R_add, 0
.endif
.ifndef R_mul
.set R_mul, 0
.endif
.ifndef R_div_var
.set R_div_var, 0
.endif
.ifndef R_div_lit
.set R_div_lit, 0
.endif
.ifndef R_mod_var
.set R_mod_var, 0
.endif
.ifndef R_mod_lit
.set R_mod_lit, 0
.endif
.ifndef R_inline2
.set R_inline2, 0
.endif
.ifndef R_call
.set R_call, 0
.endif
.ifndef R_curry_apply
.set R_curry_apply, 0
.endif
.ifndef R_closure
.set R_closure, 0
.endif
.ifndef R_initial
.set R_initial, 0
.endif
.ifndef R_in_cata_sum
.set R_in_cata_sum, 0
.endif
.ifndef R_in_cata_gen
.set R_in_cata_gen, 0
.endif
.ifndef R_nu
.set R_nu, 0
.endif

.extern once_exhausted
.extern once_15Interpretations_5Linux_8Syscalls_4exit

.section .text
.globl once_main
once_main:
    xorl %r14d, %r14d            # the 2-word free list (null nil, link at 8, as list-common.s)
    xorl %ebx, %ebx              # acc
    movq $N, %r12                # i
.if R_nu
.ifndef KNOWN
    # the stream's suspension: [code, seed], one 2-word cell, forced in place (owned: the
    # tail's suspension reuses the cell; its code word stays)
    leaq 16(%r15), %r11
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, %r13
    movq %r11, %r15
    leaq nat_co(%rip), %rax
    movq %rax, (%r13)
    movq $1, 8(%r13)
.else
    movl $1, %r13d               # the seed, in a register
.endif
.endif
    testq %r12, %r12
    jz 9f
1:
    imulq $31, %rbx, %rbx
.if R_iter + R_iter_caseclo + R_id + R_compose + R_pair + R_case_known + R_curry_apply + R_initial + R_closure
    addq %r12, %rbx              # closure: app1 (adder (acc*31)) (app1 (adder 0) i), both known
.elseif R_case_eq
    cmpq $7, %r12
    je 3f
    addq %r12, %rbx
2:
.elseif R_const
    leaq 12345(%rbx,%r12), %rbx
.elseif R_terminal
    leaq 5(%rbx,%r12), %rbx
.elseif R_add
    leaq (%rbx,%r12,2), %rbx
.elseif R_mul
    movq %r12, %rax
    imulq %rax, %rax
    addq %rax, %rbx
.elseif R_div_var
    movl $1000003, %eax          # the zero guard elided: the round's case proved i != 0
    cqto
    idivq %r12
    addq %rax, %rbx
.elseif R_mod_var
    movl $1000003, %eax
    cqto
    idivq %r12
    addq %rdx, %rbx
.elseif R_div_lit
    movq %r12, %rax              # gcc's signed i / 7
    movabsq $5270498306774157605, %rdx
    imulq %rdx
    movq %r12, %rax
    sarq $63, %rax
    sarq %rdx
    subq %rax, %rdx
    addq %rdx, %rbx
.elseif R_mod_lit
    movq %r12, %rax              # gcc's signed i % 7
    movabsq $5270498306774157605, %rdx
    imulq %rdx
    movq %r12, %rax
    sarq $63, %rax
    sarq %rdx
    subq %rax, %rdx
    leaq 0(,%rdx,8), %rax
    subq %rdx, %rax
    movq %r12, %rdx
    subq %rax, %rdx
    addq %rdx, %rbx
.elseif R_inline2 + R_call
    addq %r12, %rbx              # call: mix inlined (a def's call is not a cost the hand pays)
    imulq $31, %rbx, %rbx
    addq %r12, %rbx
.elseif R_in_cata_sum + R_in_cata_gen
.ifdef FUSED
    addq %r12, %rbx              # cata alg (In l) = alg (F (cata alg) l): no cell
.else
    movq %r14, %rdx              # ALLOC2: the free list's head (a hit after round 1) ...
    testq %rdx, %rdx
    jz 4f
    movq 8(%rdx), %r14
5:  movq %r12, (%rdx)            # In (inr (i, In (inl unit))): head, the nil link null
    movq $0, 8(%rdx)
    xorl %eax, %eax              # the fold: r := 0, then per cell r := r (op) head
    movq %rdx, %rsi
6:
.if R_in_cata_gen
    imulq $31, %rax, %rax        # the general fold's step (one element: no backward pass)
.endif
    addq (%rsi), %rax
    movq %rsi, %rdi
    movq 8(%rsi), %rsi
    testq %rsi, %rsi
    jnz 6b
    movq %r14, 8(%rdi)           # SPLICE2: the consumed chain onto the free list
    movq %rdx, %r14
    addq %rax, %rbx
.endif
.elseif R_nu
.ifdef KNOWN
    addq %r13, %rbx              # Out of nat's suspension: head = seed, tail seed + 1
    incq %r13
.else
    movq 8(%r13), %rdi           # Out: run the coalgebra on the seed ...
    call *(%r13)
    movq %rdx, 8(%r13)           # ... the tail's suspension in the same cell (owned, in place)
    addq %rax, %rbx
.endif
.else
    .error "no row"
.endif
    decq %r12
    jnz 1b
9:
    movq %rbx, %rdi
    andl $255, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit
.if R_case_eq
3:  addq $1, %rbx                # i == 7: the Right arm (cold)
    jmp 2b
.endif
.if R_in_cata_sum + R_in_cata_gen
.ifndef FUSED
4:  leaq 16(%r15), %r11          # ALLOC2's bump path (round 1 only)
    cmpq %rsp, %r11
    ja once_exhausted
    movq %r15, %rdx
    movq %r11, %r15
    jmp 5b
.endif
.endif
.if R_nu
.ifndef KNOWN
nat_co:                          # the coalgebra s -> (s, s + 1): head %rax, seed %rdx
    movq %rdi, %rax
    leaq 1(%rdi), %rdx
    ret
.endif
.endif
