# docs/design/g3/hand/iter.s — the bench/audit `iter` round (f p = snd p * 31 + fst p; Iter over (i, acc),
# i from N down to 1; exit acc mod 256), hand-written for plan 0.159 T4d G3. Linked with Once's
# runtime objects and docs/design/g3/hand/once-rt.s. Variant by --defsym (exactly one):
#   IDEAL=1  the ideal loop (bench/audit/hand/loop.s): imul, add, dec, jnz           (4 / round)
#   NOG3=1   what the compiler emits after G1 (done) + `*` inline (D762) + known tags (D763),
#            WITHOUT G3: `==` is still the arith block through the stack buffer (plan 0.165),
#            each literal goes through %rax                                          (40 / round)
#   G3=1     the same plus G3: each literal straight into its name's register (`instr-load
#            (s-const …) (Gp c)`), nothing else changes on this round (no call, no spill: since
#            G1 the round has no vcall, so i/acc already live in r13/r14)             (37 / round)
#   G3X=1    after plan 0.165 (compare fused with the branch, `==` inline) and G8 (immediates)
#            as well: what the generic walk can reach with no loop rotation             (7 / round)
# The register names are the compiler's: i r13, acc r14, temporaries rbx/rbp (Gp 0..3), r8 the
# x86 r-sigop's two-address scratch.
.include "once-rt.s"
.ifndef IDEAL
.set IDEAL, 0
.endif
.ifndef NOG3
.set NOG3, 0
.endif
.ifndef G3
.set G3, 0
.endif
.ifndef G3X
.set G3X, 0
.endif
.extern once_15Interpretations_5Linux_8Syscalls_4exit
.extern once_exhausted
.globl once_main
once_main:
    subq $64, %rsp
    RT_INIT
    movq $N, %r13
    xorl %r14d, %r14d
.if IDEAL
1:  imulq $31, %r14, %r14
    addq %r13, %r14
    decq %r13
    jnz 1b
.endif
.if G3X
1:  testq %r13, %r13
    je 9f
    leaq -1(%r13), %rbx
    imulq $31, %r14, %r14
    addq %r13, %r14
    movq %rbx, %r13
    jmp 1b
9:
.endif
.if NOG3 + G3
1:
.if NOG3
    movq $0, %rax
    movq %rax, %rbx
.else
    movq $0, %rbx                # G3: the literal into its register
.endif
    movq %r13, 0(%rsp)           # `==`: the arith block through the buffer (plan 0.165)
    movq %rbx, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call rt_arith_K4
    movq %rax, %rbx
    movq %rbx, %rax              # the Bool re-encoded (vnz; plan 0.165 C)
    cmpq $1, %rax
    sbbq %rax, %rax
    addq $1, %rax
    movq %rax, %rbx
    testq %rbx, %rbx
    jne 9f
.if NOG3
    movq $1, %rax
    movq %rax, %rbx
.else
    movq $1, %rbx
.endif
    movq %r13, %r8               # i - 1 (today's r-sigop: two-address through r8)
    subq %rbx, %r8
    movq %r8, %rbx
.if NOG3
    movq $31, %rax
    movq %rax, %rbp
.else
    movq $31, %rbp
.endif
    movq %r14, %r8               # acc * 31 (D762: `*` an r-sigop, assumed the same shape)
    imulq %rbp, %r8
    movq %r8, %r14
    addq %r13, %r14              # + i
    movq %rbx, %r13              # the back edge (D763: the known `inr` jumps to the head)
    jmp 1b
9:
.endif
    movq %r14, %rdi
    call once_15Interpretations_5Linux_8Syscalls_4exit
