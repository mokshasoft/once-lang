# docs/design/g3/hand/call.s — the bench/audit `call` row (f p = mix (fst p, mix p), mix q = snd q * 31 + fst q)
# with `mix` NOT inlined (D623's size setting: a def used twice is called), to show G3's internal
# calling convention. Every variant assumes G1 (done), `*` inline (D762), known tags (D763) and a
# DIRECT call of the def (G5: no closure cell, thunk or room check), and keeps `==` as the arith
# block (plan 0.165). Variants (--defsym, exactly one):
#   G5=1    today's convention (D537/D571): arguments stored to the caller's buffer, its address in
#           Input1 (%rdi), the callee saves it to its slot B, loads its parameters through it and
#           stores its result back through it; a name live across a call (i, acc) lives in a slot
#   G5G3=1  G3: arguments and results in Gp 0, 1, … (r13, r14, …), the callee's clobber set known
#           (mix writes r13, r14, rbx; IPRA), so i and acc stay in registers (rbp, rcx) across
#           both calls; mix has an empty frame (no %rsp adjustment, no save slot)
#   G5G3F1=1  G5G3 with frames >= 1 word (VLower's `1 ⊔`, FrameCoversCode.Made, kept by the user's
#           decision 2026-12-10): mix_reg adjusts %rsp by one word at entry and return
#   SYSV=1  the ideal out-of-line call (what a C compiler emits for a noinline leaf): 3 + 3 per call
.include "once-rt.s"
.ifndef G5
.set G5, 0
.endif
.ifndef G5G3F1
.set G5G3F1, 0
.endif
.ifndef G5G3
.if G5G3F1
.set G5G3, 1
.else
.set G5G3, 0
.endif
.endif
.ifndef SYSV
.set SYSV, 0
.endif
.extern once_15Interpretations_5Linux_8Syscalls_4exit
.extern once_exhausted
.globl once_main
once_main:
    subq $96, %rsp
    RT_INIT
.if G5
    movq $N, %rax
    movq %rax, 64(%rsp)          # i: a slot (live across the calls, D537)
    movq $0, %rax
    movq %rax, 72(%rsp)          # acc: a slot
1:  movq $0, %rax
    movq %rax, %rbx
    movq 64(%rsp), %rax          # `==` through the buffer
    movq %rax, 0(%rsp)
    movq %rbx, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call rt_arith_K4
    movq %rax, %rbx
    movq %rbx, %rax
    cmpq $1, %rax
    sbbq %rax, %rax
    addq $1, %rax
    movq %rax, %rbx
    testq %rbx, %rbx
    jne 9f
    movq 64(%rsp), %rax          # m := mix p: the arguments to the buffer, Input1 at it
    movq %rax, 0(%rsp)
    movq 72(%rsp), %rax
    movq %rax, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call mix_buf
    movq 0(%rsp), %r13           # the result back from the buffer
    movq 64(%rsp), %rax          # mix (i, m)
    movq %rax, 0(%rsp)
    movq %r13, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call mix_buf
    movq 0(%rsp), %r13
    movq %r13, 72(%rsp)          # acc
    movq $1, %rax
    movq %rax, %rbx
    movq 64(%rsp), %r8           # i - 1
    subq %rbx, %r8
    movq %r8, 64(%rsp)
    jmp 1b
9:  movq 72(%rsp), %rdi
    call once_15Interpretations_5Linux_8Syscalls_4exit
mix_buf:                         # c-entry, Input1 saved to slot B, parameters in through it
    subq $32, %rsp
    movq %rdi, %rax
    movq %rax, 16(%rsp)
    movq 0(%rdi), %r13
    movq 8(%rdi), %r14
    movq $31, %rax
    movq %rax, %rbx
    movq %r14, %r8
    imulq %rbx, %r8
    movq %r8, %r14
    addq %r13, %r14
    movq 16(%rsp), %rdi          # restore-input B, the result out through the caller's buffer
    movq %r14, 0(%rdi)
    addq $32, %rsp
    ret
.endif
.if G5G3
    movq $N, %rbp                # i in rbp, acc in rcx: outside mix's clobber set {r13, r14, rbx}
    movq $0, %rcx
1:  movq $0, %r13
    movq %rbp, 0(%rsp)           # `==` through the buffer (plan 0.165, not G3)
    movq %r13, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call rt_arith_K4
    movq %rax, %r13
    movq %r13, %rax
    cmpq $1, %rax
    sbbq %rax, %rax
    addq $1, %rax
    movq %rax, %r13
    testq %r13, %r13
    jne 9f
    movq %rbp, %r13              # m := mix p: the arguments' parallel move into Gp 0, 1
    movq %rcx, %r14
    call mix_reg
    movq %r13, %r14              # mix (i, m): m already in Gp 0 → Gp 1, i → Gp 0
    movq %rbp, %r13
    call mix_reg
    movq %r13, %rcx              # acc := the result (Gp 0)
    movq $1, %r13
    movq %rbp, %r8               # i - 1
    subq %r13, %r8
    movq %r8, %rbp
    jmp 1b
9:  movq %rcx, %rdi
    call once_15Interpretations_5Linux_8Syscalls_4exit
mix_reg:                         # q = (r13, r14); the result in r13; an empty frame
.if G5G3F1
    subq $8, %rsp                # frames >= 1 word: the one-word frame VLower always reserves
.endif
    movq $31, %rbx
    movq %r14, %r8
    imulq %rbx, %r8
    movq %r8, %r14
    addq %r14, %r13
.if G5G3F1
    addq $8, %rsp
.endif
    ret
.endif
.if SYSV
    movq $N, %rbx
    xorl %ebp, %ebp
1:  movq %rbx, %rdi
    movq %rbp, %rsi
    call mix_sysv
    movq %rbx, %rdi
    movq %rax, %rsi
    call mix_sysv
    movq %rax, %rbp
    decq %rbx
    jnz 1b
    movq %rbp, %rdi
    call once_15Interpretations_5Linux_8Syscalls_4exit
mix_sysv:
    imulq $31, %rsi, %rax
    addq %rdi, %rax
    ret
.endif
