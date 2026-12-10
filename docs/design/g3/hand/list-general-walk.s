# docs/design/g3/hand/list-general-walk.s — bench/cata `list-general`, OWNED (r ↦ (r*r + v) % 1009 from the
# end; neither associative nor affine), by Once's GENERIC WALK — the algorithm today's `--vcode`
# runs (`Image` loopᴵ as lowered, one layer pending): going down, each consumed cell is freed and
# the pending layer pushed on a stack of 2-word cells [prev, head]; coming back, each stack cell is
# popped, freed and the algebra applied. G3 changes no algorithm, only where values live, so this
# is the walk register-allocated, with Once's own call-mode allocator routines and arith blocks
# (once-rt.s, verbatim). Variants (--defsym, exactly one):
#   BUILD=1  only the build loop (the list [1..N], 2-word cells [link, head], D633), exit 0
#   DROP=1   build, then free each cell (the owned drop's work), exit 0
#   G3=1     build + the walk after G1 (done), `*` inline (D762), known tags (D763) and G3: every
#            name in a register (7 allocatable: r13 r14 rbx rbp rcx rsi r10), literals straight
#            into registers, no swap through a buffer slot. `%` is still the arith block through
#            the stack buffer (plan 0.165 / G8), the allocator in call mode (D482's default)
#   G3X=1    G3 and plan 0.165/G8 as well: `% 1009` the reciprocal multiply inline
# Exit: r mod 256 (N = 20000: 10, as `once --vcode`). The ideal (A5) is bench/cata/hand/list-general.s
# (link reversal, no stack, 18 / element over the drop); this file is G3's bound on the GENERIC walk.
.include "once-rt.s"
.ifndef BUILD
.set BUILD, 0
.endif
.ifndef DROP
.set DROP, 0
.endif
.ifndef G3
.set G3, 0
.endif
.ifndef G3X
.set G3X, 0
.endif
.extern once_15Interpretations_5Linux_8Syscalls_4exit
.extern once_exhausted

# x <- x % 1009 (gcc's reciprocal; clobbers %rax %rdx) — bench/cata/hand/list-common.s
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

.globl once_main
once_main:
    subq $64, %rsp
    RT_INIT
    # build [1..N]: i from N down to 1, xs := In (inr (i, xs)); cell [0] link, [8] head
    xorl %r13d, %r13d
    movq $N, %rbx
1:  call rt_alloc_2a2
    movq %r13, 0(%rax)
    movq %rbx, 8(%rax)
    movq %rax, %r13
    decq %rbx
    jnz 1b
.if BUILD
    xorl %edi, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit
.endif
.if DROP
1:  testq %r13, %r13
    je 2f
    movq %r13, %rdi
    movq 0(%r13), %r13
    call rt_alloc_2f2
    jmp 1b
2:  xorl %edi, %edi
    call once_15Interpretations_5Linux_8Syscalls_4exit
.endif
.if G3 + G3X
    # ---- down: cur r13, stack rbx, pending head rbp, have-pending r14 (a run-time tag: the
    # first layer has none; not a known tag)
    xorl %ebx, %ebx
    xorl %r14d, %r14d
down:
    testq %r13, %r13
    je flush
    movq 8(%r13), %rsi           # the layer's head
    movq %r13, %rdi              # the consumed cell, freed (owned)
    movq 0(%r13), %r13           # its link: the next cursor
    call rt_alloc_2f2
    testq %r14, %r14
    je 2f
    call rt_alloc_2a2            # push the pending layer: a stack cell [prev, head]
    movq %rbx, 0(%rax)
    movq %rbp, 8(%rax)
    movq %rax, %rbx
2:  movq %rsi, %rbp              # pending := this layer
    movq $1, %r14
    jmp down
flush:
    # the nil layer: r := zeroI (); then the pending layer's algebra, then the stack's
    xorl %r14d, %r14d
    movq %rbp, %rsi
    jmp alg
up:
    testq %rbx, %rbx
    je done
    movq 8(%rbx), %rsi           # the popped layer's head
    movq %rbx, %rdi
    movq 0(%rbx), %rbx           # prev
    call rt_alloc_2f2
alg:
    movq %r14, %r8               # r * r (D762's r-sigop, two-address through r8)
    imulq %r14, %r8
    movq %r8, %r14
    addq %rsi, %r14              # + head
.if G3
    movq $1009, %rcx             # `% 1009`: the arith block through the buffer (plan 0.165)
    movq %r14, 0(%rsp)
    movq %rcx, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call rt_arith_R
    movq %rax, %r14
.else
    MOD1009 %r14
.endif
    jmp up
done:
    movq %r14, %rdi
    call once_15Interpretations_5Linux_8Syscalls_4exit
.endif
