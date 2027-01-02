# docs/design/g3/hand/once-rt.s — Once's own call-mode allocator routines (2-word class: alloc_2a2 / free
# alloc_2f2) and its out-of-line arith blocks (K4 ==, M *, R %), copied VERBATIM from the
# `once --vcode` output of list-general (compiler 98c94c538 + G1, the G4 unit's base build
# `once-g4a`), so a hand target that calls them pays exactly what the compiler's code pays.
# Renamed with an `rt_` prefix. The record layout is the compiler's: +0 the heap's limit,
# +8/+16 scratch, +40 the 2-word free list's head (a chain ending in a sentinel whose word 0 is 0).
.section .text
rt_alloc_2a2:
    subq $0, %rsp
    movq %rdi, %rax
    movq %rax, once_alloc_record+8(%rip)
    movq once_alloc_record+40(%rip), %rax
    movq %rax, %rdi
    cmpq $0, 0(%rdi)
    je .Lonce_rt_alloc_30
    movq 0(%rdi), %rax
    movq %rax, once_alloc_record+40(%rip)
    movq %rdi, %rax
    movq %rax, once_alloc_record+16(%rip)
    movq once_alloc_record+8(%rip), %rax
    movq %rax, %rdi
    movq once_alloc_record+16(%rip), %rax
    jmp .Lonce_rt_alloc_31
.Lonce_rt_alloc_30:
    leaq 16(%r15), %r11
    cmpq once_alloc_record+0(%rip), %r11
    jbe 1f
    call once_exhausted
1:
    movq once_alloc_record+8(%rip), %rax
    movq %rax, %rdi
    movq %r15, %rax
    addq $16, %r15
.Lonce_rt_alloc_31:
    addq $0, %rsp
    ret
rt_alloc_2f2:
    subq $0, %rsp
    movq %rax, once_alloc_record+8(%rip)
    movq once_alloc_record+40(%rip), %rax
    movq %rax, 0(%rdi)
    movq %rdi, %rax
    movq %rax, once_alloc_record+40(%rip)
    movq once_alloc_record+8(%rip), %rax
    addq $0, %rsp
    ret
rt_arith_M:
    subq $8, %rsp
    movq 0(%rdi), %r8
    movq %r8, 0(%rsp)
    movq 8(%rdi), %r8
    movq 0(%rsp), %r9
    imulq %r9, %r8
    movq %r8, %rax
    addq $8, %rsp
    ret

rt_arith_R:
    subq $8, %rsp
    movq 0(%rdi), %r8
    movq %r8, 0(%rsp)
    movq 8(%rdi), %r8
    movq 0(%rsp), %r9
    movq %r9, %rax
    testq %r8, %r8
    jne 1f
    jmp 3f
1:
    cmpq $-1, %r8
    jne 2f
    movabsq $0x8000000000000000, %rdx
    cmpq %rdx, %rax
    jne 2f
    xorl %eax, %eax
    jmp 3f
2:
    cqto
    idivq %r8
    movq %rdx, %rax
3:
    movq %rax, %r8
    movq %r8, %rax
    addq $8, %rsp
    ret

rt_arith_K4:
    subq $8, %rsp
    movq 0(%rdi), %r8
    movq %r8, 0(%rsp)
    movq 8(%rdi), %r8
    movq 0(%rsp), %r9
    cmpq %r8, %r9
    sete %al
    movzbq %al, %rax
    movq %rax, %r8
    movq %r8, %rax
    addq $8, %rsp
    ret

# the record's init, as the compiler's main prologue does it (frame reservation 4 KiB here)
.macro RT_INIT
    movq %rsp, %r11
    subq $4096, %r11
    movq %r11, once_alloc_record+0(%rip)
    movq %r15, %rax              # the sentinel: one word, 0
    addq $8, %r15
    movq $0, 0(%rax)
    movq %rax, once_alloc_record+40(%rip)
.endm

.section .bss
.balign 8
once_alloc_record:
    .skip 512
.section .text
