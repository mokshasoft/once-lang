# today's --vcode (once-g4a), bench/audit call row: 269 instructions/round (two Calls of mix, each a closure cell + thunk + body)
once_16oncezu45_lincore_3b15:
    subq $64, %rsp
    movq %rdi, %rax
    movq %rax, 24(%rsp)
    movq 0(%rdi), %rbx
    movq 8(%rdi), %rbp
    call once_14oncezu45_alloc_2a5
    movq once_alloc_record+0(%rip), %r11
    leaq 232(%r11), %r11
    cmpq %rsp, %r11
    jbe 2f
    leaq 232(%r15), %r11
    cmpq %rsp, %r11
    jbe 1f
    call once_exhausted
1:
    movq %rsp, %r11
    subq $232, %r11
    movq %r11, once_alloc_record+0(%rip)
2:
    movq %rax, %r14
    movq %r14, 0(%r14)
    leaq .L_thunk_once_16oncezu45_lincore_2b1_0(%rip), %r13
    movq %r13, 8(%r14)
    leaq .L_thunk_once_16oncezu45_lincore_3b19_0(%rip), %r13
    movq %r13, 16(%r14)
    leaq .L_thunk_once_16oncezu45_lincore_3b23_0(%rip), %r13
    movq %r13, 24(%r14)
    leaq .L_thunk_once_16oncezu45_lincore_2b1_0(%rip), %r13
    movq %r13, 32(%r14)
    movq %r14, %rdi
    leaq 24(%rdi), %rax
    movq %rax, %rdi
    movq %rdi, %r12
    movq %r14, 0(%rsp)
    movq %rbx, 8(%rsp)
    movq %rbp, 16(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call *8(%r12)
    movq 0(%rsp), %r13
    movq 24(%rsp), %rdi
    movq %r13, 0(%rdi)
    addq $64, %rsp
    ret
.L_thunk_once_16oncezu45_lincore_3b15_0:
    subq $56, %rsp
    movq %rdi, %rax
    movq %rax, 24(%rsp)
    movq 0(%rdi), %r13
    movq 8(%rdi), %r14
    movq 16(%rdi), %rbx
    movq %r13, %rdi
    call once_14oncezu45_alloc_2f5
    movq %r14, 0(%rsp)
    movq %rbx, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_16oncezu45_lincore_3b15
    movq 0(%rsp), %r13
    movq 24(%rsp), %rdi
    movq %r13, 0(%rdi)
    addq $56, %rsp
    ret
once_16oncezu45_lincore_3b17:
    subq $80, %rsp
    movq %rdi, %rax
    movq %rax, 24(%rsp)
    movq $3, %rax
    movq %rax, 64(%rsp)
    movq $0, %rax
    movq %rax, %r13
.Lonce_once_16oncezu45_lincore_3b17_1:
    movq $0, %rax
    movq %rax, %r14
    movq 64(%rsp), %rax
    movq %rax, 0(%rsp)
    movq %r14, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_25arithzdblockzdpiiK4IFZISZ
    movq %rax, %r14
    movq %r14, %rax
    cmpq $1, %rax
    sbbq %rax, %rax
    addq $1, %rax
    movq %rax, %r14
    testq %r14, %r14
    je .Lonce_once_16oncezu45_lincore_3b17_3
    jmp .Lonce_once_16oncezu45_lincore_3b17_4
.Lonce_once_16oncezu45_lincore_3b17_2:
    movq %r13, 0(%rsp)
    movq %r13, %rdi
    call once_15Interpretations_5Linux_8Syscalls_4exit
    call once_leave
.Lonce_once_16oncezu45_lincore_3b17_3:
    movq $1, %rax
    movq %rax, %r14
    movq 64(%rsp), %rax
    subq %r14, %rax
    movq %rax, 72(%rsp)
    movq 64(%rsp), %rax
    movq %rax, 0(%rsp)
    movq %r13, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_16oncezu45_lincore_3b16
    movq 0(%rsp), %r13
    movq 64(%rsp), %rax
    movq %rax, 0(%rsp)
    movq %r13, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_16oncezu45_lincore_3b15
    movq 0(%rsp), %r13
    movq $1, %r14
    testq %r14, %r14
    je .Lonce_once_16oncezu45_lincore_3b17_5
    jmp .Lonce_once_16oncezu45_lincore_3b17_6
.Lonce_once_16oncezu45_lincore_3b17_4:
    movq $256, %rax
    movq %rax, %r14
    movq %r13, 0(%rsp)
    movq %r14, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiRIFZISZ
    movq %rax, 64(%rsp)
    movq $0, %r13
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b17_7
    jmp .Lonce_once_16oncezu45_lincore_3b17_8
.Lonce_once_16oncezu45_lincore_3b17_5:
    movq $0, %r13
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b17_9
    movq 72(%rsp), %rax
    movq %rax, 64(%rsp)
    jmp .Lonce_once_16oncezu45_lincore_3b17_1
.Lonce_once_16oncezu45_lincore_3b17_9:
    movq 72(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b17_2
.Lonce_once_16oncezu45_lincore_3b17_6:
    movq $1, %r14
    testq %r14, %r14
    je .Lonce_once_16oncezu45_lincore_3b17_10
    movq 72(%rsp), %rax
    movq %rax, 64(%rsp)
    jmp .Lonce_once_16oncezu45_lincore_3b17_1
.Lonce_once_16oncezu45_lincore_3b17_10:
    movq 72(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b17_2
.Lonce_once_16oncezu45_lincore_3b17_7:
    movq $0, %r13
    testq %r13, %r13
    jne .Lonce_once_16oncezu45_lincore_3b17_1
    movq 64(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b17_2
.Lonce_once_16oncezu45_lincore_3b17_8:
    movq $1, %r14
    testq %r14, %r14
    jne .Lonce_once_16oncezu45_lincore_3b17_1
    movq 64(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b17_2
.L_thunk_once_16oncezu45_lincore_3b17_0:
    subq $24, %rsp
    movq %rdi, %rax
    movq %rax, 8(%rsp)
    movq 0(%rdi), %r13
    movq %r13, %rdi
    call once_14oncezu45_alloc_2f5
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_16oncezu45_lincore_3b17
    movq 8(%rsp), %rdi
    addq $24, %rsp
    ret
