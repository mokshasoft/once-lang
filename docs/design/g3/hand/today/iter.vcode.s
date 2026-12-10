# today's --vcode (98c94c538 + G1, the G4 unit's base build once-g4a), bench/audit iter, N=1000000: 59 instructions/round
# the round: blocks _1 -> _3 -> _6 -> _1 (rounds before the exit); == and * are arith-block calls through the buffer
once_16oncezu45_lincore_2b7:
    subq $64, %rsp
    movq %rdi, %rax
    movq %rax, 24(%rsp)
    movq $1000000, %rax
    movq %rax, %r13
    movq $0, %rax
    movq %rax, %r14
.Lonce_once_16oncezu45_lincore_2b7_1:
    movq $0, %rax
    movq %rax, %rbx
    movq %r13, 0(%rsp)
    movq %rbx, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_25arithzdblockzdpiiK4IFZISZ
    movq %rax, %rbx
    movq %rbx, %rax
    cmpq $1, %rax
    sbbq %rax, %rax
    addq $1, %rax
    movq %rax, %rbx
    testq %rbx, %rbx
    je .Lonce_once_16oncezu45_lincore_2b7_3
    jmp .Lonce_once_16oncezu45_lincore_2b7_4
.Lonce_once_16oncezu45_lincore_2b7_2:
    movq %r13, 0(%rsp)
    movq %r13, %rdi
    call once_15Interpretations_5Linux_8Syscalls_4exit
    call once_leave
.Lonce_once_16oncezu45_lincore_2b7_3:
    movq $1, %rax
    movq %rax, %rbx
    movq %r13, %r8
    subq %rbx, %r8
    movq %r8, %rbx
    movq $31, %rax
    movq %rax, %rbp
    movq %r14, 0(%rsp)
    movq %rbp, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiMIFZISZ
    movq %rax, %r14
    addq %r13, %r14
    movq $1, %r13
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_2b7_5
    jmp .Lonce_once_16oncezu45_lincore_2b7_6
.Lonce_once_16oncezu45_lincore_2b7_4:
    movq $256, %rax
    movq %rax, %r13
    movq %r14, 0(%rsp)
    movq %r13, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiRIFZISZ
    movq %rax, %r13
    movq $0, %r14
    testq %r14, %r14
    je .Lonce_once_16oncezu45_lincore_2b7_7
    jmp .Lonce_once_16oncezu45_lincore_2b7_8
.Lonce_once_16oncezu45_lincore_2b7_5:
    movq $0, %r14
    testq %r14, %r14
    je .Lonce_once_16oncezu45_lincore_2b7_9
    movq %rbx, %r13
    jmp .Lonce_once_16oncezu45_lincore_2b7_1
.Lonce_once_16oncezu45_lincore_2b7_9:
    movq %rbx, %r13
    jmp .Lonce_once_16oncezu45_lincore_2b7_2
.Lonce_once_16oncezu45_lincore_2b7_6:
    movq $1, %r13
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_2b7_10
    movq %rbx, %r13
    jmp .Lonce_once_16oncezu45_lincore_2b7_1
.Lonce_once_16oncezu45_lincore_2b7_10:
    movq %rbx, %r13
    jmp .Lonce_once_16oncezu45_lincore_2b7_2
.Lonce_once_16oncezu45_lincore_2b7_7:
    movq $0, %r14
    testq %r14, %r14
    je .Lonce_once_16oncezu45_lincore_2b7_2
    jmp .Lonce_once_16oncezu45_lincore_2b7_1
.Lonce_once_16oncezu45_lincore_2b7_8:
    movq $1, %rbx
    testq %rbx, %rbx
once_25arithzdblockzdpiiK4IFZISZ:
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
once_24arithzdblockzdpiiMIFZISZ:
    subq $8, %rsp
    movq 0(%rdi), %r8
    movq %r8, 0(%rsp)
    movq 8(%rdi), %r8
    movq 0(%rsp), %r9
    imulq %r9, %r8
    movq %r8, %rax
    addq $8, %rsp
    ret

