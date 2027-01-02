# today's --vcode (98c94c538 + G1, once-g4a), bench/cata list-general OWNED: the generic walk (lincore_3b12)
# per element (gdb trace, N=4 vs 3): walk 74 + alloc_2a2 17 + alloc_2f2 2x9 + arith R 17 + arith M 9 = 135; minus the owned drop (27) = 108 (bench convention)
once_16oncezu45_lincore_3b12:
    subq $96, %rsp
    movq %rdi, %rax
    movq %rax, 32(%rsp)
    movq 0(%rdi), %r13
    movq $0, %r14
    movq %r14, %rbp
    movq %r14, %rbx
.Lonce_once_16oncezu45_lincore_3b12_1:
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b12_3
    jmp .Lonce_once_16oncezu45_lincore_3b12_4
.Lonce_once_16oncezu45_lincore_3b12_2:
    movq $0, %rbx
    testq %rbx, %rbx
    je .Lonce_once_16oncezu45_lincore_3b12_11
    jmp .Lonce_once_16oncezu45_lincore_3b12_12
.Lonce_once_16oncezu45_lincore_3b12_3:
    movq $0, %r13
    movq $0, %rax
    movq %rax, 72(%rsp)
    movq $0, %rax
    movq %rax, 80(%rsp)
    movq 80(%rsp), %rax
    movq %rax, 0(%rsp)
    movq %r13, 80(%rsp)
    movq 0(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b12_5
.Lonce_once_16oncezu45_lincore_3b12_4:
    movq $1, %rax
    movq %rax, 72(%rsp)
    movq 0(%r13), %rax
    movq %rax, 88(%rsp)
    movq 8(%r13), %rax
    movq %rax, 80(%rsp)
    movq %r13, %rdi
    call once_14oncezu45_alloc_2f2
    movq 88(%rsp), %r13
    movq 72(%rsp), %rax
    movq %rax, 0(%rsp)
    movq 80(%rsp), %rax
    movq %rax, 72(%rsp)
    movq 0(%rsp), %rax
    movq %rax, 80(%rsp)
.Lonce_once_16oncezu45_lincore_3b12_5:
    testq %r14, %r14
    jne .Lonce_once_16oncezu45_lincore_3b12_7
.Lonce_once_16oncezu45_lincore_3b12_6:
    movq $0, %rbx
    jmp .Lonce_once_16oncezu45_lincore_3b12_8
.Lonce_once_16oncezu45_lincore_3b12_7:
    call once_14oncezu45_alloc_2a2
    movq %rax, %r14
    movq %rbx, 0(%r14)
    movq %rbp, 8(%r14)
    movq %r14, %rbx
.Lonce_once_16oncezu45_lincore_3b12_8:
    movq 80(%rsp), %rax
    testq %rax, %rax
    jne .Lonce_once_16oncezu45_lincore_3b12_10
.Lonce_once_16oncezu45_lincore_3b12_9:
    movq $0, %r14
    testq %r14, %r14
    je .Lonce_once_16oncezu45_lincore_3b12_43
    movq %rbx, %r13
    movq %r14, %rbp
    movq %r14, %rbx
    jmp .Lonce_once_16oncezu45_lincore_3b12_1
.Lonce_once_16oncezu45_lincore_3b12_43:
    movq %rbx, %r13
    jmp .Lonce_once_16oncezu45_lincore_3b12_2
.Lonce_once_16oncezu45_lincore_3b12_10:
    movq $1, %r14
    movq $1, %rbp
    testq %rbp, %rbp
    je .Lonce_once_16oncezu45_lincore_3b12_2
    movq 72(%rsp), %rbp
    jmp .Lonce_once_16oncezu45_lincore_3b12_1
.Lonce_once_16oncezu45_lincore_3b12_11:
    movq $0, %rax
    movq %rax, 72(%rsp)
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b12_13
    jmp .Lonce_once_16oncezu45_lincore_3b12_14
.Lonce_once_16oncezu45_lincore_3b12_12:
    movq %rbx, 0(%rsp)
    movq %rbx, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiMIFZISZ
    movq %rax, %r14
    addq %rbx, %r14
    movq $1009, %rax
    movq %rax, %rbx
    movq %r14, 0(%rsp)
    movq %rbx, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiRIFZISZ
    movq %rax, 72(%rsp)
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b12_28
    jmp .Lonce_once_16oncezu45_lincore_3b12_29
.Lonce_once_16oncezu45_lincore_3b12_13:
    movq $0, %r13
    movq $0, %r14
    movq $0, %rbx
    jmp .Lonce_once_16oncezu45_lincore_3b12_15
.Lonce_once_16oncezu45_lincore_3b12_14:
    movq $1, %r14
    movq 0(%r13), %rbp
    movq 8(%r13), %rbx
    movq %r13, %rdi
    call once_14oncezu45_alloc_2f2
    movq %r14, %r13
    movq %rbx, %r14
    movq %rbp, %rbx
.Lonce_once_16oncezu45_lincore_3b12_15:
    movq %rbx, %rbp
    movq %r14, %rbx
    movq 72(%rsp), %r14
.Lonce_once_16oncezu45_lincore_3b12_16:
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b12_18
    jmp .Lonce_once_16oncezu45_lincore_3b12_19
.Lonce_once_16oncezu45_lincore_3b12_17:
    movq 32(%rsp), %rdi
    movq %r13, 0(%rdi)
    addq $96, %rsp
    ret
.Lonce_once_16oncezu45_lincore_3b12_18:
    movq $0, %r13
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b12_44
    movq %r13, %rbx
    movq %r13, %rbp
    jmp .Lonce_once_16oncezu45_lincore_3b12_16
.Lonce_once_16oncezu45_lincore_3b12_44:
    movq %r14, %r13
    jmp .Lonce_once_16oncezu45_lincore_3b12_17
.Lonce_once_16oncezu45_lincore_3b12_19:
    movq $1, %r13
    testq %r13, %r13
    jne .Lonce_once_16oncezu45_lincore_3b12_21
.Lonce_once_16oncezu45_lincore_3b12_20:
    movq $0, %rax
    movq %rax, %r13
    testq %rbp, %rbp
    je .Lonce_once_16oncezu45_lincore_3b12_22
    jmp .Lonce_once_16oncezu45_lincore_3b12_23
.Lonce_once_16oncezu45_lincore_3b12_21:
    movq %r14, 0(%rsp)
    movq %r14, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiMIFZISZ
    movq %rax, %r13
    addq %rbx, %r13
    movq $1009, %rax
    movq %rax, %r14
    movq %r13, 0(%rsp)
    movq %r14, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiRIFZISZ
    movq %rax, %r13
    testq %rbp, %rbp
    je .Lonce_once_16oncezu45_lincore_3b12_25
    jmp .Lonce_once_16oncezu45_lincore_3b12_26
.Lonce_once_16oncezu45_lincore_3b12_22:
    movq $0, %r14
    movq $0, %rbx
    movq $0, %rbp
    jmp .Lonce_once_16oncezu45_lincore_3b12_24
.Lonce_once_16oncezu45_lincore_3b12_23:
    movq $1, %r14
    movq 0(%rbp), %rax
    movq %rax, 72(%rsp)
    movq 8(%rbp), %rbx
    movq %rbp, %rdi
    call once_14oncezu45_alloc_2f2
    movq 72(%rsp), %rbp
.Lonce_once_16oncezu45_lincore_3b12_24:
    movq $1, %rax
    movq %rax, 72(%rsp)
    movq 72(%rsp), %rax
    testq %rax, %rax
    je .Lonce_once_16oncezu45_lincore_3b12_17
    movq %r14, 0(%rsp)
    movq %r13, %r14
    movq 0(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b12_16
.Lonce_once_16oncezu45_lincore_3b12_25:
    movq $0, %r14
    movq $0, %rbx
    movq $0, %rbp
    jmp .Lonce_once_16oncezu45_lincore_3b12_27
.Lonce_once_16oncezu45_lincore_3b12_26:
    movq $1, %r14
    movq 0(%rbp), %rax
    movq %rax, 72(%rsp)
    movq 8(%rbp), %rbx
    movq %rbp, %rdi
    call once_14oncezu45_alloc_2f2
    movq 72(%rsp), %rbp
.Lonce_once_16oncezu45_lincore_3b12_27:
    movq $1, %rax
    movq %rax, 72(%rsp)
    movq 72(%rsp), %rax
    testq %rax, %rax
    je .Lonce_once_16oncezu45_lincore_3b12_17
    movq %r14, 0(%rsp)
    movq %r13, %r14
    movq 0(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b12_16
.Lonce_once_16oncezu45_lincore_3b12_28:
    movq $0, %r13
    movq $0, %r14
    movq $0, %rbx
    jmp .Lonce_once_16oncezu45_lincore_3b12_30
.Lonce_once_16oncezu45_lincore_3b12_29:
    movq $1, %r14
    movq 0(%r13), %rbp
    movq 8(%r13), %rbx
    movq %r13, %rdi
    call once_14oncezu45_alloc_2f2
    movq %r14, %r13
    movq %rbx, %r14
    movq %rbp, %rbx
.Lonce_once_16oncezu45_lincore_3b12_30:
    movq %rbx, %rbp
    movq %r14, %rbx
    movq 72(%rsp), %r14
.Lonce_once_16oncezu45_lincore_3b12_31:
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b12_33
    jmp .Lonce_once_16oncezu45_lincore_3b12_34
.Lonce_once_16oncezu45_lincore_3b12_32:
    movq 32(%rsp), %rdi
    movq %r13, 0(%rdi)
    addq $96, %rsp
    ret
.Lonce_once_16oncezu45_lincore_3b12_33:
    movq $0, %r13
    testq %r13, %r13
    je .Lonce_once_16oncezu45_lincore_3b12_45
    movq %r13, %rbx
    movq %r13, %rbp
    jmp .Lonce_once_16oncezu45_lincore_3b12_31
.Lonce_once_16oncezu45_lincore_3b12_45:
    movq %r14, %r13
    jmp .Lonce_once_16oncezu45_lincore_3b12_32
.Lonce_once_16oncezu45_lincore_3b12_34:
    movq $1, %r13
    testq %r13, %r13
    jne .Lonce_once_16oncezu45_lincore_3b12_36
.Lonce_once_16oncezu45_lincore_3b12_35:
    movq $0, %rax
    movq %rax, %r13
    testq %rbp, %rbp
    je .Lonce_once_16oncezu45_lincore_3b12_37
    jmp .Lonce_once_16oncezu45_lincore_3b12_38
.Lonce_once_16oncezu45_lincore_3b12_36:
    movq %r14, 0(%rsp)
    movq %r14, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiMIFZISZ
    movq %rax, %r13
    addq %rbx, %r13
    movq $1009, %rax
    movq %rax, %r14
    movq %r13, 0(%rsp)
    movq %r14, 8(%rsp)
    leaq 0(%rsp), %rax
    movq %rax, %rdi
    call once_24arithzdblockzdpiiRIFZISZ
    movq %rax, %r13
    testq %rbp, %rbp
    je .Lonce_once_16oncezu45_lincore_3b12_40
    jmp .Lonce_once_16oncezu45_lincore_3b12_41
.Lonce_once_16oncezu45_lincore_3b12_37:
    movq $0, %r14
    movq $0, %rbx
    movq $0, %rbp
    jmp .Lonce_once_16oncezu45_lincore_3b12_39
.Lonce_once_16oncezu45_lincore_3b12_38:
    movq $1, %r14
    movq 0(%rbp), %rax
    movq %rax, 72(%rsp)
    movq 8(%rbp), %rbx
    movq %rbp, %rdi
    call once_14oncezu45_alloc_2f2
    movq 72(%rsp), %rbp
.Lonce_once_16oncezu45_lincore_3b12_39:
    movq $1, %rax
    movq %rax, 72(%rsp)
    movq 72(%rsp), %rax
    testq %rax, %rax
    je .Lonce_once_16oncezu45_lincore_3b12_32
    movq %r14, 0(%rsp)
    movq %r13, %r14
    movq 0(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b12_31
.Lonce_once_16oncezu45_lincore_3b12_40:
    movq $0, %r14
    movq $0, %rbx
    movq $0, %rbp
    jmp .Lonce_once_16oncezu45_lincore_3b12_42
.Lonce_once_16oncezu45_lincore_3b12_41:
    movq $1, %r14
    movq 0(%rbp), %rax
    movq %rax, 72(%rsp)
    movq 8(%rbp), %rbx
    movq %rbp, %rdi
    call once_14oncezu45_alloc_2f2
    movq 72(%rsp), %rbp
.Lonce_once_16oncezu45_lincore_3b12_42:
    movq $1, %rax
    movq %rax, 72(%rsp)
    movq 72(%rsp), %rax
    testq %rax, %rax
    je .Lonce_once_16oncezu45_lincore_3b12_32
    movq %r14, 0(%rsp)
    movq %r13, %r14
    movq 0(%rsp), %r13
    jmp .Lonce_once_16oncezu45_lincore_3b12_31
