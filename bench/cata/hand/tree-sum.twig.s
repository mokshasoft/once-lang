# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-sum, twigs.
.include "twig-common.s"
run:
.ifdef OWNED
    jmp sumT
.else
    movq %rdi, %rbx
    call sumB
    BTAIL
.endif
