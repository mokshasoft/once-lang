# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-sum, chunked: chunk by chunk, a full chunk unrolled.
.include "chunk-common.s"
run:
.ifdef OWNED
    jmp sumL
.else
    movq %rdi, %rbx
    call sumB
    BTAIL
.endif
