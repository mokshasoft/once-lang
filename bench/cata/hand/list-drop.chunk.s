# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-drop, chunked: owned walks to the last chunk and splices the list away; borrowed sums it (consuming).
.include "chunk-common.s"
run:
.ifdef OWNED
    call freeC
    xorl %eax, %eax
    ret
.else
    jmp sumL
.endif
