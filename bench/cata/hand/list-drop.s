# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# list-drop (baseline): owned frees the list; borrowed sums it (consuming).
.include "list-common.s"
run:
.ifdef OWNED
    call freeL
    xorl %eax, %eax
    ret
.else
    jmp sumL
.endif
