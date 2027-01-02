# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
# tree-drop (baseline): owned frees the tree; borrowed sums it (consuming).
.include "tree-common.s"
run:
.ifdef OWNED
    call freeT
    xorl %eax, %eax
    ret
.else
    jmp sumT
.endif
