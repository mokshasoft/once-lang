#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""reached.py SRC ROOT: the MAlonzo modules under SRC that the module ROOT imports, directly or not, one a line."""
import os, re, sys

src, root = sys.argv[1:3]
if not os.path.exists(os.path.join(src, root.replace(".", "/") + ".hs")):
    sys.exit(f"reached: no module {root} under {src}")
seen, todo = {root}, [root]
while todo:
    path = os.path.join(src, todo.pop().replace(".", "/") + ".hs")
    with open(path, encoding="utf-8") as f:
        for m in re.findall(r"^import (?:qualified )?(MAlonzo\.Code\.[\w.']+)", f.read(), re.M):
            if m not in seen and os.path.exists(os.path.join(src, m.replace(".", "/") + ".hs")):
                seen.add(m)
                todo.append(m)
print("\n".join(seen))
