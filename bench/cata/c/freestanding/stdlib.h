/* SPDX-License-Identifier: AGPL-3.0-or-later
 * Copyright (C) 2025-2026 Jonas Claesson
 *
 * bench/cata/c/freestanding/stdlib.h — what pool.h needs of <stdlib.h>, for the C rows built
 * without a C library (x86_32 and riscv64: the host has no 32-bit or riscv64 static libc).
 * Used by hand/run-arch.sh with -I before the system headers; start-<arch>.s gives _start
 * (exit with main's value) and abort (exit 134, as Once's once_exhausted). */
void abort(void) __attribute__((noreturn));
