#!/usr/bin/env python3
"""codegen-freeze-scan.py WORK/b — the record lines of codegen-freeze.sh (plan 0.164).

WORK/b/PROGRAM/TARGET/SETTING/ holds one build (--save-temps -o prog): its .s files,
prog.o, and rc. One line per build:

  PROGRAM TARGET SETTING SHA256|NOBUILD ASM-INSTRS TEXT-BYTES RC

SHA256 is over the .s files (name, then content, sorted by name); NOBUILD when there
is none. ASM-INSTRS counts the .s lines that are instructions (not blank, a label, a
directive or a comment). TEXT-BYTES is the .text size of the object files assembled
from those .s files (prog.o; prog.pN.o for an image), `-` when one is absent.
RC is the compiler's exit status (124: the 60 s cap).
"""
import hashlib, os, struct, sys


def text_size(path):
    try:
        d = open(path, 'rb').read()
    except OSError:
        return '-'
    if d[:4] != b'\x7fELF':
        return '-'
    b64, e = d[4] == 2, '<' if d[5] == 1 else '>'
    if b64:
        shoff, = struct.unpack_from(e + 'Q', d, 0x28)
        shentsize, shnum, shstrndx = struct.unpack_from(e + 'HHH', d, 0x3A)
    else:
        shoff, = struct.unpack_from(e + 'I', d, 0x20)
        shentsize, shnum, shstrndx = struct.unpack_from(e + 'HHH', d, 0x2E)

    def sec(i):
        o = shoff + i * shentsize
        name, = struct.unpack_from(e + 'I', d, o)
        if b64:
            size, = struct.unpack_from(e + 'Q', d, o + 0x20)
            off, = struct.unpack_from(e + 'Q', d, o + 0x18)
        else:
            off, size = struct.unpack_from(e + 'II', d, o + 0x10)
        return name, off, size

    _, stroff, _ = sec(shstrndx)
    total, found = 0, False
    for i in range(shnum):
        name, _, size = sec(i)
        n = d[stroff + name:d.index(b'\0', stroff + name)]
        if n == b'.text' or n.startswith(b'.text.'):
            total += size
            found = True
    return str(total) if found else '-'


def instrs(text):
    n = 0
    for line in text.splitlines():
        s = line.split('#', 1)[0].strip()
        if not s or s.startswith('.') or s.startswith('//') or s.startswith(';'):
            continue
        if s.endswith(':'):
            continue
        if ':' in s and ' ' not in s.split(':', 1)[0]:
            s = s.split(':', 1)[1].strip()   # "label: instr"
            if not s:
                continue
        n += 1
    return n


def main(top):
    for prog in sorted(os.listdir(top)):
        for arch in sorted(os.listdir(os.path.join(top, prog))):
            for setting in sorted(os.listdir(os.path.join(top, prog, arch))):
                d = os.path.join(top, prog, arch, setting)
                try:
                    rc = open(os.path.join(d, 'rc')).read().strip()
                except OSError:
                    rc = 'NA'
                ss = sorted(f for f in os.listdir(d) if f.endswith('.s'))
                if not ss:
                    print(prog, arch, setting, 'NOBUILD', '-', '-', rc)
                    continue
                h, n = hashlib.sha256(), 0
                for f in ss:
                    b = open(os.path.join(d, f), 'rb').read()
                    h.update(f.encode() + b'\0' + b + b'\0')
                    n += instrs(b.decode('utf-8', 'replace'))
                sizes = [text_size(os.path.join(d, f[:-2] + '.o')) for f in ss]
                text = '-' if '-' in sizes else str(sum(int(x) for x in sizes))
                print(prog, arch, setting, h.hexdigest(), n, text, rc)


if __name__ == '__main__':
    main(sys.argv[1])
