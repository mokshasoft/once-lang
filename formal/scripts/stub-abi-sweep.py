#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
"""stub-abi-sweep.py — plan 0.111 S2.6 (D770): the stubs against the convention.

Every external SigOp is a stub in `Strata/Interpretations/<Group>/<File>.<arch>`, or a Host's own in
`Strata/Hosts/<Host>/Interpretations/…` (plan 0.140; the sweep runs once per Host)
(renamed to `once_<path>` by objcopy, so the stub IS the callee); its helpers
live in `Strata/Hosts/<Platform>/Host.<arch>`. `Once.Spec.ABI` (D768) and the
target conventions (`Once.Target.<arch>.ABI`) state what a callee owes; this
sweep checks, for every file of every arch, what can be read off the code:

  assemble   every file assembles with the plain assembler `CLI.hs` runs
             (x86_64 `as --64`, x86_32 `as --32`, riscv64 `riscv64-…-as`);
  stack      the deepest the stack goes below the pre-call stack pointer,
             helpers included (a walk of the control-flow graph, calls charged
             with the callee's depth), less what the call itself writes (the
             convention's `call-words`: x86's return address), is within the
             stub's declared words: a line `#once stack <name> <words>` in its
             file (plan 0.111 W3, D798; the CLI reads it, the room checks run
             at it). `--write-stack` writes the measured words where a line is
             missing or below them (never lowering one);
  preserved  every callee-saved register the code writes is saved to and
             restored from the stack (x86_64 rbx rbp r12-r15; x86_32 ebx esi
             edi ebp; riscv64 s0-s11), and riscv64's gp and tp, which the CPU
             model lacks, are never written;
  reads      the caller-saved registers a signature stub reads before writing
             them are the convention's argument and destination (D2, D4).

Reported, not gated (no static check decides it): the stores whose base is not
the stack pointer (a block answer's `dst`, a heap stub's own memory, a Host's
state), for review against "no Owned memory outside the windows" (design §2.6).

Usage: formal/scripts/stub-abi-sweep.py [--arch A ...] [--verbose] [--write-stack]
Exit 0 iff every gated check holds on every arch.
"""

import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
STRATA = os.path.join(ROOT, 'Strata')
STACK_LINE = re.compile(r'^\s*#once\s+stack\s+([A-Za-z_][A-Za-z0-9_]*)\s+(\d+)\s*$')

ARCHS = {
    'x86_64': dict(
        as_cmd=['as', '--64'], objdump='objdump', nm='nm', word=8, ret_words=1,
        sp='rsp', arg='rdi', dst='rsi', ret='rax',
        preserved={'rbx', 'rbp', 'r12', 'r13', 'r14', 'r15'}, forbidden=set(),
        caller_saved={'rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11'}),
    'x86_32': dict(
        as_cmd=['as', '--32'], objdump='objdump', nm='nm', word=4, ret_words=1,
        sp='esp', arg='ecx', dst='edx', ret='eax',
        preserved={'ebx', 'esi', 'edi', 'ebp'}, forbidden=set(),
        caller_saved={'eax', 'ecx', 'edx'}),
    'riscv64': dict(
        as_cmd=['riscv64-unknown-linux-gnu-as'], objdump='riscv64-unknown-linux-gnu-objdump',
        nm='riscv64-unknown-linux-gnu-nm', word=8, ret_words=0,
        sp='sp', arg='a0', dst='a1', ret='a0',
        preserved={'s%d' % i for i in range(12)}, forbidden={'gp', 'tp'},
        caller_saved={'a%d' % i for i in range(8)} | {'t%d' % i for i in range(7)} | {'ra'}),
}

# ---------------------------------------------------------------- registers
X86_ALIAS = {}
for b in ['ax', 'bx', 'cx', 'dx', 'si', 'di', 'bp', 'sp']:
    for n in ('r' + b, 'e' + b, b):
        X86_ALIAS[n] = b
X86_ALIAS.update({'al': 'ax', 'ah': 'ax', 'bl': 'bx', 'bh': 'bx', 'cl': 'cx', 'ch': 'cx',
                  'dl': 'dx', 'dh': 'dx', 'sil': 'si', 'dil': 'di', 'bpl': 'bp', 'spl': 'sp'})
for i in range(8, 16):
    for s in ('', 'd', 'w', 'b'):
        X86_ALIAS['r%d%s' % (i, s)] = 'r%d' % i


def x86_norm(r, arch):
    base = X86_ALIAS.get(r)
    if base is None:
        return r
    if base.startswith('r'):
        return base
    return ('r' if arch == 'x86_64' else 'e') + base


RV_ALIAS = {'fp': 's0', 'x0': 'zero', 'x1': 'ra', 'x2': 'sp', 'x3': 'gp', 'x4': 'tp'}


def rv_norm(r):
    return RV_ALIAS.get(r, r)


# ---------------------------------------------------------------- objects
def assemble(arch, src, out):
    cfg = ARCHS[arch]
    p = subprocess.run(cfg['as_cmd'] + [src, '-o', out], capture_output=True, text=True)
    return p.returncode, (p.stderr or '').strip()


def symbols_of(arch, obj):
    """(globals, every text symbol with its address, local ones included)"""
    out = subprocess.run([ARCHS[arch]['nm'], obj], capture_output=True, text=True).stdout
    g = set()
    addrs = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[1] in ('T', 't'):
            addrs[parts[2]] = int(parts[0], 16)
            if parts[1] == 'T':
                g.add(parts[2])
    return g, addrs


def disassemble(arch, obj):
    """(heads, code): every symbol objdump heads with its address, and every
    instruction (addr, op, args, target_symbol, target_addr) in address order"""
    cmd = [ARCHS[arch]['objdump'], '-dr', '--no-show-raw-insn']
    if arch.startswith('x86'):
        cmd += ['-M', 'suffix']
    out = subprocess.run(cmd + [obj], capture_output=True, text=True).stdout
    heads = {}
    code = []
    for line in out.splitlines():
        m = re.match(r'^([0-9a-f]+) <(.+)>:', line)
        if m:
            heads[m.group(2)] = int(m.group(1), 16)
            continue
        mr = re.match(r'^\s+[0-9a-f]+: (R_\S+)\s+([^\s+-]+)', line)
        if mr:
            # an unresolved target (another object's symbol): the call or jump
            # names it; riscv64's `call` is `auipc ra` (the relocation) + `jalr ra`
            if code and ('CALL' in mr.group(1) or 'PLT' in mr.group(1) or 'PC32' in mr.group(1)):
                a, op, rest, _t, _ta = code[-1]
                code[-1] = (a, op, rest, mr.group(2), None)
            continue
        m = re.match(r'^\s+([0-9a-f]+):\s+(\S+)\s*(.*)$', line)
        if m and heads:
            rest = m.group(3).split('#')[0].strip()
            tsym = taddr = None
            mt = re.search(r'([0-9a-f]+) <([^>+]+)(\+0x[0-9a-f]+)?>', rest)
            if mt:
                taddr = int(mt.group(1), 16)
                tsym = mt.group(2)
                rest = rest[:mt.start()].strip().rstrip(',')
            code.append((int(m.group(1), 16), m.group(2), rest, tsym, taddr))
    code.sort()
    if arch == 'riscv64':
        for i in range(len(code) - 1):
            a, op, rest, tsym, _ta = code[i]
            b, op2, rest2, _t2, _ta2 = code[i + 1]
            if op == 'auipc' and tsym and op2 == 'jalr':
                code[i] = (a, op, rest, None, None)
                code[i + 1] = (b, op2, rest2, tsym, None)
    return heads, code


# ---------------------------------------------------------------- one object
class Obj:
    def __init__(self, arch, path, src):
        self.arch = arch
        self.path = path
        self.src = src
        self.glob, local = symbols_of(arch, path)
        self.addr_of, self.code = disassemble(arch, path)
        for n, a in local.items():
            self.addr_of.setdefault(n, a)
        self.index = {a: i for i, (a, *_r) in enumerate(self.code)}


# ---------------------------------------------------------------- x86 effects
def x86_ops(args):
    return [o.strip() for o in re.split(r',(?![^(]*\))', args)] if args else []


def x86_regs(s, arch):
    return [x86_norm(r, arch) for r in re.findall(r'%([a-z0-9]+)', s)]


def x86_effect(arch, op, args, cfg):
    """(sp delta in words or None for unknown, written regs, read regs, store?)"""
    w = cfg['word']
    sp = cfg['sp']
    ops = x86_ops(args)
    reads, writes = [], []
    store = None
    if op.startswith('pusha'):
        return 8, [], [], None
    if op.startswith('popa'):
        return -8, list(cfg['preserved']) + list(cfg['caller_saved']), [], None
    if op.startswith('pushf'):
        return 1, [], [], None
    if op.startswith('popf'):
        return -1, [], [], None
    # the assembler's alignment padding: a register's own address, loaded into it
    if op.startswith('lea') and re.match(r'^(?:%cs:)?(?:0x0)?\(%(\w+)(?:,%[er]iz,1)?\),%\1$', args.replace(' ', '')):
        return 0, [], [], None
    if op.startswith('push'):
        return 1, [], x86_regs(args, arch), None
    if op.startswith('pop'):
        return -1, x86_regs(args, arch), [], None
    # the kernel's inputs are the platform's convention (Linux: the number in
    # rax/eax; seL4: in rdx), set by the stub itself: not a read of the caller's
    if op.startswith('syscall'):
        return 0, ['rax', 'rcx', 'r11'], [], None
    if op.startswith('int'):
        return 0, ['eax'], [], None
    if op.startswith(('cmp', 'test', 'bt', 'nop', 'ud2', 'hlt', 'j', 'ret', 'call', 'lfence', 'mfence', 'sfence', 'cpuid', 'rdtsc')):
        rs = [r for o in ops for r in x86_regs(o, arch)]
        wr = ['rax', 'rdx'] if op.startswith('rdtsc') else []
        if op.startswith('cpuid'):
            wr = [x86_norm(r, arch) for r in ('eax', 'ebx', 'ecx', 'edx')]
        return 0, wr, rs, None
    if op.startswith(('cqto', 'cqo', 'cltd', 'cdq', 'cltq', 'cwtl')):
        a = x86_norm('eax', arch)
        return 0, [x86_norm('edx', arch)] if not op.startswith(('cltq', 'cwtl')) else [a], [a], None
    if op.startswith(('mul', 'div', 'idiv')) or (op.startswith('imul') and len(ops) == 1):
        a, d = x86_norm('eax', arch), x86_norm('edx', arch)
        return 0, [a, d], [a, d] + x86_regs(args, arch), None
    if op.startswith('xchg'):
        rs = x86_regs(args, arch)
        return 0, rs, rs, None
    if not ops:
        return 0, [], [], None
    dst = ops[-1]
    srcs = ops[:-1]
    for s in srcs:
        reads += x86_regs(s, arch)
    if '(' in dst:
        reads += x86_regs(dst, arch)
        base = re.search(r'\(%([a-z0-9]+)', dst)
        store = (x86_norm(base.group(1), arch) if base else 'abs') + ':' + dst
        if op.startswith(('cmp', 'test')):
            store = None
        return 0, [], reads, store
    if dst.startswith('%'):
        d = x86_norm(dst[1:], arch)
        # a zeroing idiom reads nothing
        if op.startswith(('xor', 'sub')) and len(srcs) == 1 and srcs[0] == dst:
            reads = []
        elif not op.startswith(('mov', 'lea', 'set', 'pop', 'cvt')):
            reads.append(d)
        if d == sp:
            m = re.match(r'^\$(-?0x[0-9a-f]+|-?\d+)$', srcs[0]) if srcs else None
            if m and op.startswith('sub'):
                return int(m.group(1), 0) // w, [], reads, None
            if m and op.startswith('add'):
                return -(int(m.group(1), 0) // w), [], reads, None
            ml = re.match(r'^(-?0x[0-9a-f]+|-?\d+)?\(%[re]?sp\)$', srcs[0]) if srcs and op.startswith('lea') else None
            if ml:
                return -(int(ml.group(1) or '0', 0) // w), [], reads, None
            if op.startswith('and'):
                return ('align', 16 // w - 1), [], reads, None
            return None, [], reads, None
        return 0, [d], reads, None
    return 0, [], reads, None


# ---------------------------------------------------------------- riscv effects
RV_STORE = ('sd', 'sw', 'sh', 'sb', 'fsd', 'fsw', 'c.sd', 'c.sw')
RV_NOWRITE = ('beq', 'bne', 'blt', 'bge', 'bltu', 'bgeu', 'beqz', 'bnez', 'blez', 'bgez', 'bltz', 'bgtz',
              'bgt', 'ble', 'bgtu', 'bleu', 'j', 'jr', 'ret', 'nop', 'fence', 'ebreak', 'unimp')


def rv_regs(s):
    return [rv_norm(r) for r in re.findall(r'\b(zero|ra|sp|gp|tp|fp|s\d+|a\d|t\d|x\d+)\b', s)]


def rv_effect(op, args, cfg):
    ops = [o.strip() for o in args.split(',')] if args else []
    if op == 'ecall':
        return 0, ['a0'], ['a7', 'a0'], None
    if op in RV_STORE:
        base = re.search(r'\((\w+)\)', ops[-1]) if ops else None
        b = rv_norm(base.group(1)) if base else '?'
        return 0, [], rv_regs(args), (None if b == 'sp' else b + ':' + args)
    if op in RV_NOWRITE:
        return 0, [], rv_regs(args), None
    if op in ('call', 'tail', 'jal') and len(rv_regs(args)) <= 1:
        return 0, ['ra'], [], None
    if op == 'jalr':
        rs = rv_regs(args)
        return 0, ['ra'], rs[-1:], None
    rs = rv_regs(args)
    if not rs:
        return 0, [], [], None
    d, srcs = rs[0], rs[1:]
    if d == 'sp':
        if op in ('addi', 'c.addi', 'c.addi16sp') and srcs == ['sp']:
            imm = int(ops[-1], 0)
            return -(imm // cfg['word']), [], ['sp'], None
        return None, [], srcs, None
    return 0, [d], srcs, None


# ---------------------------------------------------------------- the walk
def is_cond_jump(arch, op):
    if arch.startswith('x86'):
        return op.startswith('j') and not op.startswith('jmp')
    return op.startswith('b')


def is_jump(arch, op):
    if arch.startswith('x86'):
        return op.startswith('jmp')
    return op in ('j', 'c.j', 'tail')


def is_ret(arch, op, args):
    if arch.startswith('x86'):
        return op.startswith('ret')
    return op == 'ret' or (op in ('jr', 'c.jr') and rv_norm(args.strip()) == 'ra')


def is_call(arch, op, args):
    if arch.startswith('x86'):
        return op.startswith('call')
    return op in ('call', 'jal', 'jalr') and 'ra' in (rv_regs(args) or ['ra'])


class World:
    """every object of one arch: symbol → (object, entry address)"""

    def __init__(self, arch, objs):
        self.arch = arch
        self.cfg = ARCHS[arch]
        self.objs = objs
        self.where = {}
        for o in objs:
            for n in o.glob:
                if n in o.addr_of:
                    self.where[n] = (o, o.addr_of[n])
        self.depth_memo = {}

    def effect(self, op, args):
        if self.arch.startswith('x86'):
            return x86_effect(self.arch, op, args, self.cfg)
        return rv_effect(op, args, self.cfg)

    def depth(self, name, stack=()):
        """words below the pre-call sp: return address, frame, callees"""
        if name not in self.where:
            return None
        o, entry = self.where[name]
        return self.depth_at(o, entry, stack)

    def callee(self, o, tsym, taddr, stack):
        if taddr is None:
            if tsym in self.where:
                return self.depth(tsym, stack)
            if tsym in o.addr_of:   # a local label of this object (riscv64 `.L…`)
                return self.depth_at(o, o.addr_of[tsym], stack)
            return None
        return self.depth_at(o, taddr, stack)

    def sp_copy(self, op, args):
        """`mov sp → r` / `mov r → sp`: ('save', r) or ('load', r)"""
        if self.arch.startswith('x86'):
            if op.startswith('mov'):
                ops = x86_ops(args)
                if len(ops) == 2 and ops[0].startswith('%') and ops[1].startswith('%'):
                    src, dst = x86_norm(ops[0][1:], self.arch), x86_norm(ops[1][1:], self.arch)
                    if src == self.cfg['sp']:
                        return ('save', dst)
                    if dst == self.cfg['sp']:
                        return ('load', src)
        elif op == 'mv':
            rs = rv_regs(args)
            if len(rs) == 2 and rs[1] == 'sp':
                return ('save', rs[0])
            if len(rs) == 2 and rs[0] == 'sp':
                return ('load', rs[1])
        return None

    def depth_at(self, o, entry, stack=()):
        key = (o.path, entry)
        if key in self.depth_memo:
            return self.depth_memo[key]
        if key in stack or entry not in o.index:
            return None
        stack = stack + (key,)
        start = self.cfg['ret_words']
        best = start
        seen = {}
        work = [(o.index[entry], start, {})]
        unknown = False
        while work:
            i, d, saved = work.pop()
            while i < len(o.code):
                if seen.get(i, -1) >= d:
                    break
                seen[i] = d
                addr, op, args, tsym, taddr = o.code[i]
                if is_ret(self.arch, op, args):
                    break
                if is_call(self.arch, op, args):
                    cd = self.callee(o, tsym, taddr, stack)
                    if cd is None:
                        unknown = True
                    else:
                        best = max(best, d + cd)
                    i += 1
                    continue
                if is_jump(self.arch, op):
                    if taddr is None:
                        # another object's symbol: a tail call
                        cd = self.depth(tsym, stack) if tsym else None
                        if cd is None:
                            unknown = True
                        else:
                            best = max(best, d - self.cfg['ret_words'] + cd)
                        break
                    if tsym in self.where and self.where[tsym] == (o, taddr) and taddr != entry:
                        cd = self.depth_at(o, taddr, stack)   # a tail call
                        if cd is None:
                            unknown = True
                        else:
                            best = max(best, d - self.cfg['ret_words'] + cd)
                        break
                    i = o.index.get(taddr, len(o.code))
                    continue
                if is_cond_jump(self.arch, op) and taddr is not None:
                    work.append((o.index.get(taddr, len(o.code)), d, dict(saved)))
                cp = self.sp_copy(op, args)
                if cp and cp[0] == 'save':
                    saved[cp[1]] = d
                    i += 1
                    continue
                if cp and cp[0] == 'load':
                    if cp[1] not in saved:
                        unknown = True
                        break
                    d = saved[cp[1]]
                    i += 1
                    continue
                delta, wr, _rd, _st = self.effect(op, args)
                for r in wr:
                    saved.pop(r, None)
                if delta is None:
                    unknown = True
                    break
                d += delta[1] if isinstance(delta, tuple) else delta
                best = max(best, d)
                i += 1
        res = None if unknown else best
        self.depth_memo[key] = res
        return res

    def body(self, name):
        o, entry = self.where[name]
        i = o.index[entry]
        out = []
        while i < len(o.code):
            a = o.code[i][0]
            if i != o.index[entry] and any(a == o.addr_of[g] for g in o.glob if g in o.addr_of):
                break
            out.append(o.code[i])
            i += 1
        return out


def preserved_check(world, name):
    cfg = world.cfg
    ins = world.body(name)
    written, saved, restored = set(), set(), set()
    for _a, op, args, _t, _ta in ins:
        _d, wr, rd, _st = world.effect(op, args)
        if world.arch.startswith('x86'):
            if op.startswith('pusha'):
                saved |= cfg['preserved']
            elif op.startswith('popa'):
                restored |= cfg['preserved']
                continue
            elif op.startswith('push'):
                saved |= set(x86_regs(args, world.arch))
            elif op.startswith('pop'):
                restored |= set(x86_regs(args, world.arch))
                continue
            elif op.startswith('mov') and '(' in args and re.search(r'\(%[re]sp\)', args.split(',')[-1]):
                saved |= set(x86_regs(args.split(',')[0], world.arch))
            elif op.startswith('mov') and re.search(r'\(%[re]sp\)', args.split(',')[0]):
                restored |= set(wr)
                continue
        else:
            if op in RV_STORE and args.endswith('(sp)'):
                saved.add(rv_norm(args.split(',')[0].strip()))
            if op in ('ld', 'lw') and args.endswith('(sp)'):
                restored.add(rv_norm(args.split(',')[0].strip()))
                continue
        written |= set(wr)
    if not any(is_ret(world.arch, op, args) or is_jump(world.arch, op) for _a, op, args, _t, _ta in ins):
        return []   # it never returns (a Void answer halts): nothing to keep
    bad = sorted(r for r in written & cfg['preserved'] if not (r in saved and r in restored))
    bad += sorted(r for r in written & cfg['forbidden'])
    return bad


def reads_check(world, name):
    """caller-saved registers read on the straight path from entry before written"""
    cfg = world.cfg
    written, first = set(), []
    for _a, op, args, _t, _ta in world.body(name):
        _d, wr, rd, _st = world.effect(op, args)
        if world.arch.startswith('x86') and op.startswith('push'):
            rd = []   # a save reads to keep, not to use
        if not world.arch.startswith('x86') and op in RV_STORE and args.endswith('(sp)'):
            rd = []
        for r in rd:
            if r in cfg['caller_saved'] and r not in written and r not in first:
                first.append(r)
        written |= set(wr)
        if is_call(world.arch, op, args):
            written |= cfg['caller_saved']   # a helper's answer, or clobbered
        if is_ret(world.arch, op, args) or is_jump(world.arch, op):
            break
    return [r for r in first if r not in (cfg['arg'], cfg['dst'], 'ra')]


def stores(world, name):
    out = []
    for _a, op, args, _t, _ta in world.body(name):
        st = world.effect(op, args)[3]
        if st:
            out.append(st)
    return out


# a stub the sweep cannot bound, with the reason it is not a failure
KNOWN = {
    ('x86_64', 'thread_detach'): 'Linux/Thread is unimportable (thread_detach : Act Eff …, plan 0.111 S2.5 '
                                 'finding); thread_spawn switches to the child stack',
}


def signatures(once_file):
    if not os.path.exists(once_file):
        return set()
    names = set()
    for line in open(once_file):
        m = re.match(r'^\s*signature\s+([A-Za-z_][A-Za-z0-9_]*)\s*:', line)
        if m:
            names.add(m.group(1))
    return names


def stack_lines(src):
    """the file's declared words, by name (`#once stack <name> <words>`)"""
    out = {}
    for line in open(src):
        m = STACK_LINE.match(line)
        if m:
            out.setdefault(m.group(1), int(m.group(2)))
    return out


def write_stack(src, name, words):
    """set the name's line to `words`: replace a lower one, else insert it above the stub
    (before its `.global`/`.globl`, else its label)"""
    lines = open(src).read().split('\n')
    for i, line in enumerate(lines):
        m = STACK_LINE.match(line)
        if m and m.group(1) == name:
            lines[i] = '#once stack %s %d' % (name, words)
            open(src, 'w').write('\n'.join(lines))
            return
    at = None
    for i, line in enumerate(lines):
        if re.match(r'^\s*\.glob(a)?l\s+%s\s*$' % re.escape(name), line):
            at = i
            break
    if at is None:
        for i, line in enumerate(lines):
            if re.match(r'^%s:' % re.escape(name), line):
                at = i
                break
    if at is None:   # a macro's invocation defines it (the seL4 stubs' `SEL4_INVOCATION name, …`)
        for i, line in enumerate(lines):
            if not line.lstrip().startswith('#') and re.search(r'(?<![\w.])%s(?![\w])' % re.escape(name), line):
                at = i
                break
    if at is None:
        raise SystemExit('write-stack: no label for %s in %s' % (name, src))
    lines.insert(at, '#once stack %s %d' % (name, words))
    open(src, 'w').write('\n'.join(lines))


HOSTS = os.path.join(STRATA, 'Hosts')


def hosts_of(arch):
    """the Hosts that exist for this arch (`Linux`, `SeL4`, `Bare/Virt`, …)"""
    return sorted(os.path.relpath(d, HOSTS) for d, _, fs in os.walk(HOSTS) if 'Host.' + arch in fs)


def files_under(d, arch):
    return sorted(os.path.join(r, f) for r, _, fs in os.walk(d) for f in fs if f.endswith('.' + arch))


def host_files(host, arch):
    """the code an image for this Host can link, as `CLI.implFileFor` picks it (plan 0.140 §3.3): an
    Interpretation of another Host is left out, and the Host's own code replaces the portable one"""
    own = os.path.join(HOSTS, host)
    envs = {h.split('/')[0] for h in os.listdir(HOSTS)}
    out = []
    for f in files_under(os.path.join(STRATA, 'Interpretations'), arch):
        rel = os.path.relpath(f, STRATA)
        env = rel.split('/')[1]
        if env in envs and env != host.split('/')[0]:
            continue
        if not os.path.exists(os.path.join(own, rel)):
            out.append(f)
    return out + files_under(own, arch)


def signature_file(src):
    """the `.once` file a stub's operations are declared in"""
    return os.path.join(STRATA, src[src.index('/Interpretations/') + 1:].rsplit('.', 1)[0] + '.once')


def sweep(arch, host, tmp, verbose, write=False):
    files = host_files(host, arch)
    fails = []
    objs = []
    for src in files:
        rel = os.path.relpath(src, ROOT)
        out = os.path.join(tmp, rel.replace('/', '_') + '.o')
        rc, err = assemble(arch, src, out)
        if rc != 0:
            fails.append('assemble %s: %s' % (rel, err.splitlines()[0] if err else rc))
            continue
        objs.append(Obj(arch, out, src))
    world = World(arch, objs)
    rows = []
    for o in objs:
        if '/Interpretations/' not in o.src:
            continue
        sigs = signatures(signature_file(o.src))
        declared = stack_lines(o.src)
        for name in sorted(sigs):
            if name not in world.where:
                rows.append((os.path.relpath(o.src, ROOT), name, 'absent', '', '', ''))
                continue
            d = world.depth(name)
            bad = preserved_check(world, name)
            rd = reads_check(world, name)
            st = stores(world, name)
            rows.append((os.path.relpath(o.src, ROOT), name, d, bad, rd, st))
            if d is None and (arch, name) in KNOWN:
                print('  note: %s %s not bounded: %s' % (arch, name, KNOWN[(arch, name)]))
            elif d is None:
                fails.append('window %s %s: depth not determined' % (arch, name))
            elif world.where[name][0] is o:
                need = d - world.cfg['ret_words']
                if declared.get(name, -1) < need:
                    if write:
                        write_stack(o.src, name, need)
                        print('  wrote: %s #once stack %s %d' % (os.path.relpath(o.src, ROOT), name, need))
                    elif name not in declared:
                        fails.append('stack %s %s: no `#once stack` line in %s (measured %d)' % (arch, name, os.path.relpath(o.src, ROOT), need))
                    else:
                        fails.append('stack %s %s: declares %d words, measured %d' % (arch, name, declared[name], need))
            if bad:
                fails.append('preserved %s %s: writes %s without save/restore' % (arch, name, ','.join(bad)))
            if rd:
                fails.append('reads %s %s: reads %s before writing (not arg/dst)' % (arch, name, ','.join(rd)))
    # the Hosts' helpers keep the preserved set too (a stub's window includes them)
    for o in objs:
        if '/Interpretations/' in o.src:
            continue
        for name in sorted(o.glob):
            if name in world.where and world.where[name][0] is o:
                bad = preserved_check(world, name)
                if bad and verbose:
                    print('  note: host %s %s writes %s (entry/runtime code, not a callee)' % (arch, name, ','.join(bad)))
    print('== %s, Host %s: %d files assembled, %d signature stubs' % (arch, host, len(objs), sum(1 for r in rows if r[2] != 'absent')))
    for f, n, d, bad, rd, st in rows:
        if verbose or d is None or d == 'absent' or bad or rd:
            print('  %-44s %-22s depth=%s preserved-bad=%s reads=%s stores=%s'
                  % (f, n, d, bad or '-', rd or '-', ('%d' % len(st)) if isinstance(st, list) else st))
    deep = max((r[2] for r in rows if isinstance(r[2], int)), default=0)
    print('  deepest stub: %d words below the pre-call stack pointer' % deep)
    absent = [r[1] for r in rows if r[2] == 'absent']
    if absent:
        print('  declared without assembly on %s (link fails if used): %s' % (arch, ' '.join(absent)))
    return fails


def main():
    archs = []
    verbose = False
    write = False
    args = sys.argv[1:]
    while args:
        a = args.pop(0)
        if a == '--arch':
            archs.append(args.pop(0))
        elif a == '--verbose':
            verbose = True
        elif a == '--write-stack':
            write = True
        else:
            print(__doc__)
            return 2
    archs = archs or list(ARCHS)
    fails = []
    with tempfile.TemporaryDirectory(prefix='stub-abi-sweep-') as tmp:
        for arch in archs:
            for host in hosts_of(arch):
                fails += sweep(arch, host, tmp, verbose, write)
    for f in fails:
        print('FAIL ' + f)
    print('stub-abi-sweep: %s' % ('OK' if not fails else '%d failure(s)' % len(fails)))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
