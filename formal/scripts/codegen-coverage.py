#!/usr/bin/env python3
"""codegen-coverage.py ONCE CORPUS.tsv [RECORD] — what the codegen corpus exercises (plan 0.164 step 1).

CORPUS.tsv is `codegen-freeze.sh --list SRCDIR` (KEY, extra flags or -, files). RECORD, when given, is
a codegen-freeze record (`codegen.sha256`, or `--build` output over every setting).

Read from the compiler's own output, per program:
  IR        `once elaborate` and `once optimize`: every CCC IR constructor (Once.IR.Show)
  core      `once build --vcode --dump-core` (x86_64): the linear core's constructors, before and
            after CoreOpt (LinCore.Core.Show), and each owned fold classified as the vcode path
            lowers it: the sum-fold arm (`CoreOpt.Rewrite.sumFold?`: an Int list, Int carrier,
            a constant at nil, `+` at cons; `Lower.sumFoldFun`) or the generic block (`lowBlock`);
            lent folds (`bcata`) are always the generic block
  sigops    the SigOp names in the optimized IR, grouped by kind
  static    `once stats`: programs that allocate (heap-sites > 0)
  settings  from RECORD: for each flag, the programs whose .s changes when only that flag changes
Prints a report; constructs no program reaches are listed as gaps.
"""
import collections, os, re, subprocess, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
STRATA = os.path.join(ROOT, 'Strata')

IR_CONSTRUCTS = [
    ('id', r'\bid\b'), ('compose', r' \. '), ('pair', r'<'), ('fst', r'\bfst\b'), ('snd', r'\bsnd\b'),
    ('inl', r'\binl\b'), ('inr', r'\binr\b'), ('case', r'\['), ('terminal', r'\bterminal\b'),
    ('initial', r'\binitial\b'), ('curry', r'\bcurry\('), ('apply', r'\bapply\b'), ('In', r'\bIn\b'),
    ('out-mu', r'\bout-mu\b'), ('cata', r'\bcata\('), ('Out', r'\bOut\b'), ('in-nu', r'\bin-nu\b'),
    ('ana', r'\bana\('), ('iter', r'\biter\('), ('const-int', r'(?<![\w.])-?\d+(?![\d.e\w])'),
    ('const-float', r'(?<![\w.])-?\d+e-\d+'), ('sigop', r'\bsigop '), ('call', r'\bcall '),
]

CORE_CONSTRUCTS = ['id', '∘', '⊗', 'ρ', 'ρ⁻', 'λu', 'λu⁻', 'assoc', 'assoc⁻', 'swap', 'dup', 'drop', 'inl',
                   'inr', 'case', 'zero', 'dist', 'In', 'Out', 'cata', 'bcata', 'clo', 'app', 'lend', 'blift',
                   'bfst', 'bsnd', 'bcaseE', 'bout', 'bcopy', 'bapp', 'lam', 'lamω', 'ev', 'bev', 'lamωᶜ',
                   'evω', 'unf', 'out', 'const', 'op', 'iter', 'many', 'once']


def run(args, cwd):
    try:
        p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=60)
        return p.returncode, p.stdout
    except subprocess.TimeoutExpired:
        return 124, ''


def ir_body(text):
    return '\n'.join(l for l in text.splitlines() if l.startswith('  = '))


def core_tokens(section):
    # constructors appear as "(name " or bare words between spaces/parens
    toks = re.findall(r'\(([^\s()<>\[\]]+)', section) + re.findall(r'(?<=[\s(])([^\s()<>\[\]]+)(?=[\s)])', section)
    return collections.Counter(t for t in toks if t in CORE_CONSTRUCTS)


def fold_kinds(section):
    kinds = []
    for m in re.finditer(r'\(cata (.*?) →(\S+) \[nil: (.*?) cons: (.*?)\] ', section):
        F, A, nil, cons = m.groups()
        intlist = F == '(+ 1 (* Int Id))'
        # CoreOpt.Rewrite.sumFold?: constOf nil, addOf cons (an add of exactly <v0,v1> or <v1,v0>)
        arm = (intlist and A == 'Int' and re.fullmatch(r'-?\d+', nil) is not None
               and re.fullmatch(r'\(\S+\{\+\} <(v0,v1|v1,v0)>\)', cons) is not None)
        kinds.append('owned fold: sum-fold arm' if arm else
                     'owned fold: generic (%s)' % ('Int list' if intlist else 'other functor'))
    kinds += ['lent fold (bcata): generic'] * len(re.findall(r'\(bcata ', section))
    return kinds


def sigop_kind(name):
    p = name.split('.')
    if p[0] == 'arith':
        return 'arith.' + p[1] if len(p) > 1 and p[1] != 'block' else 'arith.block'
    if p[0] == 'Interpretations' and len(p) > 2:
        return 'I.' + p[1] + '.' + p[2]
    return p[0]


def main():
    once, corpus = sys.argv[1], sys.argv[2]
    record = sys.argv[3] if len(sys.argv) > 3 else None
    progs = []
    for line in open(corpus):
        k, extra, files = line.rstrip('\n').split('\t')
        progs.append((k, extra, files.split()))
    work = os.environ.get('TMPDIR', '/tmp')
    ir_e, ir_o, core_b, core_a = collections.defaultdict(set), collections.defaultdict(set), \
        collections.defaultdict(set), collections.defaultdict(set)
    folds, sigops, sigkinds = collections.defaultdict(set), collections.defaultdict(set), collections.defaultdict(set)
    alloc, nocore = set(), []
    for k, extra, files in progs:
        for f in files:
            for cmd, acc in (('elaborate', ir_e), ('optimize', ir_o)):
                rc, out = run([once, cmd, f], ROOT)
                body = ir_body(out)
                for name, rx in IR_CONSTRUCTS:
                    if re.search(rx, body):
                        acc[name].add(k)
                if cmd == 'optimize':
                    for s in re.findall(r'\bsigop (\S+?)[ )>,\]]', body + ' '):
                        sigops[s].add(k)
                        sigkinds[sigop_kind(s)].add(k)
            rc, out = run([once, 'stats', f], ROOT)
            m = re.search(r'^heap-sites (\d+)', out, re.M)
            if m and int(m.group(1)) > 0:
                alloc.add(k)
        if extra != '-':
            continue  # the seL4 images: the IR above; the core dump is per single program
        base = os.path.join(work, 'cov-' + k)
        rc, _ = run([once, 'build', '--vcode', '--dump-core', '--target', 'x86_64', '--strata', STRATA,
                     files[0], '-o', base], work)
        try:
            text = open(base + '.core').read()
        except OSError:
            nocore.append(k)
            continue
        for p in [base + s for s in ('.core', '.s', '.o', '')] + \
                 [os.path.join(work, x) for x in os.listdir(work) if x.startswith('cov-' + k + '.')]:
            if os.path.isfile(p):
                os.remove(p)
        parts = text.split('-- after CoreOpt')
        for c, n in core_tokens(parts[0]).items():
            core_b[c].add(k)
        after = parts[1] if len(parts) > 1 else parts[0]
        for c, n in core_tokens(after).items():
            core_a[c].add(k)
        for kind in fold_kinds(after):
            folds[kind].add(k)

    def table(title, names, acc):
        print('## ' + title)
        gaps = []
        for n in names:
            ks = acc.get(n, set())
            if not ks:
                gaps.append(n)
            print('  %-16s %4d  %s' % (n, len(ks), ' '.join(sorted(ks)[:4]) + (' ...' if len(ks) > 4 else '')))
        print('  GAPS: ' + (', '.join(gaps) if gaps else 'none'))

    print('# codegen coverage over %d corpus programs' % len(progs))
    names = [n for n, _ in IR_CONSTRUCTS]
    table('IR constructs, as elaborated', names, ir_e)
    table('IR constructs, after the optimizer', names, ir_o)
    table('linear core, as bridged (--vcode --dump-core)', CORE_CONSTRUCTS, core_b)
    table('linear core, after CoreOpt', CORE_CONSTRUCTS, core_a)
    print('  (no core dump: %s)' % (' '.join(nocore) or 'none'))
    table('folds, by the vcode lowering they take', ['owned fold: sum-fold arm', 'owned fold: generic (Int list)',
          'owned fold: generic (other functor)', 'lent fold (bcata): generic'], folds)
    table('SigOp kinds (optimized IR)', sorted(sigkinds), sigkinds)
    print('## SigOps: %d distinct; %s' % (len(sigops), ' '.join(sorted(sigops))))
    print('## programs that allocate (once stats heap-sites > 0): %d of %d' % (len(alloc), len(progs)))
    if record:
        rec = collections.defaultdict(dict)
        for line in open(record):
            if line.startswith('#'):
                continue
            p, a, s, h = line.split()[:4]
            rec[(p, a)][s] = h
        print('## settings: programs (of %d) whose .s changes when only that flag changes, per target' % len(progs))
        flips = [('--vcode', lambda s: s.replace('slot.', 'vcode.', 1) if s.startswith('slot.') else None),
                 ('--alloc=pool', lambda s: s.replace('.slab', '.pool') if '.slab' in s else None),
                 ('--inline-alloc', lambda s: None if '.ia' in s else re.sub(r'^(\w+\.\w+)', r'\1.ia', s)),
                 ('--unchecked', lambda s: None if '.u' in s.split('.') else
                  (s.replace('.inl', '') + '.u' + ('.inl' if '.inl' in s else ''))),
                 ('--inline', lambda s: s + '.inl' if s.startswith('vcode.') and not s.endswith('.inl') else None)]
        for flag, flip in flips:
            row = []
            for a in ('x86_64', 'x86_32', 'riscv64'):
                ch = set()
                for (p, aa), ss in rec.items():
                    if aa != a:
                        continue
                    for s, h in ss.items():
                        t = flip(s)
                        if t and t in ss:
                            if ss[t] != h:
                                ch.add((p, s.split('.')[0]))
                slot = len({p for p, q in ch if q == 'slot'}); vc = len({p for p, q in ch if q == 'vcode'})
                row.append('%s slot %d vcode %d' % (a, slot, vc))
            print('  %-15s %s' % (flag, '; '.join(row)))


if __name__ == '__main__':
    main()
