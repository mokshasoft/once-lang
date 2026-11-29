#!/usr/bin/env python3
"""Find `_` passed for an explicit argument that a lemma's type mentions only FLEXIBLY:
every occurrence sits under a defined function (subTm, w, …), never rigidly under a
constructor/former.  Agda cannot invert such an occurrence, so it must solve the `_`
by unfolding and comparing — the pattern behind the Gcd/StepExt unsolved meta and the
Gcd/Dvd 5.5 GB OOM.  Usage: flexmeta.py [--implicits] ROOT [FILE…]  (FILEs: report only those).

--implicits also reports a call that leaves an IMPLICIT unpinned when the lemma's type sees
that implicit only under functions (2026-11-29: Gcd/DvdLs's `⊢Q-fst dcall`, whose
`u₁ u₂ v` occur only in `El (QCode u₁ u₂ v)` and `dvdT v u₁`: >5.5 GB, pinned 0.7 GB).
⚠ NOISY (~190 hits in Examples/Gcd, most in green modules: DvdL passes the same unpinned
`⊢Q-fst` at depth 8).  Whether a site costs depends on the term's depth, which a text scan
cannot see: use it on a module ALREADY KNOWN to be slow or OOM, as a list of suspects."""
import re, sys, os, glob

args = sys.argv[1:]
IMPL = '--implicits' in args
args = [x for x in args if x != '--implicits']
ROOT = args[0]
only = set(os.path.abspath(f) for f in args[1:])
files = glob.glob(os.path.join(ROOT, '**/*.agda'), recursive=True)
files += [f for f in only if f not in map(os.path.abspath, files)]
src = {f: open(f, encoding='utf-8').read() for f in files}

# constructors / formers / pattern synonyms: RIGID heads
rigid = set()
for s in src.values():
    rigid |= set(re.findall(r'^\s*pattern\s+(\S+)', s, re.M))
    for blk in re.findall(r'^\s*data [^\n]*where\n((?:[ \t]+[^\n]*\n)+)', s, re.M):
        rigid |= set(re.findall(r'^\s+(\S+)\s*:', blk, re.M))
rigid |= {'var', 'vz', 'vs', '_≡_', '_⟶*_', '_⟶_', '_⊢_∷_', 'Prv', 'El', 'Id', 'Π', 'Σ', 'Hom', '_∷_'}

defined = set()
for _s in src.values():
    defined |= set(re.findall(r'^\s*(\S+) : ', _s, re.M))
defined -= rigid
TOK = re.compile(r'\(|\)|\{|\}|[^\s(){}]+')

def toks(s): return TOK.findall(s)

def group(ts, i):
    """one argument starting at ts[i]: returns (kind, tokens, next index)"""
    if ts[i] in '({':
        close = ')' if ts[i] == '(' else '}'
        d, j = 0, i
        while j < len(ts):
            if ts[j] in '({': d += 1
            elif ts[j] in ')}': d -= 1
            if d == 0: break
            j += 1
        return ts[i], ts[i+1:j], j + 1
    return 'tok', [ts[i]], i + 1

def flex_only(ty, x, bound=()):
    """True if x occurs in ty and every occurrence has a non-rigid application head
    somewhere above it (inside the same parenthesised spine)."""
    ts = toks(ty)
    occ, rig = 0, 0
    def walk(ts, under_flex):
        nonlocal occ, rig
        # split into application spines by parentheses; head = first token of the spine
        i, head = 0, None
        spine_flex = under_flex
        while i < len(ts):
            t = ts[i]
            if t in ('→', ':', '=', '∀', '.'):
                head, spine_flex = None, under_flex; i += 1; continue
            if t in '({':
                k, inner, i = group(ts, i)
                walk(inner, spine_flex); continue
            if head is None:
                head = t
                spine_flex = under_flex or (t in defined and t not in rigid and t != x
                                            and t not in bound)   # a bound variable is a RIGID head
                if t == x:
                    occ += 1; rig += not under_flex
                i += 1; continue
            if t == x:
                occ += 1; rig += not spine_flex
            i += 1
    walk(ts, False)
    return occ > 0 and rig == 0

# signatures:  name : TYPE   (continuation lines indented deeper)
sigs = {}
for f, s in src.items():
    L = s.split('\n')
    for k, l in enumerate(L):
        m = re.match(r'^(\s*)(\S+) : (.*)$', l)
        if not m or m.group(2) in ('--', 'field', '_') or l.lstrip().startswith('--'): continue
        ind, name, body = len(m.group(1)), m.group(2), [m.group(3)]
        j = k + 1
        while j < len(L) and L[j].strip() and (len(L[j]) - len(L[j].lstrip())) > ind:
            body.append(L[j].split('--')[0]); j += 1
        ty = ' '.join(body).split('--')[0]
        # explicit binders, in order: (x y : T) → …   and plain arrows A → … (unnamed: skip)
        ts, i, pos, explicit = toks(ty), 0, 0, []
        implicit, bound = [], set()
        for g in re.findall(r'[({]([^(){}:]*):', ty): bound |= set(g.split())
        while i < len(ts):
            if ts[i] == '{':
                _, inner, i = group(ts, i)
                # term-level implicits only: a scope (`Γ : Ctx`) is matched against the
                # SAME expression at the use site, which is cheap
                if ':' in inner and inner[inner.index(':') + 1:][:1] in (['RTm'], ['RTy']):
                    implicit += inner[:inner.index(':')]
                continue
            if ts[i] == '∀':
                i += 1; continue
            if ts[i] == '(':
                k2, inner, i2 = group(ts, i)
                if ':' in inner:
                    names = inner[:inner.index(':')]
                    for n in names: explicit.append(n)
                    i = i2
                    if i < len(ts) and ts[i] == '→': i += 1
                    continue
            # first non-binder: an unnamed explicit argument or the result
            # count unnamed explicit arguments up to the last top-level →
            rest = ts[i:]
            d, cnt = 0, 0
            for t in rest:
                if t in '({': d += 1
                elif t in ')}': d -= 1
                elif t == '→' and d == 0: cnt += 1
            explicit += [None] * cnt
            break
        flagged = [p for p, n in enumerate(explicit) if n and flex_only(ty.split(':', 1)[-1] if False else ty[ty.find(n) + len(n):], n)]
        def after(n):
            # the type past n's binder group (n's own `: T` is not an occurrence)
            m2 = re.search(r'\{[^{}]*\b' + re.escape(n) + r'\b[^{}]*\}', ty)
            return ty[m2.end():] if m2 else ty
        flagged_imp = [n for n in implicit if flex_only(after(n), n, bound)]
        if name not in rigid:
            sigs.setdefault(name, []).append((f, k + 1, explicit, flagged, ind, flagged_imp))

sig_lines = {(c[0], c[1]) for cs in sigs.values() for c in cs}

# call sites: NAME a₁ a₂ … with `_` at a flagged explicit position
hits = 0
seen = set()
def rel(p): return os.path.relpath(p, ROOT) if os.path.abspath(p).startswith(os.path.abspath(ROOT)) else os.path.basename(p)
for f, s in src.items():
    if only and os.path.abspath(f) not in only: continue
    for ln, l in enumerate(s.split('\n'), 1):
        if l.lstrip().startswith('--'): continue
        if 'using' in l or l.lstrip().startswith(('open', 'import', ';', ')')): continue   # import lists
        ts = toks(l.split('--')[0])
        for i, t in enumerate(ts):
            if t not in sigs: continue
            cand = [c for c in sigs[t] if c[0] == f] or sigs[t]
            if len(cand) != 1 or (cand[0][0] != f and cand[0][4] > 0): continue   # ambiguous, or a local of another file
            df, dl, explicit, flagged, _, flagged_imp = cand[0]
            if IMPL and flagged_imp and not (i == 0 and '=' in ts) and (f, ln) not in sig_lines:
                named, positional, j = set(), False, i + 1
                while j < len(ts) and ts[j] == '{':
                    k, inner, j = group(ts, j)
                    if '=' in inner: named.add(inner[0])
                    else: positional = True
                miss = [n for n in flagged_imp if n not in named]
                if miss and not positional and (f, ln, t, 'imp') not in seen:
                    seen.add((f, ln, t, 'imp')); hits += 1
                    print(f'{rel(f)}:{ln}: `{t}` leaves implicit(s) {" ".join(miss)} unpinned; '
                          f'its type sees them only under a function ({rel(df)}:{dl})')
            if not flagged: continue
            j, p = i + 1, 0
            while j < len(ts) and p < len(explicit) and ts[j] not in (')', '}', '=', '→', ';'):
                k, inner, j2 = group(ts, j)
                if k == '{': j = j2; continue
                if k == 'tok' and inner[0] == '_' and p in flagged and (f, ln, t, p) not in seen:
                    seen.add((f, ln, t, p)); hits += 1
                    print(f'{rel(f)}:{ln}: `{t}` arg {p+1} ({explicit[p]}) is `_`, '
                          f'seen only under a function in its type ({rel(df)}:{dl})')
                p += 1; j = j2
print(f'{hits} site(s)', file=sys.stderr)
