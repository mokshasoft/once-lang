# PLAN-CASE — case analysis with evidence, so gcd's proofs stop replaying its encoding

> Written 2026-12-02, after the generic-syntax sweep (SPIKE-GENERIC-SYNTAX
> S6(b)) made `Examples/Gcd` green. Status: **plan + spike approved by the
> user** ("go ahead with the plan and spike"). The spike decides whether the
> rest of this plan is done.

## 0. The goal

The point of the POC is to find the kernel and library abstractions that make
use sites (gcd, …) easy to write and fast to compile. gcd's proofs are neither,
and the measurement says why.

## 1. The evidence

`Gcd/LeMid` (the `le` branch of gcd's defining equation at variables, used by
`Gcd/LeEq`) costs **85 s of Agda time, 113 GB allocated, 4.9 GB peak**
(profile 2026-12-02, `agda-profile.sh`). Four definitions are ~90 % of it:

| site | CPU | alloc | what it is |
|---|---|---|---|
| `⊢M3s` | 23.8 s | 34.6 GB | typing an intermediate evaluation state at depth |
| `gcd-le-prefix` | 20.6 s | 37.7 GB | the hand-written reduction chain |
| `⊢S3` (+ positivity/termination) | 23.8 s | 25 GB | typing an intermediate state |
| `⊢Z3s` | 12.1 s | 9.9 GB | typing an intermediate state |

`gcd-le-prefix` unfolds the generic syntax's substitution traversal 2.57 M times
(`subK` ×556 k, `ext` ×435 k, `travF` ×347 k): every `β`/`natrec-suc` step's
stated target is a `subTm (single …) body`, and Agda checks it by RUNNING the
substitution through gcd's inner terms. The typing lemmas exist because there
is no subject reduction: each intermediate state (`R1'`, `W'`, `R2'`, `Z3'`,
`S3'`, `D3'`, `σz` — five nested `subTm (extS …)`) is typed separately, at
contexts up to 10 binders deep. The states themselves were found by "stating
the chain with a deliberately WRONG target and reading the real endpoint out
of Agda's mismatch message" (`LeMid`'s header): running an evaluator by hand.

## 2. The root cause: the program is the kernel primitive, used as a case

`gcdStp` is three nested non-dependent `natrec`s used as CASE SPLITS
(`snd x`, `fst x`, `suc a ∸ suc b`). Every proof about gcd pays for that:

- **depth** — `G3z`/`G3s` sit 6–7 binders deep, the leaves 10 (~1.7× per
  slot, `agda-cost-is-context-depth`);
- **no scrutinee evidence** — a `natrec` used as a case forgets which case it
  is in (LESSONS: "`natrec` branches carry no scrutinee evidence"). Three
  workarounds for that one missing fact: `IndG`'s `Π (IdN μAB v)` premise,
  `LeMid`'s `D3'`-vs-`monus` mismatch, equation 4's "premise unsatisfiable at
  variables" bridge (`⊢monusLe`), which is why `LeEq` only reaches the
  DIAGONAL `a' = b' = d`;
- **proofs mirror the nesting** — the split motives and `Gcd/Splits` exist
  because proofs must follow the program's three-level `natrec` structure.
  `Splits` (2026-12-02) helped, but it fixes a symptom one level up.

## 3. The design

1. **`caseNat` with evidence (Lib).** The branches receive the evidence:
   `z` under `e : IdN n 0`, `s` under `p` and `e : IdN n (suc p)`. Derived,
   not a kernel former: the convoy `app (natrec (lam z) (lam s′) n) (reflN n)`
   with motive `Π (IdN n x) A`. Sealed interface (MASTER-DT-ABSTRACTIONS §4a):
   typing, `-sub`/`-ren`, β at `0`/`suc`, and the PROPOSITIONAL rules at a
   stuck scrutinee:
   - `e : IdN n 0 → Id A (caseNat n z s) (z[e])`
   - `e : IdN n (suc p) → Id A (caseNat n z s) (s[p, e])`

   Proof, with only `jsub` (transport; its motive ranges over the endpoint,
   not the path) and object-level induction: (i) `F x = natrec (lam z) (lam s′) x`
   is evidence-irrelevant, `app (F x) q ≡ app (F x) q'`, by induction on `x`
   GIVEN irrelevant branches; (ii) transport along `e` with motive
   `C x = Π (q : IdN n x). Id A (caseNat n z s) (app (F x) q)`, instantiate
   `q := e`. No UIP.
2. **`Hom Nat` is a proposition (Lib).** `Hom Nat` computes
   (`Hom-Nat-z ⟶ Unit`, `Hom-Nat-sz ⟶ base`, `Hom-Nat-ss`), so
   `Π (c c' : Hom Nat m n). Id c c'` is an induction on `m`. This is what
   makes gcd's branches evidence-irrelevant: they pass the evidence only into
   the recursive call's CERTIFICATE.
3. **gcd written with it.**
   `λx ih. caseNat (snd x) (λe. fst x)
             (λb' e. caseNat (fst x) (λe. snd x)
               (λa' e. caseNat (a ∸ b) (λe. ih (a, b ∸ a) (certLe e))
                                       (λp e. ih (a ∸ b, b) (certGt e))))`
   — result type `Nat` in every branch, `ih` at its ORIGINAL type (no
   motive re-typing per branch), certificates built from the evidence.
   Evidence is at usage 0: it erases, and `caseNat` extracts to an ordinary
   test (PLAN-GRADED §3's extraction test; invariant 1).
4. **Proofs by the combinator's rules**, not by replaying the evaluator:
   gcd's defining equations at variables are instances of the propositional
   rules — at ANY `a'`, `b'` given the order evidence, not only the diagonal.
5. **Leftover concrete chains go to `Lib/Eval`** (`evN` with soundness), never
   hand-written.

Invariant 2 (conversion stays inductive) is untouched: nothing new in the
kernel; `caseNat` is a library term.

## 4. The spike (decides the rest)

New, isolated: `Lib/Case.agda` and `Examples/GcdCase/` — the existing gcd is
not touched until the spike has numbers.

- **C1** `caseNat`: definition, typing, `-sub`/`-ren`, β at `0`/`suc`; sealed.
  ✅ core 2026-12-02 (`Lib/Case`: definition, `⊢caseNat`, β at `0`/`suc`;
  1.1 s / 0.15 GB, first try). `-sub`/`-ren` and sealing still to do.
- **C2** the propositional rules under branch irrelevance (§3.1 i–ii).
  ✅ ZERO RULE 2026-12-02 (`Lib/CaseRules.ZeroRule.rule`, 2.3 s / 0.21 GB,
  first try) — by a SIMPLER route than §3.1: ONE transport BACKWARDS along
  `symN e : IdN 0 m`, motive `D x = Π (q : IdN m x). Id A (app (Fat x) q) (z[e])`.
  At `x = 0` the recursor computes, so only the zero branch's irrelevance
  (POINTED at `e`: `Id (z[q]) (z[e])`) is needed — no case split, no suc
  case, no UIP. The suc rule is the same with `s`. `Lib/Case` refactored:
  the recursor `Fat` is typed at any scrutinee (`⊢Fat`).
- **C3** ~~`Hom Nat` is a proposition~~ — **BLOCKED, re-scoped (2026-12-02).**
  The kernel's `Unit` has formation and `unit` but NO eliminator and NO η, so
  `Π (c c' : Unit). Id c c'` is unprovable and `Hom Nat 0 n ⟶ Unit` stops the
  induction at its first case. Instead the branch irrelevance gcd needs comes
  from a hypothesis on the IH — certificate irrelevance,
  `Π y c c'. Id (ih y c) (ih y c')` — which every equation proof already
  takes `ih` alongside (`eq4-at-var`), the trivial IH satisfies by `refl`, and
  `Lib/Amrec`'s derived irrelevance supplies for the real recursive call.
  **Kernel finding, recorded:** `Unit` lacks an eliminator; a positive
  `Unit` eliminator (untyped conversion rules out η, cf. D071's Σ) would make
  `Hom Nat` a provable proposition.
- **C4** `gcdStpC` written with `caseNat` (§3.3) + its typing.
- **C5** the `le` defining equation of `gcdStpC` at VARIABLES `a'`, `b'` given
  `a' ≤ b'` — the statement `LeMid`+`LeEq` reach only on the diagonal.

**RESULT (2026-12-02): SUCCESS.**
- C4 `GcdCase/Step` 28.6 s / 2.1 GB — after SEALING `caseNat` (transparent it
  OOM-killed: its implicit branches were solved under `renTm`).
- C5 `GcdCase/Eq.gcd-le` **8.8 s / 0.64 GB, first try**, at ANY `a'`, `b'` given
  `suc a' ∸ suc b' = 0` — vs `LeMid` + `LeEq` 85 s + 13 s / 4.9 GB, DIAGONAL only.
  Chain: two βs, then per level `caseNat-sub` · `caseNat-redM` · `caseNat-suc'`
  (generic laws in `Lib/Case`), then `ZeroRule.rule`. Stated over CONTEXT
  VARIABLES, so every substitution computes. The third branch never mentions
  its evidence, so the rule's irrelevance premise is `idrefl`: C3's IH
  hypothesis is NOT needed for `le` (only where a branch's certificate
  depends on the stuck case's own evidence).

**PORT (2026-12-02): gcd's specification re-proved on the `caseNat` step.**
Library: `Lib/Case` (sealed combinator + laws), `Lib/CaseRules` (`ZeroRule`,
`SucRule`), `Lib/CaseInd` (`caseNat-cong`, `caseNat-ind`, `caseNat-ren`).
Use sites (single module each, warm deps, shared box):

| new (`Examples/GcdCase/`) | CPU | replaces (`Examples/Gcd/`) |
|---|---|---|
| `Step` (program + typing) | 28 s | `Step` 7.5 s (motive trick) |
| `Eq` (`le` + `gt` equations, ANY `a`,`b`) | 9 s | `LeMid`+`LeEq` 85+13 s (`le`, diagonal only) |
| `Ext` (`StepExt`) | 18 s | `StepExt`·`L`·`Ls`·`E`·`A` + `Splits` ≈ 7+10+14+9+9+9 s |
| `Ind` (`IndStep`, any `Motive`) | 15 s | `IndG` plumbing 91 s / 3.0 GB |
| `Spec`, `MaxSpec` | 8 s, 8 s | `Spec` 9 s, `MaxSpec` 10 s |

Every proof FOLLOWS THE PROGRAM: one `caseNat` law per `caseNat` in the
step; no split motives, no hand reduction chains, no typings of
intermediate states, no context-depth-10 leaves. Two lessons on the way:
SEAL the combinator (transparent `caseNat` OOM-killed `GcdCase/Step`);
STATE AT VARIABLES (every substitution computes).

**Done since:** `GcdCase/Rec` — gap A on `gcdTm`, both recursive equations at
any `a'`, `b'` given evidence (9 s); `OneApp`, `AbsProbe` repointed; DELETED
`LeEq`, `LeMid`, `Eqs`, `Rec`, old `Spec`/`MaxSpec`, `StepExtA`, `Cert`,
`Splits`, `StepExtL`, `StepExtLs`; `IndG` trimmed to the `Motive` record and its
generic helpers (≈880 → 337 lines; 91 s → 8.7 s).

**Left (open):**
- trim the OLD step out of `Gcd/Step` (G-terms, `gcdStp`, certificates) and
  `Gcd/StepExt` (`f₁₋₃`, probes, leaves), keeping their generic parts (`msr`,
  `gcdIH`, `eqG`, `pwT`, …) — blocked on the next item;
- **DECISION (user): `Comparison/GcdRoute2Kernel` / `Route3`** ("gcd three
  ways") use the old step's numeral computations (`gcdStp`, `X20`,
  `gcd-computes-b0`). Their premise (the kernel computing gcd at numerals) still
  holds for the new step, so: port them to `gcdStpC`, or retire them?
  (2026-12-07: Route2's OOM is FIXED on the old step — the branches dropped
  `⊢wk³ ⊢gcdStp` for the context-polymorphic `⊢gcdStp`; 12.2 s. The
  port-or-retire question now only concerns trimming the old step.)
- rename `GcdCase` → `Gcd` once the old step is gone.

**Success criterion:** C5 checks in a small fraction of `LeMid`'s 85 s (target
≤ 10 s) with no hand-written reduction chain and no typing of intermediate
states. Each of C1–C3 measured alone (they are the library; the use site is
C5 — `judge-abstractions-at-the-use-site`).

**If it succeeds:** port gcd to `caseNat` (Step, StepExt*, the leaves, IndG,
Eqs/Rec/LeEq, LeMid deleted), measure the whole Gcd tree against the
2026-12-02 numbers, and record the abstraction in LESSONS.

**Risks / what would stop it:**
- `Unit` may lack the uniqueness principle C3 needs at `Hom Nat 0 n`; then C3
  needs a `Unit` lemma first (or `Hom`'s own `hrefl` computation).
- C2's motive must be a CODE (`jsub` transports code families), so `A` needs a
  code; gcd's `A` is `El ⌜Nat⌝`, fine; general `A` would need `U`-valued
  results.
- If the propositional rules cost as much as `LeMid` at the use site, the
  depth was not the cost — re-profile before concluding.
