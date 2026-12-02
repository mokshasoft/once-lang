-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- DirectedHoTT · ★★★ FORMER COVERAGE, AS A **TYPE-CHECKED** OBLIGATION.
--
-- ⚠⚠ THE BUG THIS EXISTS FOR IS THE ONE `FUTURE.md` NAMES:
--   *"a DATATYPE DECLARATION carries no totality obligation"*.  Agda's
--   coverage checker checks FUNCTIONS, not DATATYPES.  Adding a former
--   to `RTm` and forgetting its row in the SN layer is a perfectly
--   well-formed omission: the module compiles, the sweep is green, and
--   nothing is obliged to notice until `fund` is finally asked to build
--   one — several modules and many minutes downstream, as a unification
--   error rather than "you forgot a case".
--
--   It has happened TWICE: `ordtr` (2026-08-05 → 06) and
--   `icon`/`ielim`/`⌜IMu⌝` (2026-08-22).  Both times the only thing that
--   caught it was an out-of-band shell script grepping the source.
--
-- ★★★ IT DOES NOT HAVE TO BE OUT OF BAND.  `Agda.Builtin.Reflection`
--   works under `--safe` (measured 2026-09-01), and `getDefinition` on a
--   `data-type` yields its CONSTRUCTOR LIST at type-check time.  So
--   "every `RTm` former is homed in ≥1 of `SNe`/`SN`/`SNRed`" is an
--   ordinary proposition, checked in the sweep, that NAMES the orphans
--   when it fails.
--
-- ⚠ WHAT THIS IS NOT.  It checks that a former is MENTIONED, not that
--   the row it appears in says the right thing — the same gap
--   `Knot/Census` has against `enDeriv`.  Mentioning is the cheap shadow
--   of coverage, and it is exactly the shadow the shell script cast.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_; _<ˢ?_ )
module DirectedHoTT.Metatheory.FormerCensus (𝒮 : Defs) where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import DirectedHoTT.Metatheory.Stuck using ( stk; intro; introcd; spineK; stablecdK )
open import Agda.Builtin.Equality
open import DirectedHoTT.Spec.Syntax using ( KCon; tm )
open import DirectedHoTT.Metatheory.LogicalRelation 𝒮
-- ★ reflection reads the ORIGINAL clauses: the applied module's `spine?` is
--   a one-clause copy delegating to them (PLAN-REF parameterised the LR)
import DirectedHoTT.Metatheory.LogicalRelation as LR₀
  using ( SNe; SN; SNRed; Ne; spine?; stablecd? )

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- ⚠ no `if_then_else_` in `Agda.Builtin.Bool`; match instead.
_∈?_ : Name → List Name → Bool
n ∈? []       = false
n ∈? (m ∷ ms) with primQNameEquality n m
... | true  = true
... | false = n ∈? ms

------------------------------------------------------------------------
-- ★ every `Name` a term mentions.  ⚠ Constructor types are `pi`/`def`/
--   `con` spines; `pat-lam` cannot occur in one, so its bodies are not
--   walked and nothing is lost.
------------------------------------------------------------------------

mutual
  names  : Term → List Name
  names (var _ as)               = namesA as
  names (con c as)               = c ∷ namesA as
  names (def f as)               = f ∷ namesA as
  names (lam _ (abs _ t))        = names t
  names (pat-lam _ as)           = namesA as
  names (pi (arg _ a) (abs _ b)) = names a ++ names b
  names (agda-sort _)            = []
  names (lit _)                  = []
  names (meta _ as)              = namesA as
  names unknown                  = []

  namesA : List (Arg Term) → List Name
  namesA []              = []
  namesA (arg _ t ∷ as)  = names t ++ namesA as

consOf : Name → TC (List Name)
consOf n = bindTC (getDefinition n) λ where
  (data-type _ cs) → returnTC cs
  _                → returnTC []

-- ★ SPIKE-GENERIC-SYNTAX: `RTm` is no longer a datatype — the TERM formers are
--   the constructors of `KCon` at sort `tm` (pattern synonyms expand to
--   `KS.node` applied to them, so they are what reflection sees in
--   constructor types and clause patterns).
tmFormers : TC (List Name)
tmFormers = bindTC (consOf (quote KCon)) keep
  where
    keep : List Name → TC (List Name)
    keep []       = returnTC []
    keep (c ∷ cs) = bindTC (getType c) λ t → bindTC (keep cs) λ r → returnTC (pick t c r)
      where
        pick : Term → Name → List Name → List Name
        pick (def _ (arg _ (con s _) ∷ [])) c r with primQNameEquality s (quote tm)
        ... | true  = c ∷ r
        ... | false = r
        pick _ _ r = r

-- every name mentioned in any constructor type of any listed datatype
mentionedIn : List Name → TC (List Name)
mentionedIn []       = returnTC []
mentionedIn (d ∷ ds) =
  bindTC (consOf d)        λ cs →
  bindTC (fromCons cs)     λ here →
  bindTC (mentionedIn ds)  λ rest →
  returnTC (here ++ rest)
  where
    fromCons : List Name → TC (List Name)
    fromCons []       = returnTC []
    fromCons (c ∷ cs) = bindTC (getType c)     λ t →
                        bindTC (fromCons cs)   λ r →
                        returnTC (names t ++ r)

orphans : List Name → List Name → List Name
orphans []       _  = []
orphans (c ∷ cs) ms with c ∈? ms
... | true  = orphans cs ms
... | false = c ∷ orphans cs ms

errs : List Name → List ErrorPart
errs []       = []
errs (n ∷ ns) = nameErr n ∷ errs ns

------------------------------------------------------------------------
-- ★★★ GATE 1 — every `RTm` former is homed in the SN layer.
------------------------------------------------------------------------

macro
  snCoversRTm : Term → TC ⊤
  snCoversRTm hole =
    bindTC tmFormers λ cs →
    bindTC (mentionedIn (quote SNe ∷ quote SN ∷ quote SNRed ∷ quote Ne ∷ [])) λ ms →
    check (orphans cs ms)
    where
      check : List Name → TC ⊤
      check []       = unify hole (con (quote tt) [])
      check os@(_ ∷ _) =
        typeError (strErr "RTm former(s) with NO row in SNe/SN/SNRed/Ne:"
                     ∷ errs os)

_ : ⊤
_ = snCoversRTm

------------------------------------------------------------------------
-- ★★★ GATE 3, AS AN OBLIGATION — PINNING A CATCH-ALL'S **EXTENT**.
--
-- ⚠⚠ THE BUG (`25602107`): `spine?` and `stablecd?` had explicit
--   `con`/`elim` rows and inherited `_ = false` for `icon`/`ielim`.
--   THREE silently wrong answers; `--safe`, zero warnings, Agda's
--   coverage checker perfectly happy — a catch-all IS total.
--
-- ★ THE FIX IS NOT "BAN CATCH-ALLS".  Most are right: `spine?` genuinely
--   answers `false` for most formers.  The fix is to make the catch-all's
--   EXTENT a number that cannot move quietly — add a former to `RTm` and
--   it silently joins the catch-all, the count changes, and THIS FAILS.
--   Bumping it is then a deliberate act taken with the list in view,
--   which is precisely the decision that was skipped.
------------------------------------------------------------------------

patHeads : Pattern → List Name
patNames : List (Arg Pattern) → List Name

patHeads (con c ps) = c ∷ patNames ps
patHeads _          = []

patNames []             = []
patNames (arg _ p ∷ ps) = patHeads p ++ patNames ps

clauseNames : List Clause → List Name
clauseNames []                        = []
clauseNames (clause _ ps _ ∷ cs)      = patNames ps ++ clauseNames cs
clauseNames (absurd-clause _ ps ∷ cs) = patNames ps ++ clauseNames cs

matchedBy : Name → TC (List Name)
matchedBy f = bindTC (getDefinition f) λ where
  (function cs) → returnTC (clauseNames cs)
  _             → returnTC []

count : List Name → Nat
count []       = 0
count (_ ∷ ns) = suc (count ns)

------------------------------------------------------------------------
-- ★ SPIKE-GENERIC-SYNTAX: the classifiers are KEYED (`Metatheory/Stuck`):
--   `spine? = stk spineK`, one clause, so its catch-all moved.  `stk` has a
--   row per ELIMINATOR-like former; every other former — an INTRODUCTION
--   FORM — reaches `stk k (KS.node c _) = intro k c`, a table per key whose
--   `_` row is the catch-all.  (`stablecdK` delegates to `introcd`.)
--   A key's catch-all EXTENT = the introduction forms its table never names.
------------------------------------------------------------------------

-- the patterns of the clauses whose FIRST explicit pattern is the key `k`
--   (`k = nothing`: every clause, for a one-argument table like `introcd`)
keyNames : Maybe Name → List Clause → List Name
keyNames k [] = []
keyNames k (clause _ ps _ ∷ cs)      = pick k ps ++ keyNames k cs
  where
    pick : Maybe Name → List (Arg Pattern) → List Name
    pick nothing  ps = patNames ps
    pick (just k) (arg _ (con c _) ∷ rest) with primQNameEquality c k
    ... | true  = patNames rest
    ... | false = []
    pick (just _) _ = []
keyNames k (absurd-clause _ _ ∷ cs) = keyNames k cs

keyTable : Maybe Name → Name → TC (List Name)
keyTable k f = bindTC (getDefinition f) λ where
  (function cs) → returnTC (keyNames k cs)
  _             → returnTC []

-- the introduction forms (term formers `stk` has no row for), less the ones
-- the key's table names
keyOrphans : Maybe Name → Name → TC (List Name)
keyOrphans k f =
  bindTC tmFormers        λ cs →
  bindTC (matchedBy (quote stk)) λ elims →
  bindTC (keyTable k f)   λ named →
  returnTC (orphans (orphans cs elims) named)

macro
  catchAllK : Maybe Name → Name → Term → TC ⊤
  catchAllK k f hole = bindTC (keyOrphans k f) λ os → unify hole (lit (nat (count os)))
  catchAllKList : Maybe Name → Name → Term → TC ⊤
  catchAllKList k f _ = bindTC (keyOrphans k f) λ os →
    typeError (strErr "reached only by the catch-all:" ∷ errs os)

-- ⚠ THESE NUMBERS ARE A DECISION, NOT AN OBSERVATION.  Each asserts "every
--   other introduction form was considered, and the catch-all's answer is
--   right".  ⇒ if one moves, do NOT just bump it — swap in `catchAllKList`,
--   read the names, decide, and put the number back.
-- ★ spineK, 17 (LEVITATION 2026-09-26, unchanged by the keyed port — read by
--   name 2026-12-02): lam pair ⌜base⌝ ⌜Σ⌝ unit nzero nsuc ⌜Nat⌝ ⌜Unit⌝ ⌜IMu⌝
--   con ⌜Fin⌝ dι dσ dρ fzero fsuc — introduction forms and codes that are no
--   spine head (`false`).
_ : catchAllK (just (quote spineK)) intro ≡ 17
_ = refl

-- ★ stablecdK → `introcd`, 13 (read by name 2026-12-02): lam pair idrefl
--   unit nzero nsuc con dι dσ dρ fzero fsuc ⌜Nat⌝ — values that never become
--   a `⌜base⌝`/`⌜Σ⌝`-headed (J-able) code (`true`).  The old by-function
--   count (7, on `stablecd?`'s own clauses) measured a different catch-all:
--   these 13 were explicit `true` rows there.
_ : catchAllK nothing introcd ≡ 13
_ = refl
