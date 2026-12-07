-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ STAGE d4 (SPIKE-GENERIC-SYNTAX §7.4): THE TYPING
-- FAMILY'S ROWS, read off the rule table.  A former's row is its rules'
-- `rowOf` (d2), one per rule index, and — at a term head — the head's
-- conversion row (`TCVat`).  Its substitution law and typing are those of
-- `rowOf`, once (`conRow`/`conOK`); the table is one line per former,
-- with no definition per rule.
--
-- Not rules: the variable (`⊢var`, its context lookup), the definition
-- reference (`⊢prim`, `RefJudge`) and conversion (`⊢conv`, `TCVat`).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.JudgeRows (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂ )
open import Agda.Builtin.Nat using ( zero; suc; _+_ ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Spec.Rules using ( RIx; rules; tr-U; tr-Hom; RKind; rk-one; rk-tr; rk-none; RK; kindOf )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( Cons; subC; tag; AllD; []ᵈ; _∷ᵈ_; _,ₚ_; Nth; nth-z; nth-s )
  renaming ( [] to []ᶜ; _∷_ to _∷ᶜ_ )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( PayV )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Tel; tι; tσ; ⌜_⌝ᵗ; ⊢tel; TelOK; ok-ι )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( SI; SD; atᵍ; atʰ )
open import DirectedHoTT.Lib.SynFib 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Row )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( KSig; TyShs; TmShs; sh-kvar )
open import DirectedHoTT.Examples.Knot.Lookup 𝒮 wf using ( rows; ⊢rows )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( JT; ⊢JT; TelLaw; rows-sub'; CTat; ⊢ctxOf; ⊢tyOf )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( okσJ )
open import DirectedHoTT.Examples.Knot.JudgeFib 𝒮 wf using ( RowOK; RowsOK; ⟨_∣_⟩∷_; []ᴿ; RowsOKG; _∷ᴳ_; []ᴳ; rowIn )
open import DirectedHoTT.Examples.Knot.JudgeRowsTm 𝒮 wf using ( ⊢varOf )
open import DirectedHoTT.Examples.Knot.QSig 𝒮 wf using ( ⌜TSig⌝ )
open import DirectedHoTT.Examples.Knot.JudgeConv 𝒮 wf core using ( TCVat; TCVat-law; okTCVat; ⌜∋⌝; ⊢⌜∋⌝; ⌜∋⌝-sub )
open import DirectedHoTT.Examples.Knot.RefJudge 𝒮 wf core using ( r⊢ref; ok⊢ref )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix; kshape; KPos; kpos )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( rowOf; rowOf-law; okRow )

private
  variable
    Δ Θ : Cx

------------------------------------------------------------------------
-- 1. The variable's row: its context lookup, and conversion
------------------------------------------------------------------------

T⊢var : RTm Δ → RTm Δ → RTm Δ → RTm Δ → Tel Δ
T⊢var q j p c = tσ (⌜∋⌝ j (fst c) (fst p) (snd c)) tι

T⊢var-law : TelLaw T⊢var
T⊢var-law σ q j p c = cong (λ S → dσ S (lam dι)) (⌜∋⌝-sub σ j (fst c) (fst p) (snd c))

okT⊢var : {Ξ : Ctx} {q j p c : RTm ⌊ Ξ ⌋} → Ξ ⊢ j ∷ El ⌜Nat⌝ →
          Ξ ⊢ p ∷ PayV sh-kvar ((tag 1) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ c ∷ El (CTat ((tag 1) ,ₚ j)) →
          TelOK Ξ JT (T⊢var q j p c)
okT⊢var dj dp dc = okσJ (⊢⌜∋⌝ dj (⊢ctxOf {s = 1} dc) (⊢varOf dp) (⊢tyOf dc)) ok-ι

r⊢var : Row
r⊢var = record
  { R     = λ q j p c → rows (⌜ T⊢var q j p c ⌝ᵗ ∷ᶜ ⌜ TCVat 0 q j p c ⌝ᵗ ∷ᶜ []ᶜ)
  ; R-sub = λ σ q j p c → trans (rows-sub' σ (⌜ T⊢var q j p c ⌝ᵗ ∷ᶜ ⌜ TCVat 0 q j p c ⌝ᵗ ∷ᶜ []ᶜ))
                                (cong₂ (λ a b → rows (a ∷ᶜ b ∷ᶜ []ᶜ)) (T⊢var-law σ q j p c) (TCVat-law 0 σ q j p c)) }

ok⊢var : RowOK 1 sh-kvar r⊢var
ok⊢var {Ξ} {q} {j} {p} {c} dq dj dp dc =
  ⊢rows {Cs = ⌜ T⊢var q j p c ⌝ᵗ ∷ᶜ ⌜ TCVat 0 q j p c ⌝ᵗ ∷ᶜ []ᶜ} ⊢JT
    (⊢tel {T = T⊢var q j p c} ⊢JT (okT⊢var {q = q} dj dp dc)
     ∷ᵈ ⊢tel {T = TCVat 0 q j p c} ⊢JT (okTCVat (atᵍ 1) (atʰ 0) dq dj dp dc)
     ∷ᵈ []ᵈ)

------------------------------------------------------------------------
-- 2. ★ A FORMER'S ROW: its rules, then (at a term head) conversion
------------------------------------------------------------------------

len : {A : Set} → List A → ℕ
len []       = zero
len (_ ∷ xs) = suc (len xs)

nT : Srt → ℕ
nT ty = zero
nT tm = suc zero

-- the head's conversion row (a type has none)
tailC : (s : Srt) (c : KCon s) → RTm Δ → RTm Δ → RTm Δ → RTm Δ → Cons Δ (nT s)
tailC ty c q j p cl = []ᶜ
tailC tm c q j p cl = ⌜ TCVat (kix c) q j p cl ⌝ᵗ ∷ᶜ []ᶜ

ruleCs : ∀ {s} (c : KCon s) (rs : List (RIx c)) → RTm Δ → RTm Δ → RTm Δ → RTm Δ → Cons Δ (len rs + nT s)
ruleCs {s = s} c []       q j p cl = tailC s c q j p cl
ruleCs         c (r ∷ rs) q j p cl = ⌜ rowOf (rules c r) q j p cl ⌝ᵗ ∷ᶜ ruleCs c rs q j p cl

tailC-sub : (s : Srt) (c : KCon s) (σ : Sub Δ Θ) (q j p cl : RTm Δ) →
            subC σ (tailC s c q j p cl) ≡ tailC s c (subTm σ q) (subTm σ j) (subTm σ p) (subTm σ cl)
tailC-sub ty c σ q j p cl = refl
tailC-sub tm c σ q j p cl = cong (λ z → z ∷ᶜ []ᶜ) (TCVat-law (kix c) σ q j p cl)

ruleCs-sub : ∀ {s} (c : KCon s) (rs : List (RIx c)) (σ : Sub Δ Θ) (q j p cl : RTm Δ) →
             subC σ (ruleCs c rs q j p cl) ≡ ruleCs c rs (subTm σ q) (subTm σ j) (subTm σ p) (subTm σ cl)
ruleCs-sub {s = s} c []       σ q j p cl = tailC-sub s c σ q j p cl
ruleCs-sub         c (r ∷ rs) σ q j p cl =
  cong₂ _∷ᶜ_ (rowOf-law (rules c r) σ q j p cl) (ruleCs-sub c rs σ q j p cl)

-- every rule of a former: three cases, by its kind
allRK : (k : RKind) → List (RK k)
allRK rk-one  = tt ∷ []
allRK rk-tr   = tr-U ∷ tr-Hom ∷ []
allRK rk-none = []

allR : ∀ {s} (c : KCon s) → List (RIx c)
allR c = allRK (kindOf c)

conRow : ∀ {s} (c : KCon s) → List (RIx c) → Row
conRow c rs = record
  { R     = λ q j p cl → rows (ruleCs c rs q j p cl)
  ; R-sub = λ σ q j p cl → trans (rows-sub' σ (ruleCs c rs q j p cl)) (cong rows (ruleCs-sub c rs σ q j p cl)) }

module _ {Ξ : Ctx} {q j p cl : RTm ⌊ Ξ ⌋} where

  tailAll : (s : Srt) (c : KCon s) → Ξ ⊢ q ∷ El ⌜TSig⌝ → Ξ ⊢ j ∷ El ⌜Nat⌝ →
            Ξ ⊢ p ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ cl ∷ El (CTat ((tag (srtK s)) ,ₚ j)) →
            AllD Ξ JT (tailC s c q j p cl)
  tailAll ty c dq dj dp dc = []ᵈ
  tailAll tm c dq dj dp dc =
    ⊢tel {T = TCVat (kix c) q j p cl} ⊢JT (okTCVat (atᵍ 1) (KPos.pos (kpos c)) dq dj dp dc) ∷ᵈ []ᵈ

  ruleAll : ∀ {s} (c : KCon s) (rs : List (RIx c)) → Ξ ⊢ q ∷ El ⌜TSig⌝ → Ξ ⊢ j ∷ El ⌜Nat⌝ →
            Ξ ⊢ p ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ cl ∷ El (CTat ((tag (srtK s)) ,ₚ j)) →
            AllD Ξ JT (ruleCs c rs q j p cl)
  ruleAll {s} c []       dq dj dp dc = tailAll s c dq dj dp dc
  ruleAll     c (r ∷ rs) dq dj dp dc =
    ⊢tel {T = rowOf (rules c r) q j p cl} ⊢JT (okRow (rules c r) {q = q} dj dp dc) ∷ᵈ ruleAll c rs dq dj dp dc

conOK : ∀ {s} (c : KCon s) (rs : List (RIx c)) → RowOK (srtK s) (kshape c) (conRow c rs)
conOK c rs {q = q} {j} {p} {cl} dq dj dp dc = ⊢rows {Cs = ruleCs c rs q j p cl} ⊢JT (ruleAll c rs dq dj dp dc)

------------------------------------------------------------------------
-- 3. ★ THE TABLE: one line per former, in the signature's order
------------------------------------------------------------------------

rows⊢ty : RowsOK 0 TyShs
rows⊢ty =
  ⟨ conRow `base (allR `base) ∣ conOK `base (allR `base) ⟩∷
  ⟨ conRow `U (allR `U) ∣ conOK `U (allR `U) ⟩∷
  ⟨ conRow `Π (allR `Π) ∣ conOK `Π (allR `Π) ⟩∷
  ⟨ conRow `Σ' (allR `Σ') ∣ conOK `Σ' (allR `Σ') ⟩∷
  ⟨ conRow `El (allR `El) ∣ conOK `El (allR `El) ⟩∷
  ⟨ conRow `Hom (allR `Hom) ∣ conOK `Hom (allR `Hom) ⟩∷
  ⟨ conRow `Unit (allR `Unit) ∣ conOK `Unit (allR `Unit) ⟩∷
  ⟨ conRow `Nat (allR `Nat) ∣ conOK `Nat (allR `Nat) ⟩∷
  ⟨ conRow `Id (allR `Id) ∣ conOK `Id (allR `Id) ⟩∷
  ⟨ conRow `IMu (allR `IMu) ∣ conOK `IMu (allR `IMu) ⟩∷
  ⟨ conRow `Desc (allR `Desc) ∣ conOK `Desc (allR `Desc) ⟩∷
  ⟨ conRow `DIh (allR `DIh) ∣ conOK `DIh (allR `DIh) ⟩∷
  ⟨ conRow `Fin (allR `Fin) ∣ conOK `Fin (allR `Fin) ⟩∷
  []ᴿ

rows⊢ : RowsOK 1 TmShs
rows⊢ =
  ⟨ r⊢var ∣ ok⊢var ⟩∷
  ⟨ conRow `lam (allR `lam) ∣ conOK `lam (allR `lam) ⟩∷
  ⟨ conRow `app (allR `app) ∣ conOK `app (allR `app) ⟩∷
  ⟨ conRow `pair (allR `pair) ∣ conOK `pair (allR `pair) ⟩∷
  ⟨ conRow `absurd (allR `absurd) ∣ conOK `absurd (allR `absurd) ⟩∷
  ⟨ conRow `ordtr (allR `ordtr) ∣ conOK `ordtr (allR `ordtr) ⟩∷
  ⟨ conRow `fst (allR `fst) ∣ conOK `fst (allR `fst) ⟩∷
  ⟨ conRow `snd (allR `snd) ∣ conOK `snd (allR `snd) ⟩∷
  ⟨ conRow `⌜base⌝ (allR `⌜base⌝) ∣ conOK `⌜base⌝ (allR `⌜base⌝) ⟩∷
  ⟨ conRow `⌜Π⌝ (allR `⌜Π⌝) ∣ conOK `⌜Π⌝ (allR `⌜Π⌝) ⟩∷
  ⟨ conRow `⌜Σ⌝ (allR `⌜Σ⌝) ∣ conOK `⌜Σ⌝ (allR `⌜Σ⌝) ⟩∷
  ⟨ conRow `⌜Hom⌝ (allR `⌜Hom⌝) ∣ conOK `⌜Hom⌝ (allR `⌜Hom⌝) ⟩∷
  ⟨ conRow `hrefl (allR `hrefl) ∣ conOK `hrefl (allR `hrefl) ⟩∷
  ⟨ conRow `tr (allR `tr) ∣ conOK `tr (allR `tr) ⟩∷
  ⟨ conRow `ap (allR `ap) ∣ conOK `ap (allR `ap) ⟩∷
  ⟨ conRow `⌜Id⌝ (allR `⌜Id⌝) ∣ conOK `⌜Id⌝ (allR `⌜Id⌝) ⟩∷
  ⟨ conRow `idrefl (allR `idrefl) ∣ conOK `idrefl (allR `idrefl) ⟩∷
  ⟨ conRow `jsub (allR `jsub) ∣ conOK `jsub (allR `jsub) ⟩∷
  ⟨ conRow `unit (allR `unit) ∣ conOK `unit (allR `unit) ⟩∷
  ⟨ conRow `nzero (allR `nzero) ∣ conOK `nzero (allR `nzero) ⟩∷
  ⟨ conRow `nsuc (allR `nsuc) ∣ conOK `nsuc (allR `nsuc) ⟩∷
  ⟨ conRow `natrec (allR `natrec) ∣ conOK `natrec (allR `natrec) ⟩∷
  ⟨ conRow `con (allR `con) ∣ conOK `con (allR `con) ⟩∷
  ⟨ conRow `ielim (allR `ielim) ∣ conOK `ielim (allR `ielim) ⟩∷
  ⟨ conRow `dι (allR `dι) ∣ conOK `dι (allR `dι) ⟩∷
  ⟨ conRow `dσ (allR `dσ) ∣ conOK `dσ (allR `dσ) ⟩∷
  ⟨ conRow `dρ (allR `dρ) ∣ conOK `dρ (allR `dρ) ⟩∷
  ⟨ conRow `dpay (allR `dpay) ∣ conOK `dpay (allR `dpay) ⟩∷
  ⟨ conRow `dih (allR `dih) ∣ conOK `dih (allR `dih) ⟩∷
  ⟨ conRow `fzero (allR `fzero) ∣ conOK `fzero (allR `fzero) ⟩∷
  ⟨ conRow `fsuc (allR `fsuc) ∣ conOK `fsuc (allR `fsuc) ⟩∷
  ⟨ conRow `fcase (allR `fcase) ∣ conOK `fcase (allR `fcase) ⟩∷
  ⟨ conRow `fcase0 (allR `fcase0) ∣ conOK `fcase0 (allR `fcase0) ⟩∷
  ⟨ conRow `psplit (allR `psplit) ∣ conOK `psplit (allR `psplit) ⟩∷
  ⟨ conRow `⌜Nat⌝ (allR `⌜Nat⌝) ∣ conOK `⌜Nat⌝ (allR `⌜Nat⌝) ⟩∷
  ⟨ conRow `⌜IMu⌝ (allR `⌜IMu⌝) ∣ conOK `⌜IMu⌝ (allR `⌜IMu⌝) ⟩∷
  ⟨ conRow `⌜Fin⌝ (allR `⌜Fin⌝) ∣ conOK `⌜Fin⌝ (allR `⌜Fin⌝) ⟩∷
  ⟨ conRow `⌜Unit⌝ (allR `⌜Unit⌝) ∣ conOK `⌜Unit⌝ (allR `⌜Unit⌝) ⟩∷
  ⟨ r⊢ref ∣ ok⊢ref ⟩∷
  []ᴿ

-- ★ THE JUDGEMENT, as its table: the `⊢ty` rows (sort 0), the `⊢` rows (sort 1)
rowsT : RowsOKG zero KSig
rowsT = rows⊢ty ∷ᴳ rows⊢ ∷ᴳ []ᴳ

rowT : ℕ → ℕ → Row
rowT = rowIn rowsT

-- the table's row at a former's tag IS its rules' row — or `ref`'s, which
-- has no rule: the lookup law, one line per former (as the table, `kpos`)
-- the law, pointwise on the row's family
-- ★ OPAQUE: a transparent `RowLaw c` in a constructor's type is unfolded
--   into the whole table (`rowT`) — >3.5 GB against 17 s opaque (measured
--   2026-12-07, not the positivity check: off, it still blows up). Read it
--   by `rowLaw`.
opaque
  RowLaw : ∀ {s} → KCon s → Set
  RowLaw {s} c = ∀ {Δ} (q j p cl : RTm Δ) → Row.R (rowT (srtK s) (kix c)) q j p cl ≡ rows (ruleCs c (allR c) q j p cl)

  rowLaw : ∀ {s} {c : KCon s} → RowLaw c → ∀ {Δ} (q j p cl : RTm Δ) →
           Row.R (rowT (srtK s) (kix c)) q j p cl ≡ rows (ruleCs c (allR c) q j p cl)
  rowLaw e = e

data RowAt : ∀ {s} → KCon s → Set where
  at-ref  : RowAt `ref
  at-rule : ∀ {s} {c : KCon s} → RowLaw c → RowAt c

opaque
  unfolding RowLaw
  rowAtV : ∀ {s} (c : KCon s) → RowAt c
  rowAtV `base = at-rule (λ q j p cl → refl)
  rowAtV `U = at-rule (λ q j p cl → refl)
  rowAtV `Π = at-rule (λ q j p cl → refl)
  rowAtV `Σ' = at-rule (λ q j p cl → refl)
  rowAtV `El = at-rule (λ q j p cl → refl)
  rowAtV `Hom = at-rule (λ q j p cl → refl)
  rowAtV `Unit = at-rule (λ q j p cl → refl)
  rowAtV `Nat = at-rule (λ q j p cl → refl)
  rowAtV `Id = at-rule (λ q j p cl → refl)
  rowAtV `IMu = at-rule (λ q j p cl → refl)
  rowAtV `Desc = at-rule (λ q j p cl → refl)
  rowAtV `DIh = at-rule (λ q j p cl → refl)
  rowAtV `Fin = at-rule (λ q j p cl → refl)
  rowAtV `lam = at-rule (λ q j p cl → refl)
  rowAtV `app = at-rule (λ q j p cl → refl)
  rowAtV `pair = at-rule (λ q j p cl → refl)
  rowAtV `absurd = at-rule (λ q j p cl → refl)
  rowAtV `ordtr = at-rule (λ q j p cl → refl)
  rowAtV `fst = at-rule (λ q j p cl → refl)
  rowAtV `snd = at-rule (λ q j p cl → refl)
  rowAtV `⌜base⌝ = at-rule (λ q j p cl → refl)
  rowAtV `⌜Π⌝ = at-rule (λ q j p cl → refl)
  rowAtV `⌜Σ⌝ = at-rule (λ q j p cl → refl)
  rowAtV `⌜Hom⌝ = at-rule (λ q j p cl → refl)
  rowAtV `hrefl = at-rule (λ q j p cl → refl)
  rowAtV `tr = at-rule (λ q j p cl → refl)
  rowAtV `ap = at-rule (λ q j p cl → refl)
  rowAtV `⌜Id⌝ = at-rule (λ q j p cl → refl)
  rowAtV `idrefl = at-rule (λ q j p cl → refl)
  rowAtV `jsub = at-rule (λ q j p cl → refl)
  rowAtV `unit = at-rule (λ q j p cl → refl)
  rowAtV `nzero = at-rule (λ q j p cl → refl)
  rowAtV `nsuc = at-rule (λ q j p cl → refl)
  rowAtV `natrec = at-rule (λ q j p cl → refl)
  rowAtV `con = at-rule (λ q j p cl → refl)
  rowAtV `ielim = at-rule (λ q j p cl → refl)
  rowAtV `dι = at-rule (λ q j p cl → refl)
  rowAtV `dσ = at-rule (λ q j p cl → refl)
  rowAtV `dρ = at-rule (λ q j p cl → refl)
  rowAtV `dpay = at-rule (λ q j p cl → refl)
  rowAtV `dih = at-rule (λ q j p cl → refl)
  rowAtV `fzero = at-rule (λ q j p cl → refl)
  rowAtV `fsuc = at-rule (λ q j p cl → refl)
  rowAtV `fcase = at-rule (λ q j p cl → refl)
  rowAtV `fcase0 = at-rule (λ q j p cl → refl)
  rowAtV `psplit = at-rule (λ q j p cl → refl)
  rowAtV `⌜Nat⌝ = at-rule (λ q j p cl → refl)
  rowAtV `⌜IMu⌝ = at-rule (λ q j p cl → refl)
  rowAtV `⌜Fin⌝ = at-rule (λ q j p cl → refl)
  rowAtV `⌜Unit⌝ = at-rule (λ q j p cl → refl)
  rowAtV `ref = at-ref

rowAt : ∀ {s} (c : KCon s) → RIx c → RowLaw c
rowAt c r with rowAtV c
rowAt _ () | at-ref
rowAt _ _  | at-rule e = e

------------------------------------------------------------------------
-- 4. A rule's position in its former's row
------------------------------------------------------------------------

data Mem {A : Set} (x : A) : List A → Set where
  mz : ∀ {xs} → Mem x (x ∷ xs)
  ms : ∀ {y xs} → Mem x xs → Mem x (y ∷ xs)

memIx : ∀ {A : Set} {x : A} {xs : List A} → Mem x xs → ℕ
memIx mz     = zero
memIx (ms m) = suc (memIx m)

memK : (k : RKind) (r : RK k) → Mem r (allRK k)
memK rk-one  tt     = mz
memK rk-tr   tr-U   = mz
memK rk-tr   tr-Hom = ms mz
memK rk-none ()

memR : ∀ {s} (c : KCon s) (r : RIx c) → Mem r (allR c)
memR c r = memK (kindOf c) r

nthRule : ∀ {s} (c : KCon s) {rs : List (RIx c)} {r : RIx c} (m : Mem r rs) (q j p cl : RTm Δ) →
          Nth (ruleCs c rs q j p cl) (memIx m) ⌜ rowOf (rules c r) q j p cl ⌝ᵗ
nthRule c mz     q j p cl = nth-z
nthRule c (ms m) q j p cl = nth-s (nthRule c m q j p cl)

-- a term former's conversion row, after its rules
nthTail : (c : KCon tm) (rs : List (RIx c)) (q j p cl : RTm Δ) →
          Nth (ruleCs c rs q j p cl) (len rs) ⌜ TCVat (kix c) q j p cl ⌝ᵗ
nthTail c []       q j p cl = nth-z
nthTail c (r ∷ rs) q j p cl = nth-s (nthTail c rs q j p cl)

------------------------------------------------------------------------
-- 5. The variable's row, its pieces
------------------------------------------------------------------------

varCs : RTm Δ → RTm Δ → RTm Δ → RTm Δ → Cons Δ 2
varCs q j p c = ⌜ T⊢var q j p c ⌝ᵗ ∷ᶜ ⌜ TCVat 0 q j p c ⌝ᵗ ∷ᶜ []ᶜ

allVar : {Ξ : Ctx} {q j p c : RTm ⌊ Ξ ⌋} → Ξ ⊢ q ∷ El ⌜TSig⌝ → Ξ ⊢ j ∷ El ⌜Nat⌝ →
         Ξ ⊢ p ∷ PayV sh-kvar ((tag 1) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ c ∷ El (CTat ((tag 1) ,ₚ j)) →
         AllD Ξ JT (varCs q j p c)
allVar {q = q} {j} {p} {c} dq dj dp dc =
  ⊢tel {T = T⊢var q j p c} ⊢JT (okT⊢var {q = q} dj dp dc)
  ∷ᵈ ⊢tel {T = TCVat 0 q j p c} ⊢JT (okTCVat (atᵍ 1) (atʰ 0) dq dj dp dc)
  ∷ᵈ []ᵈ
