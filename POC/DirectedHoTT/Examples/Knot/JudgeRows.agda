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
open import DirectedHoTT.Spec.Rules using ( RIx; rules; tr-U; tr-Hom )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( Cons; subC; tag; AllD; []ᵈ; _∷ᵈ_; _,ₚ_ )
  renaming ( [] to []ᶜ; _∷_ to _∷ᶜ_ )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( PayV )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Tel; tι; tσ; ⌜_⌝ᵗ; ⊢tel; TelOK; ok-ι )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( SI; SD; atᵍ; atʰ )
open import DirectedHoTT.Lib.SynFib 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Row )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( KSig; TyShs; TmShs; sh-kvar )
open import DirectedHoTT.Examples.Knot.Lookup 𝒮 wf using ( rows; ⊢rows )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( JT; ⊢JT; TelLaw; rows-sub'; CTat; ⊢ctxOf; ⊢tyOf )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( okσJ )
open import DirectedHoTT.Examples.Knot.JudgeFib 𝒮 wf using ( RowOK; RowsOK; ⟨_∣_⟩∷_; []ᴿ )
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
  ⟨ conRow `base (tt ∷ []) ∣ conOK `base (tt ∷ []) ⟩∷
  ⟨ conRow `U (tt ∷ []) ∣ conOK `U (tt ∷ []) ⟩∷
  ⟨ conRow `Π (tt ∷ []) ∣ conOK `Π (tt ∷ []) ⟩∷
  ⟨ conRow `Σ' (tt ∷ []) ∣ conOK `Σ' (tt ∷ []) ⟩∷
  ⟨ conRow `El (tt ∷ []) ∣ conOK `El (tt ∷ []) ⟩∷
  ⟨ conRow `Hom (tt ∷ []) ∣ conOK `Hom (tt ∷ []) ⟩∷
  ⟨ conRow `Unit (tt ∷ []) ∣ conOK `Unit (tt ∷ []) ⟩∷
  ⟨ conRow `Nat (tt ∷ []) ∣ conOK `Nat (tt ∷ []) ⟩∷
  ⟨ conRow `Id (tt ∷ []) ∣ conOK `Id (tt ∷ []) ⟩∷
  ⟨ conRow `IMu (tt ∷ []) ∣ conOK `IMu (tt ∷ []) ⟩∷
  ⟨ conRow `Desc (tt ∷ []) ∣ conOK `Desc (tt ∷ []) ⟩∷
  ⟨ conRow `DIh (tt ∷ []) ∣ conOK `DIh (tt ∷ []) ⟩∷
  ⟨ conRow `Fin (tt ∷ []) ∣ conOK `Fin (tt ∷ []) ⟩∷
  []ᴿ

rows⊢ : RowsOK 1 TmShs
rows⊢ =
  ⟨ r⊢var ∣ ok⊢var ⟩∷
  ⟨ conRow `lam (tt ∷ []) ∣ conOK `lam (tt ∷ []) ⟩∷
  ⟨ conRow `app (tt ∷ []) ∣ conOK `app (tt ∷ []) ⟩∷
  ⟨ conRow `pair (tt ∷ []) ∣ conOK `pair (tt ∷ []) ⟩∷
  ⟨ conRow `absurd (tt ∷ []) ∣ conOK `absurd (tt ∷ []) ⟩∷
  ⟨ conRow `ordtr (tt ∷ []) ∣ conOK `ordtr (tt ∷ []) ⟩∷
  ⟨ conRow `fst (tt ∷ []) ∣ conOK `fst (tt ∷ []) ⟩∷
  ⟨ conRow `snd (tt ∷ []) ∣ conOK `snd (tt ∷ []) ⟩∷
  ⟨ conRow `⌜base⌝ (tt ∷ []) ∣ conOK `⌜base⌝ (tt ∷ []) ⟩∷
  ⟨ conRow `⌜Π⌝ (tt ∷ []) ∣ conOK `⌜Π⌝ (tt ∷ []) ⟩∷
  ⟨ conRow `⌜Σ⌝ (tt ∷ []) ∣ conOK `⌜Σ⌝ (tt ∷ []) ⟩∷
  ⟨ conRow `⌜Hom⌝ (tt ∷ []) ∣ conOK `⌜Hom⌝ (tt ∷ []) ⟩∷
  ⟨ conRow `hrefl (tt ∷ []) ∣ conOK `hrefl (tt ∷ []) ⟩∷
  ⟨ conRow `tr (tr-U ∷ tr-Hom ∷ []) ∣ conOK `tr (tr-U ∷ tr-Hom ∷ []) ⟩∷
  ⟨ conRow `ap (tt ∷ []) ∣ conOK `ap (tt ∷ []) ⟩∷
  ⟨ conRow `⌜Id⌝ (tt ∷ []) ∣ conOK `⌜Id⌝ (tt ∷ []) ⟩∷
  ⟨ conRow `idrefl (tt ∷ []) ∣ conOK `idrefl (tt ∷ []) ⟩∷
  ⟨ conRow `jsub (tt ∷ []) ∣ conOK `jsub (tt ∷ []) ⟩∷
  ⟨ conRow `unit (tt ∷ []) ∣ conOK `unit (tt ∷ []) ⟩∷
  ⟨ conRow `nzero (tt ∷ []) ∣ conOK `nzero (tt ∷ []) ⟩∷
  ⟨ conRow `nsuc (tt ∷ []) ∣ conOK `nsuc (tt ∷ []) ⟩∷
  ⟨ conRow `natrec (tt ∷ []) ∣ conOK `natrec (tt ∷ []) ⟩∷
  ⟨ conRow `con (tt ∷ []) ∣ conOK `con (tt ∷ []) ⟩∷
  ⟨ conRow `ielim (tt ∷ []) ∣ conOK `ielim (tt ∷ []) ⟩∷
  ⟨ conRow `dι (tt ∷ []) ∣ conOK `dι (tt ∷ []) ⟩∷
  ⟨ conRow `dσ (tt ∷ []) ∣ conOK `dσ (tt ∷ []) ⟩∷
  ⟨ conRow `dρ (tt ∷ []) ∣ conOK `dρ (tt ∷ []) ⟩∷
  ⟨ conRow `dpay (tt ∷ []) ∣ conOK `dpay (tt ∷ []) ⟩∷
  ⟨ conRow `dih (tt ∷ []) ∣ conOK `dih (tt ∷ []) ⟩∷
  ⟨ conRow `fzero (tt ∷ []) ∣ conOK `fzero (tt ∷ []) ⟩∷
  ⟨ conRow `fsuc (tt ∷ []) ∣ conOK `fsuc (tt ∷ []) ⟩∷
  ⟨ conRow `fcase (tt ∷ []) ∣ conOK `fcase (tt ∷ []) ⟩∷
  ⟨ conRow `fcase0 (tt ∷ []) ∣ conOK `fcase0 (tt ∷ []) ⟩∷
  ⟨ conRow `psplit (tt ∷ []) ∣ conOK `psplit (tt ∷ []) ⟩∷
  ⟨ conRow `⌜Nat⌝ (tt ∷ []) ∣ conOK `⌜Nat⌝ (tt ∷ []) ⟩∷
  ⟨ conRow `⌜IMu⌝ (tt ∷ []) ∣ conOK `⌜IMu⌝ (tt ∷ []) ⟩∷
  ⟨ conRow `⌜Fin⌝ (tt ∷ []) ∣ conOK `⌜Fin⌝ (tt ∷ []) ⟩∷
  ⟨ conRow `⌜Unit⌝ (tt ∷ []) ∣ conOK `⌜Unit⌝ (tt ∷ []) ⟩∷
  ⟨ r⊢ref ∣ ok⊢ref ⟩∷
  []ᴿ
