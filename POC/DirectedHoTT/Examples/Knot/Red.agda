-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★ THE REDUCTION FAMILY, as its table (stage E1,
-- SPIKE-GENERIC-SYNTAX §7.5).
--
-- ONE family over both sorts, as the Spec has one relation (`_⟶ᴳ_`): a
-- former's row is its generic ξ rows (`Knot/XiRow`, one per recursive field,
-- in field order) followed by its contraction rows (generated:
-- `RedRowsTm`/`RedRowsTy`, `comp⟶`/`comp⟶ᵀ`).  The table is one line per
-- former; the variable has no row.  The row law at a former is OPAQUE
-- (`RowLaw`, read through `rowLaw`): transparent, a constructor's type
-- unfolds the whole table (opaque-law-in-constructor-type).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.Red (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst )
open import Agda.Builtin.Nat using ( zero; suc; _+_ ) renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( Cons; subC; tag; AllD; []ᵈ; _,ₚ_; conₗ; Nth )
  renaming ( [] to []ᶜ; _∷_ to _∷ᶜ_ )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( PayV )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( ⌜_⌝ᵗ )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( SI; SD; nsucs; Args; ⊢conSyn; nthSh-ok; nthG-ok )
open import DirectedHoTT.Lib.SynFib 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Row; ⊢conRowₖ )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( K; KSig; KOK; TyShs; TmShs )
open import DirectedHoTT.Examples.Knot.Lookup 𝒮 wf using ( rows; ⊢rows )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( rows-sub'; ⊢payK )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( ⌜S⌝ )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix; kshape; KPos; kpos; kg )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( ltK )
open import DirectedHoTT.Examples.Knot.QSig 𝒮 wf using ( ⌜QSig⌝ )
open import DirectedHoTT.Examples.Knot.RedIx 𝒮 wf using ( module Redₘ; ⊢tgt; ⊢toCR )
open import DirectedHoTT.Examples.Knot.XiRow 𝒮 wf core
  using ( FldK; fldAt; setAt; ixR; ⊢ixR; xiRow; nrec; xiCs; xiCs-sub; xpos; nthXi; Flds⊢; ⊢flds; xiAll; ⊢xiPay )
open import DirectedHoTT.Examples.Knot.RedRowsTm 𝒮 wf core using ( ncomp⟶; comp⟶; comp⟶-sub; compAll⟶ )
open import DirectedHoTT.Examples.Knot.RedRowsTy 𝒮 wf core using ( ncomp⟶ᵀ; comp⟶ᵀ; comp⟶ᵀ-sub; compAll⟶ᵀ )
open Redₘ using ( RowOK; RowsOK; ⟨_∣_⟩∷_; ⟨_∣∀_⟩∷_; []ᴿ; RowsOKG; _∷ᴳ_; []ᴳ; rowIn )

private
  variable
    Δ Θ : Cx

------------------------------------------------------------------------
-- 1. A former's contraction rows, at either sort
------------------------------------------------------------------------

ncomp : (s : Srt) → KCon s → ℕ
ncomp ty = ncomp⟶ᵀ
ncomp tm = ncomp⟶

comp : (s : Srt) (c : KCon s) → RTm Δ → RTm Δ → RTm Δ → RTm Δ → Cons Δ (ncomp s c)
comp ty = comp⟶ᵀ
comp tm = comp⟶

comp-sub : (s : Srt) (c : KCon s) (σ : Sub Δ Θ) (q j p X : RTm Δ) →
           subC σ (comp s c q j p X) ≡ comp s c (subTm σ q) (subTm σ j) (subTm σ p) (subTm σ X)
comp-sub ty = comp⟶ᵀ-sub
comp-sub tm = comp⟶-sub

compAll : (s : Srt) (c : KCon s) {Ξ : Ctx} {q j p X : RTm ⌊ Ξ ⌋} → Ξ ⊢ q ∷ El ⌜QSig⌝ → Ξ ⊢ j ∷ El ⌜Nat⌝ →
          Ξ ⊢ p ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ X ∷ El (Redₘ.Cat ((tag (srtK s)) ,ₚ j)) →
          AllD Ξ Redₘ.J (comp s c q j p X)
compAll ty = compAll⟶ᵀ
compAll tm = compAll⟶

------------------------------------------------------------------------
-- 2. ★ A former's row: its ξ rows, then its contractions
------------------------------------------------------------------------

headCs : ∀ {s} (c : KCon s) → RTm Δ → RTm Δ → RTm Δ → RTm Δ → Cons Δ (nrec c (kfields c) + ncomp s c)
headCs {s = s} c q j p X = xiCs c (kfields c) (λ i → i) q j p X (comp s c q j p X)

headCs-sub : ∀ {s} (c : KCon s) (σ : Sub Δ Θ) (q j p X : RTm Δ) →
             subC σ (headCs c q j p X) ≡ headCs c (subTm σ q) (subTm σ j) (subTm σ p) (subTm σ X)
headCs-sub {s = s} c σ q j p X = xiCs-sub c (kfields c) (λ i → i) σ q j p X (comp-sub s c σ q j p X)

headRow : ∀ {s} → KCon s → Row
headRow c = record
  { R     = λ q j p X → rows (headCs c q j p X)
  ; R-sub = λ σ q j p X → trans (rows-sub' σ (headCs c q j p X)) (cong rows (headCs-sub c σ q j p X)) }

headAll : ∀ {s} (c : KCon s) {Ξ : Ctx} {q j p X : RTm ⌊ Ξ ⌋} → Ξ ⊢ q ∷ El ⌜QSig⌝ → Ξ ⊢ j ∷ El ⌜Nat⌝ →
          Ξ ⊢ p ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ X ∷ El (Redₘ.Cat ((tag (srtK s)) ,ₚ j)) →
          AllD Ξ Redₘ.J (headCs c q j p X)
headAll {s} c {q = q} dq dj dp dX =
  xiAll c (kfields c) (λ i → i) {q = q} dj (⊢flds (kfields c) dp) (⊢tgt {s = srtK s} dX) (compAll s c dq dj dp dX)

headOK : ∀ {s} (c : KCon s) → RowOK (srtK s) (kshape c) (headRow c)
headOK c {q = q} {j} {p} {X} dq dj dp dX = ⊢rows {Cs = headCs c q j p X} Redₘ.⊢J (headAll c dq dj dp dX)

------------------------------------------------------------------------
-- 3. ★ THE TABLE: one line per former
------------------------------------------------------------------------

noRow : Row
noRow = record { R = λ q j p c → rows []ᶜ ; R-sub = λ σ q j p c → refl }

noOK : (s : ℕ) (sh : _) → RowOK s sh noRow
noOK s sh dq dj dp dc = ⊢rows {Cs = []ᶜ} Redₘ.⊢J []ᵈ

rows⟶ᵀ : RowsOK 0 TyShs
rows⟶ᵀ =
  ⟨ headRow `base ∣ headOK `base ⟩∷
  ⟨ headRow `U ∣ headOK `U ⟩∷
  ⟨ headRow `Π ∣ headOK `Π ⟩∷
  ⟨ headRow `Σ' ∣ headOK `Σ' ⟩∷
  ⟨ headRow `El ∣ headOK `El ⟩∷
  ⟨ headRow `Hom ∣ headOK `Hom ⟩∷
  ⟨ headRow `Unit ∣ headOK `Unit ⟩∷
  ⟨ headRow `Nat ∣ headOK `Nat ⟩∷
  ⟨ headRow `Id ∣ headOK `Id ⟩∷
  ⟨ headRow `IMu ∣ headOK `IMu ⟩∷
  ⟨ headRow `Desc ∣ headOK `Desc ⟩∷
  ⟨ headRow `DIh ∣ headOK `DIh ⟩∷
  ⟨ headRow `Fin ∣ headOK `Fin ⟩∷
  []ᴿ

rows⟶ : RowsOK 1 TmShs
rows⟶ =
  ⟨ noRow ∣∀ noOK ⟩∷
  ⟨ headRow `lam ∣ headOK `lam ⟩∷
  ⟨ headRow `app ∣ headOK `app ⟩∷
  ⟨ headRow `pair ∣ headOK `pair ⟩∷
  ⟨ headRow `absurd ∣ headOK `absurd ⟩∷
  ⟨ headRow `ordtr ∣ headOK `ordtr ⟩∷
  ⟨ headRow `fst ∣ headOK `fst ⟩∷
  ⟨ headRow `snd ∣ headOK `snd ⟩∷
  ⟨ headRow `⌜base⌝ ∣ headOK `⌜base⌝ ⟩∷
  ⟨ headRow `⌜Π⌝ ∣ headOK `⌜Π⌝ ⟩∷
  ⟨ headRow `⌜Σ⌝ ∣ headOK `⌜Σ⌝ ⟩∷
  ⟨ headRow `⌜Hom⌝ ∣ headOK `⌜Hom⌝ ⟩∷
  ⟨ headRow `hrefl ∣ headOK `hrefl ⟩∷
  ⟨ headRow `tr ∣ headOK `tr ⟩∷
  ⟨ headRow `ap ∣ headOK `ap ⟩∷
  ⟨ headRow `⌜Id⌝ ∣ headOK `⌜Id⌝ ⟩∷
  ⟨ headRow `idrefl ∣ headOK `idrefl ⟩∷
  ⟨ headRow `jsub ∣ headOK `jsub ⟩∷
  ⟨ headRow `unit ∣ headOK `unit ⟩∷
  ⟨ headRow `nzero ∣ headOK `nzero ⟩∷
  ⟨ headRow `nsuc ∣ headOK `nsuc ⟩∷
  ⟨ headRow `natrec ∣ headOK `natrec ⟩∷
  ⟨ headRow `con ∣ headOK `con ⟩∷
  ⟨ headRow `ielim ∣ headOK `ielim ⟩∷
  ⟨ headRow `dι ∣ headOK `dι ⟩∷
  ⟨ headRow `dσ ∣ headOK `dσ ⟩∷
  ⟨ headRow `dρ ∣ headOK `dρ ⟩∷
  ⟨ headRow `dpay ∣ headOK `dpay ⟩∷
  ⟨ headRow `dih ∣ headOK `dih ⟩∷
  ⟨ headRow `fzero ∣ headOK `fzero ⟩∷
  ⟨ headRow `fsuc ∣ headOK `fsuc ⟩∷
  ⟨ headRow `fcase ∣ headOK `fcase ⟩∷
  ⟨ headRow `fcase0 ∣ headOK `fcase0 ⟩∷
  ⟨ headRow `psplit ∣ headOK `psplit ⟩∷
  ⟨ headRow `⌜Nat⌝ ∣ headOK `⌜Nat⌝ ⟩∷
  ⟨ headRow `⌜IMu⌝ ∣ headOK `⌜IMu⌝ ⟩∷
  ⟨ headRow `⌜Fin⌝ ∣ headOK `⌜Fin⌝ ⟩∷
  ⟨ headRow `⌜Unit⌝ ∣ headOK `⌜Unit⌝ ⟩∷
  ⟨ headRow `ref ∣ headOK `ref ⟩∷
  []ᴿ

rowsR : RowsOKG zero KSig
rowsR = rows⟶ᵀ ∷ᴳ rows⟶ ∷ᴳ []ᴳ

module ⟶F = Redₘ.FamilyT rowsR

------------------------------------------------------------------------
-- 4. The judgement, at either sort, and its code (OPAQUE)
------------------------------------------------------------------------

KR : Srt → RTm Δ → RTm Δ → RTm Δ → RTm Δ → RTy Δ
KR s q d t u = ⟶F.KF q (ixR s d t u)

K⟶ K⟶ᵀ : RTm Δ → RTm Δ → RTm Δ → RTm Δ → RTy Δ
K⟶  = KR tm
K⟶ᵀ = KR ty

opaque
  ⌜KR⌝ : Srt → RTm Δ → RTm Δ → RTm Δ → RTm Δ → RTm Δ
  ⌜KR⌝ s q d t u = ⌜IMu⌝ Redₘ.J (⟶F.DF q) (ixR s d t u)

  ⊢⌜KR⌝ : {Ξ : Ctx} (s : Srt) {q d t u : RTm ⌊ Ξ ⌋} → Ξ ⊢ q ∷ El ⌜QSig⌝ → Ξ ⊢ d ∷ El ⌜Nat⌝ →
          Ξ ⊢ t ∷ K (srtK s) d → Ξ ⊢ u ∷ K (srtK s) d → Ξ ⊢ ⌜KR⌝ s q d t u ∷ U
  ⊢⌜KR⌝ s dq dd dt du = ⊢⌜IMu⌝ Redₘ.⊢J (⟶F.⊢DF dq) (⊢ixR s dd dt du)

  ⌜KR⌝-sub : (s : Srt) (σ : Sub Δ Θ) (q d t u : RTm Δ) →
             subTm σ (⌜KR⌝ s q d t u) ≡ ⌜KR⌝ s (subTm σ q) (subTm σ d) (subTm σ t) (subTm σ u)
  ⌜KR⌝-sub ty σ q d t u = cong₂ (λ I D → ⌜IMu⌝ I D (ixR ty (subTm σ d) (subTm σ t) (subTm σ u))) (Redₘ.J-sub σ) (⟶F.DF-sub σ q)
  ⌜KR⌝-sub tm σ q d t u = cong₂ (λ I D → ⌜IMu⌝ I D (ixR tm (subTm σ d) (subTm σ t) (subTm σ u))) (Redₘ.J-sub σ) (⟶F.DF-sub σ q)

  El-⌜KR⌝ : {s : Srt} {q d t u : RTm Δ} → El (⌜KR⌝ s q d t u) ≅ᵀ KR s q d t u
  El-⌜KR⌝ = credᵀ El-⌜IMu⌝

-- the two fibres' codes, by their old names
⌜⟶⌝ ⌜⟶ᵀ⌝ : RTm Δ → RTm Δ → RTm Δ → RTm Δ → RTm Δ
⌜⟶⌝  = ⌜KR⌝ tm
⌜⟶ᵀ⌝ = ⌜KR⌝ ty

⊢⌜⟶⌝ : {Ξ : Ctx} {q d t u : RTm ⌊ Ξ ⌋} → Ξ ⊢ q ∷ El ⌜QSig⌝ → Ξ ⊢ d ∷ El ⌜Nat⌝ → Ξ ⊢ t ∷ K 1 d → Ξ ⊢ u ∷ K 1 d → Ξ ⊢ ⌜⟶⌝ q d t u ∷ U
⊢⌜⟶⌝ = ⊢⌜KR⌝ tm

⊢⌜⟶ᵀ⌝ : {Ξ : Ctx} {q d t u : RTm ⌊ Ξ ⌋} → Ξ ⊢ q ∷ El ⌜QSig⌝ → Ξ ⊢ d ∷ El ⌜Nat⌝ → Ξ ⊢ t ∷ K 0 d → Ξ ⊢ u ∷ K 0 d → Ξ ⊢ ⌜⟶ᵀ⌝ q d t u ∷ U
⊢⌜⟶ᵀ⌝ = ⊢⌜KR⌝ ty

⌜⟶⌝-sub : (σ : Sub Δ Θ) (q d t u : RTm Δ) → subTm σ (⌜⟶⌝ q d t u) ≡ ⌜⟶⌝ (subTm σ q) (subTm σ d) (subTm σ t) (subTm σ u)
⌜⟶⌝-sub = ⌜KR⌝-sub tm

⌜⟶ᵀ⌝-sub : (σ : Sub Δ Θ) (q d t u : RTm Δ) → subTm σ (⌜⟶ᵀ⌝ q d t u) ≡ ⌜⟶ᵀ⌝ (subTm σ q) (subTm σ d) (subTm σ t) (subTm σ u)
⌜⟶ᵀ⌝-sub = ⌜KR⌝-sub ty

El-⌜⟶⌝ : {q d t u : RTm Δ} → El (⌜⟶⌝ q d t u) ≅ᵀ K⟶ q d t u
El-⌜⟶⌝ = El-⌜KR⌝

El-⌜⟶ᵀ⌝ : {q d t u : RTm Δ} → El (⌜⟶ᵀ⌝ q d t u) ≅ᵀ K⟶ᵀ q d t u
El-⌜⟶ᵀ⌝ = El-⌜KR⌝

------------------------------------------------------------------------
-- 5. ★ The fibre at a former IS its row (the lookup law, opaque)
------------------------------------------------------------------------

rowR : ℕ → ℕ → Row
rowR = rowIn rowsR

opaque
  RowLaw : ∀ {s} → KCon s → Set
  RowLaw {s} c = ∀ {Δ} (q j p X : RTm Δ) → Row.R (rowR (srtK s) (kix c)) q j p X ≡ rows (headCs c q j p X)

  rowLaw : ∀ {s} {c : KCon s} → RowLaw c → ∀ {Δ} (q j p X : RTm Δ) →
           Row.R (rowR (srtK s) (kix c)) q j p X ≡ rows (headCs c q j p X)
  rowLaw e = e

opaque
  unfolding RowLaw
  rowLawV : ∀ {s} (c : KCon s) → RowLaw c
  rowLawV `base = λ q j p X → refl
  rowLawV `U = λ q j p X → refl
  rowLawV `Π = λ q j p X → refl
  rowLawV `Σ' = λ q j p X → refl
  rowLawV `El = λ q j p X → refl
  rowLawV `Hom = λ q j p X → refl
  rowLawV `Unit = λ q j p X → refl
  rowLawV `Nat = λ q j p X → refl
  rowLawV `Id = λ q j p X → refl
  rowLawV `IMu = λ q j p X → refl
  rowLawV `Desc = λ q j p X → refl
  rowLawV `DIh = λ q j p X → refl
  rowLawV `Fin = λ q j p X → refl
  rowLawV `lam = λ q j p X → refl
  rowLawV `app = λ q j p X → refl
  rowLawV `pair = λ q j p X → refl
  rowLawV `absurd = λ q j p X → refl
  rowLawV `ordtr = λ q j p X → refl
  rowLawV `fst = λ q j p X → refl
  rowLawV `snd = λ q j p X → refl
  rowLawV `⌜base⌝ = λ q j p X → refl
  rowLawV `⌜Π⌝ = λ q j p X → refl
  rowLawV `⌜Σ⌝ = λ q j p X → refl
  rowLawV `⌜Hom⌝ = λ q j p X → refl
  rowLawV `hrefl = λ q j p X → refl
  rowLawV `tr = λ q j p X → refl
  rowLawV `ap = λ q j p X → refl
  rowLawV `⌜Id⌝ = λ q j p X → refl
  rowLawV `idrefl = λ q j p X → refl
  rowLawV `jsub = λ q j p X → refl
  rowLawV `unit = λ q j p X → refl
  rowLawV `nzero = λ q j p X → refl
  rowLawV `nsuc = λ q j p X → refl
  rowLawV `natrec = λ q j p X → refl
  rowLawV `con = λ q j p X → refl
  rowLawV `ielim = λ q j p X → refl
  rowLawV `dι = λ q j p X → refl
  rowLawV `dσ = λ q j p X → refl
  rowLawV `dρ = λ q j p X → refl
  rowLawV `dpay = λ q j p X → refl
  rowLawV `dih = λ q j p X → refl
  rowLawV `fzero = λ q j p X → refl
  rowLawV `fsuc = λ q j p X → refl
  rowLawV `fcase = λ q j p X → refl
  rowLawV `fcase0 = λ q j p X → refl
  rowLawV `psplit = λ q j p X → refl
  rowLawV `⌜Nat⌝ = λ q j p X → refl
  rowLawV `⌜IMu⌝ = λ q j p X → refl
  rowLawV `⌜Fin⌝ = λ q j p X → refl
  rowLawV `⌜Unit⌝ = λ q j p X → refl
  rowLawV `ref = λ q j p X → refl

fibR : {q j : RTm Δ} → ∀ {s} (c : KCon s) {p X : RTm Δ} →
       app (⟶F.DF q) (ixR s j (conₗ (kix c) p) X) ⟶* rows (headCs c q j p X)
fibR {q = q} {j} {s} c {p} {X} =
  subst (λ R → app (⟶F.DF q) (ixR s j (conₗ (kix c) p) X) ⟶* R) (rowLaw (rowLawV c) q j p X)
    (⟶F.fibF {s = srtK s} {k = kix c} {q = q} {j = j} {p = p} {c = X} (kg s) (KPos.pos (kpos c)))

------------------------------------------------------------------------
-- 6. ★ Every ξ rule's constructor, once
------------------------------------------------------------------------

-- the payload's typing, field by field, as quotation gives it
argsPay : ∀ {s} (c : KCon s) {Ξ : Ctx} {j p : RTm ⌊ Ξ ⌋} → Ξ ⊢ j ∷ El ⌜Nat⌝ → Args Ξ 2 KSig j (kshape c) p →
          Ξ ⊢ p ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ j) (SI 2) (SD KSig)
argsPay {s} c dj as = ⊢payK (ltK s) (nthSh-ok (nthG-ok KOK (kg s)) (KPos.pos (kpos c))) dj as

conXi : ∀ {s} (c : KCon s) {s' : Srt} {b : ℕ} (i : FldK (kfields c) s' b) {Ξ : Ctx} {q j p X e r w : RTm ⌊ Ξ ⌋} →
        Ξ ⊢ q ∷ El ⌜QSig⌝ → Ξ ⊢ j ∷ El ⌜Nat⌝ → Args Ξ 2 KSig j (kshape c) p → Ξ ⊢ X ∷ K (srtK s) j →
        Ξ ⊢ e ∷ K (srtK s') (nsucs b j) →
        Ξ ⊢ r ∷ KR s' q (nsucs b j) (fldAt i p) e →
        Ξ ⊢ w ∷ El (⌜Id⌝ (⌜S⌝ s j) X (conₗ (kix c) (setAt i p e))) →
        Ξ ⊢ conₗ (xpos c i) (pair e (pair r (pair w unit))) ∷ KR s q j (conₗ (kix c) p) X
conXi {s} c i {q = q} {j} {p} {X} dq dj as dX de dr dw =
  ⊢conRowₖ {c = nrec c (kfields c) + ncomp s c} {Cs = headCs c q j p X} (nthXi c (kfields c) (λ i' → i') i q j p X) Redₘ.⊢J (⟶F.⊢DF dq)
    (⊢ixR s dj (⊢conSyn KOK (kg s) (KPos.pos (kpos c)) dj as) dX) (fibR c) (headAll c dq dj (argsPay c dj as) (⊢toCR dX))
    (⊢xiPay c i {q = q} (⟶F.⊢DF dq) dj (⊢flds (kfields c) (argsPay c dj as)) dX de dr dw)
