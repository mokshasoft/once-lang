-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ STAGE d3a (SPIKE-GENERIC-SYNTAX §7.4, S5's switch):
-- the QUOTATION of the kernel's syntax into the Knot, generic over
-- `KBSig`: ONE recursion on `node`/`var`, no clause per former.
--
--   var x       ↦  kvar (the variable as a `Fin` of the depth)
--   node c xs   ↦  conₗ (kix c) (the fields' quotations, a `fnat` field
--                  as an object numeral)
--
-- D0 (`Knot/ConTags`) proved the Knot's tags ARE `kix c`, so on every
-- former this reduces to the generated `kX …` (`Knot/Terms`): the
-- generated quotation can be this one.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.Quote (𝒮 : Defs) (wf : WfK 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; cong )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢-cast )
import DirectedHoTT.Spec.Bind as G
open G using ( _⋯_; ⟨⟩; _,ᶠ_ )
open import DirectedHoTT.Lib.NatCode 𝒮 (Defs.size 𝒮) using ( toI; fromI; ⊢isuc )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( nsucs; Args; a[]; a-rec; a-nat; a-v; ⊢conSyn; atᵍ; atʰ )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( conₗ )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( KSig; KOK; K; TmShs; kvar )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix; shOf; KPos; kpos; kg )

------------------------------------------------------------------------
-- Depths, numerals, variables
------------------------------------------------------------------------

-- the depth of a context, as an object numeral
dep : Cx → {Θ : Cx} → RTm Θ
dep ε       = nzero
dep (Γ ∙)   = nsuc (dep Γ)

⊢dep' : (Γ : Cx) {Θ : Ctx} → Θ ⊢ dep Γ ∷ El ⌜Nat⌝
⊢dep' ε       = toI ⊢nzero
⊢dep' (Γ ∙)   = ⊢isuc (⊢dep' Γ)

dep-⋯ : (Γ : Cx) (k : ℕ) {Θ : Cx} → dep (Γ ⋯ k) {Θ} ≡ nsucs k (dep Γ)
dep-⋯ Γ zero    = refl
dep-⋯ Γ (suc k) = cong nsuc (dep-⋯ Γ k)

-- a meta-level natural, as an object numeral
quoteℕ : ℕ → {Θ : Cx} → RTm Θ
quoteℕ zero    = nzero
quoteℕ (suc n) = nsuc (quoteℕ n)

⊢quoteℕ : (n : ℕ) {Θ : Ctx} → Θ ⊢ quoteℕ n ∷ El ⌜Nat⌝
⊢quoteℕ zero    = toI ⊢nzero
⊢quoteℕ (suc n) = ⊢isuc (⊢quoteℕ n)

-- a variable is a `Fin` of the depth
quoteVar : {Γ : Cx} → Var Γ → {Θ : Cx} → RTm Θ
quoteVar {Γ ∙} vz     = fzero
quoteVar {Γ ∙} (vs x) = fsuc (quoteVar x)

⊢quoteVar : {Γ : Cx} (x : Var Γ) {Θ : Ctx} → Θ ⊢ quoteVar x ∷ Fin (dep Γ)
⊢quoteVar {Γ ∙} vz     = ⊢fzero (fromI (⊢dep' Γ))
⊢quoteVar {Γ ∙} (vs x) = ⊢fsuc (⊢quoteVar x)

------------------------------------------------------------------------
-- ★ THE QUOTATION, once
------------------------------------------------------------------------

quoteᴷ  : ∀ {s Γ} → G.Tm KBSig s Γ → {Θ : Cx} → RTm Θ
quoteᴷᶠ : ∀ {Γ} (fs : List (G.Field Srt)) → G.⟦_⟧ KBSig fs Γ → {Θ : Cx} → RTm Θ

quoteᴷ (G.var x)     = kvar (quoteVar x)
quoteᴷ (G.node c xs) = conₗ (kix c) (quoteᴷᶠ (kfields c) xs)

quoteᴷᶠ []                                     _          = unit
quoteᴷᶠ (G.fld s zero ∷ fs)                    (a ,ᶠ xs)  = pair (quoteᴷ a) (quoteᴷᶠ fs xs)
quoteᴷᶠ (G.fld s (suc zero) ∷ fs)              (a ,ᶠ xs)  = pair (quoteᴷ a) (quoteᴷᶠ fs xs)
quoteᴷᶠ (G.fld s (suc (suc zero)) ∷ fs)        (a ,ᶠ xs)  = pair (quoteᴷ a) (quoteᴷᶠ fs xs)
quoteᴷᶠ (G.fld s (suc (suc (suc k))) ∷ fs)     (a ,ᶠ xs)  = pair (quoteᴷ a) (quoteᴷᶠ fs xs)
quoteᴷᶠ (G.fnat ∷ fs)                          (n ,ᶠ xs)  = pair (quoteℕ n) (quoteᴷᶠ fs xs)

-- its typing: a term of depth `|Γ|` is a Knot term at `(sort, |Γ|)`
⊢quoteᴷ  : ∀ {s Γ} (t : G.Tm KBSig s Γ) {Θ : Ctx} → Θ ⊢ quoteᴷ t ∷ K (srtK s) (dep Γ)
⊢quoteᴷᶠ : ∀ {Γ} (fs : List (G.Field Srt)) (xs : G.⟦_⟧ KBSig fs Γ) {Θ : Ctx} →
           Args Θ 2 KSig (dep Γ) (shOf fs) (quoteᴷᶠ fs xs)

⊢quoteᴷ {Γ = Γ} (G.var x)     = ⊢conSyn {sg = KSig} {shs = TmShs} KOK (atᵍ 1) (atʰ 0) (⊢dep' Γ) (a-v (⊢quoteVar x))
⊢quoteᴷ {s} {Γ} (G.node c xs) = ⊢conSyn KOK (kg s) (KPos.pos (kpos c)) (⊢dep' Γ) (⊢quoteᴷᶠ (kfields c) xs)

⊢quoteᴷᶠ []                                 _         = a[]
⊢quoteᴷᶠ (G.fld s zero ∷ fs)                (a ,ᶠ xs) = a-rec (⊢quoteᴷ a) (⊢quoteᴷᶠ fs xs)
⊢quoteᴷᶠ (G.fld s (suc zero) ∷ fs)          (a ,ᶠ xs) = a-rec (⊢quoteᴷ a) (⊢quoteᴷᶠ fs xs)
⊢quoteᴷᶠ (G.fld s (suc (suc zero)) ∷ fs)    (a ,ᶠ xs) = a-rec (⊢quoteᴷ a) (⊢quoteᴷᶠ fs xs)
⊢quoteᴷᶠ {Γ} (G.fld s (suc (suc (suc k))) ∷ fs) (a ,ᶠ xs) =
  a-rec (⊢-cast (cong (K (srtK s)) (dep-⋯ Γ (suc (suc (suc k))))) (⊢quoteᴷ a)) (⊢quoteᴷᶠ fs xs)
⊢quoteᴷᶠ (G.fnat ∷ fs)                      (n ,ᶠ xs) = a-nat (⊢quoteℕ n) (⊢quoteᴷᶠ fs xs)
