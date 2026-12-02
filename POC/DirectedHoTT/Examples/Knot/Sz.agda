-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★ THE SIZE of a term of the kernel's syntax,
-- object-level: the library fold (`Lib/TelFoldS`, `sizeAlg`) at the
-- Knot's signature.  No Knot-specific method is written: a sorted
-- syntax folds like a flat one.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.Sz (𝒮 : Defs) (wf : WfK 𝒮) where



open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax hiding ( Fin )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( conₗ; tag; Lt; _,ₚ_ )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Tel; Tels; NthT; dihN )
open import DirectedHoTT.Lib.TelAt 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( NthST )
open import DirectedHoTT.Lib.TelFold 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( sizeAlg; foldK )
open import DirectedHoTT.Lib.TelFoldS 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( sortFolds; ⊢foldₛ; fold-ιₛ )
open import DirectedHoTT.Lib.MethAt 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( methAt )
open import DirectedHoTT.Lib.Sorted 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Dₛₜ )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf

private
  variable
    Γ : Cx

-- the method: the size algebra, sort by sort
szM : RTm Γ
szM {Γ} = methAt (sortFolds sizeAlg (stels {Δ = Γ} KSig))

-- (the generic fold lemmas are stated at `Dₛₜ (stels KSig)`: unfold the description)
opaque
  unfolding SD
  ⊢szM : {Γ : Ctx} → Γ ⊢ szM ∷ MethTy (SI 2) KD Nat
  ⊢szM = ⊢foldₛ sizeAlg ⊢⌜Nat⌝ (sigOK KOK)

-- ★ `sz s d t`: the size of `t : K s d`
sz : ℕ → RTm Γ → RTm Γ → RTm Γ
sz s d t = ielim KD ((tag s) ,ₚ d) szM t

⊢sz : {Γ : Ctx} {s : ℕ} {d t : RTm ⌊ Γ ⌋} → Lt s 2 → Γ ⊢ d ∷ El ⌜Nat⌝ → Γ ⊢ t ∷ K s d → Γ ⊢ sz s d t ∷ Nat
⊢sz lt dd dt = ⊢ielim ⊢KI ⊢KD ty-Nat ⊢szM (⊢kix lt dd) (⊢SK→IMu {sg = KSig} dt)

-- ★ …and it computes, one node at a time: `1 + Σ (sizes of the recursive fields)`
opaque
  unfolding SD
  sz-con : {s c k : ℕ} {Ts : Tels (Γ ∙) c} {T : Tel (Γ ∙)} {d p : RTm Γ} →
           NthST (stels KSig) s Ts → NthT Ts k T →
           sz s d (conₗ k p) ⟶* nsuc (foldK sizeAlg T (dihN (single ((tag s) ,ₚ d)) T KD szM p))
  sz-con ns nt = fold-ιₛ sizeAlg ns nt
