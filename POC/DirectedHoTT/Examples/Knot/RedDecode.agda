-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★ THE REDUCTION JUDGEMENT IS EXACT (PLAN-FAITHFUL F6;
-- stage E1, SPIKE-GENERIC-SYNTAX §7.5): the converse of `RedAgree`.  A
-- closed normal inhabitant at a quoted judgement, at either sort, is one of
-- its subject's rows (`rows-dec`): a ξ row decodes to a congruence step at
-- its field (`XiDecode.decXi`, recursing below the inhabitant's size), a
-- contraction row to its contraction (generated: `RedCompDecode.compH⟶`/
-- `compH⟶ᵀ`).  One clause per subject form, none per former — the
-- template of `JudgeDecode`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.RedDecode (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( ⊥-elim )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Metatheory.LogicalRelation 𝒮 using ( IsNormal )
open import DirectedHoTT.Metatheory.Canonicity 𝒮 wf using ( sz; _≤_; ≤-refl )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( atᵍ; atʰ )
open import DirectedHoTT.Lib.Decode 𝒮 wf using ( rows-dec; rows-none )
open import DirectedHoTT.Lib.Size 𝒮 wf using ( Acc; acc; <-wf )
open import DirectedHoTT.Lib.RowsElim 𝒮 wf using ( rows-elim<; Handlers< )
open import DirectedHoTT.Examples.Knot.Terms 𝒮 wf using ( quoteTm; quoteTy )
open import DirectedHoTT.Examples.Knot.Quote 𝒮 wf using ( dep; quoteᴷ; quoteᴷᶠ )
open import DirectedHoTT.Examples.Knot.QuoteSig 𝒮 wf using ( q𝒮 )
open import DirectedHoTT.Examples.Knot.RedIx 𝒮 wf using ( module Redₘ; ix⟶; ix⟶ᵀ )
open import DirectedHoTT.Examples.Knot.XiRow 𝒮 wf core using ( ixR )
open import DirectedHoTT.Examples.Knot.Red 𝒮 wf core using ( module ⟶F; headCs; comp; fibR )
open import DirectedHoTT.Examples.Knot.XiDecode 𝒮 wf core using ( IHR; xiH )
open import DirectedHoTT.Examples.Knot.RedCompDecode 𝒮 wf core using ( compH⟶; compH⟶ᵀ )

private
  D : RTm ε
  D = ⟶F.DF q𝒮

  -- a former's contraction handlers, at either sort
  compH : {N : ℕ} (s : Srt) (c : KCon s) {Γ : Cx} (xs : G.⟦_⟧ KBSig (kfields c) Γ) (u : G.Tm KBSig s Γ) →
          Handlers< N Redₘ.J D (comp s c q𝒮 (dep Γ) (quoteᴷᶠ (kfields c) xs) (quoteᴷ u)) (G.node c xs ⟶ᴳ u)
  compH {N} tm c xs u = compH⟶ {N} c xs u
  compH {N} ty c xs u = compH⟶ᵀ {N} c xs u

decR : {N : ℕ} → Acc N → (s : Srt) {Γ : Cx} (t : G.Tm KBSig s Γ) {u : G.Tm KBSig s Γ} {k : RTm ε} → sz k ≤ N →
       ◇ ⊢ k ∷ IMu Redₘ.J D (ixR s (dep Γ) (quoteᴷ t) (quoteᴷ u)) → IsNormal k → t ⟶ᴳ u
decR (acc rs) .tm {Γ} (G.var x) {u} hk dk nk =
  ⊥-elim (rows-none (⟶F.fibF {s = 1} {k = 0} {q = q𝒮} {j = dep Γ} {c = quoteᴷ u} (atᵍ 1) (atʰ 0)) dk nk)
decR (acc rs) s {Γ} (G.node c xs) {u} hk dk nk =
  rows-elim< (rows-dec {I = Redₘ.J} {D = D} {Cs = headCs c q𝒮 (dep Γ) (quoteᴷᶠ (kfields c) xs) (quoteᴷ u)} (fibR c) dk nk)
    hk (xiH D ih c (kfields c) (λ i → i) xs u {q = q𝒮} (compH s c xs u))
  where
    ih : IHR D _
    ih s' t' {r = r} lt dr nr = decR (rs (sz r) lt) s' t' ≤-refl dr nr

-- the two sorts, by their old names
decRed : {Γ : Cx} (t : RTm Γ) {u : RTm Γ} {k : RTm ε} →
  ◇ ⊢ k ∷ IMu Redₘ.J (⟶F.DF q𝒮) (ix⟶ (dep Γ) (quoteTm t) (quoteTm u)) → IsNormal k → t ⟶ u
decRed t {k = k} dk nk = decR (<-wf (sz k)) tm t ≤-refl dk nk

decRedT : {Γ : Cx} (t : RTy Γ) {u : RTy Γ} {k : RTm ε} →
  ◇ ⊢ k ∷ IMu Redₘ.J (⟶F.DF q𝒮) (ix⟶ᵀ (dep Γ) (quoteTy t) (quoteTy u)) → IsNormal k → t ⟶ᵀ u
decRedT t {k = k} dk nk = decR (<-wf (sz k)) ty t ≤-refl dk nk
