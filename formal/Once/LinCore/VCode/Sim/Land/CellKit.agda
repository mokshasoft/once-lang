-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.CellKit — plan 0.159 (D740/D742): WHAT EVERY CALL THROUGH A CELL'S TRAMPOLINE
-- SHARES (`Land.OneShotCall`, `ManyUseCall`, `Observation`, `CellCopy`, `NuCopy`, `CellFree`, `NuFree`), each fact
-- over variables only, so that no landing elaborates it in its own context:
--
--   * `OTfn`: the trampoline table's fact (`Sim.Base.Assembly.BB.Owed.o-tfn`'s form);
--   * `frm-∘`: frames composed, nothing freed first; `hd-get`, `up-fresh`, `nd-lem`: the names;
--   * `steps-join`: the call's step, then the prologue's run (no two spellings of a run compared);
--   * `rebase`: the base moved back along the machine's run, the run an opaque equation.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_)
import Data.Nat
open import Data.Nat.Properties using (<⇒≢; m≤n+m)
open import Data.List.Base using (List; []; _∷_)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; [])
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)
open import Once.CCC.Label using (e-thunk)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Sim.Land.CellKit
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Key; BSig)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Lower fmt bw using (tl; idx)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (HFree; HFreeR)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (freshV; hd; module Lowering)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords

module CK {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; FrameOK; T₀)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; stepS; stepsS; findFn)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷; freshV-ge; freshV-end)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; module Frm)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base)

  -- ★ (D740) the trampoline table's fact
  OTfn : Set
  OTfn = ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK U) {g : VFun ℕ}
       → tramp (idx p) κ ≡ g ∷ [] → findFn P (e-thunk (tl (idx p))) ≡ just g

  -- frames composed: nothing freed, then `L`
  frm-∘ : ∀ {H H₁ H₂ : HeapLocation → Maybe W} {al al₁ al₂ : AllocState {FS}} {L}
        → Frm H H₁ al al₁ [] → Frm H₁ H₂ al₁ al₂ L → Frm H H₂ al al₂ L
  frm-∘ f₁ f₂ = record
    { h-miss = λ hl q → trans (Frm.h-miss f₂ hl q) (Frm.h-miss f₁ hl [])
    ; a-size = λ x → trans (Frm.a-size f₂ x) (Frm.a-size f₁ x)
    ; a-next = trans (Frm.a-next f₂) (Frm.a-next f₁)
    ; a-free = λ x q → trans (Frm.a-free f₂ x q) (Frm.a-free f₁ x []) }

  hd-get : ∀ (e : Env) ns {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
  hd-get e []       ()
  hd-get e (n ∷ ns) g =
    let (w′ , ws′ , eq , en , _) = gets-∷ e n ns g
    in trans en (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

  up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
  up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (m≤n+m c w)

  -- the contents' names are not the cell's, `0`
  nd-lem : ∀ w → All (λ d → ¬ 0 ≡ d) (proj₁ (freshV w 1))
  nd-lem w = Data.List.Relation.Unary.All.map (λ le → <⇒≢ le) (freshV-ge w 1)

  steps-join : ∀ (σ₀ : VState) {σ₁ σ₂ : VState} M → stepS P σ₀ ≡ σ₁ → stepsS P M σ₁ ≡ σ₂ → stepsS P (suc M) σ₀ ≡ σ₂
  steps-join σ₀ M e₁ e₂ = trans (cong (stepsS P M) e₁) e₂

  -- the base, moved back along the machine's run (no whnf of it)
  rebase : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n} {σ₁ σ₂ : VState} {k₀}
         → σ₁ ≡ σ₂ → (V : VRelated c r m n σ₂) → HFree c
         → (∀ {h} → InvH m r n h → Inj (VRelated.v-θ V) h) → HFreeR r → FrameOK σ₂ → BaseR c r m n σ₁ k₀
  rebase refl V hf ij hfr fok = base V hf ij hfr fok
