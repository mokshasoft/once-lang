-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.FreeKeepsReturnStack (was `VFrameKR`, T4b) — plan 0.159 R2b (D692, O4): ★ THE FRAME OVER THE
-- RETURN STACK. The suspended frames' names (`VCode.Sim.Relation.KR`'s `kr-call`) keep
-- their words when the heap and the allocator change only at blocks none of
-- the frames' values hold (`VCode.Sim.FreeKeepsWords.Frm`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List using (List; [])
open import Data.Maybe.Base using (Maybe)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
import Relation.Binary.PropositionalEquality
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Sim.FreeKeepsReturnStack
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Core.Values fmt bw using (Id; MV)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; []ᵉ; vw; ln; Stk; []ˢ; _∷ˢ_)
import Data.List.Relation.Unary.All
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ; frm; _∷ⁱ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.FreeKeepsWords

module K {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) Relation.Binary.PropositionalEquality.refl using (U)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (KR; kr-main; kr-loop; kr-while; kr-call; T₀)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; AllE; AllS; allE-map; allS-map; envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off)
  open Rel {FS} U wordOf using (W)

  -- (D730) every value of every saved frame satisfies `Q`
  AllR : (∀ {A} → MV A → Set) → ∀ {U′} → Ret U′ T₀ → Set
  AllR Q []ʳ              = ⊤
  AllR Q (frm k es os r)  = AllE Q es × AllS Q os × AllR Q r
  AllR Q (k ∷ⁱ r)         = AllR Q r

  allR-map : ∀ {P Q : ∀ {A} → MV A → Set} → (∀ {A} (w : MV A) → P w → Q w) → ∀ {U′} (r : Ret U′ T₀) → AllR P r → AllR Q r
  allR-map f []ʳ              _            = tt
  allR-map f (frm k es os r)  (pe , ps , pr) = allE-map f es pe , allS-map f os ps , allR-map f r pr
  allR-map f (k ∷ⁱ r)         pr           = allR-map f r pr

  -- every value of every saved frame off `L`
  OffR : (Id → ℕ) → List ℕ → ∀ {U′} → Ret U′ T₀ → Set
  OffR θ L = AllR (λ w → Off θ w L)

  -- nothing is off the empty list (a frame change that frees nothing)
  off[] : ∀ {θ A} (v : MV A) → Off θ v []
  off[] v _ _ _ = Data.List.Relation.Unary.All.[]

  offE[] : ∀ {θ Es} (es : Slots Es) → OffE θ [] es
  offE[] []ᵉ         = tt
  offE[] (vw v es)   = off[] v , offE[] es
  offE[] (ln v x es) = (λ _ _ _ → Data.List.Relation.Unary.All.[]) , offE[] es

  offS[] : ∀ {θ S} (os : Stk S) → OffS θ [] os
  offS[] []ˢ       = tt
  offS[] (v ∷ˢ os) = off[] v , offS[] os

  offR[] : ∀ {θ U′} (r : Ret U′ T₀) → OffR θ [] r
  offR[] []ʳ             = tt
  offR[] (frm {t = t} {Es = Es} k es os r) = offE[] es , offS[] os , offR[] r
  offR[] (k ∷ⁱ r)        = offR[] r

  -- ★ the return stack's relation, kept
  kr-frame : ∀ {θ : Id → ℕ} {H H′ : HeapLocation → Maybe W} {al al′ : AllocState {FS}} {L : List ℕ} → Frm H H′ al al′ L
           → ∀ {F U′ κ} {r : Ret U′ T₀} {st} → OffR θ L r → KR (θ , H , al) F κ r st → KR (θ , H′ , al′) F κ r st
  kr-frame fm _ kr-main = kr-main
  kr-frame fm o (kr-loop ρ L pl sz kr) = kr-loop ρ L pl sz (kr-frame fm o kr)
  kr-frame fm o (kr-while ρ L wl sz w kr) = kr-while ρ L wl sz w (kr-frame fm o kr)
  kr-frame fm {r = frm k es os r} (oe , os′ , or) (kr-call ρ L e₁ e₂ e₃ pe po c rf be bs bl kr) =
    kr-call ρ L e₁ e₂ e₃ (envN-frame fm _ es oe pe) (stkN-frame fm _ os os′ po) c rf be bs bl (kr-frame fm or kr)
