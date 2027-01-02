-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.PrimNull (was `VPrimNull`, T4b) — plan 0.159 R2b (D622, D731, D734): ★ THE PRIMS
-- LOWERED TO CODE WHOSE STEP `VCode.Sim.PrimDone` LEAVES (`¬ PrimDone g`): exactly a
-- node built or taken apart at a null-nil layout. Every other prim is
-- refuted: one done (`PrimDone`), one lowered to a renaming (the point's
-- `ptRen` is code), or one no lowered code holds (`PrimIn ⊥`). The two left
-- land by `VCode.Sim.Step.NodeInNullNil.land-in-null`, `VCode.Sim.Step.NodeOutNullNil.land-outμ-null`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.PrimNull
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; lid; _∘l_; _⊗l_; ρl; ρl⁻; lul; lul⁻; lassoc; lassoc⁻; lswap; dup; drop; linl; linr; lcase; lzero; ldist; lIn; lOutμ; lcata; lclo; lapp; lend; blift; bcopy; llam; llamω; lev; llamωᶜ; levω; lunf; lout; lconst; lop; liter)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; prim)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Core.Values fmt bw using (MV; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ; module In)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (MuLay; muLay; lay-cell; lay-null; renP; code; Nm; module Lowering)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At)
open import Once.LinCore.VCode.Sim.PrimDone fmt bw using (PrimDone; cell-in; cell-out; d-inl; d-inr; d-const; d-lam; d-lamω; d-lamωᶜ; d-unf; d-op; d-bsw)
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV; isSwap; is-inr; is-inl)
open import Data.Bool.Base using (T; true)
open import Once.LinCore.VCode.Compile.While fmt bw using (quietP)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Base.Prim
import Once.LinCore.VCode.Sim.Step.Prim
import Once.LinCore.VCode.Sim.Step.NodeInNullNil
import Once.LinCore.VCode.Sim.Step.NodeOutNullNil

-- ★ the prims left: a node built or taken apart at a null-nil layout
data NullPrim {Γ} : ∀ {A B} → LTm Γ A B → Set where
  n-in  : ∀ {F₁} → muLay F₁ ≡ lay-null → NullPrim {Γ} (lIn {F = F₁} {One})
  n-out : ∀ {F₁} → muLay F₁ ≡ lay-null → NullPrim {Γ} (lOutμ {F = F₁} {One})

-- (plan 0.159, ana Part B, B3) no null layout's prim is quiet: none in a while's test
null-quiet : ∀ {Γ A B} {g : LTm Γ A B} → NullPrim g → quietP g ≡ true → ⊥
null-quiet (n-in _) ()
null-quiet (n-out _) ()

module PN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (PrimIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; VPnt; vp-low)
  open At U ncty using (vlow)
  open Lowering U ncty using (topO)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module BaseR; module L)
  open Once.LinCore.VCode.Sim.Base.Prim.PB fmt ans bw {FS} ds f ldConst fr wordOf using (PrimCode)
  open L P using (Land)
  open Once.LinCore.VCode.Sim.Step.Prim.SP fmt ans bw {FS} ds f ldConst fr wordOf using (ptRen)
  open Once.LinCore.VCode.Sim.Step.NodeInNullNil.SIN fmt ans bw {FS} ds f ldConst fr wordOf P using (land-in-null)
  open Once.LinCore.VCode.Sim.Step.NodeOutNullNil.SMN fmt ans bw {FS} ds f ldConst fr wordOf P using (land-outμ-null)

  private
    inN : ∀ {Δ F₁} (l : MuLay) → muLay F₁ ≡ l → ¬ PrimDone {Δ} (lIn {F = F₁} {One}) → NullPrim {Δ} (lIn {F = F₁} {One})
    inN lay-cell q nd = ⊥-elim (nd (cell-in q))
    inN lay-null q nd = n-in q

    outN : ∀ {Δ F₁} (l : MuLay) → muLay F₁ ≡ l → ¬ PrimDone {Δ} (lOutμ {F = F₁} {One}) → NullPrim {Δ} (lOutμ {F = F₁} {One})
    outN lay-cell q nd = ⊥-elim (nd (cell-out q))
    outN lay-null q nd = n-out q

    -- a case in the universe is Bool's braiding, done
    bswD : ∀ {Δ A B C} {f₁ : LTm Δ A C} {g₁ : LTm Δ B C} (s : SwapV f₁ g₁) → T (isSwap s) → PrimDone (lcase f₁ g₁)
    bswD (sw is-inr is-inl) _ = d-bsw
    bswD nsw ()

  -- ★ a prim lowered to code whose step is not done: a null-nil node's
  refute : ∀ {Δ} {ds′ : Defs Δ} {A B} (g : LTm Δ A B) → ¬ PrimDone g → PrimIn ds′ g → (ns : Nm) → renP g ns ≡ code → NullPrim g
  refute (lIn {F = F₁}) nd _ _ _   = inN (muLay F₁) refl nd
  refute (lOutμ {F = F₁}) nd _ _ _ = outN (muLay F₁) refl nd
  refute linl nd _ _ _             = ⊥-elim (nd d-inl)
  refute linr nd _ _ _             = ⊥-elim (nd d-inr)
  refute (lconst _) nd _ _ _       = ⊥-elim (nd d-const)
  refute (lop _) nd _ _ _          = ⊥-elim (nd d-op)
  refute (llam _ _) nd _ _ _       = ⊥-elim (nd d-lam)
  refute (llamω _ _) nd _ _ _      = ⊥-elim (nd d-lamω)
  refute (llamωᶜ _ _) nd _ _ _     = ⊥-elim (nd d-lamωᶜ)
  refute lunf nd _ _ _             = ⊥-elim (nd d-unf)
  refute ρl _ _ _ ()
  refute ρl⁻ _ _ _ ()
  refute lul _ _ _ ()
  refute lul⁻ _ _ _ ()
  refute lassoc _ _ _ ()
  refute lassoc⁻ _ _ _ ()
  refute lswap _ _ _ ()
  refute drop _ _ _ ()
  refute ldist _ _ _ ()
  refute (lclo _ _) _ _ _ ()
  refute lid _ () _ _
  refute (_ ∘l _) _ () _ _
  refute (_ ⊗l _) _ () _ _
  refute dup _ () _ _
  refute (lcase f₁ g₁) nd p _ _    = ⊥-elim (nd (bswD (swapV f₁ g₁) p))
  refute lzero _ () _ _
  refute (lcata _ _ _) _ () _ _
  refute (lapp _) _ () _ _
  refute (lend _) _ () _ _
  refute (blift _) _ () _ _
  refute bcopy _ () _ _
  refute lev _ () _ _
  refute levω _ () _ _
  refute lout _ () _ _
  refute (liter _ _) _ () _ _

  -- the point's prim: in the universe, lowered (here) to code
  pointOf : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {m n σ}
            (V : VRelated (prim ds′ g ⨾ k) r m n σ)
          → ptRen (VRelated.v-pt V) ≡ code
          → PrimIn ds′ g × Σ Nm λ ns → renP g ns ≡ code
  pointOf record { v-pt = vp-low ρ (vlow nm (ei , ec) kk ok σL fi) } q = ei , topO nm , q

  -- ★★ o-prim-code: a prim lowered to code, its step not done (`¬ PrimDone`), lands
  land-null : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ h k₀}
            → NullPrim g → (R : Run ds′ g mone v n (gives w n′) t) → InvI (es ∥ v ∷ˢ os) r n h
            → BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
            → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-null (n-in q) R inv b  = land-in-null q R inv b
  land-null (n-out q) R inv b = land-outμ-null q R inv b

  -- (B3) a quiet prim lowered to code is one VPrimDone lands
  code-quiet : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {m n σ}
               (V : VRelated (prim ds′ g ⨾ k) r m n σ) → ptRen (VRelated.v-pt V) ≡ code → ¬ PrimDone g → quietP g ≡ true → ⊥
  code-quiet {g = g} V pc nd =
    null-quiet (refute g nd (proj₁ (pointOf V pc)) (proj₁ (proj₂ (pointOf V pc))) (proj₂ (proj₂ (pointOf V pc))))

  prim-code-null : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t}
                     (R : Run ds′ g mone v n (gives w n′) t) {h σ k₀}
                 → InvI (es ∥ v ∷ˢ os) r n h → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → PrimCode b
                 → ¬ PrimDone g
                 → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  prim-code-null {g = g} R inv b pc nd =
    let pt = pointOf (BaseR.rel b) pc
    in land-null (refute g nd (proj₁ pt) (proj₁ (proj₂ pt)) (proj₂ (proj₂ pt))) R inv b
