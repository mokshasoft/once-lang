-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeCells — plan 0.159 arm 2 B (R4c, A3): ★ A TWO-CHILD NODE'S CELLS, THREE WAYS.
-- The node's live distinct cells (`Cells`, its `tids`: `Kids.Two.tids-two`) are its own cell's, child 0's and child
-- 1's, each live and distinct, the three apart (`cells3`, by `KidCells.cells-∷`/`cells-++`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _<ᵇ_)
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.NodeCells (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minr)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; nodeIn)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Kids
import Once.LinCore.VCode.Arm.Recursion.KidCells

module NCs {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open VRelW {FS} U wordOf using (place)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; serials)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Two)
  open Once.LinCore.VCode.Arm.Recursion.KidCells.KC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-∷; cells-++; ser-++)

  module _ {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
           (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
           (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           (eE : MV E) (I : RecInv ds′ (Kone ⊕f G) alg) (g : CanonicalName)
           (i l : ℕ) (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) where
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids)
    module T2 = Two ds′ pa alg fG kids nilS nodeS eE I g i l k2 p n

    X₀ X₁ : List Id
    X₀ = tids (proj₁ T2.vn₀)
    X₁ = tids (proj₁ T2.vn₁)

    -- ★ the node's cell, child 0's, child 1's: each live and distinct, the three apart
    record Cells3 (k : ℕ) (al : AllocState {FS}) (θ : Id → ℕ) (ι : Id) : Set where
      field
        cι  : Cells k al (place θ ι ∷ [])
        c₀  : Cells k al (map (place θ) X₀)
        c₁  : Cells k al (map (place θ) X₁)
        dι₀ : All (λ b → ¬ θ ι ≡ b) (serials (map (place θ) X₀))
        dι₁ : All (λ b → ¬ θ ι ≡ b) (serials (map (place θ) X₁))
        d₀₁ : All (λ x → All (λ y → ¬ x ≡ y) (serials (map (place θ) X₁))) (serials (map (place θ) X₀))

    cells3 : ∀ {k al} θ ι → Cells k al (map (place θ) (tids (mmu ι (minr p)))) → Cells3 k al θ ι
    cells3 {k} {al} θ ι C =
      let Cn = subst (λ L → Cells k al (map (place θ) L)) (T2.tids-two ι) C
          (Cι , Cr , dι) = cells-∷ (place θ ι) (map (place θ) (X₀ ++ (X₁ ++ []))) Cn
          e++ = Data.List.Properties.map-++ (place θ) X₀ (X₁ ++ [])
          e1 = cong (map (place θ)) (Data.List.Properties.++-identityʳ X₁)
          (C₀ , C₁′ , d) = cells-++ (map (place θ) X₀) (map (place θ) (X₁ ++ [])) (subst (Cells k al) e++ Cr)
          es = trans (cong serials e++) (ser-++ (map (place θ) X₀) (map (place θ) (X₁ ++ [])))
          dι′ = subst (All (λ b → ¬ θ ι ≡ b)) es dι
      in record
        { cι = Cι ; c₀ = C₀ ; c₁ = subst (Cells k al) e1 C₁′
        ; dι₀ = Data.List.Relation.Unary.All.Properties.++⁻ˡ (serials (map (place θ) X₀)) dι′
        ; dι₁ = subst (λ L → All (λ b → ¬ θ ι ≡ b) (serials L)) e1
                  (Data.List.Relation.Unary.All.Properties.++⁻ʳ (serials (map (place θ) X₀)) dι′)
        ; d₀₁ = subst (λ L → All (λ x → All (λ y → ¬ x ≡ y) (serials L)) (serials (map (place θ) X₀))) e1 d }
