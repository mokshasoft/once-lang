-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeCells — plan 0.159 arm 2 B (R4c, A3): ★ A TWO-CHILD NODE'S CELLS, THREE WAYS.
-- The node's live distinct cells (`Cells`, its `tids`: `Kids.Two.tids-two`) are its own cell's, child 0's and child
-- 1's, each live and distinct, the three apart (`cells3`, by `KidCells.cells-∷`/`cells-++`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _<ᵇ_)
import Data.Nat
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties
import Data.List.Relation.Unary.All
import Data.Bool.Base
import Data.Unit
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
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.FreeKeepsWords
open import Once.LinCore.VCode.Syntax fmt using (module Step)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
import Data.List.Relation.Unary.Any
open import Data.Nat.Base using (_≤_)

module NCs {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open VRelW {FS} U wordOf using (place; VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; serials; Freed)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Two)
  open Once.LinCore.VCode.Arm.Recursion.KidCells.KC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-∷; cells-++; ser-++; cells-keep; cnt-tids)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-frm)

  -- (L1) over a fold (`FoldI`); the owned body's (its cells)
  module _ {E G} (fG : Flat G) (FI : Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI fmt ans bw fG E) (eE : MV E) (own : Data.Bool.Base.Bool) (g : CanonicalName)
           (i l : ℕ) (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) where
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids)

    X₀ X₁ : List Id
    X₀ = tids (proj₁ (Two.vn₀ fG FI eE own g i l k2 p n))
    X₁ = tids (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n))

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
      let Cn = subst (λ L → Cells k al (map (place θ) L)) (Two.tids-two fG FI eE own g i l k2 p n ι) C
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

    private
      ser-in : ∀ (θ : Id → ℕ) {i X} → i ∈ X → θ i ∈ serials (map (place θ) X)
      ser-in θ (Data.List.Relation.Unary.Any.here refl) = Data.List.Relation.Unary.Any.here refl
      ser-in θ (Data.List.Relation.Unary.Any.there m) = Data.List.Relation.Unary.Any.there (ser-in θ m)

      swapD : ∀ {A B : List ℕ} → All (λ x′ → All (λ y → ¬ x′ ≡ y) B) A → All (λ y → All (λ x′ → ¬ y ≡ x′) A) B
      swapD {A} {B} d = Data.List.Relation.Unary.All.tabulate (λ {y} my → Data.List.Relation.Unary.All.tabulate
                          (λ {x′} mx q → Data.List.Relation.Unary.All.lookup (Data.List.Relation.Unary.All.lookup d mx) my (sym q)))

    -- ★ child 1's cells, kept across child 0's frees and the node's cell's
    keep1 : ∀ {k θ ι m₀ m₁ m} → Cells3 k (Mem.alloc m₀) θ ι → Freed m₀ m₁ (map (place θ) X₀) → Freed m₁ m (place θ ι ∷ [])
          → Cells k (Mem.alloc m) (map (place θ) X₁)
    keep1 {k} {θ} {ι} C3 f0 f1 =
      cells-keep {is = place θ ι ∷ []} {js = map (place θ) X₁} f1
        (Data.List.Relation.Unary.All.map (λ d → (λ q → d (sym q)) Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]) (Cells3.dι₁ C3))
        (cells-keep {is = map (place θ) X₀} {js = map (place θ) X₁} f0 (swapD (Cells3.d₀₁ C3)) (Cells3.c₁ C3))

    -- ★ child 1's value, kept across them (its counted ids its tids, apart from child 0's and the node's)
    vv1 : ∀ {k θ ι m₀ m₁ m ws} → Cells3 k (Mem.alloc m₀) θ ι
        → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n)) ws
        → Freed m₀ m₁ (map (place θ) X₀) → Freed m₁ m (place θ ι ∷ [])
        → VV (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n)) ws
    vv1 {k} {θ} {ι} C3 vv f0 f1 =
      Once.LinCore.VCode.Sim.FreeKeepsWords.F.vv-frame fmt ans bw {FS} U wordOf (freed-frm f1) offι
        (Once.LinCore.VCode.Sim.FreeKeepsWords.F.vv-frame fmt ans bw {FS} U wordOf (freed-frm f0) off0 vv)
      where
        off0 : ∀ i′ → 1 ≤ cnt (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n)) i′ → 1 ≤ θ i′ → All (λ b → ¬ θ i′ ≡ b) (serials (map (place θ) X₀))
        off0 i′ c t = Data.List.Relation.Unary.All.tabulate
                        (λ mb q → Data.List.Relation.Unary.All.lookup (Data.List.Relation.Unary.All.lookup (Cells3.d₀₁ C3) mb) (ser-in θ (cnt-tids fG vv i′ c t)) (sym q))
        offι : ∀ i′ → 1 ≤ cnt (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n)) i′ → 1 ≤ θ i′ → All (λ b → ¬ θ i′ ≡ b) (serials (place θ ι ∷ []))
        offι i′ c t = (λ q → Data.List.Relation.Unary.All.lookup (Cells3.dι₁ C3) (ser-in θ (cnt-tids fG vv i′ c t)) (sym q))
                      Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]

    ------------------------------------------------------------------
    -- ★ (L1) in the mode: owned, the three cells apart; lent, nothing freed and nothing needed
    ------------------------------------------------------------------

    -- child 0's frees
    frees0 : Data.Bool.Base.Bool → (Id → ℕ) → List Id
    frees0 o θ = Data.Bool.Base.if o then map (place θ) X₀ else []

    Cells3O : Data.Bool.Base.Bool → ℕ → AllocState {FS} → (Id → ℕ) → Id → Set
    Cells3O o k al θ ι = Data.Bool.Base.if o then Cells3 k al θ ι else Data.Unit.⊤

    cells3O : ∀ o {k al} θ ι → (Data.Bool.Base.if o then Cells k al (map (place θ) (tids (mmu ι (minr p)))) else Data.Unit.⊤)
            → Cells3O o k al θ ι
    cells3O Data.Bool.Base.true  θ ι C = cells3 θ ι C
    cells3O Data.Bool.Base.false θ ι _ = Data.Unit.tt

    -- the node's cell apart from child 0's frees
    dι₀O : ∀ o {k al θ ι} → Cells3O o k al θ ι → All (λ b → ¬ θ ι ≡ b) (serials (frees0 o θ))
    dι₀O Data.Bool.Base.true  C3 = Cells3.dι₀ C3
    dι₀O Data.Bool.Base.false _  = Data.List.Relation.Unary.All.[]

    -- the node's cell kept across child 0's frees (owned: the mid block frees it)
    cιO : ∀ o {k θ ι m₀ m} → Cells3O o k (Mem.alloc m₀) θ ι → Freed m₀ m (frees0 o θ)
        → Data.Bool.Base.if o then Cells k (Mem.alloc m) (place θ ι ∷ []) else Data.Unit.⊤
    cιO Data.Bool.Base.true  C3 f = cells-keep f (Cells3.dι₀ C3 Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]) (Cells3.cι C3)
    cιO Data.Bool.Base.false _  _ = Data.Unit.tt

    -- child 0's cells
    c₀O : ∀ o {k al θ ι} → Cells3O o k al θ ι → Data.Bool.Base.if o then Cells k al (map (place θ) X₀) else Data.Unit.⊤
    c₀O Data.Bool.Base.true  C3 = Cells3.c₀ C3
    c₀O Data.Bool.Base.false _  = Data.Unit.tt

    -- the node's cell's free (owned: the mid block's)
    freeι : Data.Bool.Base.Bool → (Id → ℕ) → Id → List Id
    freeι o θ ι = Data.Bool.Base.if o then place θ ι ∷ [] else []

    -- ★ child 1's cells, kept across child 0's frees and the node's cell's
    keep1O : ∀ o {k θ ι m₀ m₁ m} → Cells3O o k (Mem.alloc m₀) θ ι → Freed m₀ m₁ (frees0 o θ) → Freed m₁ m (freeι o θ ι)
           → Data.Bool.Base.if o then Cells k (Mem.alloc m) (map (place θ) X₁) else Data.Unit.⊤
    keep1O Data.Bool.Base.true  C3 f0 f1 = keep1 C3 f0 f1
    keep1O Data.Bool.Base.false _  _  _  = Data.Unit.tt

    -- ★ child 1's value, kept across them
    vv1O : ∀ o {k θ ι m₀ m₁ m ws} → Cells3O o k (Mem.alloc m₀) θ ι
         → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n)) ws
         → Freed m₀ m₁ (frees0 o θ) → Freed m₁ m (freeι o θ ι)
         → VV (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n)) ws
    vv1O Data.Bool.Base.true  C3 vv f0 f1 = vv1 C3 vv f0 f1
    vv1O Data.Bool.Base.false _  vv f0 f1 =
      Once.LinCore.VCode.Sim.FreeKeepsWords.F.vv-frame fmt ans bw {FS} U wordOf (freed-frm f1) (λ _ _ _ → Data.List.Relation.Unary.All.[])
        (Once.LinCore.VCode.Sim.FreeKeepsWords.F.vv-frame fmt ans bw {FS} U wordOf (freed-frm f0) (λ _ _ _ → Data.List.Relation.Unary.All.[]) vv)
