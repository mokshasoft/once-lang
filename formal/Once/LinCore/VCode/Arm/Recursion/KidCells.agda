-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.KidCells — plan 0.159 arm 2 B (R4c, assembly A3): ★ A NODE'S CELLS BY CHILD.
-- A node's cells below are its children's in order (`tidsL-kids`: `tidsL` is `kidsN`'s `tids`, concatenated); the
-- live distinct cells (`Cells`) split along it (`cells-++`, `cells-∷`), each part distinct from the others; a free
-- off them keeps them (`cells-keep`). A value's counted ids placed off 0 are its tree's nodes (`cnt-tids`): what
-- `FreeKeepsWords.Off` asks of a child kept across another's frees.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Sum.Base
import Relation.Nullary
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Recursion.KidCells (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mpair; mone; serial; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-≢)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Data.Nat

module KC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open VRelW {FS} U wordOf using (VV; place; vone; vpair; vbase; vmuC; vnil; vcons)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; module Cells; serials)

  -- the serials of a concatenation
  ser-++ : ∀ is js → serials (is ++ js) ≡ serials is ++ serials js
  ser-++ []       js = refl
  ser-++ (i ∷ is) js = cong (serial i ∷_) (ser-++ is js)

  -- distinct, split
  uniq-++ : ∀ (xs ys : List ℕ) → Unique (xs ++ ys) → Unique xs × Unique ys × All (λ x → All (λ y → ¬ x ≡ y) ys) xs
  uniq-++ []       ys u       = Data.List.Relation.Unary.AllPairs.[] , u , []
  uniq-++ (x ∷ xs) ys (a Data.List.Relation.Unary.AllPairs.∷ u) =
    let (u₁ , u₂ , d) = uniq-++ xs ys u
    in (Data.List.Relation.Unary.All.Properties.++⁻ˡ xs a Data.List.Relation.Unary.AllPairs.∷ u₁) , u₂
       , (Data.List.Relation.Unary.All.Properties.++⁻ʳ xs a ∷ d)

  -- ★ live distinct cells, split: each part's, the parts apart
  cells-++ : ∀ {k al} is js → Cells k al (is ++ js) → Cells k al is × Cells k al js × All (λ x → All (λ y → ¬ x ≡ y) (serials js)) (serials is)
  cells-++ {k} {al} is js C =
    let e = ser-++ is js
        lv = subst (All _) e (Cells.c-live C)
        bl = subst (All _) e (Cells.c-below C)
        (u₁ , u₂ , d) = uniq-++ (serials is) (serials js) (subst Unique e (Cells.c-uniq C))
    in record { c-live = Data.List.Relation.Unary.All.Properties.++⁻ˡ (serials is) lv ; c-pos = Cells.c-pos C ; c-uniq = u₁
              ; c-below = Data.List.Relation.Unary.All.Properties.++⁻ˡ (serials is) bl }
     , record { c-live = Data.List.Relation.Unary.All.Properties.++⁻ʳ (serials is) lv ; c-pos = Cells.c-pos C ; c-uniq = u₂
              ; c-below = Data.List.Relation.Unary.All.Properties.++⁻ʳ (serials is) bl }
     , d

  cells-∷ : ∀ {k al} i is → Cells k al (i ∷ is) → Cells k al (i ∷ []) × Cells k al is × All (λ y → ¬ serial i ≡ y) (serials is)
  cells-∷ i is C = let (C₁ , C₂ , d) = cells-++ (i ∷ []) is C in C₁ , C₂ , Data.List.Relation.Unary.All.head d

  -- ★ a free off the cells keeps them
  cells-keep : ∀ {k m m′ is js} → Freed m m′ is → All (λ x → All (λ y → ¬ x ≡ y) (serials is)) (serials js)
             → Cells k (Mem.alloc m) js → Cells k (Mem.alloc m′) js
  cells-keep {k} {m} {m′} {is} {js} F d C = record
    { c-live  = Data.List.Relation.Unary.All.zipWith (λ { {x} ((sz , fe) , nx) → trans (a-size x) sz , trans (a-free x nx) fe }) (Cells.c-live C , d)
    ; c-pos   = Cells.c-pos C
    ; c-uniq  = Cells.c-uniq C
    ; c-below = Data.List.Relation.Unary.All.map (λ {x} lt → subst (x Data.Nat.<_) (sym a-next) lt) (Cells.c-below C) }
    where
      a-size : ∀ x → AllocState.block-size (Mem.alloc m′) x ≡ AllocState.block-size (Mem.alloc m) x
      a-size x = cong (λ a → AllocState.block-size a x) (Freed.f-al F)
      a-next : AllocState.next-heap-ref (Mem.alloc m′) ≡ AllocState.next-heap-ref (Mem.alloc m)
      a-next = cong AllocState.next-heap-ref (Freed.f-al F)
      a-free : ∀ x → All (λ b → ¬ x ≡ b) (serials is) → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc m) x
      a-free x nx = trans (cong (λ a → AllocState.freed a x) (Freed.f-al F)) (Freed.f-M-miss F x nx)

  module _ {G : LF} (fG : Flat G) where
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; tidsL)

    private
      F : LF
      F = Kone ⊕f G

      no10 : ¬ (1 ≤ 0)
      no10 ()

      split1 : ∀ a b → 1 ≤ a + b → (1 ≤ a) Data.Sum.Base.⊎ (1 ≤ b)
      split1 zero    b le = Data.Sum.Base.inj₂ le
      split1 (suc a) b le = Data.Sum.Base.inj₁ (s≤s z≤n)

    -- ★ a value's counted ids placed off 0: its tree's nodes
    mutual
      cnt-tids : ∀ {θ rd al} {v : MV (μt F)} {ws} → VV (θ , rd , al) v ws → ∀ i → 1 ≤ cnt v i → 1 ≤ θ i → i ∈ tids v
      cnt-tids (vmuC () _ _ _)
      cnt-tids {θ} (vnil {i = j} z) i c t = nil (j ≟ᵢ i)
        where
          nil : Relation.Nullary.Dec (j ≡ i) → i ∈ []
          nil (yes refl) = ⊥-elim (no10 (subst (1 ≤_) z t))
          nil (no ne)    = ⊥-elim (no10 (subst (λ d → 1 ≤ d + 0) (δ-≢ ne) c))
      cnt-tids {θ} (vcons {i = j} {p = p} pv _ _) i c t = cons (j ≟ᵢ i)
        where
          cons : Relation.Nullary.Dec (j ≡ i) → i ∈ j ∷ tidsL fG p
          cons (yes refl) = here refl
          cons (no ne)    = there (cnt-tidsL fG pv i (subst (λ d → 1 ≤ d + cnt p i) (δ-≢ ne) c) t)

      cnt-tidsL : ∀ {θ rd al H} (fH : Flat H) {v : MV (LF∙ H (μt F))} {ws} → VV (θ , rd , al) v ws → ∀ i → 1 ≤ cnt v i → 1 ≤ θ i → i ∈ tidsL fH v
      cnt-tidsL f-id vv i c t = cnt-tids vv i c t
      cnt-tidsL f-one vone i () t
      cnt-tidsL f-b vbase i () t
      cnt-tidsL (f-pair fa fb) {mpair a b} (vpair pa pb) i c t =
        Data.Sum.Base.[ (λ c₁ → ∈-++⁺ˡ (cnt-tidsL fa pa i c₁ t)) , (λ c₂ → ∈-++⁺ʳ (tidsL fa a) (cnt-tidsL fb pb i c₂ t)) ] (split1 (cnt a i) (cnt b i) c)
