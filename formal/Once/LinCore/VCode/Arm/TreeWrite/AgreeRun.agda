-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.AgreeRun — plan 0.159, the other tree walks, mirror M6: ★ A WALK'S ANSWER HAS
-- THE WALKED TREE'S SHAPE, ITS CHILDREN MOVED (`run-agP`, `RelabP.RP.AgP`), for any run of a tree's layers: the owned
-- map's (`MapAgree`) and the lent copy's (`MapAgreeB`). From the run's facts: its layer of answers (`yOf`, `nOf`) a
-- child's the run's at it, a pair's its parts'; a nil's answer a nil (`nil-ag`); a node's answer a node (`wEq`) whose
-- child slot `j` is, erased, the layer of answers' child at `src j` (`mk`). Slot by slot (`mapL-agP`), structurally.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Empty
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.TreeWrite.AgreeRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; coh; inμ)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair; mbase; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
import Once.LinCore.VCode.Arm.TreeWrite.RelabP

module AR {G : LF} (fG : Flat G) (src : ℕ → ℕ) (cut : Id → MV (LF∙ G (μt (Kone ⊕f G))) → MV (μt (Kone ⊕f G)))
          (run : MV (μt (Kone ⊕f G)) → ℕ → MV (μt (Kone ⊕f G)))
          (yOf : ∀ {H} → Flat H → MV (LF∙ H (μt (Kone ⊕f G))) → ℕ → MV (LF∙ H (μt (Kone ⊕f G))))
          (nOf : ∀ {H} → Flat H → MV (LF∙ H (μt (Kone ⊕f G))) → ℕ → ℕ)
          (y-id : ∀ z n → yOf f-id z n ≡ run z n)
          (y-b : ∀ {b} (h : ⟦ b ⟧b) n → Σ ⟦ b ⟧b λ h′ → yOf (f-b {b}) (mbase h) n ≡ mbase h′)
          (y-pair : ∀ {H₁ H₂} (fa : Flat H₁) (fb : Flat H₂) a b n → yOf (f-pair fa fb) (mpair a b) n ≡ mpair (yOf fa a n) (yOf fb b (nOf fa a n)))
          where
  open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG src cut using (T; AgP; agp-nil; agp-node; agp-cut; agPL-of; slots-wd; nth-++⁻)
  open SlotsOf {G} using (Slot; sb; sk; slots)

  SlotAg : ∀ {H} → Flat H → MV (LF∙ H T) → MV (LF∙ H T) → Set
  SlotAg fH z y = ∀ j q → nth (slots fH y) j ≡ just (sk q) → Σ (MV T) λ w′ → (nth (slots fH z) j ≡ just (sk w′)) × AgP w′ (er q)

  private
    sk-inj : ∀ {a b : MV T} → just (sk a) ≡ just (sk b) → a ≡ b
    sk-inj refl = refl

    no-sk : ∀ {b} (h : ⟦ b ⟧b) j {q} → nth (slots (f-b {b}) (mbase h)) j ≡ just (sk q) → Data.Empty.⊥
    no-sk h zero    ()
    no-sk h (suc j) ()

  -- (a node's answer: a node, its child slot `j` the layer of answers' at `src j` (`mk`); or, cut, the cut's nil)
  MkF : MV (LF∙ G T) → ℕ → MV (LF∙ G T) → Set
  MkF pv n P′ = ∀ j q → nth (slots fG P′) j ≡ just (sk q)
              → Σ ℕ λ j₁ → Σ (MV T) λ v₁ → (src j ≡ j₁) × (nth (slots fG (yOf fG pv n)) j₁ ≡ just (sk v₁)) × (er q ≡ er v₁)
  NodeF : Id → MV (LF∙ G T) → ℕ → Set
  NodeF i pv n = Σ Id λ i′ → Σ (MV (LF∙ G T)) λ P′ → (run (mmu i (minr pv)) n ≡ mmu i′ (minr P′)) × MkF pv n P′
  CutF : Id → MV (LF∙ G T) → ℕ → Set
  CutF i pv n = Σ _ λ d → (er (run (mmu i (minr pv)) n) ≡ inμ (inj₁ d)) × (er (cut i pv) ≡ inμ (inj₁ d))

  module RunC (nil-ag : ∀ i n → AgP (mmu i (minl mone)) (er (run (mmu i (minl mone)) n)))
              (side : ∀ i (pv : MV (LF∙ G T)) n → NodeF i pv n ⊎ CutF i pv n) where

    mutual
      -- ★★ the answer agrees with the walked tree, its children moved, its cut nodes nils
      run-agP : ∀ (v : MV T) n → AgP v (er (run v n))
      run-agP (mmu i (minl mone)) n = nil-ag i n
      run-agP (mmu i (minr pv)) n = node-agP i pv n (side i pv n)

      node-agP : ∀ i pv n → NodeF i pv n ⊎ CutF i pv n → AgP (mmu i (minr pv)) (er (run (mmu i (minr pv)) n))
      node-agP i pv n (inj₁ (i′ , P′ , wE , mk)) =
        subst (λ w → AgP (mmu i (minr pv)) (er w)) (sym wE)
          (agp-node (agPL-of fG (slots fG pv) 0 pv P′ (moved pv n P′ mk (mapL-agP fG pv n))))
      node-agP i pv n (inj₂ (d , e₁ , e₂)) = subst (AgP (mmu i (minr pv))) (sym e₁) (agp-cut e₂)

      -- the layer of answers' child at each slot: the run's at the walked layer's child there
      mapL-agP : ∀ {H} (fH : Flat H) (z : MV (LF∙ H T)) n → SlotAg fH z (yOf fH z n)
      mapL-agP f-id z n zero q e = z , refl , subst (λ q′ → AgP z (er q′)) (trans (sym (y-id z n)) (sk-inj e)) (run-agP z n)
      mapL-agP f-id z n (suc j) q ()
      mapL-agP f-one z n j q ()
      mapL-agP (f-b {b}) (mbase h) n j q e =
        let (h′ , yq) = y-b h n in Data.Empty.⊥-elim (no-sk h′ j (subst (λ y → nth (slots (f-b {b}) y) j ≡ just (sk q)) yq e))
      mapL-agP (f-pair fa fb) (mpair a b) n j q e =
        by (nth-++⁻ (slots fa (yOf fa a n)) (slots fb (yOf fb b (nOf fa a n))) j
              (subst (λ y → nth (slots (f-pair fa fb) y) j ≡ just (sk q)) (y-pair fa fb a b n) e))
        where
          by : _ → Σ (MV T) λ w′ → (nth (slots fa a ++ slots fb b) j ≡ just (sk w′)) × AgP w′ (er q)
          by (inj₁ l) = let (w′ , ew , ag) = mapL-agP fa a n j q l in w′ , nth-++ˡ (slots fa a) (slots fb b) ew , ag
          by (inj₂ (j′ , refl , r)) =
            let (w′ , ew , ag) = mapL-agP fb b (nOf fa a n) j′ q r
            in w′ , trans (cong (λ l → nth (slots fa a ++ slots fb b) (l + j′)) (trans (slots-wd fa (yOf fa a n)) (sym (slots-wd fa a))))
                          (trans (nth-++ʳ (slots fa a) (slots fb b) j′) ew) , ag

      -- the answer's child slot `j`: the layer of answers' at `src j`
      moved : ∀ pv n P′ → MkF pv n P′ → SlotAg fG pv (yOf fG pv n)
            → ∀ j q → nth (slots fG P′) j ≡ just (sk q) → Σ (MV T) λ w′ → (nth (slots fG pv) (src (0 + j)) ≡ just (sk w′)) × AgP w′ (er q)
      moved pv n P′ mk sa j q nb =
        let (j₁ , v₁ , e₁ , ny₁ , dv₁) = mk j q nb
            (w′ , ew , ag) = sa j₁ v₁ ny₁
        in w′ , subst (λ k → nth (slots fG pv) k ≡ just (sk w′)) (sym e₁) ew , subst (AgP w′) (sym dv₁) ag

  -- (every node kept: the map's, the copy's, the mirror's)
  module Run (nil-ag : ∀ i n → AgP (mmu i (minl mone)) (er (run (mmu i (minl mone)) n)))
             (iOf : ∀ i (pv : MV (LF∙ G T)) n → Id) (P′ : ∀ i (pv : MV (LF∙ G T)) n → MV (LF∙ G T))
             (wEq : ∀ i pv n → run (mmu i (minr pv)) n ≡ mmu (iOf i pv n) (minr (P′ i pv n)))
             (mk : ∀ i pv n → MkF pv n (P′ i pv n)) where
    run-agP : ∀ (v : MV T) n → AgP v (er (run v n))
    run-agP = RunC.run-agP nil-ag (λ i pv n → inj₁ (iOf i pv n , P′ i pv n , wEq i pv n , mk i pv n))
