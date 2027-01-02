-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CellWords — plan 0.159, the other tree walks, map B14e: ★ A CELL AND A LAYER FROM
-- THEIR WORDS, FIELD BY FIELD. The converses of the readers the walks use: a cell holds its words in their order where
-- it holds each at its field's offset (`at-ord-of`, of `Recursion.Slots.CellAt.at-ord`); a layer is related with its
-- words where each slot is with its word (`slots-vv`, of `Recursion.Slots.View.vv-slots`). A written node's cell and
-- its answer's layer, built field by field.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Data.Empty
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.TreeWrite.CellWords (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mbase; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW; lastW; initW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; nth-last; nth-init; nth-len; module SlotsOf; module View)

private
  len-init : ∀ {X : Set} (x : X) xs → length (initW x xs) ≡ length xs
  len-init x []       = refl
  len-init x (y ∷ ys) = cong suc (len-init y ys)

  ≡ᵇ-refl : ∀ k → (k ≡ᵇ k) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc k) = ≡ᵇ-refl k

  ≡ᵇ-lt : ∀ {k n} → k < n → (k ≡ᵇ n) ≡ false
  ≡ᵇ-lt {k} {n} lt = by (k ≡ᵇ n) refl
    where
      by : ∀ b → (k ≡ᵇ n) ≡ b → (k ≡ᵇ n) ≡ false
      by false q = q
      by true  q = Data.Empty.⊥-elim (Data.Nat.Properties.<⇒≢ lt (Data.Nat.Properties.≡ᵇ⇒≡ k n (subst Data.Bool.Base.T (sym q) tt)))

module CW {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; At; cellLoc)
  open Lowering U ncty using (cellOff)

  -- a cell's words from offset `o`, each where it is
  at-of : ∀ {hp : HeapLocation → Maybe W} {c} ws o → (∀ {k w} → nth ws k ≡ just w → hp (cellLoc c (o + k)) ≡ just w) → At hp c o ws
  at-of []       o f = tt
  at-of {hp} {c} (w ∷ ws) o f =
      subst (λ z → hp (cellLoc c z) ≡ just w) (Data.Nat.Properties.+-identityʳ o) (f {0} refl)
    , at-of ws (suc o) (λ {k} {w′} q → subst (λ z → hp (cellLoc c z) ≡ just w′) (Data.Nat.Properties.+-suc o k) (f {suc k} q))

  -- ★ a cell holds its words in their order where it holds each at its field's offset
  at-ord-of : ∀ {hp : HeapLocation → Maybe W} {c} ws → (∀ {j w} → nth ws j ≡ just w → hp (cellLoc c (cellOff (length ws) j)) ≡ just w)
            → At hp c 0 (ordW ws)
  at-ord-of []       f = tt
  at-ord-of {hp} {c} (x ∷ xs) f =
      subst (λ z → hp (cellLoc c z) ≡ just (lastW x xs)) (cong (λ b → if b then 0 else suc (length xs)) (≡ᵇ-refl (length xs))) (f (nth-last x xs))
    , at-of (initW x xs) 1 tl
    where
      tl : ∀ {k w} → nth (initW x xs) k ≡ just w → hp (cellLoc c (1 + k)) ≡ just w
      tl {k} {w} q =
        let lt = subst (k <_) (len-init x xs) (nth-len (initW x xs) q)
        in subst (λ z → hp (cellLoc c z) ≡ just w) (cong (λ b → if b then 0 else suc k) (≡ᵇ-lt lt))
             (f (trans (sym (nth-init x xs k lt)) q))

  open VRelW {FS} U wordOf using (VV; Rd; vone; vpair; vbase)

  module Layer {G : LF} (fG : Flat G) where
    open SlotsOf {G} using (T; slots)
    open View {FS} U wordOf fG using (SWs; SW; []; _∷_)

    sws-split : ∀ {R} ss {ss′ ws} → SWs R (ss ++ ss′) ws → Σ (List W) λ w₁ → Σ (List W) λ w₂ → (ws ≡ w₁ ++ w₂) × SWs R ss w₁ × SWs R ss′ w₂
    sws-split []       p       = [] , _ , refl , [] , p
    sws-split (s ∷ ss) (q ∷ p) = let (w₁ , w₂ , e , a , b) = sws-split ss p in _ ∷ w₁ , w₂ , cong (_ ∷_) e , q ∷ a , b

    -- ★ a layer is related with its words where each slot is with its word
    slots-vv : ∀ {R H} (fH : Flat H) {x : MV (LF∙ H T)} {ws} → SWs R (slots fH x) ws → VV R x ws
    slots-vv f-id (p ∷ []) = p
    slots-vv f-one {mone} [] = vone
    slots-vv f-b {mbase h} (refl ∷ []) = vbase
    slots-vv (f-pair fa fb) {mpair x y} p =
      let (w₁ , w₂ , e , a , b) = sws-split (slots fa x) p
      in subst (VV _ (mpair x y)) (sym e) (vpair (slots-vv fa a) (slots-vv fb b))
