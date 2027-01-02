-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Lowering.ArmCases — plan 0.159 (prototype store arms): ★ AN OWNED FOLD'S ARM IS ITS
-- FALLBACK OR A FUNCTION NAMED BY ITS BLOCK. `Compile.Lower.armOr` picks, by the fold's verdict, the monoid
-- arm, the walk back (`backCode`: its function where the expressions lower to a word each, else the fallback) or the
-- image's code (`lowBlock`). Every schema is
-- `mkFun (e-fn (nameOf j)) …`, so any property of such a function (`Named`) and of the fallback holds of the arm:
-- proved here once, for every property (its name, `FindFunction`). So for a lent
-- fold's arm (`lentArmOr`) and a tree's free (`treeFreeOr`), and for any block's function: `blockFun-p`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _⊔_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using ([]; _∷_; _++_; upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (_,_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Lowering.ArmCases
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu; μt; Bt; shapeF)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw using (Key; blockᴵ; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty; module Univ; module In)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfun; vfun′)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; needC; needB; cellW; muLay; verdictOf; treeOf; listOf; listGate; walkGate)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (treeFold?)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (mfold; mcase)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (forward-monoid; general; store-map)
open import Once.LinCore.CoreOpt.Recognise.Store fmt using (walk-back)
open import Once.SourcePath using (SrcPath)

module Arms (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open In U using (CIn)
  open Lowering U ncty using (lowBlock; listFreeOr; listFree; armOr; recWrap; listOr; listArm?; lentListArm?; walkArm?; lentWalkArm?; treeFoldLoop; named; listLoop; svCE; module WalkBack; backStep; sameSV; oneWord; backCode; restored; ownedAfter; lentArmOr; lentBackOr; treeFreeOr; treeCopyOr; treeCopy?; blockFun)

  -- a property of every function block `j`'s schemas make (`mkFun (e-fn (nameOf j))`, unfolded)
  Named : ℕ → (VFun ℕ → Set) → Set
  Named j P = ∀ ps c bs as → P (vfun′ (e-fn (nameOf j)) (1 ⊔ (needC c ⊔ needB bs)) ps c bs 1 as)

  -- each store arm: its schema where the expressions lowered to one word, else the fallback `d`
  oneWord-p : ∀ {P : VFun ℕ → Set} m {k d} → (∀ is r fr → P (k is r fr)) → P d → P (oneWord m k d)
  oneWord-p nothing                       n h = h
  oneWord-p (just (is , [] , fr))         n h = h
  oneWord-p (just (is , r ∷ [] , fr))     n h = n is r fr
  oneWord-p (just (is , r ∷ _ ∷ _ , fr))  n h = h

  backStep-p : ∀ {P} j wE ps aft k c v d ni na fr → Named j P → P d → P (backStep j wE ps aft k c v d ni na fr)
  backStep-p {P} j wE ps aft k c nothing  d ni na fr nm h = oneWord-p {P} (svCE c (WalkBack.env wE) fr) (λ _ _ _ → nm _ _ _ _) h
  backStep-p {P} j wE ps aft k c (just v) d ni na fr nm h = one (sameSV c v)
      (oneWord-p {P} (svCE c (WalkBack.env wE) fr) (λ _ _ _ → nm _ _ _ _) h)
      (oneWord-p {P} (svCE c (WalkBack.env wE) fr) (λ _ _ fr′ → oneWord-p {P} (svCE v (WalkBack.env wE) fr′) (λ _ _ _ → nm _ _ _ _) h) h)
    where
      one : ∀ b {x y} → P x → P y → P (if b then x else y)
      one true  px py = px
      one false px py = py

  backCode-p : ∀ {P} j wE ps aft m d → Named j P → P d → P (backCode j wE ps aft m d)
  backCode-p {P} j wE ps aft (walk-back k n c v) d nm h =
    oneWord-p {P} (svCE n (WalkBack.env wE) (WalkBack.fresh wE k)) (λ ni na fr → backStep-p {P} j wE ps aft k c v d ni na fr nm h) h

  -- (arm 2 B) the tree recursion's wrapper is named as block `j`'s function
  recWrap-p : ∀ {P} j m d → Named j P → P d → P (recWrap j m d)
  recWrap-p j (just (w ∷ gs)) d n h = n _ _ _ _
  recWrap-p j (just [])       d n h = h
  recWrap-p j nothing         d n h = h

  -- (plan 0.159 arm 5 B0) the list write's arm: the loop rebuilt under the block's name
  listOr-p : ∀ {P} j b m d → Named j P → P d → P (listOr j (if b then Data.Maybe.Base.map (named j) m else nothing) d)
  listOr-p j true  (just w) d n h = n _ _ _ _
  listOr-p j true  nothing  d n h = h
  listOr-p j false m        d n h = h

  listArm-p : ∀ {P} j {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A) {d} → Named j P → P d → P (listOr j (listArm? ds′ j F alg) d)
  listArm-p {P} j ds′ F {E} {A} alg {d} n h =
    listOr-p {P} j (listGate ds′ F alg) (listLoop true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) F A (listWrite? ds′ F alg)) d n h

  -- (plan 0.159 arm 6 B0) …and the lent list write's
  lentListArm-p : ∀ {P} j {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) {d} → Named j P → P d
                → P (listOr j (lentListArm? ds′ j F alg) d)
  lentListArm-p {P} j ds′ F {E} {A} alg {d} n h =
    listOr-p {P} j (listGate ds′ F alg) (listLoop false j (wsz E) (wsz E ∷ upTo (wsz E)) F A (listWrite? ds′ F alg)) d n h

  -- (the other tree walks B0) a walk's arm, owned and lent
  walkArm-p : ∀ {P} j {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A) {d} → Named j P → P d → P (listOr j (walkArm? ds′ j F alg) d)
  walkArm-p {P} j ds′ F {E} {A} alg {d} n h =
    listOr-p {P} j (walkGate ds′ F alg) (treeFoldLoop true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) F (treeFold? ds′ F alg)) d n h
  lentWalkArm-p : ∀ {P} j {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) {d} → Named j P → P d
                → P (listOr j (lentWalkArm? ds′ j F alg) d)
  lentWalkArm-p {P} j ds′ F {E} {A} alg {d} n h =
    listOr-p {P} j (walkGate ds′ F alg) (treeFoldLoop false j (wsz E) (wsz E ∷ upTo (wsz E)) F (treeFold? ds′ F alg)) d n h

  -- ★ an owned fold's block function, whatever its verdict: a property of block `j`'s schemas and of the image's
  -- code holds of it
  armOr-p : ∀ {P} j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) e v
          → Named j P → P (lowBlock j (kfold {at = pa} ds′ F alg) e) → P (armOr ds′ j F {pa = pa} alg e v)
  armOr-p {P} j ds′ F alg e (just (forward-monoid (mfold c g s hf))) n h = n _ _ _ _
  armOr-p {P} j ds′ F alg e (just (forward-monoid (mcase c z)))      n h = n _ _ _ _
  armOr-p {P} j ds′ F alg e (just (general _))                       n h = recWrap-p {P} j _ _ n (walkArm-p {P} j ds′ F alg n (listArm-p {P} j ds′ F alg n h))
  armOr-p {P} j ds′ F {E} {pa = pa} alg e (just (store-map m)) n h =
    backCode-p {P} j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (ownedAfter (cellW (muLay F) (wsz (LF∙ F (μt F)))) m) m (lowBlock j (kfold {at = pa} ds′ F alg) e) n h
  armOr-p {P} j ds′ F alg e nothing n h = h

  -- a lent fold's: the same
  lentBackOr-p : ∀ {P} j wE m d → Named j P → P d → P (lentBackOr j wE m d)
  lentBackOr-p {P} j wE m@(walk-back k n c nothing)  d nm h = backCode-p {P} j wE (wE ∷ upTo wE) (restored false) m d nm h
  lentBackOr-p     j wE   (walk-back k n c (just v)) d nm h = h

  lentArmOr-p : ∀ {P} j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} p alg e v
              → Named j P → P (lowBlock j (kbfold {at = pa} ds′ F {E} {A} p alg) e) → P (lentArmOr ds′ j F {E} {A} {pa = pa} p alg e v)
  lentArmOr-p j ds′ F p alg e (just (forward-monoid (mfold c g s hf))) n h = n _ _ _ _
  lentArmOr-p j ds′ F p alg e (just (forward-monoid (mcase c z)))      n h = n _ _ _ _
  lentArmOr-p {P} j ds′ F p alg e (just (general _))                   n h = recWrap-p {P} j _ _ n (lentWalkArm-p {P} j ds′ F alg n (lentListArm-p {P} j ds′ F alg n h))
  lentArmOr-p {P} j ds′ F {E} {pa = pa} p alg e (just (store-map m))   n h =
    lentBackOr-p {P} j (wsz E) m (lowBlock j (kbfold {at = pa} ds′ F p alg) e) n h
  lentArmOr-p j ds′ F p alg e nothing                                  n h = h

  -- a tree's free
  treeFreeOr-p : ∀ {P} j F m d → Named j P → P d → P (treeFreeOr j F m d)
  treeFreeOr-p j F (just (p , qs)) d n h = n _ _ _ _
  treeFreeOr-p j F nothing         d n h = h

  -- (drop D1) a tree's copy, the lent map's at the identity under the block's name
  treeCopyOr-p : ∀ {P} j F m d → Named j P → P d → P (treeCopyOr j F m d)
  treeCopyOr-p {P} j F m d n h = listOr-p {P} j true (treeCopy? j F m) d n h

  -- (the drop of an owned list) a list's free, the tree free's fallback, under the block's name
  listFreeOr-p : ∀ {P} j F d → Named j P → P d → P (listFreeOr j F d)
  listFreeOr-p {P} j F d n h = go (listOf F)
    where
      go : ∀ b → P (if b then listFree j F else d)
      go true  = n _ _ _ _
      go false = h

  -- the types whose copy may be a loop's
  kcopy-p : ∀ {P} j T (e : CIn (blockᴵ (kcopy T))) → Named j P → P (lowBlock j (kcopy T) e) → P (blockFun j (kcopy T) e)
  kcopy-p {P} j (μt F)   e n h = treeCopyOr-p {P} j F (treeOf F) (lowBlock j (kcopy (μt F)) e) n h
  kcopy-p j One        e n h = h
  kcopy-p j Zero       e n h = h
  kcopy-p j (A ⊗t B)   e n h = h
  kcopy-p j (A ⊕t B)   e n h = h
  kcopy-p j (Ct l X)   e n h = h
  kcopy-p j (Fn m g A B) e n h = h
  kcopy-p j (Nu F)     e n h = h
  kcopy-p j (Bt b)     e n h = h

  -- the types whose free may be a loop's
  kfree-p : ∀ {P} j T (e : CIn (blockᴵ (kfree T))) → Named j P → P (lowBlock j (kfree T) e) → P (blockFun j (kfree T) e)
  kfree-p {P} j (μt F)   e n h = treeFreeOr-p {P} j F (treeOf F) (listFreeOr j F (lowBlock j (kfree (μt F)) e)) n (listFreeOr-p {P} j F _ n h)
  kfree-p j One        e n h = h
  kfree-p j Zero       e n h = h
  kfree-p j (A ⊗t B)   e n h = h
  kfree-p j (A ⊕t B)   e n h = h
  kfree-p j (Ct l X)   e n h = h
  kfree-p j (Fn m g A B) e n h = h
  kfree-p j (Nu F)     e n h = h
  kfree-p j (Bt b)     e n h = h

  -- ★★ any block's function: a property of block `j`'s schemas and of the image's code holds of it
  blockFun-p : ∀ {P σ} j (κ : Key σ) e → Named j P → P (lowBlock j κ e) → P (blockFun j κ e)
  blockFun-p {P} j κ@(kfold ds′ F alg)    e n h = armOr-p {P} j ds′ F alg e (verdictOf κ) n h
  blockFun-p {P} j κ@(kbfold ds′ F p alg) e n h = lentArmOr-p {P} j ds′ F p alg e (verdictOf κ) n h
  blockFun-p {P} j (kfree T)              e n h = kfree-p {P} j T e n h
  blockFun-p j (kbody1 _ _ _) e n h = h
  blockFun-p j (kbodyω _ _ _) e n h = h
  blockFun-p j (kobs _ _ _)   e n h = h
  blockFun-p {P} j (kcopy T)              e n h = kcopy-p {P} j T e n h
  blockFun-p j (ktr1 _ _ _)   e n h = h
  blockFun-p j (ktrω _ _ _)   e n h = h
  blockFun-p j (ktro _ _ _)   e n h = h
  blockFun-p j (ktrc _ _)     e n h = h
  blockFun-p j (ktrf _ _)     e n h = h
