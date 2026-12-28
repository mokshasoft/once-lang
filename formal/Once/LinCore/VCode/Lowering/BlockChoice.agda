-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Lowering.BlockChoice — plan 0.159 P1: ★ WHAT `VCode.Compile.Lower.blockFun` CHOSE, BY ITS
-- KEY, an equation a choice:
--   * a fold `monoidFold?` reads (a lent one, `lentRead`): the monoid arm (`block-sum`, `block-lent`), read before
--     any other arm;
--   * a key of neither class (`Sim.Base.WhichCall.SumKey`, `ArmKey`): its block's own lowering (`block-low`; from the
--     recogniser's answer, `fold-rest`, `lent-rest`).
-- What another arm's function is (`ArmKey`) is that arm's proof's to say. Over any universe (D700: no program here).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Lowering.BlockChoice (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.Bool.Base using (true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu; Bt; μt; shapeF; lentOn)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw using (Key; blockᴵ; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay; treeOf; listOf; recGate; genOf; listGate; walkGate)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?; monoidWhy; lent-no-arm)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (MonoidInv; monoid-inv; monoid-case; monoid-nat; monoidFold-inv)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead; lentBack; lent?; forward-monoid; storeOr; monoidVerdict)
open import Once.LinCore.CoreOpt.Recognise.Store fmt using (StoreMap; storeFold?)
open import Once.LinCore.CoreOpt.Recognise.LentInversion fmt using (LentInv; lent-case; lent-op; lent-nat; lentRead-inv)
open import Once.LinCore.VCode.Sim.Base.WhichCall fmt ans bw using (SumKey; NotSum; NotArm; store-key; tree-key; copy-key; lfree-key; rec-key; list-key; walk-key; sk; ck; sn; lk; lo; ln)

private
  -- the monoid arm is read before a store arm
  storeOr-fm : ∀ m r → storeOr m (forward-monoid r) ≡ forward-monoid r
  storeOr-fm (just _) r = refl
  storeOr-fm nothing  r = refl

  -- a fold the recogniser reads is a sum fold's key
  sumKey : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) {r}
         → monoidFold? ds′ F alg ≡ just r → MonoidInv ds′ F alg r → SumKey (kfold {at = pa} ds′ F alg)
  sumKey ds′ F alg q (monoid-inv _)  = sk q
  sumKey ds′ F alg q (monoid-nat _)  = sn q
  sumKey ds′ F alg q (monoid-case _) = ck q

  -- (S6b) a lent fold read as an arm is one too
  lentKey : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) {r}
          → lentRead ds′ F alg ≡ just r → LentInv ds′ F alg r → SumKey (kbfold {at = pa} ds′ F p alg)
  lentKey ds′ F p alg q (lent-case _ _) = lk q
  lentKey ds′ F p alg q (lent-op _ _)   = lo q
  lentKey ds′ F p alg q (lent-nat _ _)  = ln q

module Choice (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (blockFun; armOr; lentArmOr; treeFreeOr; treeCopyOr; listFreeOr; listFree; lowBlock; monoidFoldFun; lentFoldFun; recWrap; recForm; recForm-off; listOr; listArm?; listArm-off; lentListArm-off; walkArm?; lentWalkArm?; walkArm-off; lentWalkArm-off)
  open In U using (CIn)

  -- ★ a recognised fold's block function is the arm's
  block-sum : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) e {r}
            → monoidFold? ds′ F alg ≡ just r
            → blockFun j (kfold {at = pa} ds′ F alg) e ≡ monoidFoldFun j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r
  block-sum j ds′ F {pa = pa} alg e {r} q =
    trans (cong (λ m → armOr ds′ j F {pa = pa} alg e (just (storeOr (storeFold? ds′ F alg) (monoidVerdict m (monoidWhy ds′ F alg))))) q)
          (cong (λ v → armOr ds′ j F {pa = pa} alg e (just v)) (storeOr-fm (storeFold? ds′ F alg) r))

  -- ★ (T3b S6b) a lent fold read as an arm: its block function is the lent arm's
  block-lent : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) e {r}
             → lentRead ds′ F alg ≡ just r
             → blockFun j (kbfold {at = pa} ds′ F p alg) e ≡ lentFoldFun j (wsz E) r
  block-lent j ds′ F {pa = pa} p alg e {r} q =
    trans (cong (λ m → lentArmOr ds′ j F {pa = pa} p alg e (just (storeOr (lentBack ds′ (lent? F) alg) (monoidVerdict m lent-no-arm)))) q)
          (cong (λ v → lentArmOr ds′ j F {pa = pa} p alg e (just v)) (storeOr-fm (lentBack ds′ (lent? F) alg) r))

  -- ★ a fold neither recogniser reads: the image's code
  fold-rest : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) e
            → monoidFold? ds′ F alg ≡ nothing → NotArm (kfold {at = pa} ds′ F alg)
            → blockFun j (kfold {at = pa} ds′ F alg) e ≡ lowBlock j (kfold {at = pa} ds′ F alg) e
  fold-rest j ds′ F {E} {A} {pa = pa} alg e q na =
    trans (cong (λ m → armOr ds′ j F {pa = pa} alg e (just (storeOr (storeFold? ds′ F alg) (monoidVerdict m (monoidWhy ds′ F alg))))) q)
          (go (storeFold? ds′ F alg) refl)
    where
      go : ∀ s → storeFold? ds′ F alg ≡ s
         → armOr ds′ j F {pa = pa} alg e (just (storeOr s (monoidVerdict nothing (monoidWhy ds′ F alg)))) ≡ lowBlock j (kfold {at = pa} ds′ F alg) e
      go nothing  q′ = trans (wo (shutW (walkGate ds′ F alg) refl))
                         (cong₂ (λ m l → recWrap j m (listOr j l (lowBlock j (kfold {at = pa} ds′ F alg) e)))
                             (recForm-off _ j _ _ ds′ F A alg (shut (recGate ds′ F alg) refl))
                             (listArm-off ds′ j F alg (shutL (listGate ds′ F alg) refl)))
        where
          -- (…and a walk's, the other tree walks B0)
          shutW : ∀ b → walkGate ds′ F alg ≡ b → walkGate ds′ F alg ≡ false
          shutW false g = g
          shutW true  g = ⊥-elim (na (walk-key (trans (cong₂ (λ s m → genOf (just (storeOr s (monoidVerdict m (monoidWhy ds′ F alg)))) ∧ walkGate ds′ F alg) q′ q) g)))
          wo : ∀ {m d} → walkGate ds′ F alg ≡ false → recWrap j m (listOr j (walkArm? ds′ j F alg) d) ≡ recWrap j m d
          wo {m} {d} g = cong (λ w → recWrap j m (listOr j w d)) (walkArm-off ds′ j F alg g)
          -- (NotArm: the recursion's gate is shut)
          shut : ∀ b → recGate ds′ F alg ≡ b → recGate ds′ F alg ≡ false
          shut false g = g
          shut true  g = ⊥-elim (na (rec-key (trans (cong₂ (λ s m → genOf (just (storeOr s (monoidVerdict m (monoidWhy ds′ F alg)))) ∧ recGate ds′ F alg) q′ q) g)))
          -- (…and the list write's, plan 0.159 arm 5 B0)
          shutL : ∀ b → listGate ds′ F alg ≡ b → listGate ds′ F alg ≡ false
          shutL false g = g
          shutL true  g = ⊥-elim (na (list-key (trans (cong₂ (λ s m → genOf (just (storeOr s (monoidVerdict m (monoidWhy ds′ F alg)))) ∧ listGate ds′ F alg) q′ q) g)))
      go (just x) q′ = ⊥-elim (na (store-key (cong₂ (λ s m → just (storeOr s (monoidVerdict m (monoidWhy ds′ F alg)))) q′ q)))

  lent-rest : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) e
            → lentRead ds′ F alg ≡ nothing → NotArm (kbfold {at = pa} ds′ F p alg)
            → blockFun j (kbfold {at = pa} ds′ F p alg) e ≡ lowBlock j (kbfold {at = pa} ds′ F p alg) e
  lent-rest j ds′ F {E} {A} {pa = pa} p alg e q na =
    trans (cong (λ m → lentArmOr ds′ j F {pa = pa} p alg e (just (storeOr (lentBack ds′ (lent? F) alg) (monoidVerdict m lent-no-arm)))) q)
          (go (lentBack ds′ (lent? F) alg) refl)
    where
      go : ∀ s → lentBack ds′ (lent? F) alg ≡ s
         → lentArmOr ds′ j F {pa = pa} p alg e (just (storeOr s (monoidVerdict nothing lent-no-arm))) ≡ lowBlock j (kbfold {at = pa} ds′ F p alg) e
      go nothing  q′ = trans (wo (shutW (walkGate ds′ F alg) refl))
                         (cong₂ (λ m l → recWrap j m (listOr j l (lowBlock j (kbfold {at = pa} ds′ F p alg) e)))
                             (recForm-off _ j _ _ ds′ F A alg (shut (recGate ds′ F alg) refl))
                             (lentListArm-off ds′ j F alg (shutL (listGate ds′ F alg) refl)))
        where
          -- (…and a lent walk's, the other tree walks B0)
          shutW : ∀ b → walkGate ds′ F alg ≡ b → walkGate ds′ F alg ≡ false
          shutW false g = g
          shutW true  g = ⊥-elim (na (walk-key (trans (cong₂ (λ s m → genOf (just (storeOr s (monoidVerdict m lent-no-arm))) ∧ walkGate ds′ F alg) q′ q) g)))
          wo : ∀ {m d} → walkGate ds′ F alg ≡ false → recWrap j m (listOr j (lentWalkArm? ds′ j F alg) d) ≡ recWrap j m d
          wo {m} {d} g = cong (λ w → recWrap j m (listOr j w d)) (lentWalkArm-off ds′ j F alg g)
          shut : ∀ b → recGate ds′ F alg ≡ b → recGate ds′ F alg ≡ false
          shut false g = g
          shut true  g = ⊥-elim (na (rec-key (trans (cong₂ (λ s m → genOf (just (storeOr s (monoidVerdict m lent-no-arm))) ∧ recGate ds′ F alg) q′ q) g)))
          -- (…and the lent list write's, plan 0.159 arm 6 B0)
          shutL : ∀ b → listGate ds′ F alg ≡ b → listGate ds′ F alg ≡ false
          shutL false g = g
          shutL true  g = ⊥-elim (na (list-key (trans (cong₂ (λ s m → genOf (just (storeOr s (monoidVerdict m lent-no-arm))) ∧ listGate ds′ F alg) q′ q) g)))
      go (just x) q′ = ⊥-elim (na (store-key (cong₂ (λ s m → just (storeOr s (monoidVerdict m lent-no-arm))) q′ q)))

  -- ★ a type's free that is no tree's loop
  free-rest : ∀ j T e → NotArm (kfree T) → blockFun j (kfree T) e ≡ lowBlock j (kfree T) e
  free-rest j (μt F) e na = go (treeOf F) refl
    where
      go : ∀ m → treeOf F ≡ m → treeFreeOr j F m (listFreeOr j F (lowBlock j (kfree (μt F)) e)) ≡ lowBlock j (kfree (μt F)) e
      go nothing   q = goL (listOf F) refl
        where
          goL : ∀ b → listOf F ≡ b → listFreeOr j F (lowBlock j (kfree (μt F)) e) ≡ lowBlock j (kfree (μt F)) e
          goL false r = cong (λ c → if c then listFree j F else lowBlock j (kfree (μt F)) e) r
          goL true  r = ⊥-elim (na (lfree-key q r))
      go (just pq) q = ⊥-elim (na (tree-key q))
  free-rest j One          e na = refl
  free-rest j Zero         e na = refl
  free-rest j (A ⊗t B)     e na = refl
  free-rest j (A ⊕t B)     e na = refl
  free-rest j (Ct l X)     e na = refl
  free-rest j (Fn m g A B) e na = refl
  free-rest j (Nu F)       e na = refl
  free-rest j (Bt b)       e na = refl

  -- ★ (the drop of an owned list) a list's free block is the list's free (`listFree`)
  block-list : ∀ j F e → treeOf F ≡ nothing → listOf F ≡ true → blockFun j (kfree (μt F)) e ≡ listFree j F
  block-list j F e q r = trans (cong (λ m → treeFreeOr j F m (listFreeOr j F (lowBlock j (kfree (μt F)) e))) q)
                               (cong (λ c → if c then listFree j F else lowBlock j (kfree (μt F)) e) r)

  -- ★ (drop D1) a type's copy that is no tree's loop
  copy-rest : ∀ j T e → NotArm (kcopy T) → blockFun j (kcopy T) e ≡ lowBlock j (kcopy T) e
  copy-rest j (μt F) e na = go (treeOf F) refl
    where
      go : ∀ m → treeOf F ≡ m → treeCopyOr j F m (lowBlock j (kcopy (μt F)) e) ≡ lowBlock j (kcopy (μt F)) e
      go nothing   q = refl
      go (just pq) q = ⊥-elim (na (copy-key q))
  copy-rest j One          e na = refl
  copy-rest j Zero         e na = refl
  copy-rest j (A ⊗t B)     e na = refl
  copy-rest j (A ⊕t B)     e na = refl
  copy-rest j (Ct l X)     e na = refl
  copy-rest j (Fn m g A B) e na = refl
  copy-rest j (Nu F)       e na = refl
  copy-rest j (Bt b)       e na = refl

  -- ★★ a key no sum fold's nor another arm's: its block function is its block's own lowering
  block-low : ∀ j {σ} (κ : Key σ) (e : CIn (blockᴵ κ)) → NotSum κ → NotArm κ → blockFun j κ e ≡ lowBlock j κ e
  block-low j κ@(kfold ds′ F alg) e ns na = go (monoidFold? ds′ F alg) refl
    where
      go : ∀ m → monoidFold? ds′ F alg ≡ m → blockFun j κ e ≡ lowBlock j κ e
      go nothing  q = fold-rest j ds′ F alg e q na
      go (just r) q = ⊥-elim (ns (sumKey ds′ F alg q (monoidFold-inv ds′ F alg q)))
  block-low j κ@(kbfold ds′ F p alg) e ns na = go (lentRead ds′ F alg) refl
    where
      go : ∀ m → lentRead ds′ F alg ≡ m → blockFun j κ e ≡ lowBlock j κ e
      go nothing  q = lent-rest j ds′ F p alg e q na
      go (just r) q = ⊥-elim (ns (lentKey ds′ F p alg q (lentRead-inv ds′ F alg q)))
  block-low j (kfree T)      e ns na = free-rest j T e na
  block-low j (kbody1 _ _ _) e ns na = refl
  block-low j (kbodyω _ _ _) e ns na = refl
  block-low j (kobs _ _ _)   e ns na = refl
  block-low j (kcopy T)      e ns na = copy-rest j T e na
  block-low j (ktr1 _ _ _)   e ns na = refl
  block-low j (ktrω _ _ _)   e ns na = refl
  block-low j (ktro _ _ _)   e ns na = refl
  block-low j (ktrc _ _)     e ns na = refl
  block-low j (ktrf _ _)     e ns na = refl
