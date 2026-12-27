-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapCode — plan 0.159, the other tree walks, map B9: ★ THE OWNED MAP'S FUNCTION, READ
-- IN PLACE (`Lowering.TreeWrite.mapBlocks`). A map moves no child (`Cover.CN.CovN.inPl`), so each child is loaded from
-- its own field: the waits are `Waits.AW.Wait.wts` (`waits-eq`), the first child's load `NodeMap`'s `stepC`; the blocks:
-- the start (0), the node block (1), each waiting child's push block and the next test (from 2, `wb`), the pop block,
-- the end (`ret m`), and the nil root's (`ret x`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; map; length)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.MapCode (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VBlock; vblock; VCode; VIns; vld; vmov; brt; vpush; vpop; jmp; ret; _⨾_; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.FlatTypes using (⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
import Once.LinCore.VCode.Arm.TreeWrite.Waits
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Relation.Nullary.Decidable.Core
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All

module MC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (x wC p : ℕ) (qs : List ℕ) (fs : List SV) where
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite)
  open TreeNames x using (t)
  open TreeWrite x wC p qs fs using (src; childK; module MapD; mapStart; mapBlocks; off; inPlace; goW; changed; reads; loads; missing; moved)
  open Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs using (ckI; ck-eq)

  popL endL afterL : ℕ
  popL = MapD.popL ; endL = MapD.endL ; afterL = MapD.afterL

  stepC : VCode ℕ
  stepC = ckI x p ⨾ brt x popL [] 1 []

  private
    ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
    ∧-l {true} _ = refl
    ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
    ∧-r {true} e = e

    -- a child read in place is loaded from its own field
    child-eq : ∀ y q k → (src q ≡ᵇ q) ≡ true → childK y q k ≡ vld y x (off q) ⨾ k
    child-eq y q k e = cong (λ b → if b then vld y x (off q) ⨾ k else vmov y (TreeNames.flds x + src q) ⨾ k) e

  -- ★ the first child's load and branch
  step-eq : (src p ≡ᵇ p) ≡ true → MapD.stepC ≡ stepC
  step-eq _ = ck-eq x p (brt x popL [] 1 [])

  apart-len : ∀ n qs′ → length (MapD.Apart.blocks t (childK t) (λ q k → vpush t ⨾ k) n qs′) ≡ 2 * length qs′
  apart-len n []        = refl
  apart-len n (q ∷ qs′) = trans (cong (λ z → suc (suc z)) (apart-len (2 + n) qs′)) (sym (Data.Nat.Properties.*-suc 2 (length qs′)))

  -- ★ the blocks, for a machine (`Waits.AW.Wait`'s code at the first child's load)
  module MB {FS : FrameSemantics} (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr)
            (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) {G : LF} (frm : ℕ) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
            (is : List (VIns ℕ)) where
    open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (blockAt)

    bl : List (VBlock ℕ)
    bl = mapBlocks is

    open Once.LinCore.VCode.Arm.TreeWrite.Waits.AW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (module Wait)
    open Wait frm bl st x t wC stepC (ckI t) using (wts; WB)

    blockAt-++ : ∀ (xs ys : List (VBlock ℕ)) k → blockAt (xs ++ ys) (length xs + k) ≡ blockAt ys k
    blockAt-++ []       ys k = refl
    blockAt-++ (b ∷ xs) ys k = blockAt-++ xs ys k

    -- ★ the waits, children read in place
    waits-eq : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → ∀ n qs′ → all (λ j → src j ≡ᵇ j) qs′ ≡ true
             → MapD.Apart.waits t (childK t) (λ q k → vpush t ⨾ k) n qs′ ≡ wts n qs′
    waits-eq ipl n []        _ = step-eq (∧-l ipl)
    waits-eq ipl n (q ∷ qs′) a = ck-eq t q (brt t (suc n) [] n [])

    next-eq : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → MapD.nextC ≡ wts 2 qs
    next-eq ipl = waits-eq ipl 2 qs (∧-r ipl)

    b0 : blockAt bl 0 ≡ just (vblock [] (mapStart 1))
    b0 = refl

    b1 : blockAt bl 1 ≡ just (vblock [] (seqI is MapD.nextC))
    b1 = refl

    -- ★ each waiting child's push block and the next test, from block `n`
    wb : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → ∀ n qs′ (pre rest : List (VBlock ℕ))
       → bl ≡ pre ++ map (vblock []) (MapD.Apart.blocks t (childK t) (λ q k → vpush t ⨾ k) n qs′) ++ rest → length pre ≡ n
       → all (λ j → src j ≡ᵇ j) qs′ ≡ true → WB n qs′
    wb ipl n []        pre rest e l a = tt
    wb ipl n (q ∷ qs′) pre rest e l a =
        trans (cong (λ b → blockAt b n) e) (trans (cong (blockAt (pre ++ Bn)) (trans (sym (Data.Nat.Properties.+-identityʳ n)) (cong (_+ 0) (sym l))))
                                                  (blockAt-++ pre Bn 0))
      , trans (cong (λ b → blockAt b (suc n)) e)
              (trans (cong (blockAt (pre ++ Bn)) (trans (sym (Data.Nat.Properties.+-comm n 1)) (cong (_+ 1) (sym l))))
                     (trans (blockAt-++ pre Bn 1) (cong (λ c → just (vblock [] c)) (waits-eq ipl (2 + n) qs′ (∧-r a)))))
      , wb ipl (2 + n) qs′ (pre ++ vblock [] (vpush t ⨾ jmp (suc n) []) ∷ vblock [] (MapD.Apart.waits t (childK t) (λ q′ k → vpush t ⨾ k) (2 + n) qs′) ∷ []) rest
           (trans e (sym (Data.List.Properties.++-assoc pre _ _)))
           (trans (Data.List.Properties.length-++ pre) (trans (cong (_+ 2) l) (Data.Nat.Properties.+-comm n 2)))
           (∧-r a)
      where
        Bn : List (VBlock ℕ)
        Bn = map (vblock []) (MapD.Apart.blocks t (childK t) (λ q′ k → vpush t ⨾ k) n (q ∷ qs′)) ++ rest

    wb2 : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → WB 2 qs
    wb2 ipl = wb ipl 2 qs (vblock [] (mapStart 1) ∷ vblock [] (seqI is MapD.nextC) ∷ []) _
                 (cong (λ z → vblock [] (mapStart 1) ∷ vblock [] (seqI is MapD.nextC) ∷ z)
                       (Data.List.Properties.++-assoc (map (vblock []) (MapD.Apart.blocks t (childK t) (λ q k → vpush t ⨾ k) 2 qs)) _ _))
                 refl (∧-r ipl)

    open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)

    private
      pre : List (VBlock ℕ)
      pre = vblock [] (mapStart 1) ∷ vblock [] (seqI is MapD.nextC) ∷ map (vblock []) (MapD.Apart.blocks t (childK t) (λ q k → vpush t ⨾ k) 2 qs)

      tl : List (VBlock ℕ)
      tl = vblock [] MapD.popC ∷ vblock [] (ret (TreeWrite.m x wC p qs fs ∷ [])) ∷ vblock [] (ret (x ∷ [])) ∷ []

      bl-eq : bl ≡ pre ++ tl
      bl-eq = Data.List.Properties.++-assoc pre _ _

      pre-len : length pre ≡ 2 + 2 * length qs
      pre-len = cong (λ z → suc (suc z)) (trans (Data.List.Properties.length-map (vblock []) (MapD.Apart.blocks t (childK t) (λ q k → vpush t ⨾ k) 2 qs)) (apart-len 2 qs))

      at : ∀ k → popL + k ≡ length pre + k
      at k = cong (_+ k) (trans (Data.Nat.Properties.+-identityʳ (2 + 2 * length qs)) (sym pre-len))

    -- ★ the pop block, the end, the nil root's
    bp : blockAt bl popL ≡ just (vblock [] (vpop x ⨾ brt x endL [] 1 []))
    bp = trans (cong (λ b → blockAt b popL) bl-eq) (trans (cong (blockAt (pre ++ tl)) (trans (sym (Data.Nat.Properties.+-identityʳ popL)) (at 0))) (blockAt-++ pre tl 0))

    be : blockAt bl endL ≡ just (vblock [] (ret (TreeWrite.m x wC p qs fs ∷ [])))
    be = trans (cong (λ b → blockAt b endL) bl-eq)
               (trans (cong (blockAt (pre ++ tl)) (trans (trans (Data.Nat.Properties.+-identityʳ (suc popL)) (Data.Nat.Properties.+-comm 1 popL)) (at 1)))
                      (blockAt-++ pre tl 1))

    ba : blockAt bl afterL ≡ just (vblock [] (ret (x ∷ [])))
    ba = trans (cong (λ b → blockAt b afterL) bl-eq)
               (trans (cong (blockAt (pre ++ tl)) (trans (cong suc (trans (Data.Nat.Properties.+-identityʳ (suc popL)) (Data.Nat.Properties.+-comm 1 popL)))
                                              (trans (Data.Nat.Properties.+-comm 1 (popL + 1)) (trans (Data.Nat.Properties.+-assoc popL 1 1) (at 2)))))
                      (blockAt-++ pre tl 2))

    -- ★ the node block's code: the fields read loaded, the changed words written, then the waits
    loads-eq : ∀ R k → seqI (loads R) k ≡ ldsC x (TreeNames.flds x) wC R k
    loads-eq []      k = refl
    loads-eq (j ∷ R) k = cong (vld (TreeNames.flds x + j) x (off j) ⨾_) (loads-eq R k)

    is-eq : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → ∀ c {c′} → inPlace [] c ≡ just (is , c′)
          → Σ (List (VIns ℕ)) λ wcode → (goW changed c ≡ just (wcode , c′)) × (seqI is (wts 2 qs) ≡ ldsC x (TreeNames.flds x) wC (reads changed) (seqI wcode (wts 2 qs)))
    is-eq ipl c {c′} q = by (goW changed c) refl q
      where
        none : Data.List.filterᵇ (λ j → Data.Bool.Base.not (src j ≡ᵇ j)) (p ∷ qs) ≡ []
        none = go (p ∷ qs) ipl
          where
            go : ∀ js → all (λ j → src j ≡ᵇ j) js ≡ true → Data.List.filterᵇ (λ j → Data.Bool.Base.not (src j ≡ᵇ j)) js ≡ []
            go []       _ = refl
            go (j ∷ js) a = trans (Data.List.Properties.filter-reject (λ j′ → Relation.Nullary.Decidable.Core.T? (Data.Bool.Base.not (src j′ ≡ᵇ j′)))
                                     (λ tt′ → subst (λ z → Data.Bool.Base.T (Data.Bool.Base.not z)) (∧-l a) tt′)) (go js (∧-r a))
        mv : moved ≡ []
        mv = cong (map src) none
        ms : ∀ R → missing [] R ≡ R
        ms R = Data.List.Properties.filter-all (λ i → Relation.Nullary.Decidable.Core.T? (Data.Bool.Base.not (Data.Bool.ListAction.any (i ≡ᵇ_) [])))
                 (Data.List.Relation.Unary.All.tabulate (λ _ → tt))
        by : ∀ r → goW changed c ≡ r → Data.Maybe.Base.map (λ q′ → loads (missing [] (reads changed)) ++ loads moved ++ proj₁ q′ , proj₂ q′) r ≡ just (is , c′)
           → Σ (List (VIns ℕ)) λ wcode → (goW changed c ≡ just (wcode , c′)) × (seqI is (wts 2 qs) ≡ ldsC x (TreeNames.flds x) wC (reads changed) (seqI wcode (wts 2 qs)))
        by (just (wcode , c″)) e refl = wcode , e
          , trans (cong (λ R → seqI (loads R ++ loads moved ++ wcode) (wts 2 qs)) (ms (reads changed)))
             (trans (cong (λ mvs → seqI (loads (reads changed) ++ loads mvs ++ wcode) (wts 2 qs)) mv)
              (trans (seqI-++′ (loads (reads changed)) wcode (wts 2 qs)) (loads-eq (reads changed) (seqI wcode (wts 2 qs)))))
          where
            seqI-++′ : ∀ xs ys k → seqI (xs ++ ys) k ≡ seqI xs (seqI ys k)
            seqI-++′ []       ys k = refl
            seqI-++′ (i ∷ xs) ys k = cong (i ⨾_) (seqI-++′ xs ys k)
        by nothing e ()
