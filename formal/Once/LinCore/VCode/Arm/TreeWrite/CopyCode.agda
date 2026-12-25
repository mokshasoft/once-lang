-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyCode — plan 0.159, the other tree walks, map B28: ★ THE LENT COPY'S FUNCTION,
-- READ IN PLACE (`Lowering.TreeWrite.copyFun`), as `MapCode` for the owned map. A map moves no child
-- (`CoverB.CNB.CovNB.inPl`), so each child is loaded from its own field: the waits are `CopyWaits.CW.Wait.wts`
-- (`waits-eq`), the first child's hole and load `stepC`; the blocks: the start (0), a node's copy cell and hole (1),
-- the node block (2), each waiting child's push block and the next test (from 3, `wb`), the pop block (the hole
-- filled, the next popped), the take block (the child from its hole), the end (`ret m`), the nil root's (`ret x`).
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

module Once.LinCore.VCode.Arm.TreeWrite.CopyCode (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vst; vaddr; vbumpt; vfits; vtag; brt; vpush; vpop; jmp; ret; _⨾_; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.FlatTypes using (⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
import Once.LinCore.VCode.Arm.TreeWrite.CopyWaits

module CC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (x wC p : ℕ) (qs : List ℕ) (fs : List SV) where
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite)
  open TreeNames x using (t)
  open TreeWrite x wC p qs fs using (src; off; module CopyD; copyStart; pushAt; pushAddr; m; h)
  module W = CopyD 1

  popL takeL endL afterL : ℕ
  popL = W.popL ; takeL = W.takeL ; endL = W.endL ; afterL = W.afterL

  -- the first child: its hole the copy's field, the child loaded, the branch
  stepC : VCode ℕ
  stepC = vaddr h m (off p) ⨾ vld x x (off p) ⨾ brt x popL [] 1 []

  headC popC takeC endC : VCode ℕ
  headC = vbumpt m wC ⨾ vst h 0 m ⨾ jmp 2 []
  popC  = vst h 0 x ⨾ vpop h ⨾ brt h endL [] takeL []
  takeC = vld x h 0 ⨾ jmp 1 []
  endC  = vpop m ⨾ vfits ⨾ ret (m ∷ [])

  private
    ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
    ∧-l {true} _ = refl
    ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
    ∧-r {true} e = e

    src-eq : ∀ q → (src q ≡ᵇ q) ≡ true → src q ≡ q
    src-eq q e = Data.Nat.Properties.≡ᵇ⇒≡ (src q) q (subst Data.Bool.Base.T (sym e) tt)

  step-eq : (src p ≡ᵇ p) ≡ true → W.stepC ≡ stepC
  step-eq e = cong (λ z → vaddr h m (off p) ⨾ vld x x (off z) ⨾ brt x popL [] 1 []) (src-eq p e)

  pop-eq : W.popC ≡ popC
  pop-eq = refl

  apart-len : ∀ n qs′ → length (W.Apart.blocks t (λ q k → vld t x (off (src q)) ⨾ vst m (off q) t ⨾ k) (pushAddr m) n qs′) ≡ 2 * length qs′
  apart-len n []        = refl
  apart-len n (q ∷ qs′) = trans (cong (λ z → suc (suc z)) (apart-len (2 + n) qs′)) (sym (Data.Nat.Properties.*-suc 2 (length qs′)))

  -- the function's blocks, at the node block's code `is`
  blsC : List (VIns ℕ) → List (VBlock ℕ)
  blsC is = W.blocks copyStart (headC ∷ []) (seqI is W.nextC) endC ++ map (vblock []) (ret (x ∷ []) ∷ [])

  -- (the load and the push of a waiting child)
  loadW : ℕ → VCode ℕ → VCode ℕ
  loadW q k = vld t x (off (src q)) ⨾ vst m (off q) t ⨾ k

  -- ★ the blocks, for a machine
  module MB {FS : FrameSemantics} (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr)
            (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) {G : LF} (frm : ℕ) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
            (is : List (VIns ℕ)) where
    open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (blockAt)

    bl : List (VBlock ℕ)
    bl = blsC is

    open Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (module Wait)
    open Wait frm bl st x m t wC stepC using (wts; WB; pushO)

    blockAt-++ : ∀ (xs ys : List (VBlock ℕ)) k → blockAt (xs ++ ys) (length xs + k) ≡ blockAt ys k
    blockAt-++ []       ys k = refl
    blockAt-++ (b ∷ xs) ys k = blockAt-++ xs ys k

    push-eq : ∀ o k → pushAt m o k ≡ pushO o k
    push-eq zero    k = refl
    push-eq (suc o) k = refl

    -- ★ the waits, children read in place
    waits-eq : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → ∀ n qs′ → all (λ j → src j ≡ᵇ j) qs′ ≡ true
             → W.Apart.waits t loadW (pushAddr m) n qs′ ≡ wts n qs′
    waits-eq ipl n []        _ = step-eq (∧-l ipl)
    waits-eq ipl n (q ∷ qs′) a = cong (λ z → vld t x (off z) ⨾ vst m (off q) t ⨾ brt t (suc n) [] n []) (src-eq q (∧-l a))

    next-eq : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → W.nextC ≡ wts 3 qs
    next-eq ipl = waits-eq ipl 3 qs (∧-r ipl)

    b0 : blockAt bl 0 ≡ just (vblock [] (copyStart 2))
    b0 = refl

    b1 : blockAt bl 1 ≡ just (vblock [] headC)
    b1 = refl

    b2 : blockAt bl 2 ≡ just (vblock [] (seqI is W.nextC))
    b2 = refl

    -- ★ each waiting child's push block and the next test, from block `n`
    wb : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → ∀ n qs′ (pre rest : List (VBlock ℕ))
       → bl ≡ pre ++ map (vblock []) (W.Apart.blocks t loadW (pushAddr m) n qs′) ++ rest → length pre ≡ n
       → all (λ j → src j ≡ᵇ j) qs′ ≡ true → WB n qs′
    wb ipl n []        pre rest e l a = tt
    wb ipl n (q ∷ qs′) pre rest e l a =
        trans (cong (λ b → blockAt b n) e) (trans (cong (blockAt (pre ++ Bn)) (trans (sym (Data.Nat.Properties.+-identityʳ n)) (cong (_+ 0) (sym l))))
                                                  (trans (blockAt-++ pre Bn 0) (cong (λ c → just (vblock [] c)) (push-eq (off q) (jmp (suc n) [])))))
      , trans (cong (λ b → blockAt b (suc n)) e)
              (trans (cong (blockAt (pre ++ Bn)) (trans (sym (Data.Nat.Properties.+-comm n 1)) (cong (_+ 1) (sym l))))
                     (trans (blockAt-++ pre Bn 1) (cong (λ c → just (vblock [] c)) (waits-eq ipl (2 + n) qs′ (∧-r a)))))
      , wb ipl (2 + n) qs′ (pre ++ vblock [] (pushAddr m q (jmp (suc n) [])) ∷ vblock [] (W.Apart.waits t loadW (pushAddr m) (2 + n) qs′) ∷ []) rest
           (trans e (sym (Data.List.Properties.++-assoc pre _ _)))
           (trans (Data.List.Properties.length-++ pre) (trans (cong (_+ 2) l) (Data.Nat.Properties.+-comm n 2)))
           (∧-r a)
      where
        Bn : List (VBlock ℕ)
        Bn = map (vblock []) (W.Apart.blocks t loadW (pushAddr m) n (q ∷ qs′)) ++ rest

    private
      pre : List (VBlock ℕ)
      pre = vblock [] (copyStart 2) ∷ vblock [] headC ∷ vblock [] (seqI is W.nextC) ∷ map (vblock []) (W.Apart.blocks t loadW (pushAddr m) 3 qs)

      tl : List (VBlock ℕ)
      tl = vblock [] popC ∷ vblock [] takeC ∷ vblock [] endC ∷ vblock [] (ret (x ∷ [])) ∷ []

      bl-eq : bl ≡ pre ++ tl
      bl-eq = cong (λ z → vblock [] (copyStart 2) ∷ vblock [] headC ∷ vblock [] (seqI is W.nextC) ∷ z)
                   (Data.List.Properties.++-assoc (map (vblock []) (W.Apart.blocks t loadW (pushAddr m) 3 qs))
                      (vblock [] popC ∷ vblock [] takeC ∷ vblock [] endC ∷ []) (vblock [] (ret (x ∷ [])) ∷ []))

    wb3 : all (λ j → src j ≡ᵇ j) (p ∷ qs) ≡ true → WB 3 qs
    wb3 ipl = wb ipl 3 qs (vblock [] (copyStart 2) ∷ vblock [] headC ∷ vblock [] (seqI is W.nextC) ∷ []) tl bl-eq refl (∧-r ipl)

    private
      pre-len : length pre ≡ 3 + 2 * length qs
      pre-len = cong (λ z → suc (suc (suc z))) (trans (Data.List.Properties.length-map (vblock []) (W.Apart.blocks t loadW (pushAddr m) 3 qs)) (apart-len 3 qs))

      at : ∀ k → popL + k ≡ length pre + k
      at k = cong (_+ k) (trans (Data.Nat.Properties.+-identityʳ (3 + 2 * length qs)) (sym pre-len))

      at′ : ∀ k → blockAt bl (popL + k) ≡ blockAt tl k
      at′ k = trans (cong (λ b → blockAt b (popL + k)) bl-eq) (trans (cong (blockAt (pre ++ tl)) (at k)) (blockAt-++ pre tl k))

    -- ★ the pop block, the take block, the end, the nil root's
    bp : blockAt bl popL ≡ just (vblock [] popC)
    bp = trans (cong (blockAt bl) (sym (Data.Nat.Properties.+-identityʳ popL))) (at′ 0)

    bt : blockAt bl takeL ≡ just (vblock [] takeC)
    bt = trans (cong (blockAt bl) (sym (Data.Nat.Properties.+-comm popL 1))) (at′ 1)

    be : blockAt bl endL ≡ just (vblock [] endC)
    be = trans (cong (blockAt bl) (sym (Data.Nat.Properties.+-suc popL 1))) (at′ 2)

    ba : blockAt bl afterL ≡ just (vblock [] (ret (x ∷ [])))
    ba = trans (cong (blockAt bl) (trans (cong suc (sym (Data.Nat.Properties.+-suc popL 1))) (sym (Data.Nat.Properties.+-suc popL 2)))) (at′ 3)
