-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyCode — plan 0.159, the other tree walks, map B28 / lent prune L2: ★ THE LENT
-- COPY'S FUNCTION (`Lowering.TreeWrite.copyMk`: the lent map's `copyFun`, no test; the lent prune's `PruneB.pruneBFun`,
-- one), as `MapCode` for the owned map. The walked node is only read, so a copy slot's child is loaded from its source
-- field (`src`), moved or not: the waits are `CopyWaits.CW.Wait.wts` (`waits-eq`), the first child's hole and load
-- `stepC`; the blocks: the start (0), the tests (from 1; a node's visit `visitB` at 1), a node's copy cell and hole
-- (`hL`), the node block (`nodeL`), each waiting child's push block and the next test (from `waitL`, `wb`), the pop block
-- (the hole filled, the next popped), the take block (the child from its hole), the end (`ret m`), the nil root's
-- (`ret x`), the blocks after (`bmore`).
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

module CC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (x wC p : ℕ) (qs : List ℕ) (fs : List SV)
          (tests more : List (VCode ℕ)) where
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite)
  open TreeNames x using (t)
  open TreeWrite x wC p qs fs using (src; off; module CopyD; copyStart; pushAt; pushAddr; m; h)
  module W = CopyD (suc (length tests))

  popL takeL endL afterL nodeL waitL hL : ℕ
  popL = W.popL ; takeL = W.takeL ; endL = W.endL ; afterL = W.afterL ; nodeL = W.nodeL ; waitL = W.waitL
  hL = suc (length tests)

  -- the first child: its hole the copy's field, the child loaded, the branch
  stepC : VCode ℕ
  stepC = vaddr h m (off p) ⨾ vld x x (off (src p)) ⨾ brt x popL [] 1 []

  headC popC takeC endC : VCode ℕ
  headC = vbumpt m wC ⨾ vst h 0 m ⨾ jmp nodeL []
  popC  = vst h 0 x ⨾ vpop h ⨾ brt h endL [] takeL []
  takeC = vld x h 0 ⨾ jmp 1 []
  endC  = vpop m ⨾ vfits ⨾ ret (m ∷ [])

  -- the code a node is visited at: the first test's, else the head's
  headOr : List (VCode ℕ) → VCode ℕ → VCode ℕ
  headOr []      c = c
  headOr (c ∷ _) _ = c

  visitB : VCode ℕ
  visitB = headOr tests headC

  step-eq : W.stepC ≡ stepC
  step-eq = refl

  pop-eq : W.popC ≡ popC
  pop-eq = refl

  apart-len : ∀ n qs′ → length (W.Apart.blocks t (λ q k → vld t x (off (src q)) ⨾ vst m (off q) t ⨾ k) (pushAddr m) n qs′) ≡ 2 * length qs′
  apart-len n []        = refl
  apart-len n (q ∷ qs′) = trans (cong (λ z → suc (suc z)) (apart-len (2 + n) qs′)) (sym (Data.Nat.Properties.*-suc 2 (length qs′)))

  -- the function's blocks, at the node block's code `is`
  blsC : List (VIns ℕ) → List (VBlock ℕ)
  blsC is = W.blocks copyStart (tests ++ headC ∷ []) (seqI is W.nextC) endC ++ map (vblock []) (ret (x ∷ []) ∷ more)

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
    open Wait frm bl st x m t wC stepC src using (wts; WB; pushO)

    blockAt-++ : ∀ (xs ys : List (VBlock ℕ)) k → blockAt (xs ++ ys) (length xs + k) ≡ blockAt ys k
    blockAt-++ []       ys k = refl
    blockAt-++ (b ∷ xs) ys k = blockAt-++ xs ys k

    push-eq : ∀ o k → pushAt m o k ≡ pushO o k
    push-eq zero    k = refl
    push-eq (suc o) k = refl

    -- ★ the waits, each child read from its source field
    waits-eq : ∀ n qs′ → W.Apart.waits t loadW (pushAddr m) n qs′ ≡ wts n qs′
    waits-eq n []        = step-eq
    waits-eq n (q ∷ qs′) = refl

    next-eq : W.nextC ≡ wts waitL qs
    next-eq = waits-eq waitL qs

    -- ★ each waiting child's push block and the next test, from block `n`
    wb : ∀ n qs′ (pre rest : List (VBlock ℕ))
       → bl ≡ pre ++ map (vblock []) (W.Apart.blocks t loadW (pushAddr m) n qs′) ++ rest → length pre ≡ n → WB n qs′
    wb n []        pre rest e l = tt
    wb n (q ∷ qs′) pre rest e l =
        trans (cong (λ b → blockAt b n) e) (trans (cong (blockAt (pre ++ Bn)) (trans (sym (Data.Nat.Properties.+-identityʳ n)) (cong (_+ 0) (sym l))))
                                                  (trans (blockAt-++ pre Bn 0) (cong (λ c → just (vblock [] c)) (push-eq (off q) (jmp (suc n) [])))))
      , trans (cong (λ b → blockAt b (suc n)) e)
              (trans (cong (blockAt (pre ++ Bn)) (trans (sym (Data.Nat.Properties.+-comm n 1)) (cong (_+ 1) (sym l))))
                     (trans (blockAt-++ pre Bn 1) (cong (λ c → just (vblock [] c)) (waits-eq (2 + n) qs′))))
      , wb (2 + n) qs′ (pre ++ vblock [] (pushAddr m q (jmp (suc n) [])) ∷ vblock [] (W.Apart.waits t loadW (pushAddr m) (2 + n) qs′) ∷ []) rest
           (trans e (sym (Data.List.Properties.++-assoc pre _ _)))
           (trans (Data.List.Properties.length-++ pre) (trans (cong (_+ 2) l) (Data.Nat.Properties.+-comm n 2)))
      where
        Bn : List (VBlock ℕ)
        Bn = map (vblock []) (W.Apart.blocks t loadW (pushAddr m) n (q ∷ qs′)) ++ rest

    private
      Wt : List (VBlock ℕ)
      Wt = map (vblock []) (W.Apart.blocks t loadW (pushAddr m) waitL qs)

      hn : List (VBlock ℕ)
      hn = vblock [] headC ∷ vblock [] (seqI is W.nextC) ∷ []

      pre : List (VBlock ℕ)
      pre = vblock [] (copyStart nodeL) ∷ map (vblock []) tests ++ hn

      tl : List (VBlock ℕ)
      tl = vblock [] popC ∷ vblock [] takeC ∷ vblock [] endC ∷ vblock [] (ret (x ∷ [])) ∷ map (vblock []) more

      T3 : List (VBlock ℕ)
      T3 = vblock [] popC ∷ vblock [] takeC ∷ vblock [] endC ∷ []

      as = Data.List.Properties.++-assoc

      -- (the tests' blocks, then the head's, the node block, the waits, the rest)
      mid : (map (vblock []) ((tests ++ headC ∷ []) ++ seqI is W.nextC ∷ W.Apart.blocks t loadW (pushAddr m) waitL qs) ++ T3) ++ map (vblock []) (ret (x ∷ []) ∷ more)
          ≡ map (vblock []) tests ++ hn ++ Wt ++ tl
      mid = trans (cong (λ z → (map (vblock []) z ++ T3) ++ map (vblock []) (ret (x ∷ []) ∷ more)) (as tests (headC ∷ []) (seqI is W.nextC ∷ W.Apart.blocks t loadW (pushAddr m) waitL qs)))
           (trans (as (map (vblock []) (tests ++ _)) T3 _)
              (trans (cong (_++ tl) (Data.List.Properties.map-++ (vblock []) tests (headC ∷ seqI is W.nextC ∷ W.Apart.blocks t loadW (pushAddr m) waitL qs)))
                (trans (as (map (vblock []) tests) (hn ++ Wt) tl) (cong (map (vblock []) tests ++_) (as hn Wt tl)))))

      bl-eq : bl ≡ pre ++ Wt ++ tl
      bl-eq = cong (vblock [] (copyStart nodeL) ∷_) (trans mid (sym (as (map (vblock []) tests) hn (Wt ++ tl))))

      pre-len : length pre ≡ waitL
      pre-len = cong suc (trans (Data.List.Properties.length-++ (map (vblock []) tests))
                           (trans (cong (_+ 2) (Data.List.Properties.length-map (vblock []) tests)) (Data.Nat.Properties.+-comm (length tests) 2)))

      -- (the tests, then a block's place among the head, node block and waits)
      at-hn : ∀ k → blockAt bl (suc (length tests + k)) ≡ blockAt (hn ++ Wt ++ tl) k
      at-hn k = trans (cong (λ b → blockAt b (suc (length tests + k))) bl-eq)
                  (trans (cong (λ b → blockAt (vblock [] (copyStart nodeL) ∷ b) (suc (length tests + k))) (as (map (vblock []) tests) hn (Wt ++ tl)))
                    (trans (cong (λ z → blockAt (map (vblock []) tests ++ hn ++ Wt ++ tl) (z + k)) (sym (Data.List.Properties.length-map (vblock []) tests)))
                      (blockAt-++ (map (vblock []) tests) (hn ++ Wt ++ tl) k)))

      hd : ∀ (ts : List (VCode ℕ)) (rest : List (VBlock ℕ)) → blockAt (map (vblock []) ts ++ vblock [] headC ∷ rest) 0 ≡ just (vblock [] (headOr ts headC))
      hd []      rest = refl
      hd (c ∷ _) rest = refl

    b0 : blockAt bl 0 ≡ just (vblock [] (copyStart nodeL))
    b0 = refl

    -- ★ a node's visit (block 1), its copy's head, the node block
    b1 : blockAt bl 1 ≡ just (vblock [] visitB)
    b1 = trans (cong (λ b → blockAt b 1) bl-eq)
           (trans (cong (λ b → blockAt (vblock [] (copyStart nodeL) ∷ b) 1) (as (map (vblock []) tests) hn (Wt ++ tl))) (hd tests _))

    bh : blockAt bl hL ≡ just (vblock [] headC)
    bh = trans (cong (λ k → blockAt bl (suc k)) (sym (Data.Nat.Properties.+-identityʳ (length tests)))) (at-hn 0)

    b2 : blockAt bl nodeL ≡ just (vblock [] (seqI is W.nextC))
    b2 = trans (cong (λ k → blockAt bl (suc k)) (Data.Nat.Properties.+-comm 1 (length tests))) (at-hn 1)

    wbW : WB waitL qs
    wbW = wb waitL qs pre tl bl-eq pre-len

    private
      pw-len : length (pre ++ Wt) ≡ popL
      pw-len = trans (Data.List.Properties.length-++ pre)
                 (trans (cong₂ _+_ pre-len (trans (Data.List.Properties.length-map (vblock []) (W.Apart.blocks t loadW (pushAddr m) waitL qs)) (apart-len waitL qs)))
                        (sym (Data.Nat.Properties.+-identityʳ (waitL + 2 * length qs))))

      at′ : ∀ k → blockAt bl (popL + k) ≡ blockAt tl k
      at′ k = trans (cong (λ b → blockAt b (popL + k)) (trans bl-eq (sym (as pre Wt tl))))
                (trans (cong (λ z → blockAt ((pre ++ Wt) ++ tl) (z + k)) (sym pw-len)) (blockAt-++ (pre ++ Wt) tl k))

    -- ★ the pop block, the take block, the end, the nil root's, the blocks after
    bp : blockAt bl popL ≡ just (vblock [] popC)
    bp = trans (cong (blockAt bl) (sym (Data.Nat.Properties.+-identityʳ popL))) (at′ 0)

    bt : blockAt bl takeL ≡ just (vblock [] takeC)
    bt = trans (cong (blockAt bl) (sym (Data.Nat.Properties.+-comm popL 1))) (at′ 1)

    be : blockAt bl endL ≡ just (vblock [] endC)
    be = trans (cong (blockAt bl) (sym (Data.Nat.Properties.+-suc popL 1))) (at′ 2)

    ba : blockAt bl afterL ≡ just (vblock [] (ret (x ∷ [])))
    ba = trans (cong (blockAt bl) (trans (cong suc (sym (Data.Nat.Properties.+-suc popL 1))) (sym (Data.Nat.Properties.+-suc popL 2)))) (at′ 3)

    bmore : ∀ k → blockAt bl (suc afterL + k) ≡ blockAt (map (vblock []) more) k
    bmore k = trans (cong (blockAt bl) E) (at′ (4 + k))
      where
        E : suc afterL + k ≡ popL + (4 + k)
        E = trans (cong (λ z → suc (suc (suc z)) + k) (Data.Nat.Properties.+-comm popL 1))
              (trans (cong (_+ k) (Data.Nat.Properties.+-comm 4 popL)) (Data.Nat.Properties.+-assoc popL 4 k))
