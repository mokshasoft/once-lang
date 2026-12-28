-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneSetup — plan 0.159, the other tree walks, prune B P3c: ★ THE PRUNE'S LOOP CODE AT
-- A CALL (`PSetup`). Over the map's fixed facts (`LoopSetup.LM.Code`: the node's reads, writes, moves, `nodeC` the prune's
-- node block): the test (its code at the fields' names, its own reads, plain), the name `u` a waiting child is tested
-- in, the node block's loads (those the test has not made), and the function's blocks: the test at 1, the node at 2,
-- the waits from 3, the pop, the take, the end, the cut, the in-line free at `freeL` (`TreeWalk.PruneFree.PF.At`'s).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
open import Data.Bool.Base using (Bool; true)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneSetup (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own; kidsOf; layIn)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vst; vmov; vtag; vaddr; vpush; vpop; vfreec; brt; jmp; _⨾_; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWalk.LoopOwn
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Arm.TreeWrite.PruneWaits

module PS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; blockAt)
  open Lowering U ncty using (svCE; envF; readsF; seqI; cellOff; module TreeNames; module TreeWrite; module TreeRead; noLeaf)
  open LM {FS} U ncty wordOf ldConst fr P using (Code)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)
  open Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO fmt ans bw {FS} U ncty wordOf ldConst fr P using (hLo; pLo; eLo)

  -- ★ the prune's loop code at a call
  record PSetup (C : Code) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) : Set where
    open Code C
    open TreeNames x using (t; l; r; flds)
    open TreeWrite x wC p qs fs using (kid; h; moved; missing; way)
    open Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs using (ckI)
    field
      -- the test: its code at the fields' names, reading the node's own words, plain; kept on the `inr` side
      tst   : SV
      inr   : Bool
      ts    : List (VIns ℕ)
      g cT cT′ : ℕ
      tsE   : svCE tst (envF flds) cT ≡ just (ts , g ∷ [] , cT′)
      tflc  : flds + proj₂ (layIn G 0) ≤ cT
      town  : own (kidsOf G 0) (proj₂ (layIn G 0)) tst ≡ true
      tpl   : plainE tst ≡ true
      -- a waiting child's name, above the fields'
      u     : ℕ
      flu   : flds + proj₂ (layIn G 0) ≤ u
      -- the node block's loads: the reads the test has not loaded
      Rl    : List ℕ
      rlE   : Rl ≡ missing (readsF tst []) R
      kidP  : kid p ≡ true
      kidQ  : ∀ {q} → q ∈ qs → kid q ≡ true
      offP  : cellOff wC p ≡ suc p
      endL takeL cutL freeL : ℕ
      endC  : VCode ℕ
      nodeE : nodeC ≡ ldsC x flds wC (Rl ++ moved) (seqI wcode (Once.LinCore.VCode.Arm.TreeWrite.PruneWaits.PW.Waits.H.wts fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                         frm bl st x u wC p qs fs (vaddr h x (cellOff wC p) ⨾ ckI x p ⨾ brt x popL [] 1 []) 3 qs))
      b1    : blockAt bl 1 ≡ just (vblock [] (ldsC x flds wC (readsF tst []) (seqI ts (way inr g 2 cutL))))
      b2    : blockAt bl 2 ≡ just (vblock [] nodeC)
      wb    : Once.LinCore.VCode.Arm.TreeWrite.PruneWaits.PW.Waits.H.WB fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                frm bl st x u wC p qs fs (vaddr h x (cellOff wC p) ⨾ ckI x p ⨾ brt x popL [] 1 []) 3 qs
      bp    : blockAt bl popL ≡ just (vblock [] (vpop h ⨾ brt h endL [] takeL []))
      btk   : blockAt bl takeL ≡ just (vblock [] (vld x h 0 ⨾ jmp 1 []))
      be    : blockAt bl endL ≡ just (vblock [] endC)
      bc    : blockAt bl cutL ≡ just (vblock [] (vtag t nullTag ⨾ vst h 0 t ⨾ jmp freeL []))
      f0    : blockAt bl freeL ≡ just (vblock [] (vmov r x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp (hLo x wC p qs freeL) []))
      f1    : blockAt bl (hLo x wC p qs freeL) ≡ just (vblock [] (TreeRead.D′.nextC true x wC p qs [] noLeaf [] freeL))
      f2    : blockAt bl (pLo x wC p qs freeL) ≡ just (vblock [] (vpop x ⨾ brt x (eLo x wC p qs freeL) [] (hLo x wC p qs freeL) []))
      f3    : blockAt bl (eLo x wC p qs freeL) ≡ just (vblock [] (vfreec l r wC ⨾ jmp popL []))
