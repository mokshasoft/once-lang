-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.OpsCopy — plan 0.159, the other tree walks: ★ A TREE'S COPY WRITES ONLY THE UNIVERSE'S OPS
-- (`Image.Ops.OpIn`): what `Passes.OpsKept` reads of a tree's copy key. Its block (`Lowering.treeCopyOr`) is the lent tree
-- map's copy at the identity fields (`treeCopy?`: each word its own variable, no op), whose code is `OpsB.TWOB.CodeB`'s;
-- where the words' code is refused, the block's own code. Read off the lowering, so for every tree (no cover asked).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
open import Data.List using (List; []; _∷_; upTo)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; map)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.OpsCopy (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; allK; module In)
open import Once.LinCore.Image.Machine fmt bw using (kcopy; blockᴵ)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf; cellW; muLay)
open import Once.LinCore.VCode.Syntax fmt using (VIns)
open import Once.LinCore.VCode.Arm.TreeWrite.Ops fmt ans bw using (module TWO)
open import Once.LinCore.VCode.Arm.TreeWrite.OpsB fmt ans bw using (module TWOB)
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.VCode.Image.EveryInstruction

module TWC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) where
  open Lowering U ncty using (blockFun; recMore; recFns; treeCopyOr; lowBlock; listOr; named; module TreeWrite; module TreeNames)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO fmt bw {FS} U ncty using (OpsV)
  open TWO {FS} U ncty kin using (OI)
  open TWOB {FS} U ncty kin using (module CodeB)
  open In U using (CIn)
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllF)

  private
    vars-ok : ∀ (is : List ℕ) → All OpsV (Data.List.map sv-var is)
    vars-ok []       = []
    vars-ok (i ∷ is) = _ ∷ vars-ok is

  -- ★★ a tree's copy holds only the universe's ops, where the block's own code does
  copy-arm : ∀ {F p qs} → treeOf F ≡ just (p , qs) → (∀ j ev → AllF OI (lowBlock j (kcopy (μt F)) ev))
           → ∀ j (ev : CIn (blockᴵ (kcopy (μt F))))
           → AllF OI (blockFun j (kcopy (μt F)) ev) × All (AllF OI) (recMore j (recFns j (kcopy (μt F))))
  copy-arm {F} {p} {qs} q low j ev =
      subst (AllF OI) (sym (cong (λ m → treeCopyOr j F m (lowBlock j (kcopy (μt F)) ev)) q)) (by code refl)
    , []
    where
      wC : ℕ
      wC = cellW (muLay F) (wsz (LF∙ F (μt F)))
      fs : List SV
      fs = Data.List.map sv-var (upTo wC)
      module TW = TreeWrite 0 wC p qs fs using (copyFun; intoCopy; words)
      code : Maybe (List (VIns ℕ) × ℕ)
      code = TW.intoCopy [] TW.words (TreeNames.flds 0 + wC)
      by : ∀ m → code ≡ m → AllF OI (listOr j (map (named j) (map (TW.copyFun j (0 ∷ [])) m)) (lowBlock j (kcopy (μt F)) ev))
      by (just (is , fr)) e = CodeB.fun-ok 0 wC p qs fs FO j (0 ∷ []) is fr (CodeB.into-ok 0 wC p qs fs FO [] TW.words _ (CodeB.words-ok 0 wC p qs fs FO) e)
        where
          FO : All OpsV fs
          FO = vars-ok (upTo wC)
      by nothing          e = low j ev
