-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning — plan 0.159, the other tree walks, prune B P3d: ★★ WHAT THE OWNED
-- PRUNE'S NODE MEANS (`PruneMean.PM.Mean.PMeaning`), from the core's run. At a node the core's value is its form's
-- (`CoverPrune.CovP.cE`: the test, the kept node on the `inr` side, a nil on the other), so it is one side's
-- (`PruneSplit.split`): kept, the map's node at the kept form (`MapMeaning.MM`'s `KMt`: its writes the core's values,
-- `OkAt.wok`; its written cell the answer's node, `MapNode.Cell′`); cut, a nil. The side the test's tag
-- (`m-tst`, the core's symbols the machine's: `MM.tr-atS`). The answer at the walked names (`MM.ansOfC` at
-- `PruneNil.cutP`): a cut node a nil at the leftmost nil under it, placed at 0 (`nil-z`); its names the walked tree's
-- (`RelabP.RP.Ids.Sub`, the cut's nil one of the tree's: `nil-in`). Its word: the node's own where kept, null where cut.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _xor_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Membership.Propositional.Properties
import Data.List.Relation.Binary.Permutation.Propositional
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.SourcePath using (SrcPath)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; δd; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er; δ; δ-same)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; sv-inl; sv-inr; sv-unit; sv-in)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (module MapRun)
import Once.LinCore.VCode.Arm.Recursion.CoreRun
import Once.LinCore.VCode.Arm.TreeWalk.CoverSum
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (side; keptOf; cutOf)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (layerSem)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.TreeWrite.MapMeaning
import Once.LinCore.VCode.Arm.TreeWrite.MapNode
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.PruneNil
import Once.LinCore.VCode.Arm.TreeWrite.PruneCore
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore)
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Arm.TreeWrite.Shape
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.Walk.Assign
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Data.Empty

private
  -- the side's word: kept where the side is the kept one
  xnor-t : ∀ b → not (b xor b) ≡ true
  xnor-t false = refl
  xnor-t true  = refl

  xnor-f : ∀ a b → ¬ a ≡ b → not (a xor b) ≡ false
  xnor-f false false n = Data.Empty.⊥-elim (n refl)
  xnor-f false true  _ = refl
  xnor-f true  false _ = refl
  xnor-f true  true  n = Data.Empty.⊥-elim (n refl)


module PMI {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ))
           {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ) {owned : Bool}
           (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x owned)
           (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (fG; kids; nilS; nodeT; t; inr; kE)
  C = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC)
  open Lowering U ncty using (module TreeWrite; module TreeNames)
  open TreeWrite x (Once.LinCore.VCode.Arm.TreeWalk.CoverSum.wCT fmt ans bw G) (CR.CovR.p C) (CR.CovR.qs C) (CR.CovR.fs C) using (changed)
  open Once.LinCore.VCode.Arm.TreeWrite.MapMeaning.MM fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e
    using (T; wC; mapCode; ansOfC; bnd-ch; kidB; module At)
  module RF = Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts.MRF fmt ans bw ds′ pa alg nA fG kids nilS nodeT e
  open RF using (cntM)
  open MapRun ds′ pa alg nA fG kids nilS nodeT e using (map-run; map-node-mt)
  open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (src)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL fmt ans bw fG using (nilId; cutP)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL.At fmt ans bw fG {FS} U ncty wordOf ldConst fr P
    (Once.LinCore.VCode.Arm.TreeWrite.PruneNil.kids-hasK fmt ans bw fG 0 (sym kE)) using (nil-z)

  LS = layerSem fG cntM e

  -- ★ the prune's core: the owned run; the prune at it (`PruneCore.PCR`), the answer's ids (`PruneCore.PN`)
  core : MapCore fG e (CR.CovR.c C)
  core = record
    { run = λ v n → RecOutW.w (map-run v n) ; cnt = cntM ; yOf = RF.yOf fG
    ; same-y = λ pv nv n″ → RF.same-y fG pv nv n″
    ; word-y = λ pv nv → RF.word-y fG pv nv
    ; slot-y = λ pv nv → RF.slot-y fG pv nv }

  module PCm = Once.LinCore.VCode.Arm.TreeWrite.PruneCore.PCR fmt ans bw U ncty CP core nA map-node-mt
  module PNm = Once.LinCore.VCode.Arm.TreeWrite.PruneCore.PN fmt ans bw {FS} U ncty wordOf ldConst fr P CP
  open PCm using (SPL; tagOf)
  open PNm using (cnt-sub)

  -- ★ the answer at the walked names: a cut node a nil at its leftmost nil
  ansOf : MV T × ℕ → MV T
  ansOf = ansOfC cutP

  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)

  -- ★ the answer's word: kept, the node's own; cut, null (at the walked tree's names only)
  pickAt : (Id → ℕ) → MV T → Bool → W
  pickAt θ v b = Data.Bool.Base.if not (b xor inr) then treeW θ v else Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.null fmt ans bw {FS} U ncty wordOf ldConst fr P

  ansWAt : (Id → ℕ) → MV T × ℕ → W
  ansWAt θ (mmu i (minl a) , n) = treeW θ (mmu i (minl a))
  ansWAt θ (mmu i (minr pv) , n) = pickAt θ (mmu i (minr pv)) (side (SPL i pv n))


  module Loop (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
              (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
              (popL waitL : ℕ) (nodeC : VCode ℕ) (wcode : List (VIns ℕ)) (c₀ c″ : ℕ)
              (goE : TreeWrite.goW x wC (CR.CovR.p C) (CR.CovR.qs C) (CR.CovR.fs C) changed c₀ ≡ just (wcode , c″))
              (flc : TreeNames.flds x + proj₂ (layIn G 0) ≤ c₀)
              (plW : all (λ w → Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P (proj₂ w)) changed ≡ true)
              {frm : ℕ} {bl : List (VBlock ℕ)} {st}
              (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    Cd = mapCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    module AA = At lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc plW {frm} {bl} {st} θ hp₀ al₀

    -- ★ the answer's word: the node's own where kept, null where cut
    ansW : MV T × ℕ → W
    ansW = ansWAt θ

    -- ★★ what the prune's node means
    meaning : Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning fmt ans bw {FS} U ncty wordOf ldConst fr P Cd frm bl st θ hp₀ al₀ t inr θ
                ansOf ansW (TV θ hp₀ al₀)
    meaning = record
      { m-sd    = λ i pv nv _ → side (SPL i pv nv)
      ; m-tst   = λ i pv nv _ → tagOf pv nv (SPL i pv nv)
      ; m-ok    = λ {i} {pv} vvp at nv _ sk → AA.OkAt.wok vvp at nv (keptOf (SPL i pv nv) sk) changed (λ m → m)
      ; m-bnd   = bnd-ch
      ; m-kB    = kidB
      ; w-nil   = λ j nv → refl
      ; w-kept  = λ i pv nv _ sk → cong (λ b → Data.Bool.Base.if b then treeW θ (mmu i (minr pv)) else _) (trans (cong (λ b → not (b xor inr)) sk) (xnor-t inr))
      ; w-cut   = λ i pv nv _ sc → cong (λ b → Data.Bool.Base.if b then treeW θ (mmu i (minr pv)) else _) (xnor-f (side (SPL i pv nv)) inr sc)
      ; m-nil   = λ { j nv h a (vnil q) → vnil q }
      ; m-cut   = λ i pv nv gd sc h a →
                    let (j , we) = cutOf (SPL i pv nv) sc
                    in subst (λ w → VV (θ , h , a) (Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cutP (mmu i (minr pv)) (er w))
                                       (Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.null fmt ans bw {FS} U ncty wordOf ldConst fr P ∷ []))
                             (sym we) (vnil (nil-z (mmu i (minr pv)) gd))
      ; m-node  = λ {i} {pv} vvp at nv gd sk h a lb hEw kidSlot kidsV →
                    Once.LinCore.VCode.Arm.TreeWrite.MapNode.MN.AtN.NodeW.Cell′.res fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e
                      lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc plW {frm} {bl} {st} θ hp₀ al₀
                      vvp at nv h (keptOf (SPL i pv nv) sk) cutP a lb ansW hEw kidSlot kidsV
      ; m-kids  = λ i pv nv gd → AA.kidsTV i pv nv gd
      ; m-cells = λ { (v , n′) tv j c1 t1 →
                      Data.List.Membership.Propositional.Properties.∈-map⁺ θ
                        (subst (j ∈_) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v))
                          (Once.LinCore.VCode.Arm.Recursion.KidCells.KC.cnt-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG tv j
                            (cnt-sub v _ j c1) t1)) }
      }
