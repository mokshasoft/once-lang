-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.ViewB — plan 0.159, the other tree walks, mirror M6: ★ THE LENT COPY'S VIEW. The
-- walked tree's ids may repeat, so the lent copy walks the view at the answer's names (`FnRunMapB`): the walked tree's
-- shape and words, its child `k` at the answer's child `inv k`, `inv` undoing the moves (`Walked.Inv`): `v° = relabP inv
-- w (er v)`. Of the walked tree's shape (`AGv`), each name as often as in the answer (`CNT`); the copy's answer there,
-- each child slot `q` at the view's child `src q`, is the answer (`BACK`, `RelabBack.RB.Back.back`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.List using (List; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst)
import Data.Bool.Base
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Arm.TreeWrite.ViewB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB fmt ans bw using (module CNB)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRunB fmt ans bw using (module MapRunB)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (module RN)
import Once.LinCore.VCode.Arm.TreeWrite.CoverRead
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.Walked
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.RelabBack
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.Relab
import Once.LinCore.VCode.Arm.TreeWrite.MapAgreeB
import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic
import Once.LinCore.VCode.Arm.TreeWalk.Visited

module VB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ Data.Bool.Base.true}
          {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {x : ℕ}
          (C : CNB.CovNB U ncty ds′ G alg x) (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) (v : MV (μt (Kone ⊕f G))) (n : ℕ) where
  open CNB.CovNB C using (fG)
  open RN fG using (ren-id)

  -- ★ the moves: child slot `q` of the answer reads the walked child at `src q`; `inv` undoes it
  module MDb = Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty (Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.ofNB fmt ans bw U ncty C)
  module IV = Once.LinCore.VCode.Arm.TreeWrite.Walked.Inv MDb.src (kidsOf G 0) using (inv; inv-in; inv-src; inv-↭; src-inv)

  UQs : Unique (map MDb.src (kidsOf G 0))
  UQs = Once.LinCore.VCode.Arm.TreeWalk.Visited.uniq-↭ fmt ans bw (Once.LinCore.VCode.Arm.TreeWrite.CopyStatic.kids-uniq fmt ans bw G 0) (↭-sym MDb.permK)

  m∈ : ∀ {k} → k ∈ kidsOf G 0 → k ∈ map MDb.src (kidsOf G 0)
  m∈ = Data.List.Relation.Binary.Permutation.Propositional.Properties.∈-resp-↭ (↭-sym MDb.permK)

  module RPi = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG IV.inv (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (AgP; Moves; moves-of; relabP)

  mvsI : ∀ p′ → RPi.Moves (SlotsOf.slots {G} fG p′)
  mvsI = RPi.moves-of (λ m → IV.inv-in (m∈ m)) MDb.kin

  module MPi = Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.P fmt ans bw {FS} U ncty wordOf ldConst fr P fG IV.inv using (ag-relabP; relab-relabP; module Perm)
  module MPPi = MPi.Perm mvsI (IV.inv-↭ UQs MDb.permK) using (cnt-relabP)
  module MR = Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (Ag)

  -- ★ the core's answer: of the walked tree's shape, its children moved
  w : MV (μt (Kone ⊕f G))
  w = RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e v n)

  AG0 : MDb.RPm.AgP v (er w)
  AG0 = subst (λ u → MDb.RPm.AgP v (er (RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e u n)))) (ren-id v)
          (Once.LinCore.VCode.Arm.TreeWrite.MapAgreeB.MAB.run-agP fmt ans bw {FS} U ncty wordOf ldConst fr P C nA e (λ i → i) v n)

  -- (the walked tree's child `k` agrees with the answer's child `inv k`)
  AGi : RPi.AgP w (er v)
  AGi = Once.LinCore.VCode.Arm.TreeWrite.RelabBack.RB.Back.Flip.flip fmt ans bw fG MDb.src IV.inv (λ m → IV.src-inv (m∈ m)) MDb.kin MDb.mvs mvsI
          (λ m → IV.inv-in (m∈ m)) v w AG0

  -- ★ the view
  v° : MV (μt (Kone ⊕f G))
  v° = RPi.relabP w (er v)

  AGv : MR.Ag v° (er v)
  AGv = MPi.ag-relabP w (er v) AGi

  REL : Once.LinCore.VCode.Arm.TreeWrite.Relab.RL.relab fmt ans bw fG v° (er v) ≡ v°
  REL = MPi.relab-relabP w (er v) AGi

  CNT : ∀ i → cnt v° i ≡ cnt w i
  CNT i = MPPi.cnt-relabP w (er v) i

  -- ★ the copy's answer at the view: the answer
  BACK : MDb.RPm.relabP v° (er w) ≡ w
  BACK = Once.LinCore.VCode.Arm.TreeWrite.RelabBack.RB.Back.back fmt ans bw fG IV.inv MDb.src (λ m → IV.inv-src UQs m) MDb.kin mvsI MDb.mvs w v AGi
