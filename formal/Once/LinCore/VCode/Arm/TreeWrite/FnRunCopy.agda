-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.FnRunCopy — plan 0.159, the other tree walks, drop D2: ★★ A TREE'S COPY'S RUN AT
-- ITS NAME (`CopyFnRun`): the copy function (`Lowering.treeCopyOr`, the lent copy at the identity fields) called on a
-- tree leaves the image's copy of it (`Core.Values.copy`) at fresh blocks, the heap as it was off them
-- (`WalkSiteL.ListEnd`). `CopyRunAt.CRA`'s run with the view the copy itself (`v° = w = proj₁ (copy v n)`: the walked
-- tree's shape, `Events.Semantics.copy-er`; at its own names, `RelabP.RP.Self` at the identity), the core the copy
-- (`CopyRun.CPR.core`), its answer at the view the copy (`RelabP.RP.Self.relabP-self`: the identity fields keep each
-- child in place, `CopyCover.CC.src-id`); its cells each named once (`copy-once`, `Events.Semantics.copy-ok`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
open import Data.List using (List; []; _∷_; _++_; upTo)
import Data.List.Properties
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Bool.ListAction using (all)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.CCC.Label using (e-fn)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.TreeWrite.FnRunCopy (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; One; Defs; LTm; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mone; copy)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er; copy-er; copy-ok; OK-le1)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vcall; _⨾_; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; module MapCore; NodeMt)
import Once.LinCore.VCode.Arm.TreeWrite.CopyCore
import Once.LinCore.VCode.Arm.TreeWrite.CopyCover
import Once.LinCore.VCode.Arm.TreeWrite.CopyRun
import Once.LinCore.VCode.Arm.TreeWrite.CopyRunAt
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.Relab
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.Words
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Step.WalkSiteL

private
  -- (a copy's cells are fresh, each named once)
  copy-once : ∀ {A} (v : MV A) n i → cnt (proj₁ (copy v n)) i ≤ 1
  copy-once v n i =
    let (ok , eq) = copy-ok v n (λ _ → 0) (λ _ _ → refl)
    in subst (_≤ 1) (eq i) (OK-le1 _ (λ _ → 0) ok (λ _ → Data.Nat.z≤n) i)

  -- (a core moved to an equal node form runs as before)
  run-subst : ∀ {E G} {fG} {e : MV E} {c c′ : SV} (q : c ≡ c′) (M : MapCore {E} {G} fG e c)
            → MapCore.run (subst (MapCore fG e) q M) ≡ MapCore.run M
  run-subst refl M = refl

  nmt-subst : ∀ {E G} {fG} {e : MV E} {c c′ : SV} (q : c ≡ c′) (M : MapCore {E} {G} fG e c)
            → (∀ i pv nv → NodeMt M i pv nv) → ∀ i pv nv → NodeMt (subst (MapCore fG e) q M) i pv nv
  nmt-subst refl M f = f

module FRC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (module TreeWrite)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; stepsS; vstate)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (Ctr)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyCover.CC fmt ans bw U ncty using (CovCopy; module CovCopy; src-id)

  -- ★ a tree's copy's run at its name: the image's copy at fresh blocks
  CopyFnRun : ∀ {G} → NotFn (μt (Kone ⊕f G)) → CanonicalName → Set
  CopyFnRun {G} nA g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Step.Env {FS} {ℕ} Data.Nat._≟_ ldConst) m₀ as c wl (θ : Id → ℕ) (v : MV (μt (Kone ⊕f G))) n
    → gets e₀ as ≡ just wl
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v wl
    → Ctr (Mem.alloc m₀)
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
         × ListEnd m₀ m′ θ mone n (proj₁ (copy v n)) wR
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  -- ★★ A TREE'S COPY'S RUN at its name
  module Copy (lok : LitOK) (oV : OpC) where

    fnRunCopy : ∀ {G} (C : CovCopy G) (nA : NotFn (μt (Kone ⊕f G))) (j : ℕ)
                (plW : all (λ w → plainE (proj₂ w))
                         (TreeWrite.words 0 (wCT G) (CR.CovR.p (CR.CovCp.rd (CovCopy.cp C))) (CR.CovR.qs (CR.CovCp.rd (CovCopy.cp C))) (CR.CovR.fs (CR.CovCp.rd (CovCopy.cp C)))) ≡ true)
              → findFn Pv (e-fn (nameOf j))
                ≡ just (TreeWrite.copyFun 0 (wCT G) (CR.CovR.p (CR.CovCp.rd (CovCopy.cp C))) (CR.CovR.qs (CR.CovCp.rd (CovCopy.cp C))) (CR.CovR.fs (CR.CovCp.rd (CovCopy.cp C)))
                                          j (0 ∷ upTo 0) (CR.CopyCode.is (CR.CovCp.cc (CovCopy.cp C)) , CR.CopyCode.fr (CR.CovCp.cc (CovCopy.cp C))))
              → CopyFnRun nA (nameOf j)
    fnRunCopy {G} C nA j plW fF frm₀ bl₀ cK st₀ e₀ m₀ as c wl θ v n eg vT CT hm =
      Once.LinCore.VCode.Arm.TreeWrite.CopyRunAt.CRA.At.runAt fmt ans bw {FS} ds f ldConst fr wordOf Pv lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀})
        CB M nmt nA j plW fF frm₀ bl₀ cK st₀ e₀ m₀ as c wl [] θ VI.θ° c′ c′ n
        (trans eg (cong just (sym (Data.List.Properties.++-identityʳ wl)))) VI.vT° CT (λ i → refl) U1 hm ANS
      where
        CB = CovCopy.cp C
        R = CR.CovCp.rd CB
        fG = CR.CovR.fG R
        c′ = proj₁ (copy v n)
        U1 : ∀ i → cnt c′ i ≤ 1
        U1 = copy-once v n
        module MDb = Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty R using (kin; module RPm)

        -- ★ the core: the copy
        M : MapCore fG mone (CR.CovR.c R)
        M = subst (MapCore fG mone) (sym (CovCopy.c≡ C)) (Once.LinCore.VCode.Arm.TreeWrite.CopyRun.CPR.core fmt ans bw nA fG)
        nmt : ∀ i pv nv → NodeMt M i pv nv
        nmt = nmt-subst (sym (CovCopy.c≡ C)) (Once.LinCore.VCode.Arm.TreeWrite.CopyRun.CPR.core fmt ans bw nA fG)
                (Once.LinCore.VCode.Arm.TreeWrite.CopyRun.CPR.node-mt fmt ans bw nA fG)

        -- ★ the view: the copy, of the walked tree's shape at its own names (`relabP` at the identity)
        module RPI = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG (λ i → i) (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (AgP; relabP; module Self)
        module SI = RPI.Self MDb.kin (λ _ → refl) using (agP-self; relabP-self)
        module MPi = Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.P fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG (λ i → i) using (ag-relabP; relab-relabP)
        AGI : RPI.AgP c′ (er v)
        AGI = subst (RPI.AgP c′) (copy-er v n) (SI.agP-self c′)
        selfI : RPI.relabP c′ (er v) ≡ c′
        selfI = trans (cong (RPI.relabP c′) (sym (copy-er v n))) (SI.relabP-self c′)
        AGv : Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.Ag fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG c′ (er v)
        AGv = subst (λ z → Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.Ag fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG z (er v)) selfI (MPi.ag-relabP c′ (er v) AGI)
        REL : Once.LinCore.VCode.Arm.TreeWrite.Relab.RL.relab fmt ans bw fG c′ (er v) ≡ c′
        REL = subst (λ z → Once.LinCore.VCode.Arm.TreeWrite.Relab.RL.relab fmt ans bw fG z (er v) ≡ z) selfI (MPi.relab-relabP c′ (er v) AGI)
        module VI = Once.LinCore.VCode.Arm.TreeWrite.CopyRunAt.CRA.View fmt ans bw {FS} ds f ldConst fr wordOf Pv fG θ v c′ c′ vT AGv REL (λ i → refl) U1 using (vT°; θ°)

        -- ★ the copy's answer at the view: the copy (the identity fields keep each child in place)
        module SM = MDb.RPm.Self MDb.kin (src-id C) using (relabP-self)
        open Once.LinCore.VCode.Arm.TreeWrite.CopyCore.CA fmt ans bw U ncty R M nA (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (ansOf)
        ANS : ansOf (c′ , n) ≡ c′
        ANS = trans (cong (λ r → MDb.RPm.relabP c′ (er (r c′ n))) (run-subst (sym (CovCopy.c≡ C)) (Once.LinCore.VCode.Arm.TreeWrite.CopyRun.CPR.core fmt ans bw nA fG)))
                (trans (cong (MDb.RPm.relabP c′) (copy-er c′ n)) (SM.relabP-self c′))
