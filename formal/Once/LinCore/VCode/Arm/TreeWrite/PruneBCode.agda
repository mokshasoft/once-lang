-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneBCode — plan 0.159, the other tree walks, lent prune L3: ★ THE LENT PRUNE'S
-- LOOP CODE (`Lowering.TreeWrite.PruneB.pruneBFun`, `tree-prune.s`'s borrowed loop). The lent copy's code
-- (`CopyRd.RD.At.ccOf`) at the prune's choices: a node kept where its test's side is the kept one (`keep`, the owned
-- prune's at its core, `PruneCore.PCR.keep`), visited at its test (`visitC`, block 1), its copy's head at 2, its node block at 3,
-- the waits from 4 (`CopyCode.CC` at one test); the node block's code the fields the test did not load
-- (`CoverPrune.CovP.isE` at `owned = false`: `intoCopy` from the test's reads). Its blocks at its name (`SC`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _xor_)
open import Data.List using (List; []; _∷_; _++_; map; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneBCode (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minr)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.PruneCore
import Once.LinCore.VCode.Arm.TreeWrite.CopyCode
import Once.LinCore.VCode.Arm.TreeWrite.CopyRd
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Shape.CodeUp

module PBC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ))
           {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} (x : ℕ)
           (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x false)
           (nA : NotFn (μt (Kone ⊕f G))) {E′} {e : MV E′}
           (M : MapCore (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP) e
                        (CR.CovR.c (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP)))
           (nodeC : ∀ i pv nv → Mt (σT (layInT (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP) 0 (MapCore.yOf M pv nv)))
                                   (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.c CP) (μt (Kone ⊕f G))
                                   (MapCore.run M (mmu i (minr pv)) nv)) where
  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (inr; p; qs; fs; wE; rs; rg; fr₁; rsE; ts; g; fr₂; tsE; is; isE; tOwn)
  tst : _
  tst = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.t CP
  u : ℕ
  u = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fr CP
  C = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP
  wC : ℕ
  wC = wCT G
  open Lowering U ncty using (readsF; envF; module TreeNames; module TreeWrite)
  open TreeNames x using (flds)
  module PB = TreeWrite.PruneB x wC p qs fs tst inr
  module CU = Once.LinCore.VCode.Shape.CodeUp.CU fmt bw U ncty using (svCE-up)
  module RDc = Once.LinCore.VCode.Arm.TreeWrite.CopyRd.RD fmt ans bw U ncty C using (nE)
  module PMm = Once.LinCore.VCode.Arm.TreeWrite.PruneCore.PCR fmt ans bw U ncty CP M nA nodeC using (keep; SPL; nmK; tagOf; module CAp)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; blockAt)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup)

  -- ★ the names: the root's test from the fields' end, the loop's after it, the copy's writes after that
  up₁ : flds + wC ≤ fr₁
  up₁ = CU.svCE-up tst (envF flds) (flds + wC) rsE
  up₂ : fr₁ ≤ fr₂
  up₂ = CU.svCE-up tst (envF flds) fr₁ tsE

  flc : flds + proj₂ (layIn G 0) ≤ fr₂
  flc = Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (cong (flds +_) RDc.nE)) (Data.Nat.Properties.≤-trans up₁ up₂)

  -- ★ a node kept: its test's side the kept one
  keep : Id → MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → Bool
  keep = PMm.keep

  -- the loop's test, a node's visit
  testC : VCode ℕ
  testC = PB.test ts g 2 PB.cutL

  -- ★ the function's blocks, at its name
  module At (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
            (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
            (j : ℕ) (ps : List ℕ) where
    F : VFun ℕ
    F = PB.pruneBFun j ps rs rg ts g (is , u)

    module K = Once.LinCore.VCode.Arm.TreeWrite.CopyCode.CC fmt ans bw U ncty x wC p qs fs (testC ∷ []) (PB.more rs rg)

    -- ★ the copy's choices: the visit the test, its fields loaded before the node block, kept nodes the test's kept side
    A : Once.LinCore.VCode.Arm.TreeWrite.CopyRd.RD.At.CcArgs fmt ans bw U ncty C wordOf ldConst fr P
    A = record
      { popL = K.popL ; takeL = K.takeL ; endL = K.endL ; have = readsF tst []
      ; hvO = Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM.reads-ownF fmt ans bw {FS} U ncty wordOf ldConst fr P tst tOwn
      ; is = is ; cc = fr₂ ; c″ = u ; cpE = isE ; flc = flc ; keep = keep ; visitC = testC ; headL = 2 ; nodeL = 3 ; waitL = 4 }

    Cd : CCode
    Cd = Once.LinCore.VCode.Arm.TreeWrite.CopyRd.RD.At.ccA fmt ans bw U ncty C wordOf ldConst fr P
           lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) PMm.CAp.LS A

    module B (st : List Susp) = K.MB {FS} wordOf ldConst fr P {G} (fr F) st is

    -- ★ the function's blocks: the lent copy's at one test (opaque: a record of block proofs, compared by name, never
    -- eta-expanded field by field where two spellings of it meet)
    opaque
      SC : ∀ st → CSetup Cd (fr F) (VFun.blocks F) st
      SC st = record { bp = B.bp st ; bt = B.bt st ; b1 = B.b1 st ; bh = B.bh st
                     ; b2 = trans (B.b2 st) (cong (λ k → just (vblock [] (Lowering.seqI U ncty is k))) (B.next-eq st))
                     ; wb = B.wbW st }
