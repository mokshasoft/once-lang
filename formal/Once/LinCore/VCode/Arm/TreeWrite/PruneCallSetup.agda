-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneCallSetup — plan 0.159, the other tree walks, prune B P3e: ★ THE PRUNE'S LOOP
-- CODE AT ITS FUNCTION (`PruneSetup.PS.PSetup`, from the cover `CoverPrune.CP.CovP` and the function's blocks
-- `PruneCode.PC.At`). The loop code the map's (`MapMeaning.MM.mapCode`) at the test's first free name, its node block
-- the in-place write after the test's loads (`Loads.LD.InPlace.inPlace-eq`) and the hole waits (`waits-eq`, their blocks
-- `wb`); the test's names past the fields' and the waiting child's past them (`Shape.CodeUp`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Base
open import Data.List using (List; []; _∷_; _++_; map; length)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Once.SourcePath using (SrcPath)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneCallSetup (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; vaddr; vpush; brt; jmp; ret; _⨾_; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.MapMeaning
import Once.LinCore.VCode.Arm.TreeWrite.PruneCode
import Once.LinCore.VCode.Arm.TreeWrite.PruneSetup
import Once.LinCore.VCode.Arm.TreeWrite.PruneWaits
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Shape.CodeUp

module PCS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ))
           {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
           (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x true)
           (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (inr; p; qs; fs; wE; rs; rg; fr₁; rsE; ts; g; fr₂; tsE; is; isE; tOwn)
  tst : _
  tst = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.t CP
  u : ℕ
  u = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fr CP
  C = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP
  wC : ℕ
  wC = wCT G
  open Lowering U ncty using (seqI; readsF; envF; cellOff; module TreeNames; module TreeWrite)
  open TreeNames x using (flds)
  open TreeWrite x wC p qs fs using (changed; moved; reads; missing; goW; childK; pushAt; pushAddr; h; m; way; kid)
  open Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs using (ckI; ck-eq; kid-p; kid-q)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)
  module IP = Once.LinCore.VCode.Arm.TreeWalk.Loads.LD.InPlace fmt ans bw {FS} U ncty wordOf ldConst fr P x wC p qs fs
  module CU = Once.LinCore.VCode.Shape.CodeUp.CU fmt bw U ncty using (svCE-up)
  module CW = Once.LinCore.VCode.Shape.CodeUp.CU.W fmt bw U ncty x wC p qs fs using (inPlace-up)
  module PCo = Once.LinCore.VCode.Arm.TreeWrite.PruneCode.PC fmt ans bw U ncty x wC p qs fs tst inr using (module At)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; blockAt)
  open Once.LinCore.VCode.Arm.TreeWrite.MapMeaning.MM fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x C
    (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.nilS CP) (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.nodeT CP) nA e using (mapCode)

  -- ★ the names: the root's test from the fields' end, the loop's after it, the writes after that
  nE′ : proj₂ (layIn G 0) ≡ wC
  nE′ = Data.Nat.Properties.≡ᵇ⇒≡ (proj₂ (layIn G 0)) wC (subst Data.Bool.Base.T (sym wE) tt)

  up₁ : flds + wC ≤ fr₁
  up₁ = CU.svCE-up tst (envF flds) (flds + wC) rsE
  up₂ : fr₁ ≤ fr₂
  up₂ = CU.svCE-up tst (envF flds) fr₁ tsE
  up₃ : fr₂ ≤ u
  up₃ = CW.inPlace-up (readsF tst []) fr₂ isE

  rflc : flds + proj₂ (layIn G 0) ≤ flds + wC
  rflc = Data.Nat.Properties.≤-reflexive (cong (flds +_) nE′)
  tflc : flds + proj₂ (layIn G 0) ≤ fr₁
  tflc = Data.Nat.Properties.≤-trans rflc up₁
  flc : flds + proj₂ (layIn G 0) ≤ fr₂
  flc = Data.Nat.Properties.≤-trans tflc up₂
  flu : flds + proj₂ (layIn G 0) ≤ u
  flu = Data.Nat.Properties.≤-trans flc up₃

  -- ★ the node block's writes: the in-place write after the test's loads
  IE = IP.inPlace-eq (readsF tst []) fr₂ isE
  wcode : List (VIns ℕ)
  wcode = proj₁ IE
  goE : goW changed fr₂ ≡ just (wcode , u)
  goE = proj₁ (proj₂ IE)

  -- ★ the function's blocks, at its name
  module At (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
            (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
            (j : ℕ) (ps : List ℕ) where
    module A = PCo.At j ps rs rg ts g is u
    module B = A.MB {FS} ldConst fr using (b1; b2; bc; be; bf0; bf1; bf2; bf3; blockAt-++; bp; bt)
    F : VFun ℕ
    F = A.Fn
    bl : List (VBlock ℕ)
    bl = A.bl
    module Du = A.Du using (nextC; module Apart)

    nodeC : VCode ℕ
    nodeC = seqI is Du.nextC

    -- the loop code: the map's, at the test's first free name
    Cd = mapCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) A.popL 3 nodeC wcode fr₂ u goE flc

    -- (the first child's word and the branch on to the test)
    K : VCode ℕ
    K = vaddr h x (cellOff wC p) ⨾ ckI x p ⨾ brt x A.popL [] 1 []

    module WS (st : List Susp) where
      module PW = Once.LinCore.VCode.Arm.TreeWrite.PruneWaits.PW.Waits fmt ans bw {FS} U ncty wordOf ldConst fr P {G} (fr F) bl st x u wC p qs fs K using (module H)
      open PW.H using (wts; WB)

      -- ★ the waits, each child's word by `childK`
      waits-eq : ∀ n qs′ → Du.Apart.waits u (childK u) (pushAddr x) n qs′ ≡ wts n qs′
      waits-eq n []        = cong (vaddr h x (cellOff wC p) ⨾_) (ck-eq x p (brt x A.popL [] 1 []))
      waits-eq n (q ∷ qs′) = ck-eq u q (brt u (suc n) [] n [])

      -- ★ each waiting child's push block and the next test, from block `n`
      wb : ∀ n qs′ (pre rest : List (VBlock ℕ))
         → bl ≡ pre ++ map (vblock []) (Du.Apart.blocks u (childK u) (pushAddr x) n qs′) ++ rest → length pre ≡ n → WB n qs′
      wb n []        pre rest e l = tt
      wb n (q ∷ qs′) pre rest e l =
          trans (cong (λ b → blockAt b n) e)
                (trans (cong (blockAt (pre ++ Bn)) (trans (sym (Data.Nat.Properties.+-identityʳ n)) (cong (_+ 0) (sym l))))
                       (trans (B.blockAt-++ pre Bn 0) (cong (λ c → just (vblock [] c)) (push-eq′ (cellOff wC q) (jmp (suc n) [])))))
        , trans (cong (λ b → blockAt b (suc n)) e)
                (trans (cong (blockAt (pre ++ Bn)) (trans (sym (Data.Nat.Properties.+-comm n 1)) (cong (_+ 1) (sym l))))
                       (trans (B.blockAt-++ pre Bn 1) (cong (λ c → just (vblock [] c)) (waits-eq (2 + n) qs′))))
        , wb (2 + n) qs′ (pre ++ vblock [] (pushAddr x q (jmp (suc n) [])) ∷ vblock [] (Du.Apart.waits u (childK u) (pushAddr x) (2 + n) qs′) ∷ []) rest
             (trans e (sym (Data.List.Properties.++-assoc pre _ _)))
             (trans (Data.List.Properties.length-++ pre) (trans (cong (_+ 2) l) (Data.Nat.Properties.+-comm n 2)))
        where
          Bn : List (VBlock ℕ)
          Bn = map (vblock []) (Du.Apart.blocks u (childK u) (pushAddr x) n (q ∷ qs′)) ++ rest
          push-eq′ : ∀ o k → pushAt x o k ≡ PW.H.pushO o k
          push-eq′ zero    k = refl
          push-eq′ (suc o) k = refl

      pre₃ : List (VBlock ℕ)
      pre₃ = vblock [] A.rootC ∷ vblock [] A.testC ∷ vblock [] nodeC ∷ []

      wb₃ : WB 3 qs
      wb₃ = wb 3 qs pre₃ A.Rest (trans A.bl-eq (Data.List.Properties.++-assoc pre₃ (map (vblock []) A.waitBs) A.Rest)) refl

      -- (the test block's code: the test's loads, then the test)
      testE : A.testC ≡ ldsC x flds wC (readsF tst []) (seqI ts (way inr g 2 A.cutL))
      testE = trans (IP.seqI-++ (Lowering.TreeWrite.loads U ncty x wC p qs fs (readsF tst [])) ts (way inr g 2 A.cutL))
                    (IP.loads-eq (readsF tst []) (seqI ts (way inr g 2 A.cutL)))

      -- ★★ THE PRUNE'S LOOP CODE AT ITS FUNCTION
      setup : (tpl : Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P tst ≡ true)
            → (offP : cellOff wC p ≡ suc p)
            → Once.LinCore.VCode.Arm.TreeWrite.PruneSetup.PS.PSetup fmt ans bw {FS} U ncty wordOf ldConst fr P Cd (fr F) bl st
      setup tpl offP = record
        { tst = tst ; inr = inr ; ts = ts ; g = g ; cT = fr₁ ; cT′ = fr₂ ; tsE = tsE ; tflc = tflc ; town = tOwn ; tpl = tpl
        ; u = u ; flu = flu ; Rl = missing (readsF tst []) (reads changed) ; rlE = refl
        ; kidP = kid-p ; kidQ = kid-q ; offP = offP
        ; endL = A.endL ; takeL = A.takeL ; cutL = A.cutL ; freeL = A.freeL ; endC = ret (m ∷ [])
        ; nodeE = trans (cong (seqI is) (waits-eq 3 qs)) (proj₂ (proj₂ IE) (wts 3 qs))
        ; b1 = trans B.b1 (cong (λ c → just (vblock [] c)) testE)
        ; b2 = B.b2 ; wb = wb₃ ; bp = B.bp ; btk = B.bt ; be = B.be ; bc = B.bc ; f0 = B.bf0 ; f1 = B.bf1 ; f2 = B.bf2 ; f3 = B.bf3 }
