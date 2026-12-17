-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.CaseCall — plan 0.159 T3b S6a (D768): ★★ THE CASE-FORM FOLD CALL, ON THE
-- MACHINE. `Sim.Step.FoldCall.sum-call`'s twin for a fold `monoidFold?` reads as the case form
-- (`mcase c z`): at a related call, held as `InvH` says with the placement injective on the held ids,
-- the machine runs the drain arm (`Arm.Monoid.DrainCall.DC.Call.callRun`) to the caller's next point,
-- related there with the fold's tag at the result's name (`Sim.Step.CallPoint.after`, at `ow-bool`).
--
-- The parts as `sum-call`'s: the callee is the arm (`fP`, the block function `monoidFoldFun … (mcase c z)`,
-- which is `caseFoldFun`: its entry, parameters and blocks by computation); the arguments the entry's
-- words, then the list's; the list a segment of live, distinct cells (`Arm.Monoid.SegmentB`), framed
-- off every other value (`Sim.TopOperandOwned.off-top`); the answer the fold of `CaseForm.caseOp z`
-- over the tags. No target fact is needed: the arm has no sigop and no literal (a tag word is the
-- machine's own), so there is no `MonoidArch` here.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool)
open import Data.List using (List; []; _∷_; _++_; map; upTo; foldr)
open import Data.List.Properties using (length-upTo)
open import Data.List.Relation.Unary.All using (All; tabulate)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Sim.Step.CaseCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mcase)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (BLIST; BOOL)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (caseOp; tags; tagMV)
open import Once.LinCore.VCode.Arm.Monoid.SegmentB fmt ans bw using (idsB)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Drain
import Once.LinCore.VCode.Arm.Monoid.DrainCall
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.SegmentB
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Trace.Residue

module SK {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ))
          (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                  (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
              → monoidFold? ds′ F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (monoidFoldFun)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; fk)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS; findFn)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; module Cells; serials)
  open Once.LinCore.VCode.Arm.Monoid.Drain.D fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Go; module Go; tagW)
  open Once.LinCore.VCode.Arm.Monoid.DrainCall.DC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Call)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-frm)
  open Once.LinCore.VCode.Arm.Monoid.SegmentB.SB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (vv-lseg; cells-of; ids-cnt; vv-tag)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺; sets-last)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (AtCall; module AtCall; at-call; ow-bool)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  private
    serials-place : ∀ (θ : Id → ℕ) js → serials (map (place θ) js) ≡ map θ js
    serials-place θ []       = refl
    serials-place θ (j ∷ js) = cong (θ j ∷_) (serials-place θ js)

    ids-all : ∀ (v : MV (μt BLIST)) → All (λ j → 1 ≤ cnt v j) (idsB v)
    ids-all v = tabulate (λ m → ids-cnt v m)

  -- the fold's tag
  foldT : Bool → Bool → MV (μt BLIST) → Bool
  foldT c z v = foldr (caseOp z) c (tags v)

  -- ★★ THE CASE-FORM FOLD CALL: from the related call point to the related next point, the fold's tag bound
  case-call : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ BLIST BOOL) BOOL}
                {k : Codeᴵ (E ∷ Es ∣ BOOL ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E ∷ Es)} {v : MV (μt BLIST)} {os : Stk S} {n σ h} {c z : Bool}
            → (V : VRelated (call (kfold {at = pa} ds′ BLIST alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
            → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
            → monoidFold? ds′ BLIST alg ≡ just (mcase c z)
            → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                × Σ (VRelated k r (es ∥ tagMV (foldT c z v) ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N σ
  case-call {ds′ = ds′} {E = E} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {σ = σ} {h = h} {c} {z} V inv inj sf n′ =
    case CR of λ where
      (N , m′ , RUN , FD) → N , σ′ m′
                          , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code)
                                  (Go.steps RUN)
                          , (REL m′ FD , REL-θ m′ FD) , Freed.f-log FD
                          , (fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong savedOf (Freed.f-al FD)) refl refl (cong AllocState.next-heap-ref (Freed.f-al FD)) (KFREE m′ FD))
                          , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) (Go.tr RUN)
    where
      θ = VRelated.v-θ V
      AC = at-call ow-bool refl refl V
      open AtCall AC using (g; κ∈; g-at; aE; aV; cK; at-code; argE; argV; after; after-θ)
      cc = AtCall.c AC
      open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS)
      open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR)
      OffE′ = λ L → OffE θ L es
      OffS′ = λ L → OffS θ L os
      OffR′ = λ L → OffR θ L r
      wE = wsz E
      wC = cellW (muLay BLIST) (wsz (LF∙ BLIST (μt BLIST)))
      F  = monoidFoldFun (idx κ∈) wE wC (mcase c z)
      fF : findFn Pv (e-fn g) ≡ just F
      fF = trans (cong (λ q → findFn Pv (e-fn q)) g-at) (fP ds′ BLIST alg κ∈ sf)
      open Call wE wC c z F g fF refl refl refl refl refl refl refl refl using (callRun)
      -- the arguments
      wsE = proj₁ argE
      LS = vv-lseg (proj₂ (proj₂ argV))
      xw = proj₁ LS
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (wsE ++ xw ∷ [])
      gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE)) (trans (proj₁ (proj₂ argV)) (cong just (proj₁ (proj₂ LS))))
      eX : sets (λ _ → nothing) (VFun.params F) (wsE ++ xw ∷ []) wE ≡ just xw
      eX = sets-last (λ _ → nothing) (upTo wE) wsE wE xw (trans (length-upTo wE) (sym (vv-len (proj₂ (proj₂ argE)))))
      is = map (place θ) (idsB v)
      CL = cells-of h inj (top-le es v os r inv) (InvH.i-le1 inv) (proj₂ (proj₂ argV))
      CR = callRun (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
             (wsE ++ xw ∷ []) (tags v) is gA eX (proj₂ (proj₂ LS)) CL (VRelated.v-run V)
      -- (D729) the frees mark only the cells, all below the counter
      KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
            → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
      KFREE m′ FD x le =
        trans (cong (λ a → AllocState.freed a x) (Freed.f-al FD))
              (Freed.f-M-miss FD x (Data.List.Relation.Unary.All.map
                 (λ lt e → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt le) (sym e)) (Cells.c-below CL)))
      SP = serials-place θ (idsB v)
      OFF = off-top θ es v os r inv inj (idsB v) (ids-all v)
      t = foldT c z v
      σ′ : Mem → VState
      σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (tagW t)) m′ (VState.stack σ)
      REL : ∀ m′ → Freed (VState.vmem σ) m′ is → VRelated k r (es ∥ tagMV t ∷ˢ os) n′ (σ′ m′)
      REL m′ FD = after (tagMV t) (tagW t) (vv-tag t) m′ n′ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                    (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)
      REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → VRelated.v-θ (REL m′ FD) ≡ θ
      REL-θ m′ FD = after-θ (tagMV t) (tagW t) (vv-tag t) m′ n′ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                      (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)
