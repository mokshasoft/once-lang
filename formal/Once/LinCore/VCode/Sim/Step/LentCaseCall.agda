-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.LentCaseCall — plan 0.159 T3b S6b (D768): ★★ THE BORROWED CASE-FORM FOLD
-- CALL, ON THE MACHINE. `Sim.Step.CaseCall.case-call`'s twin for a lent fold `Recognise.Verdict.lentRead`
-- reads (`mcase c z`): at a related call the machine runs the lent arm (`Arm.Monoid.LentCase.LC.Call.callRun`)
-- to the caller's next point, related there with the fold's tag at the result's name
-- (`Sim.Step.CallPoint.after`, at `ow-bool`).
--
-- The callee is the lent arm (`fL`, the block function `lentFoldFun … (mcase c z)`: its entry, parameters
-- and blocks by computation); the arguments are the lent pair's words (the list's, then the environment's)
-- and the input's (none). The list heads a segment of tags (`Arm.Monoid.SegmentB.vv-lseg` of the pair's
-- first part). NOTHING IS FREED: the frame is over no blocks (`Freed` over no cells), so every other value
-- is off it trivially (`offE[]`, `offS[]`, `offR[]`), and the call needs neither the placement injective nor
-- the held counts (the owned arm's `cells-of`, `off-top`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true)
open import Data.List using (List; []; _∷_; _++_; map; upTo; foldr)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_; id)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Sim.Step.LentCaseCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (mcase)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (BLIST; BOOL)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (caseOp; tags; tagMV)
open import Once.LinCore.VCode.Arm.Monoid.LentCaseForm fmt ans bw using (lst)
open import Once.LinCore.VCode.Arm.Monoid.SegmentB fmt ans bw using (idsB)
open import Once.LinCore.Words fmt ans bw using (module Rel)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Drain
import Once.LinCore.VCode.Arm.Monoid.LentCase
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.SegmentB
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Trace.Residue

-- the lent fold's tag
foldL : ∀ {E} → Bool → Bool → MV (μt BLIST ⊗t E) → Bool
foldL c z e = foldr (caseOp z) c (tags (lst e))

module LK {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ))
          (fL : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
                  (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f)) {r}
              → lentRead ds′ F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx q)))
                ≡ just (Lowering.lentFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (wsz E) r)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (lentFoldFun)
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; fk)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS; findFn)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LSeg; Freed; module Freed)
  open Once.LinCore.VCode.Arm.Monoid.Drain.D fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Go; module Go; tagW)
  open Once.LinCore.VCode.Arm.Monoid.LentCase.LC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Call)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-frm)
  open Once.LinCore.VCode.Arm.Monoid.SegmentB.SB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (vv-lseg; vv-tag)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺; sets-miss; set-hit)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (AtCall; module AtCall; at-call; ow-bool)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (offE[]; offS[]; offR[])
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vpair; place)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ a lent pair's words: the list's word first, heading the segment of its tags
  vv-lst : ∀ {θ rd al} {E} {x : MV (μt BLIST ⊗t E)} {ws} → VV (θ , rd , al) x ws
         → Σ W λ xw → Σ (List W) λ wb → ws ≡ xw ∷ wb × LSeg rd xw (map tagW (tags (lst x))) (map (place θ) (idsB (lst x)))
  vv-lst (vpair {wb = wb} va vb) = go (vv-lseg va)
    where
      go : ∀ {wa} {v : MV (μt BLIST)} → Σ W (λ xw → wa ≡ xw ∷ [] × LSeg _ xw (map tagW (tags v)) (map (place _) (idsB v)))
         → Σ W λ xw → Σ (List W) λ wb′ → wa ++ wb ≡ xw ∷ wb′ × LSeg _ xw (map tagW (tags v)) (map (place _) (idsB v))
      go (xw , refl , ls) = xw , wb , refl , ls

  -- the list's name, first among the parameters, holds the list's word
  first-param : ∀ wE xw ws → sets (λ _ → nothing) (wE ∷ upTo wE) (xw ∷ ws) wE ≡ just xw
  first-param wE xw ws =
    trans (sets-miss (set (λ _ → nothing) wE xw) (upTo wE) ws wE
             (Data.List.Relation.Unary.All.Properties.applyUpTo⁺₁ id wE (λ lt e → Data.Nat.Properties.<-irrefl (sym e) lt)))
          (set-hit (λ _ → nothing) wE xw)

  -- ★★ THE BORROWED CASE-FORM FOLD CALL: from the related call point to the related next point, the fold's tag bound
  lent-call : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                {alg : Tm Γ′ (LF∙ BLIST (μt BLIST) ⊗t E) (LF∙ BLIST BOOL) BOOL}
                {k : Codeᴵ ((μt BLIST ⊗t E) ∷ Es ∣ BOOL ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots ((μt BLIST ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ} {c z : Bool}
            → (V : VRelated (call (kbfold {at = pa} ds′ BLIST p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
            → lentRead ds′ BLIST alg ≡ just (mcase c z)
            → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                × Σ (VRelated k r (es ∥ tagMV (foldL c z (see es)) ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N σ
  lent-call {ds′ = ds′} {E = E} {p = p} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {σ = σ} {c} {z} V sf n′ =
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
      wE = wsz E
      F  = lentFoldFun (idx κ∈) wE (mcase c z)
      fF : findFn Pv (e-fn g) ≡ just F
      fF = trans (cong (λ q → findFn Pv (e-fn q)) g-at) (fL ds′ BLIST p alg κ∈ sf)
      open Call wE c z F g fF refl refl refl refl refl refl using (callRun)
      -- the arguments: the lent pair's words, then the input's
      LS = vv-lst (proj₂ (proj₂ argE))
      xw = proj₁ LS
      wb = proj₁ (proj₂ LS)
      wsV = proj₁ argV
      gA : gets (VState.env σ) (aE ++ aV) ≡ just ((xw ∷ wb) ++ wsV)
      gA = gets-++⁺ (VState.env σ) aE aV (trans (proj₁ (proj₂ argE)) (cong just (proj₁ (proj₂ (proj₂ LS))))) (proj₁ (proj₂ argV))
      t = foldL c z (see es)
      CR = callRun (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
             ((xw ∷ wb) ++ wsV) (tags (lst (see es))) (map (place θ) (idsB (lst (see es)))) gA (first-param wE xw (wb ++ wsV))
             (proj₂ (proj₂ (proj₂ LS))) (VRelated.v-run V)
      -- nothing freed: every mark kept
      KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
            → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
      KFREE m′ FD x le = trans (cong (λ a → AllocState.freed a x) (Freed.f-al FD)) (Freed.f-M-miss FD x Data.List.Relation.Unary.All.[])
      σ′ : Mem → VState
      σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (tagW t)) m′ (VState.stack σ)
      REL : ∀ m′ → Freed (VState.vmem σ) m′ [] → VRelated k r (es ∥ tagMV t ∷ˢ os) n′ (σ′ m′)
      REL m′ FD = after (tagMV t) (tagW t) (vv-tag t) m′ n′ (freed-frm FD) (offE[] es) (offS[] os) (offR[] r) (Freed.f-hlt FD)
      REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → VRelated.v-θ (REL m′ FD) ≡ θ
      REL-θ m′ FD = after-θ (tagMV t) (tagW t) (vv-tag t) m′ n′ (freed-frm FD) (offE[] es) (offS[] os) (offR[] r) (Freed.f-hlt FD)
