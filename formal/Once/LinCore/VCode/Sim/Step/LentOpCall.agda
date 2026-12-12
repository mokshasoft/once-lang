-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.LentOpCall — plan 0.159 T3b S6b (D768): ★★ THE BORROWED OP-FORM FOLD CALL,
-- ON THE MACHINE. `Sim.Step.FoldCall.sum-call`'s twin for a lent fold `Recognise.Verdict.lentRead` reads
-- as the op form (`mfold c g s hf`): at a related call the machine runs the lent arm
-- (`Arm.Monoid.LentOpCall.LOC.Call.callRun`) to the caller's next point, related there with the fold's
-- value at the result's name (`Sim.Step.CallPoint.after`, at `ow-int`).
--
-- The callee is the lent arm (`fL`, the block function `lentFoldFun … (mfold c g s hf)`: its entry,
-- parameters and blocks by `LentOpCall.lent-entry` … `lent-nil`); the arguments are the lent pair's words
-- (the list's, then the environment's) and the input's (none). The list heads a segment of its heads
-- (`Arm.Monoid.Segment.vv-lseg` of the pair's first part). The answer is the image fold's value
-- (`Arm.Monoid.Answer.answer-exact`, `ImageValue.fold-ans`), as the owned arm's. NOTHING IS FREED (`Freed`
-- over no cells), so every other value is off the frame trivially (`offE[]`, `offS[]`, `offR[]`), and the
-- call needs neither the placement injective nor the held counts. The target's facts are the owned
-- arm's `Sim.Step.FoldCall.SS.MonoidArch`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; map)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Sim.Step.LentOpCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; GenAt)
open import Once.LinCore.CoreOpt.Recognise.Entry using (unitLit)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; Id; wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (FoldR; elems; genV)
open import Once.LinCore.VCode.Arm.Monoid.ImageValue fmt ans bw using (fold-ans)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids)
open import Once.LinCore.VCode.Arm.Monoid.LentOpForm fmt ans bw using (lstL)
open import Once.LinCore.VCode.Sim.Step.FoldCall fmt ans bw using (fold-bits; module SS)
open import Once.LinCore.VCode.Sim.Step.LentCaseCall fmt ans bw using (module LK)
open import Once.LinCore.Words fmt ans bw using (module Rel)
import Once.LinCore.VCode.Arm.Monoid.Op
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Monoid.Answer
import Once.LinCore.VCode.Arm.Monoid.LentOpCall
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Emit.RegisterSigop
import Once.LinCore.VCode.Trace.Residue

module LOK {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ))
           (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                   (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
               → monoidFold? ds′ F alg ≡ just r
               → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                 ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                           (cellW (muLay F) (wsz (LF∙ F (μt F)))) r))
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
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns)
  open Once.LinCore.VCode.Arm.Monoid.Op fmt {FS} using (bitsF)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (argsOf; genW; LSeg; Freed; module Freed)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg; freed-frm)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (litOf)
  open Once.LinCore.VCode.Arm.Monoid.LentOpCall.LOC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Call; lent-entry; lent-head; lent-cons; lent-nil)
  open Once.LinCore.VCode.Arm.Monoid.Answer.A fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Ans)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (AtCall; module AtCall; at-call; ow-int)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (offE[]; offS[]; offR[])
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vpair; place; vbase)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open SS {FS} ds f ldConst fr wordOf Pv fP using (MonoidArch; module MonoidArch; IntW; rint; heads-int; heads-lit)
  open LK {FS} ds f ldConst fr wordOf Pv fL using (first-param)

  -- ★ a lent pair's words: the list's word first, heading the segment of its heads
  vv-lstL : ∀ {θ rd al} {b E} {x : MV (μt (LIST b) ⊗t E)} {ws} → VV (θ , rd , al) x ws
          → Σ W λ xw → Σ (List W) λ wb → ws ≡ xw ∷ wb × LSeg rd xw (heads (lstL x)) (map (place θ) (ids (lstL x)))
  vv-lstL (vpair {wb = wb} va vb) = go (vv-lseg va)
    where
      go : ∀ {wa} {b} {v : MV (μt (LIST b))} → Σ W (λ xw → wa ≡ xw ∷ [] × LSeg _ xw (heads v) (map (place _) (ids v)))
         → Σ W λ xw → Σ (List W) λ wb′ → wa ++ wb ≡ xw ∷ wb′ × LSeg _ xw (heads v) (map (place _) (ids v))
      go (xw , refl , ls) = xw , wb , refl , ls

  module _ (A : MonoidArch) where
    open MonoidArch A

    -- ★★ THE BORROWED OP-FORM FOLD CALL: from the related call point to the related next point, the fold's value bound
    lent-op-call : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′ b} {pa : SrcPath} {p : lentOn ≡ true}
                     {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (LIST b) (Bt int)) (Bt int)}
                     {k : Codeᴵ ((μt (LIST b) ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots ((μt (LIST b) ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ} {c g₀ s hf} {x : ⟦ int ⟧b}
                 → (V : VRelated (call (kbfold {at = pa} ds′ (LIST b) p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
                 → lentRead ds′ (LIST b) alg ≡ just (mfold c g₀ s hf) → ∀ o → isOp o s ≡ true → (G : GenAt g₀ b)
                 → FoldR g₀ s hf c (elems (lstL (see es))) x
                 → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                     × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                     × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                     × FrameKeep σ σ′
                     × Tr N σ
    lent-op-call {ds′ = ds′} {E = E} {b = b} {p = p} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {σ = σ} {c} {g₀} {s} {hf} {x}
                 V sf o iso G fR n′ =
      case CR of λ where
        (N , m′ , RUN , FD , T) → N , σ′ m′
                            , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code)
                                    (trans RUN (cong (λ w → vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc w) m′ (VState.stack σ)) ANS))
                            , (REL m′ FD , REL-θ m′ FD) , Freed.f-log FD
                            , (fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong AllocState.saved-frames (Freed.f-al FD)) refl refl (cong AllocState.next-heap-ref (Freed.f-al FD)) (KFREE m′ FD))
                            , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
      where
        θ = VRelated.v-θ V
        AC = at-call ow-int refl V
        open AtCall AC using (g; κ∈; g-at; aE; aV; cK; at-code; argE; argV; after; after-θ)
        cc = AtCall.c AC
        wE = wsz E
        F  = lentFoldFun (idx κ∈) wE (mfold c g₀ s hf)
        rx′ : ∀ h′ a m → IntW h′ → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fr F
            → RegEx s (argsOf hf h′ a) m
        rx′ h′ a m ih ia hm fs = rx o s hf (fr F) h′ a m (fr2 F) iso ih ia hm fs
        rint′ : ∀ h′ a → IntW h′ → IntW a → IntW (rAns s (argsOf hf h′ a))
        rint′ h′ a = rint o s hf h′ a iso
        fF : findFn Pv (e-fn g) ≡ just F
        fF = trans (cong (λ q → findFn Pv (e-fn q)) g-at) (fL ds′ (LIST b) p alg κ∈ sf)
        open Call s hf wE (unitLit o) g₀ IntW F rx′ rint′ litW lit-out lit-kept ilit c g fF
               (lent-entry (idx κ∈) wE c g₀ s o hf) (lent-head (idx κ∈) wE c g₀ s hf)
               (lent-cons (idx κ∈) wE c g₀ s hf (litOf litW g₀) IntW (fr F) rx′ rint′)
               (lent-nil o (idx κ∈) wE c g₀ s hf litW) using (Answer; callRun)
        -- the arguments: the lent pair's words, then the input's
        LS = vv-lstL (proj₂ (proj₂ argE))
        xw = proj₁ LS
        wb = proj₁ (proj₂ LS)
        wsV = proj₁ argV
        gA : gets (VState.env σ) (aE ++ aV) ≡ just ((xw ∷ wb) ++ wsV)
        gA = gets-++⁺ (VState.env σ) aE aV (trans (proj₁ (proj₂ argE)) (cong just (proj₁ (proj₂ (proj₂ LS))))) (proj₁ (proj₂ argV))
        lv = lstL (see es)
        CR = callRun (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
               ((xw ∷ wb) ++ wsV) (heads lv) (map (place θ) (ids lv)) (Once.LinCore.VCode.Arm.Monoid.Op.op-nim fmt {FS} o s iso)
               gA (first-param wE xw (wb ++ wsV)) (heads-int A G lv) (proj₂ (proj₂ (proj₂ LS))) (VRelated.v-run V)
        -- nothing freed: every mark kept
        KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
              → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
        KFREE m′ FD x le = trans (cong (λ a → AllocState.freed a x) (Freed.f-al FD)) (Freed.f-M-miss FD x Data.List.Relation.Unary.All.[])
        -- the answer: the image fold's value
        open Ans o s iso hf wE g₀ (litOf litW g₀) IntW (fr F) rx′ rint′ litW lit-int using (answer-exact)
        ANS : Answer (map (genW g₀ (litOf litW g₀)) (heads lv)) ≡ wordOf {int} x
        ANS = trans (cong Answer (heads-lit A G lv))
                (trans (answer-exact c (map (genV G) (elems lv)) (fold-bits o bitsF bits hf c (map (genV G) (elems lv)) (fold-ans {o} iso G fR)))
                       (sym (w-int x)))
        σ′ : Mem → VState
        σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (wordOf {int} x)) m′ (VState.stack σ)
        REL : ∀ m′ → Freed (VState.vmem σ) m′ [] → VRelated k r (es ∥ mbase x ∷ˢ os) n′ (σ′ m′)
        REL m′ FD = after (mbase x) (wordOf {int} x) vbase m′ n′ (freed-frm FD) (offE[] es) (offS[] os) (offR[] r) (Freed.f-hlt FD)
        REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → VRelated.v-θ (REL m′ FD) ≡ θ
        REL-θ m′ FD = after-θ (mbase x) (wordOf {int} x) vbase m′ n′ (freed-frm FD) (offE[] es) (offS[] os) (offR[] r) (Freed.f-hlt FD)
