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
--
-- (D798) The call is stated at any layer (`lent-call`), over what it reads of the lent pair's words
-- (`Chain`): the first word heading a segment of operand sources as the operand reads them (`LSegG`), the
-- operands `Int` words and the image fold's elements. A list gives its heads (`lent-op-call`); a counter
-- the words of its operands, the literal once per successor (`lent-nat-call`).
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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-fn)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.Maybe.Base using (Maybe)

module Once.LinCore.VCode.Sim.Step.LentOpCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; NAT; GenAt; at-lit)
open import Once.LinCore.CoreOpt.Recognise.Entry using (unitLit; Gen; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; Id; wsz)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (FoldR; elems; nels; genV)
open import Once.LinCore.VCode.Arm.Monoid.ImageValue fmt ans bw using (fold-ans)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids; nids)
open import Once.LinCore.VCode.Arm.Monoid.LentOpForm fmt ans bw using (lstL; natL)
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
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (argsOf; genW; LSeg; LSegG; lseg-g; Freed; module Freed)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg; vv-nseg; freed-frm)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (litOf)
  open Once.LinCore.VCode.Arm.Monoid.LentOpCall.LOC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Call; lent-entry; lent-head; lent-cons; lent-nil)
  open Once.LinCore.VCode.Arm.Monoid.Answer.A fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (lit; module Ans)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (AtCall; module AtCall; at-call; ow-int)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (offE[]; offS[]; offR[])
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vpair; place; vbase)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open SS {FS} ds f ldConst fr wordOf Pv fP using (MonoidArch; module MonoidArch; IntW; rint; heads-int; heads-lit; gen-int; gen-lit)
  open LK {FS} ds f ldConst fr wordOf Pv fL using (first-param)

  -- ★ a lent pair's words: the list's word first, heading the segment of its heads
  vv-lstL : ∀ {θ rd al} {b E} {x : MV (μt (LIST b) ⊗t E)} {ws} → VV (θ , rd , al) x ws
          → Σ W λ xw → Σ (List W) λ wb → ws ≡ xw ∷ wb × LSeg rd xw (heads (lstL x)) (map (place θ) (ids (lstL x)))
  vv-lstL (vpair {wb = wb} va vb) = go (vv-lseg va)
    where
      go : ∀ {wa} {b} {v : MV (μt (LIST b))} → Σ W (λ xw → wa ≡ xw ∷ [] × LSeg _ xw (heads v) (map (place _) (ids v)))
         → Σ W λ xw → Σ (List W) λ wb′ → wa ++ wb ≡ xw ∷ wb′ × LSeg _ xw (heads v) (map (place _) (ids v))
      go (xw , refl , ls) = xw , wb , refl , ls

  -- (D798) a lent pair's words: the counter's word first, heading the segment of its operands' words
  vv-natL : ∀ {θ rd al k} {E} {x : MV (μt NAT ⊗t E)} {ws} → VV (θ , rd , al) x ws
          → Σ W λ xw → Σ (List W) λ wb → ws ≡ xw ∷ wb × LSegG (g-lit k) rd xw (map (wordOf {int}) (nels k (natL x))) (map (place θ) (nids (natL x)))
  vv-natL {k = k} (vpair {wb = wb} va vb) = go (vv-nseg va)
    where
      go : ∀ {wa} {v : MV (μt NAT)} → Σ W (λ xw → wa ≡ xw ∷ [] × LSegG (g-lit k) _ xw (map (wordOf {int}) (nels k v)) (map (place _) (nids v)))
         → Σ W λ xw → Σ (List W) λ wb′ → wa ++ wb ≡ xw ∷ wb′ × LSegG (g-lit k) _ xw (map (wordOf {int}) (nels k v)) (map (place _) (nids v))
      go (xw , refl , ls) = xw , wb , refl , ls

  module _ (A : MonoidArch) where
    open MonoidArch A

    -- the operand words of elements' words: `Int` words, the elements' operands
    srcs-int : ∀ {g b} → GenAt g b → ∀ (xs : List ⟦ b ⟧b) → All IntW (map (genW g (litOf litW g)) (map (wordOf {b}) xs))
    srcs-int G []       = []
    srcs-int G (h ∷ xs) = gen-int A G h ∷ srcs-int G xs

    srcs-lit : ∀ {g b} (G : GenAt g b) (xs : List ⟦ b ⟧b) → map (genW g (litOf litW g)) (map (wordOf {b}) xs) ≡ map lit (map (genV G) xs)
    srcs-lit G []       = refl
    srcs-lit G (h ∷ xs) = cong₂ _∷_ (gen-lit A G h) (srcs-lit G xs)

    -- ★ (D798) WHAT THE CALL READS of the lent pair's words `ws`: the first word heading a segment of operand
    -- sources `hs` through the cells `is` as the operand reads it, the operands `Int` words, and the image
    -- fold's elements `xs`
    record Chain (rd : HeapLocation → Maybe W) (ws : List W) (g₀ : Gen) {b} (G : GenAt g₀ b) (xs : List ⟦ b ⟧b) : Set where
      field
        xw    : W
        wb    : List W
        hs    : List W
        is    : List Id
        split : ws ≡ xw ∷ wb
        seg   : LSegG g₀ rd xw hs is
        ints  : All IntW (map (genW g₀ (litOf litW g₀)) hs)
        lits  : map (genW g₀ (litOf litW g₀)) hs ≡ map lit (map (genV G) xs)

    -- ★★ THE BORROWED OP-FORM FOLD CALL, at any layer: from the related call point to the related next point,
    -- the fold's value bound
    lent-call : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) (Bt int)) (Bt int)}
                  {k : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots ((μt F ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ} {c g₀ s hf} {x : ⟦ int ⟧b} {b} {xs : List ⟦ b ⟧b}
              → (V : VRelated (call (kbfold {at = pa} ds′ F p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
              → lentRead ds′ F alg ≡ just (mfold c g₀ s hf) → ∀ o → isOp o s ≡ true → (G : GenAt g₀ b)
              → FoldR g₀ s hf c xs x
              → (∀ {θ rd al ws} → VV (θ , rd , al) (see es) ws → Chain rd ws g₀ G xs)
              → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                  × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                  × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                  × FrameKeep σ σ′
                  × Tr N σ
    lent-call {ds′ = ds′} {F = F′} {E = E} {p = p} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {σ = σ} {c} {g₀} {s} {hf} {x} {xs = xs}
              V sf o iso G fR chain n′ =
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
        Fn = lentFoldFun (idx κ∈) wE (mfold c g₀ s hf)
        rx′ : ∀ h′ a m → IntW h′ → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fr Fn
            → RegEx s (argsOf hf h′ a) m
        rx′ h′ a m ih ia hm fs = rx o s hf (fr Fn) h′ a m (fr2 Fn) iso ih ia hm fs
        rint′ : ∀ h′ a → IntW h′ → IntW a → IntW (rAns s (argsOf hf h′ a))
        rint′ h′ a = rint o s hf h′ a iso
        fF : findFn Pv (e-fn g) ≡ just Fn
        fF = trans (cong (λ q → findFn Pv (e-fn q)) g-at) (fL ds′ F′ p alg κ∈ sf)
        open Call s hf wE (unitLit o) g₀ IntW Fn rx′ rint′ litW lit-out lit-kept ilit c g fF
               (lent-entry (idx κ∈) wE c g₀ s o hf) (lent-head (idx κ∈) wE c g₀ s hf)
               (lent-cons (idx κ∈) wE c g₀ s hf (litOf litW g₀) IntW (fr Fn) rx′ rint′)
               (lent-nil o (idx κ∈) wE c g₀ s hf litW) using (Answer; callRun)
        -- the arguments: the lent pair's words, then the input's
        CH = chain (proj₂ (proj₂ argE))
        xw = Chain.xw CH
        wb = Chain.wb CH
        wsV = proj₁ argV
        gA : gets (VState.env σ) (aE ++ aV) ≡ just ((xw ∷ wb) ++ wsV)
        gA = gets-++⁺ (VState.env σ) aE aV (trans (proj₁ (proj₂ argE)) (cong just (Chain.split CH))) (proj₁ (proj₂ argV))
        CR = callRun (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
               ((xw ∷ wb) ++ wsV) (Chain.hs CH) (Chain.is CH) (Once.LinCore.VCode.Arm.Monoid.Op.op-nim fmt {FS} o s iso)
               gA (first-param wE xw (wb ++ wsV)) (Chain.ints CH) (Chain.seg CH) (VRelated.v-run V)
        -- nothing freed: every mark kept
        KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
              → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
        KFREE m′ FD x le = trans (cong (λ a → AllocState.freed a x) (Freed.f-al FD)) (Freed.f-M-miss FD x [])
        -- the answer: the image fold's value
        open Ans o s iso hf wE g₀ (litOf litW g₀) IntW (fr Fn) rx′ rint′ litW lit-int using (answer-exact)
        ANS : Answer (map (genW g₀ (litOf litW g₀)) (Chain.hs CH)) ≡ wordOf {int} x
        ANS = trans (cong Answer (Chain.lits CH))
                (trans (answer-exact c (map (genV G) xs) (fold-bits o bitsF bits hf c (map (genV G) xs) (fold-ans {o} iso G fR)))
                       (sym (w-int x)))
        σ′ : Mem → VState
        σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (wordOf {int} x)) m′ (VState.stack σ)
        REL : ∀ m′ → Freed (VState.vmem σ) m′ [] → VRelated k r (es ∥ mbase x ∷ˢ os) n′ (σ′ m′)
        REL m′ FD = after (mbase x) (wordOf {int} x) vbase m′ n′ (freed-frm FD) (offE[] es) (offS[] os) (offR[] r) (Freed.f-hlt FD)
        REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → VRelated.v-θ (REL m′ FD) ≡ θ
        REL-θ m′ FD = after-θ (mbase x) (wordOf {int} x) vbase m′ n′ (freed-frm FD) (offE[] es) (offS[] os) (offR[] r) (Freed.f-hlt FD)

    -- ★★ A LIST'S: its heads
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
    lent-op-call {es = es} {g₀ = g₀} V sf o iso G fR = lent-call V sf o iso G fR ch
      where
        ch : ∀ {θ rd al ws} → VV (θ , rd , al) (see es) ws → Chain rd ws g₀ G (elems (lstL (see es)))
        ch {θ} vv = let (xw , wb , e , ls) = vv-lstL vv in record
          { xw = xw ; wb = wb ; hs = heads (lstL (see es)) ; is = map (place θ) (ids (lstL (see es))) ; split = e
          ; seg = lseg-g g₀ (heads (lstL (see es))) (map (place θ) (ids (lstL (see es)))) ls
          ; ints = heads-int A G (lstL (see es)) ; lits = heads-lit A G (lstL (see es)) }

    -- ★★ (D798) A COUNTER'S: the words of its operands, the literal once per successor
    lent-nat-call : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                      {alg : Tm Γ′ (LF∙ NAT (μt NAT) ⊗t E) (LF∙ NAT (Bt int)) (Bt int)}
                      {k : Codeᴵ ((μt NAT ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                      {es : Slots ((μt NAT ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ} {c kl s hf} {x : ⟦ int ⟧b}
                  → (V : VRelated (call (kbfold {at = pa} ds′ NAT p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
                  → lentRead ds′ NAT alg ≡ just (mfold c (g-lit kl) s hf) → ∀ o → isOp o s ≡ true
                  → FoldR (g-lit kl) s hf c (nels kl (natL (see es))) x
                  → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                      × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                      × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                      × FrameKeep σ σ′
                      × Tr N σ
    lent-nat-call {es = es} {kl = kl} V sf o iso fR = lent-call V sf o iso (at-lit {kl} {int}) fR ch
      where
        ch : ∀ {θ rd al ws} → VV (θ , rd , al) (see es) ws → Chain rd ws (g-lit kl) (at-lit {kl} {int}) (nels kl (natL (see es)))
        ch {θ} vv = let (xw , wb , e , ls) = vv-natL {k = kl} vv in record
          { xw = xw ; wb = wb ; hs = map (wordOf {int}) (nels kl (natL (see es))) ; is = map (place θ) (nids (natL (see es))) ; split = e
          ; seg = ls ; ints = srcs-int at-lit (nels kl (natL (see es))) ; lits = srcs-lit at-lit (nels kl (natL (see es))) }
