-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.OpRun (was `VOpRun`, T4b) — plan 0.159 R2b (D737): ★ AN OP ON THE VCODE MACHINE,
-- BY ITS CONTRACT.
--
-- The VCode machine runs a sigop through its frame's buffer (`opRun`): the
-- argument's words stored at slots 0… (`bufIn`), the argument register (a
-- scalar its word, any other base the buffer's address), a structured
-- answer's buffer past the argument's (`Output`), the sigop, the answer's
-- words (`Output`, or read back from the buffer). The world's contract
-- (`Machine.OpStep.Agree.OpValN`) speaks of the sigop at the state `arg s fs 0 ws`
-- (`argD` for an answer in memory) for any flat state `fs` with the
-- machine's history. Read at the flat state of the machine's memory after
-- `bufIn` (`fsOf`), that IS the state the sigop runs at (`Armed`: by `refl`,
-- registers being a record), so the machine does not halt, logs the
-- contract's events, and answers the contract's words, its heap and
-- allocator kept (`op-run`). The frame covers the buffer (`needOp`, D736).
--
-- Flat values (`⌜ a ⌝`) have no cells: their words are read against no heap
-- (`vw-flat`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _⊔_; _<ᵇ_; pred; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Function.Base using (case_of_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; FTy; funit; fvoid; fw; _f*_; _f+_)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.SigOp.Info using (SigOpInfo; mk-info'; module SigOpInfo; EffectShape; Pure; effect)
import Once.Spec.Type as ST

module Once.LinCore.VCode.Machine.OpRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; sdom; scod; ⌜_⌝; Bt)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; wsz)
open import Once.LinCore.Lower fmt bw using (inMem; opSig)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c; flt-c)
open import Once.Type using (fits-int)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (needOp)
open import Once.LinCore.VCode.Syntax fmt using (module Step)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree)

import Once.LinCore.VCode.Emit.Buffer
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Emit.RegisterSigop
open import Once.LinCore.Machine.ArgumentDecode fmt ans bw using (tsize-wsz)
import Once.LinCore.Machine.AnswerWrite

module O {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; wAns; run; withI; outOf; bufIn; bufOut; argM; ansM; ansOut; opRun; kind; k-mem; faultM
                                                 ; k-reg; k-none; pureS; regA; pureW; wordRun; vopRun)
  open Rel {FS} U wordOf using (W; VW; SlotsAt; vone; vpair; vinl; vinr; vbase; vw-len)
  open Agree {FS} U wordOf using (OpValN; OpValM; arg; argD)
  open FlatMachine {FS} using (FlatState; mkFlat; module FlatState)
  open FlatState using (floc; falloc)
  open AbstractExec {FS} using (exec-abstract; tsize; ans-words; arg-words; sigop-store; sigop-store-at; sigop-gate; exec-sigop-halts; exec-sigop-output; sigop-events; sigop-answer; ans-had; ans-had-just)
  open ExecFinal {FS} using (range-ok; ans-ok; after-arg; same-frame; live-frames)
  open Once.LinCore.VCode.Emit.Buffer.VBufRun fmt {FS} ldConst using (VBuf; module VBuf; bufIn-core; bufOut-core)
  open import Once.LinCore.Moves {FS} using (slot)

  ----------------------------------------------------------------------
  -- ★ flat values: their words, against any heap
  ----------------------------------------------------------------------

  vw-flat : ∀ (a : FTy Base) {rd rd′} {v : MV ⌜ a ⌝} {ws} → VW rd v ws → VW rd′ v ws
  vw-flat funit    vone        = vone
  vw-flat fvoid    ()
  vw-flat (fw b)   vbase       = vbase
  vw-flat (a f* b) (vpair p q) = vpair (vw-flat a p) (vw-flat b q)
  vw-flat (a f+ b) (vinl p e)  = vinl (vw-flat a p) e
  vw-flat (a f+ b) (vinr p e)  = vinr (vw-flat b p) e

  ----------------------------------------------------------------------
  -- ★ the frame and the buffer
  ----------------------------------------------------------------------

  private
    t≡ : ∀ {b : Bool} → Data.Bool.T b → b ≡ true
    t≡ {true} _ = refl

  -- every slot below the frame's size is gated in
  gate-below : ∀ F → 1 ≤ F → ∀ j → j < suc (pred F) → (j <ᵇ F) ≡ true
  gate-below (suc F) _ j lt = t≡ (Data.Nat.Properties.<⇒<ᵇ lt)

  -- the flat state the contract is read at: the machine's memory
  fsOf : Mem → FlatState
  fsOf m = mkFlat (Mem.loc m) (Mem.alloc m) 0

  -- holding words is the contract's slots
  holds-slots : ∀ s f j ws → Once.LinCore.VCode.Emit.Buffer.Holds fmt {FS} s f j ws → SlotsAt (λ k → LocState.stackMem s f k) j ws
  holds-slots s f j []       _       = tt
  holds-slots s f j (w ∷ ws) (h , H) = h , holds-slots s f (suc j) ws H

  slots-holds : ∀ s f j ws → SlotsAt (λ k → LocState.stackMem s f k) j ws → Once.LinCore.VCode.Emit.Buffer.Holds fmt {FS} s f j ws
  slots-holds s f j []       _       = tt
  slots-holds s f j (w ∷ ws) (h , H) = h , slots-holds s f (suc j) ws H

  -- an address of a slot inside the frame, in `Output`
  lea-run : ∀ j m → (j <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true
          → run (lea-slot j) m
            ≡ mem (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Ptr (AtStack (AllocState.current-frame (Mem.alloc m)) j)) })
                  (Mem.alloc m)
  lea-run j m bj =
    cong (λ G → if G then mem (proj₁ (exec-abstract (lea-slot j) (Mem.loc m) (Mem.alloc m))) (proj₂ (exec-abstract (lea-slot j) (Mem.loc m) (Mem.alloc m)))
                else faultM m) bj

  ----------------------------------------------------------------------
  -- ★ THE ARGUMENT SET: the machine before its sigop is the contract's `arg`
  ----------------------------------------------------------------------

  record Armed (s : Sig) (ws : List W) (m : Mem) (fs : FlatState) : Set where
    field
      a-run   : ∀ r → opRun s ws r m
                      ≡ ansOut (kind (SigOpInfo.conB (Sig.info s))) (length ws) r
                          (run (instr-sigop (Sig.info s)) (ansM (kind (SigOpInfo.conB (Sig.info s))) (length ws) (mem (arg s fs 0 ws) (falloc fs))))
      a-al    : falloc fs ≡ Mem.alloc m
      a-log   : LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m)
      a-hp    : LocState.heapMem (floc fs) ≡ LocState.heapMem (Mem.loc m)
      a-hlt   : LocState.halted (floc fs) ≡ false
      a-end   : ending (floc fs) ≡ ending (Mem.loc m)
      a-slots : SlotsAt (slot fs) 0 ws
      a-range : range-ok (live-frames (falloc fs)) (arg-words (SigOpInfo.baseA (Sig.info s))) (readReg (LocState.regs (arg s fs 0 ws)) Input1) ≡ true
      -- (D747) the argument set itself: the machine's state before the answer's buffer is the contract's `arg`
      a-arg   : argM (kind (SigOpInfo.baseA (Sig.info s))) ws (bufIn 0 ws m) ≡ mem (arg s fs 0 ws) (falloc fs)

  private
    -- (by the argument's base: a scalar's word in `Input1`, any other the buffer's address)
    arm-arg : ∀ (s : Sig) {rd} {x : MV ⌜ sdom s ⌝} {ws} m → (0 <ᵇ AllocState.frame-slots (Mem.alloc (bufIn 0 ws m))) ≡ true
            → (0 <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true → VW rd x ws
            → argM (kind (SigOpInfo.baseA (Sig.info s))) ws (bufIn 0 ws m) ≡ mem (arg s (fsOf (bufIn 0 ws m)) 0 ws) (Mem.alloc (bufIn 0 ws m))
    arm-arg (sig (mk-info' nm c (ST.b-var {i = ()} _) bB))
    arm-arg (sig (mk-info' nm c ST.b-Void bB)) m b₀ b ()
    arm-arg s@(sig (mk-info' nm c ST.b-Int bB)) {ws = w ∷ []} m b₀ b vbase =
      subst (λ z → withI w z ≡ mem (arg s (fsOf z) 0 (w ∷ [])) (Mem.alloc z))
            (sym (Once.LinCore.VCode.Emit.Buffer.VBufRun.v-store fmt {FS} ldConst 0 0 w m b)) refl
    arm-arg s@(sig (mk-info' nm c ST.b-Float bB)) {ws = w ∷ []} m b₀ b vbase =
      subst (λ z → withI w z ≡ mem (arg s (fsOf z) 0 (w ∷ [])) (Mem.alloc z))
            (sym (Once.LinCore.VCode.Emit.Buffer.VBufRun.v-store fmt {FS} ldConst 0 0 w m b)) refl
    arm-arg s@(sig (mk-info' nm c ST.b-Unit bB)) {ws = []} m b₀ b vone = cong (run mov-to-input) (lea-run 0 m b)
    arm-arg s@(sig (mk-info' nm c (ST.b-* bl br) bB)) {ws = ws} m b₀ b vx = cong (run mov-to-input) (lea-run 0 (bufIn 0 ws m) b₀)
    arm-arg s@(sig (mk-info' nm c (ST.b-+ bl br) bB)) {ws = ws} m b₀ b vx = cong (run mov-to-input) (lea-run 0 (bufIn 0 ws m) b₀)

  private
    -- (by the argument's base: a scalar's word in `Input1`, any other the buffer's address)
    arm-run : ∀ (s : Sig) {rd} {x : MV ⌜ sdom s ⌝} {ws} m → (0 <ᵇ AllocState.frame-slots (Mem.alloc (bufIn 0 ws m))) ≡ true
            → (0 <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true → VW rd x ws
            → (∀ r → opRun s ws r m
                     ≡ ansOut (kind (SigOpInfo.conB (Sig.info s))) (length ws) r
                         (run (instr-sigop (Sig.info s)) (ansM (kind (SigOpInfo.conB (Sig.info s))) (length ws)
                            (mem (arg s (fsOf (bufIn 0 ws m)) 0 ws) (Mem.alloc (bufIn 0 ws m))))))
    arm-run (sig (mk-info' nm c (ST.b-var {i = ()} _) bB))
    arm-run (sig (mk-info' nm c ST.b-Void bB)) m b₀ b ()
    arm-run s@(sig (mk-info' nm c ST.b-Int bB)) {ws = w ∷ []} m b₀ b vbase r =
      cong (λ z → ansOut (kind bB) 1 r (run (instr-sigop (Sig.info s)) (ansM (kind bB) 1 z)))
           (subst (λ z → withI w z ≡ mem (arg s (fsOf z) 0 (w ∷ [])) (Mem.alloc z))
                  (sym (Once.LinCore.VCode.Emit.Buffer.VBufRun.v-store fmt {FS} ldConst 0 0 w m b)) refl)
    arm-run s@(sig (mk-info' nm c ST.b-Float bB)) {ws = w ∷ []} m b₀ b vbase r =
      cong (λ z → ansOut (kind bB) 1 r (run (instr-sigop (Sig.info s)) (ansM (kind bB) 1 z)))
           (subst (λ z → withI w z ≡ mem (arg s (fsOf z) 0 (w ∷ [])) (Mem.alloc z))
                  (sym (Once.LinCore.VCode.Emit.Buffer.VBufRun.v-store fmt {FS} ldConst 0 0 w m b)) refl)
    arm-run s@(sig (mk-info' nm c ST.b-Unit bB)) {ws = []} m b₀ b vone r =
      cong (λ z → ansOut (kind bB) 0 r (run (instr-sigop (Sig.info s)) (ansM (kind bB) 0 (run mov-to-input z)))) (lea-run 0 m b)
    arm-run s@(sig (mk-info' nm c (ST.b-* bl br) bB)) {ws = ws} m b₀ b vx r =
      cong (λ z → ansOut (kind bB) (length ws) r (run (instr-sigop (Sig.info s)) (ansM (kind bB) (length ws) (run mov-to-input z))))
           (lea-run 0 (bufIn 0 ws m) b₀)
    arm-run s@(sig (mk-info' nm c (ST.b-+ bl br) bB)) {ws = ws} m b₀ b vx r =
      cong (λ z → ansOut (kind bB) (length ws) r (run (instr-sigop (Sig.info s)) (ansM (kind bB) (length ws) (run mov-to-input z))))
           (lea-run 0 (bufIn 0 ws m) b₀)

    arm-range : ∀ (s : Sig) {rd} {x : MV ⌜ sdom s ⌝} {ws} (fs : FlatState) B → length ws ≤ suc B
              → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true) → VW rd x ws
              → range-ok (live-frames (falloc fs)) (arg-words (SigOpInfo.baseA (Sig.info s))) (readReg (LocState.regs (arg s fs 0 ws)) Input1) ≡ true
    arm-range (sig (mk-info' nm c (ST.b-var {i = ()} _) bB))
    arm-range (sig (mk-info' nm c ST.b-Void bB)) fs B le bf ()
    arm-range (sig (mk-info' nm c ST.b-Int bB)) fs B le bf vx   = refl
    arm-range (sig (mk-info' nm c ST.b-Float bB)) fs B le bf vx = refl
    arm-range (sig (mk-info' nm c ST.b-Unit bB)) fs B le bf vx  = refl
    arm-range (sig {sA = A} (mk-info' nm c b@(ST.b-* bl br) bB)) fs B le bf vx =
      Once.LinCore.VCode.Emit.RegisterResidue.buf-range fmt {FS} B (falloc fs) (tsize A)
        (subst (_≤ suc B) (trans (vw-len vx) (sym (tsize-wsz {FS = FS} b))) le) bf
    arm-range (sig {sA = A} (mk-info' nm c b@(ST.b-+ bl br) bB)) fs B le bf vx =
      Once.LinCore.VCode.Emit.RegisterResidue.buf-range fmt {FS} B (falloc fs) (tsize A)
        (subst (_≤ suc B) (trans (vw-len vx) (sym (tsize-wsz {FS = FS} b))) le) bf

    -- the answer's buffer is past the argument's words
    in-frame : ∀ f {b} → b ≡ true → same-frame (FrameSemantics._≟F_ FS f f) b ≡ true
    in-frame f {b} e = go (FrameSemantics._≟F_ FS f f)
      where go : ∀ d → same-frame d b ≡ true
            go (yes _) = e
            go (no ¬e) = Data.Empty.⊥-elim (¬e refl)

    past-arg : ∀ f n a → n ≤ a → after-arg n (SV-Ptr (AtStack f 0)) (SV-Ptr (AtStack f a)) ≡ true
    past-arg f zero    a le = refl
    past-arg f (suc n) a le = in-frame f (t≡ (Data.Nat.Properties.<⇒<ᵇ (subst (_< a) (sym (Data.Nat.Properties.+-identityʳ n)) le)))

    arm-after : ∀ (s : Sig) {rd} {x : MV ⌜ sdom s ⌝} {ws} (fs : FlatState) → VW rd x ws
              → after-arg (arg-words (SigOpInfo.baseA (Sig.info s))) (readReg (LocState.regs (arg s fs 0 ws)) Input1)
                          (SV-Ptr (AtStack (AllocState.current-frame (falloc fs)) (length ws))) ≡ true
    arm-after (sig (mk-info' nm c (ST.b-var {i = ()} _) bB))
    arm-after (sig (mk-info' nm c ST.b-Void bB)) fs ()
    arm-after (sig (mk-info' nm c ST.b-Int bB)) fs vx   = refl
    arm-after (sig (mk-info' nm c ST.b-Float bB)) fs vx = refl
    arm-after (sig (mk-info' nm c ST.b-Unit bB)) fs vx  = refl
    arm-after (sig {sA = A} (mk-info' nm c b@(ST.b-* bl br) bB)) fs vx =
      past-arg _ (tsize A) _ (Data.Nat.Properties.≤-reflexive (sym (trans (vw-len vx) (sym (tsize-wsz {FS = FS} b)))))
    arm-after (sig {sA = A} (mk-info' nm c b@(ST.b-+ bl br) bB)) fs vx =
      past-arg _ (tsize A) _ (Data.Nat.Properties.≤-reflexive (sym (trans (vw-len vx) (sym (tsize-wsz {FS = FS} b)))))

  -- ★★ the argument set, in a frame of its words (at least one slot)
  armed : ∀ (s : Sig) {rd} {x : MV ⌜ sdom s ⌝} ws m → LocState.halted (Mem.loc m) ≡ false
        → 1 ≤ AllocState.frame-slots (Mem.alloc m) → length ws ≤ AllocState.frame-slots (Mem.alloc m)
        → VW rd x ws → Armed s ws m (fsOf (bufIn 0 ws m))
  armed s ws m hm f1 fl vx = record
    { a-run   = arm-run s m (subst (λ a → (0 <ᵇ AllocState.frame-slots a) ≡ true) (sym (VBuf.v-alloc V)) b0) b0 vx
    ; a-al    = VBuf.v-alloc V
    ; a-log   = VBuf.v-log V
    ; a-hp    = VBuf.v-hp V
    ; a-hlt   = trans (VBuf.v-hlt V) hm
    ; a-end   = cong₂ _,_ (VBuf.v-lft V) (VBuf.v-flt V)
    ; a-slots = holds-slots (Mem.loc m₀) (AllocState.current-frame (Mem.alloc m₀)) 0 ws
                  (subst (λ a → Once.LinCore.VCode.Emit.Buffer.Holds fmt {FS} (Mem.loc m₀) (AllocState.current-frame a) 0 ws) (sym (VBuf.v-alloc V)) (VBuf.v-holds V))
    ; a-range = arm-range s (fsOf m₀) B (subst (_≤ suc B) refl le′) bf₀ vx
    ; a-arg   = arm-arg s m (subst (λ a → (0 <ᵇ AllocState.frame-slots a) ≡ true) (sym (VBuf.v-alloc V)) b0) b0 vx }
    where
      F  = AllocState.frame-slots (Mem.alloc m)
      B  = pred F
      bf : ∀ j′ → j′ < suc B → (j′ <ᵇ F) ≡ true
      bf = gate-below F f1
      le′ : length ws ≤ suc B
      le′ = subst (length ws ≤_) (sym (Data.Nat.Properties.suc-pred F ⦃ Data.Nat.>-nonZero f1 ⦄)) fl
      V : VBuf B m (bufIn 0 ws m) 0 ws
      V = bufIn-core B 0 ws m bf le′
      m₀ = bufIn 0 ws m
      b0 : (0 <ᵇ F) ≡ true
      b0 = bf 0 (s≤s z≤n)
      bf₀ : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m₀)) ≡ true
      bf₀ j′ lt = subst (λ a → (j′ <ᵇ AllocState.frame-slots a) ≡ true) (sym (VBuf.v-alloc V)) (bf j′ lt)

  ----------------------------------------------------------------------
  -- ★ THE ANSWER: the sigop at the contract's state, its words out
  ----------------------------------------------------------------------

  -- what an op leaves: the contract's answer, its events logged, running, the heap and allocator kept
  record OpOut (s : Sig) (y : MV ⌜ scod s ⌝) (E : List SigOpEvent) (m : Mem) (q : List W × Mem) : Set where
    field
      o-val : ∀ {rd} → VW rd y (proj₁ q)
      o-log : LocState.ev-log (Mem.loc (proj₂ q)) ≡ LocState.ev-log (Mem.loc m) ++ E
      o-hlt : LocState.halted (Mem.loc (proj₂ q)) ≡ false
      o-hp  : LocState.heapMem (Mem.loc (proj₂ q)) ≡ LocState.heapMem (Mem.loc m)
      o-al  : Mem.alloc (proj₂ q) ≡ Mem.alloc m

  private
    -- an answer in memory, written at a slot, leaves the heap
    store-hp : ∀ {A B} (bB : ST.Base ST.∅ₖ B) (si : SigOpInfo A B) (mf : Bool) → mf ≡ true → ∀ f a ma (s : LocState FS)
             → LocState.heapMem (sigop-store-at {B = B} mf (just (AtStack f a)) ma s) ≡ LocState.heapMem s
    store-hp bB si true refl f a (just v) s = Once.LinCore.Machine.AnswerWrite.Keep.wt-heap fmt ans bw {FS} bB v f a s
    store-hp bB si true refl f a nothing  s = refl

    -- an answer's buffer, past the argument's, inside the frame
    ans-range : ∀ (al : AllocState {FS}) B n a → n + a ≤ suc B
              → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots al) ≡ true)
              → ans-ok (live-frames al) n (SV-Ptr (AtStack (AllocState.current-frame al) a)) ≡ true
    ans-range al B zero    a le bf = refl
    ans-range al B (suc n) a le bf = Once.LinCore.VCode.Emit.RegisterResidue.cur-window fmt {FS} al (n + a) (bf (n + a) le)

    no-word : ∀ {rd} {b} {v : MV (Bt b)} → VW rd v [] → Data.Empty.⊥
    no-word ()

  -- (public, D747: VOpRes reads the buffer's gates off it)
  needs : ∀ (s : Sig) a r F → needOp s a r ≤ F
        → (1 ≤ F) × (a + r ≤ F) × (inMem (SigOpInfo.conB (Sig.info s)) ≡ true → suc a ≤ F)
  needs s a r F le =
    Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n 1 (a + r)) l₁
    , Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m 1 (a + r)) l₁
    , λ e → Data.Nat.Properties.≤-trans (subst (λ b → suc a ≤ (if b then suc a else 0)) (sym e) Data.Nat.Properties.≤-refl)
              (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (1 ⊔ (a + r)) _) le)
    where
      l₁ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (1 ⊔ (a + r)) _) le

  -- the answer's run, from the argument set
  AnsRun : (s : Sig) → List W → FlatState → List W × Mem
  AnsRun s ws fs =
    ansOut (kind (SigOpInfo.conB (Sig.info s))) (length ws) (wsz ⌜ scod s ⌝)
      (run (instr-sigop (Sig.info s)) (ansM (kind (SigOpInfo.conB (Sig.info s))) (length ws) (mem (arg s fs 0 ws) (falloc fs))))

  private
    -- an answer in memory: its buffer's address past the argument's, the sigop at the contract's `argD`, its words read back
    ans-mem : ∀ (s : Sig) {rd} {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m fs B
            → kind (SigOpInfo.conB (Sig.info s)) ≡ k-mem → inMem (SigOpInfo.conB (Sig.info s)) ≡ true
            → in-memory? (Sig.sB s) ≡ true → wsz ⌜ scod s ⌝ ≡ tsize (Sig.sB s)
            → Armed s ws m fs → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
            → length ws + wsz ⌜ scod s ⌝ ≤ suc B → suc (length ws) ≤ suc B
            → VW rd x ws → OpValN true s x y E fs
            → OpOut s y E m (AnsRun s ws fs)
    ans-mem s {x = x} {y} {E} ws m fs B km im am ts A bf le lm vx C =
      subst (λ k → OpOut s y E m (ansOut k a r (run (instr-sigop si) (ansM k a (mem sA al))))) (sym km)
        (subst (λ z → OpOut s y E m (bufOut a r (run (instr-sigop si) z))) (sym (lea-run a (mem sA al) ba))
          (subst (λ n → OpOut s y E m (bufOut a n mS)) eq out))
      where
        si = Sig.info s
        a  = length ws
        r  = wsz ⌜ scod s ⌝
        al = falloc fs
        sA = arg s fs 0 ws
        sD = argD s fs 0 a ws
        mS = run (instr-sigop si) (mem sD al)
        ba : (a <ᵇ AllocState.frame-slots al) ≡ true
        ba = bf a lm
        R  = C 0 a ws (vw-flat (sdom s) vx) (Armed.a-slots A)
        h0 = proj₁ R
        ev = proj₁ (proj₂ R)
        ex = proj₁ (proj₂ (proj₂ R))
        -- (D751) the answer there: the contract's (D747)
        HD : ans-had {Sig.sB s} (in-memory? (Sig.sB s)) (just (AtStack (AllocState.current-frame al) a)) (sigop-answer si sD) ≡ true
        HD = trans (cong (ans-had {Sig.sB s} (in-memory? (Sig.sB s)) (just (AtStack (AllocState.current-frame al) a))) (proj₂ ex))
                   (ans-had-just (in-memory? (Sig.sB s)) (just (AtStack (AllocState.current-frame al) a)) (proj₁ ex))
        wy = proj₁ (proj₂ (proj₂ (proj₂ R)))
        vy = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
        sl = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))
        eq : length wy ≡ r
        eq = vw-len vy
        le′ : a + length wy ≤ suc B
        le′ = subst (λ n → a + n ≤ suc B) (sym eq) le
        BO = bufOut-core B a wy mS (slots-holds (Mem.loc mS) (AllocState.current-frame al) a wy sl) bf le′
        q₂ = proj₂ (proj₂ BO)
        AO : ans-ok (live-frames al) (ans-words (Sig.sB s)) (SV-Ptr (AtStack (AllocState.current-frame al) a)) ≡ true
        AO = subst (λ b → ans-ok (live-frames al) (if b then tsize (Sig.sB s) else 0) (SV-Ptr (AtStack (AllocState.current-frame al) a)) ≡ true)
                   (sym am)
                   (ans-range al B (tsize (Sig.sB s)) a
                      (subst (_≤ suc B) (trans (Data.Nat.Properties.+-comm a r) (cong (_+ a) ts)) le) bf)
        AA = arm-after s fs vx
        out : OpOut s y E m (bufOut a (length wy) mS)
        out = record
          { o-val = subst (VW _ y) (sym (proj₁ BO)) (vw-flat (scod s) vy)
          ; o-log = trans (cong (λ q → LocState.ev-log (Mem.loc q)) q₂) (cong₂ _++_ (Armed.a-log A) ev)
          ; o-hlt = trans (cong (λ q → LocState.halted (Mem.loc q)) q₂) (cong₂ (λ h g → h ∨ not g) h0 (cong₂ _∧_ (cong (λ b → not b ∨ true) am) (cong₂ _∧_ (Armed.a-range A) (cong₂ _∧_ AO (cong₂ _∧_ (cong₂ (λ b g → not b ∨ g) am AA) HD)))))
          ; o-hp  = trans (cong (λ q → LocState.heapMem (Mem.loc q)) q₂)
                          (trans (store-hp (SigOpInfo.conB si) si (in-memory? (Sig.sB s)) am (AllocState.current-frame al) a (sigop-answer si sD) sD) (Armed.a-hp A))
          ; o-al  = trans (cong Mem.alloc q₂) (Armed.a-al A) }

    -- (by the answer's base: a scalar in `Output`, none, or its words in the buffer past the argument's)
    answered : ∀ (s : Sig) {rd} {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m fs B → Armed s ws m fs
             → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
             → length ws + wsz ⌜ scod s ⌝ ≤ suc B → (inMem (SigOpInfo.conB (Sig.info s)) ≡ true → suc (length ws) ≤ suc B)
             → VW rd x ws → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x y E fs
             → OpOut s y E m (AnsRun s ws fs)
    answered (sig (mk-info' nm c bA (ST.b-var {i = ()} _)))
    answered (sig (mk-info' nm c bA ST.b-Void)) {y = ()}
    answered s@(sig (mk-info' nm c bA ST.b-Int)) ws m fs B A bf le lm vx C =
      case C 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A) of λ where
        (h0 , ev , wy , vy , inj₁ refl) → Data.Empty.⊥-elim (no-word vy)
        (h0 , ev , wy , vy , inj₂ refl) → record
          { o-val = vw-flat (scod s) vy
          ; o-log = cong₂ _++_ (Armed.a-log A) ev
          ; o-hlt = cong₂ (λ h g → h ∨ not (g ∧ true)) h0 (Armed.a-range A)
          ; o-hp  = Armed.a-hp A
          ; o-al  = Armed.a-al A }
    answered s@(sig (mk-info' nm c bA ST.b-Float)) ws m fs B A bf le lm vx C =
      case C 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A) of λ where
        (h0 , ev , wy , vy , inj₁ refl) → Data.Empty.⊥-elim (no-word vy)
        (h0 , ev , wy , vy , inj₂ refl) → record
          { o-val = vw-flat (scod s) vy
          ; o-log = cong₂ _++_ (Armed.a-log A) ev
          ; o-hlt = cong₂ (λ h g → h ∨ not (g ∧ true)) h0 (Armed.a-range A)
          ; o-hp  = Armed.a-hp A
          ; o-al  = Armed.a-al A }
    answered s@(sig (mk-info' nm c bA ST.b-Unit)) {y = mone} ws m fs B A bf le lm vx C =
      case C 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A) of λ where
        (h0 , ev , _) → record
          { o-val = vone
          ; o-log = cong₂ _++_ (Armed.a-log A) ev
          ; o-hlt = cong₂ (λ h g → h ∨ not (g ∧ true)) h0 (Armed.a-range A)
          ; o-hp  = Armed.a-hp A
          ; o-al  = Armed.a-al A }
    answered s@(sig (mk-info' nm c bA bB@(ST.b-* bl br))) ws m fs B A bf le lm vx C = ans-mem s ws m fs B refl refl refl (sym (tsize-wsz {FS = FS} bB)) A bf le (lm refl) vx C
    answered s@(sig (mk-info' nm c bA bB@(ST.b-+ bl br))) ws m fs B A bf le lm vx C = ans-mem s ws m fs B refl refl refl (sym (tsize-wsz {FS = FS} bB)) A bf le (lm refl) vx C

  -- ★★ AN OP ON THE MACHINE: in a frame covering its buffer (`needOp`), on its argument's words, by the
  -- world's contract at the machine's history: running, the contract's events logged, its answer's words
  op-run : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
         → LocState.halted (Mem.loc m) ≡ false
         → needOp s (length ws) (wsz ⌜ scod s ⌝) ≤ AllocState.frame-slots (Mem.alloc m)
         → VW (LocState.heapMem (Mem.loc m)) x ws
         → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x y E fs)
         → OpOut s y E m (opRun s ws (wsz ⌜ scod s ⌝) m)
  op-run s {x} {y} {E} ws m hm nd vx C =
    subst (OpOut s y E m) (sym (Armed.a-run A r))
      (answered s ws m fs B A bf′ (subst (length ws + r ≤_) (sym sp) (proj₁ (proj₂ N)))
                (λ e → subst (suc (length ws) ≤_) (sym sp) (proj₂ (proj₂ N) e)) vx (C fs (Armed.a-log A)))
    where
      r  = wsz ⌜ scod s ⌝
      F  = AllocState.frame-slots (Mem.alloc m)
      N  = needs s (length ws) r F nd
      B  = pred F
      sp : suc B ≡ F
      sp = Data.Nat.Properties.suc-pred F ⦃ Data.Nat.>-nonZero (proj₁ N) ⦄
      fs = fsOf (bufIn 0 ws m)
      A  = armed s ws m hm (proj₁ N) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length ws) r) (proj₁ (proj₂ N))) vx
      bf′ : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
      bf′ j′ lt = subst (λ a → (j′ <ᵇ AllocState.frame-slots a) ≡ true) (sym (Armed.a-al A)) (gate-below F (proj₁ N) j′ lt)

  ----------------------------------------------------------------------
  -- ★ A COMPARISON (`cmpOf s = just o`): the compare block's sigop, its `Int` answer, then its truth
  ----------------------------------------------------------------------

  record CmpOut (s : Sig) (y : MV ⌜ scod s ⌝) (E : List SigOpEvent) (m : Mem) (q : List W × Mem) : Set where
    field
      c-k   : ℕ
      c-wd  : proj₁ q ≡ SV-Lit fits-int c-k ∷ []
      c-wrd : sv-word {FS} (SV-Lit fits-int c-k) ≡ true  -- (D773)
      c-val : ∀ {rd} → VW rd y (sv-nz (SV-Lit {FS} fits-int c-k) ∷ [])
      c-log : LocState.ev-log (Mem.loc (proj₂ q)) ≡ LocState.ev-log (Mem.loc m) ++ E
      c-hlt : LocState.halted (Mem.loc (proj₂ q)) ≡ false
      c-hp  : LocState.heapMem (Mem.loc (proj₂ q)) ≡ LocState.heapMem (Mem.loc m)
      c-al  : Mem.alloc (proj₂ q) ≡ Mem.alloc m

  cmp-run : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
          → LocState.halted (Mem.loc m) ≡ false
          → needOp (opSig s (just o)) (length ws) 1 ≤ AllocState.frame-slots (Mem.alloc m)
          → VW (LocState.heapMem (Mem.loc m)) x ws
          → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValM s (just o) x y E fs)
          → CmpOut s y E m (opRun (opSig s (just o)) ws 1 m)
  cmp-run s@(sig (mk-info' nm c (ST.b-* ST.b-Int ST.b-Int) bB)) o@(int-c op) ws m hm nd vx C =
    record
      { c-k   = proj₁ (proj₂ (proj₂ R))
      ; c-wd  = trans (cong proj₁ (Armed.a-run A 1)) (cong (_∷ []) (proj₁ (proj₂ (proj₂ (proj₂ R)))))
      ; c-wrd = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
      ; c-val = vw-flat (scod s) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
      ; c-log = trans (cong (λ q → LocState.ev-log (Mem.loc (proj₂ q))) (Armed.a-run A 1)) (cong₂ _++_ (Armed.a-log A) (proj₁ (proj₂ R)))
      ; c-hlt = trans (cong (λ q → LocState.halted (Mem.loc (proj₂ q))) (Armed.a-run A 1))
                      (cong₂ (λ h g → h ∨ not (g ∧ true)) (proj₁ R) (Armed.a-range A))
      ; c-hp  = trans (cong (λ q → LocState.heapMem (Mem.loc (proj₂ q))) (Armed.a-run A 1)) (Armed.a-hp A)
      ; c-al  = trans (cong (λ q → Mem.alloc (proj₂ q)) (Armed.a-run A 1)) (Armed.a-al A) }
    where
      s′ = opSig s (just o)
      N  = needs s′ (length ws) 1 (AllocState.frame-slots (Mem.alloc m)) nd
      A  = armed s′ ws m hm (proj₁ N) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length ws) 1) (proj₁ (proj₂ N))) vx
      R  = C (fsOf (bufIn 0 ws m)) (Armed.a-log A) 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A)
  cmp-run s@(sig (mk-info' nm c (ST.b-* ST.b-Float ST.b-Float) bB)) o@(flt-c op) ws m hm nd vx C =
    record
      { c-k   = proj₁ (proj₂ (proj₂ R))
      ; c-wd  = trans (cong proj₁ (Armed.a-run A 1)) (cong (_∷ []) (proj₁ (proj₂ (proj₂ (proj₂ R)))))
      ; c-wrd = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
      ; c-val = vw-flat (scod s) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
      ; c-log = trans (cong (λ q → LocState.ev-log (Mem.loc (proj₂ q))) (Armed.a-run A 1)) (cong₂ _++_ (Armed.a-log A) (proj₁ (proj₂ R)))
      ; c-hlt = trans (cong (λ q → LocState.halted (Mem.loc (proj₂ q))) (Armed.a-run A 1))
                      (cong₂ (λ h g → h ∨ not (g ∧ true)) (proj₁ R) (Armed.a-range A))
      ; c-hp  = trans (cong (λ q → LocState.heapMem (Mem.loc (proj₂ q))) (Armed.a-run A 1)) (Armed.a-hp A)
      ; c-al  = trans (cong (λ q → Mem.alloc (proj₂ q)) (Armed.a-run A 1)) (Armed.a-al A) }
    where
      s′ = opSig s (just o)
      N  = needs s′ (length ws) 1 (AllocState.frame-slots (Mem.alloc m)) nd
      A  = armed s′ ws m hm (proj₁ N) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length ws) 1) (proj₁ (proj₂ N))) vx
      R  = C (fsOf (bufIn 0 ws m)) (Armed.a-log A) 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A)

  ----------------------------------------------------------------------
  -- ★★ (D816) THE VCODE STEP (`Step.vopRun`): a word SigOp (`pureW`) steps to its register value, the memory untouched
  -- (`wordRun`); at a frame that holds its buffer that is the buffered run's word (`RegisterResidue.RegExAt.regEx`), so
  -- what the buffered run gives (`OpOut`, `CmpOut`) the step gives, no event logged
  ----------------------------------------------------------------------

  private
    RegEx : Sig → List W → Mem → Set
    RegEx = Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx fmt {FS} ldConst

    present : ∀ {X : Set} → Maybe X → Bool
    present = FlatMachine.present {FS}

    reg-wsz : ∀ (s : Sig) → kind (SigOpInfo.conB (Sig.info s)) ≡ k-reg → wsz ⌜ scod s ⌝ ≡ 1
    reg-wsz (sig (mk-info' nm c bA (ST.b-var {i = ()} _)))
    reg-wsz (sig (mk-info' nm c bA ST.b-Int))     _ = refl
    reg-wsz (sig (mk-info' nm c bA ST.b-Float))   _ = refl
    reg-wsz (sig (mk-info' nm c bA ST.b-Unit))    ()
    reg-wsz (sig (mk-info' nm c bA ST.b-Void))    ()
    reg-wsz (sig (mk-info' nm c bA (ST.b-* _ _))) ()
    reg-wsz (sig (mk-info' nm c bA (ST.b-+ _ _))) ()

    pure-ef : ∀ {B′} (e : EffectShape B′) → pureS e ≡ true → e ≡ Pure
    pure-ef Pure                        _ = refl
    pure-ef (Once.SigOp.Info.Emits _)   ()
    pure-ef (Once.SigOp.Info.Halts _)   ()
    pure-ef Once.SigOp.Info.Answers     ()

    kd-reg : ∀ kd → regA kd ≡ true → kd ≡ k-reg
    kd-reg k-reg  _ = refl
    kd-reg k-mem  ()
    kd-reg k-none ()

    ∧ˡ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧ˡ true _ = refl
    ∧ʳ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
    ∧ʳ true e = e

    just-of : ∀ {X : Set} (mx : Maybe X) → present mx ≡ true → Σ X λ x → mx ≡ just x
    just-of (just x) _ = x , refl
    just-of nothing  ()

    reg-of : ∀ (s : Sig) → pureW s ≡ true → kind (SigOpInfo.conB (Sig.info s)) ≡ k-reg
    reg-of s pw = kd-reg _ (∧ʳ _ (∧ʳ (pureS (effect (Sig.info s))) pw))

    wr-m : ∀ (s : Sig) ws m → present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true → proj₂ (wordRun s ws m) ≡ m
    wr-m s ws m d = cong (λ b → if b then m else faultM m) d

  -- ★ a word SigOp's buffered run at a frame that holds its buffer: its register value (`RegEx`)
  word-ex : ∀ (s : Sig) ws m → pureW s ≡ true → present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true
          → LocState.halted (Mem.loc m) ≡ false → needOp s (length ws) 1 ≤ AllocState.frame-slots (Mem.alloc m)
          → RegEx s ws m
  word-ex s ws m pw d hm nd =
    Once.LinCore.VCode.Emit.RegisterResidue.RegExAt.regEx fmt {FS} ldConst (pred F) s ws m {proj₁ (proj₁ J)} {proj₂ (proj₁ J)}
      (pure-ef (effect (Sig.info s)) (∧ˡ (pureS (effect (Sig.info s))) pw)) (reg-of s pw) (proj₂ J) hm (gate-below F (proj₁ N))
      (subst (length ws ≤_) (sym (Data.Nat.Properties.suc-pred F ⦃ Data.Nat.>-nonZero (proj₁ N) ⦄))
             (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length ws) 1) (proj₁ (proj₂ N))))
    where
      F = AllocState.frame-slots (Mem.alloc m)
      N = needs s (length ws) 1 F nd
      J = just-of (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) d

  out-word : ∀ (s : Sig) {y E} ws m → RegEx s ws m → OpOut s y E m (opRun s ws 1 m) → OpOut s y E m (wordRun s ws m)
  out-word s {y} {E} ws m X O = record
    { o-val = λ {rd} → subst (VW rd y) (Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx.r-word X) (OpOut.o-val O)
    ; o-log = subst (λ m′ → LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m) ++ E) (sym w) (trans (sym (Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx.r-log X)) (OpOut.o-log O))
    ; o-hlt = subst (λ m′ → LocState.halted (Mem.loc m′) ≡ false) (sym w) (trans (sym (Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx.r-hlt X)) (OpOut.o-hlt O))
    ; o-hp  = cong (λ m′ → LocState.heapMem (Mem.loc m′)) w
    ; o-al  = cong Mem.alloc w }
    where
      w = wr-m s ws m (Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx.r-dec X)

  cmp-word : ∀ (s s′ : Sig) {y E} ws m → RegEx s′ ws m → CmpOut s y E m (opRun s′ ws 1 m) → CmpOut s y E m (wordRun s′ ws m)
  cmp-word s s′ {y} {E} ws m X Q = record
    { c-k   = CmpOut.c-k Q
    ; c-wd  = trans (sym (Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx.r-word X)) (CmpOut.c-wd Q)
    ; c-wrd = CmpOut.c-wrd Q
    ; c-val = CmpOut.c-val Q
    ; c-log = subst (λ m′ → LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m) ++ E) (sym w) (trans (sym (Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx.r-log X)) (CmpOut.c-log Q))
    ; c-hlt = subst (λ m′ → LocState.halted (Mem.loc m′) ≡ false) (sym w) (trans (sym (Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx.r-hlt X)) (CmpOut.c-hlt Q))
    ; c-hp  = cong (λ m′ → LocState.heapMem (Mem.loc m′)) w
    ; c-al  = cong Mem.alloc w }
    where
      w = wr-m s′ ws m (Once.LinCore.VCode.Emit.RegisterSigop.RegAns.RegEx.r-dec X)

  -- ★★ the op on the VCode machine: what `op-run` gives, at the step (a word SigOp's argument decodes: the residue's `RegInV`)
  op-runV : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
          → LocState.halted (Mem.loc m) ≡ false
          → needOp s (length ws) (wsz ⌜ scod s ⌝) ≤ AllocState.frame-slots (Mem.alloc m)
          → VW (LocState.heapMem (Mem.loc m)) x ws
          → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x y E fs)
          → (pureW s ≡ true → present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true)
          → OpOut s y E m (vopRun s ws (wsz ⌜ scod s ⌝) m)
  op-runV s {x} {y} {E} ws m hm nd vx C dc = go (pureW s) refl
    where
      O = op-run s ws m hm nd vx C
      go : ∀ b → pureW s ≡ b → OpOut s y E m (if b then wordRun s ws m else opRun s ws (wsz ⌜ scod s ⌝) m)
      go false _ = O
      go true  q = out-word s ws m (word-ex s ws m q (dc q) hm (subst (λ r → needOp s (length ws) r ≤ AllocState.frame-slots (Mem.alloc m)) one nd))
                            (subst (λ r → OpOut s y E m (opRun s ws r m)) one O)
        where
          one = reg-wsz s (reg-of s q)

  -- ★ (plan 0.159 route 1) …and a WORD SigOp needs no frame: its value is the buffered run's in a GHOST memory, `m`
  -- with the buffer's slots (`OpValN` holds at every flat state of the same log), and its run at `m` leaves `m`
  op-runW : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
          → LocState.halted (Mem.loc m) ≡ false
          → VW (LocState.heapMem (Mem.loc m)) x ws
          → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x y E fs)
          → pureW s ≡ true → present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true
          → OpOut s y E m (vopRun s ws (wsz ⌜ scod s ⌝) m)
  op-runW s {x} {y} {E} ws m hm vx C q d =
    subst (λ b → OpOut s y E m (if b then wordRun s ws m else opRun s ws (wsz ⌜ scod s ⌝) m)) (sym q) at-m
    where
      m′ : Mem
      m′ = record m { alloc = record (Mem.alloc m) { frame-slots = needOp s (length ws) (wsz ⌜ scod s ⌝) } }
      O′ : OpOut s y E m′ (vopRun s ws (wsz ⌜ scod s ⌝) m′)
      O′ = op-runV s ws m′ hm Data.Nat.Properties.≤-refl vx C (λ _ → d)
      W′ : OpOut s y E m′ (wordRun s ws m′)
      W′ = subst (λ b → OpOut s y E m′ (if b then wordRun s ws m′ else opRun s ws (wsz ⌜ scod s ⌝) m′)) q O′
      -- the run at either memory is the word, the memory as it was
      run-at : ∀ (n : Mem) → wordRun s ws n ≡ (wAns s ws ∷ [] , n)
      run-at n = cong (λ b → wAns s ws ∷ [] , (if b then n else faultM n)) d
      M′ : OpOut s y E m′ (wAns s ws ∷ [] , m′)
      M′ = subst (OpOut s y E m′) (run-at m′) W′
      at-m′ : OpOut s y E m (wAns s ws ∷ [] , m)
      at-m′ = record { o-val = OpOut.o-val M′ ; o-log = OpOut.o-log M′ ; o-hlt = OpOut.o-hlt M′ ; o-hp = OpOut.o-hp M′ ; o-al = refl }
      at-m : OpOut s y E m (wordRun s ws m)
      at-m = subst (OpOut s y E m) (sym (run-at m)) at-m′

  cmp-runV : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
           → LocState.halted (Mem.loc m) ≡ false
           → needOp (opSig s (just o)) (length ws) 1 ≤ AllocState.frame-slots (Mem.alloc m)
           → VW (LocState.heapMem (Mem.loc m)) x ws
           → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValM s (just o) x y E fs)
           → (pureW (opSig s (just o)) ≡ true → present (decodeWs (SigOpInfo.baseA (Sig.info (opSig s (just o)))) ws) ≡ true)
           → CmpOut s y E m (vopRun (opSig s (just o)) ws 1 m)
  cmp-runV s o {x} {y} {E} ws m hm nd vx C dc = go (pureW (opSig s (just o))) refl
    where
      Q = cmp-run s o ws m hm nd vx C
      go : ∀ b → pureW (opSig s (just o)) ≡ b → CmpOut s y E m (if b then wordRun (opSig s (just o)) ws m else opRun (opSig s (just o)) ws 1 m)
      go false _ = Q
      go true  q = cmp-word s (opSig s (just o)) ws m (word-ex (opSig s (just o)) ws m q (dc q) hm nd) Q

  -- ★ (route 1) a comparison whose block SigOp is a word SigOp needs no frame (as `op-runW`)
  cmp-runW : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
           → LocState.halted (Mem.loc m) ≡ false
           → VW (LocState.heapMem (Mem.loc m)) x ws
           → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValM s (just o) x y E fs)
           → pureW (opSig s (just o)) ≡ true → present (decodeWs (SigOpInfo.baseA (Sig.info (opSig s (just o)))) ws) ≡ true
           → CmpOut s y E m (vopRun (opSig s (just o)) ws 1 m)
  cmp-runW s o {x} {y} {E} ws m hm vx C q d =
    subst (λ b → CmpOut s y E m (if b then wordRun s′ ws m else opRun s′ ws 1 m)) (sym q) at-m
    where
      s′ = opSig s (just o)
      m′ : Mem
      m′ = record m { alloc = record (Mem.alloc m) { frame-slots = needOp s′ (length ws) 1 } }
      Q′ : CmpOut s y E m′ (vopRun s′ ws 1 m′)
      Q′ = cmp-runV s o ws m′ hm Data.Nat.Properties.≤-refl vx C (λ _ → d)
      W′ : CmpOut s y E m′ (wordRun s′ ws m′)
      W′ = subst (λ b → CmpOut s y E m′ (if b then wordRun s′ ws m′ else opRun s′ ws 1 m′)) q Q′
      run-at : ∀ (n : Mem) → wordRun s′ ws n ≡ (wAns s′ ws ∷ [] , n)
      run-at n = cong (λ b → wAns s′ ws ∷ [] , (if b then n else faultM n)) d
      M′ : CmpOut s y E m′ (wAns s′ ws ∷ [] , m′)
      M′ = subst (CmpOut s y E m′) (run-at m′) W′
      at-m′ : CmpOut s y E m (wAns s′ ws ∷ [] , m)
      at-m′ = record { c-k = CmpOut.c-k M′ ; c-wd = CmpOut.c-wd M′ ; c-wrd = CmpOut.c-wrd M′ ; c-val = CmpOut.c-val M′
                     ; c-log = CmpOut.c-log M′ ; c-hlt = CmpOut.c-hlt M′ ; c-hp = CmpOut.c-hp M′ ; c-al = refl }
      at-m : CmpOut s y E m (wordRun s′ ws m)
      at-m = subst (CmpOut s y E m) (sym (run-at m)) at-m′

  ----------------------------------------------------------------------
  -- ★ A HALT (`OpHalt`): the sigop the op's code runs halts the machine, its events logged
  ----------------------------------------------------------------------

  -- `OpHalt` at the sigop `opSig s mo` (at `mo = cmpOf s` it is `OpHalt` itself)
  HaltC : (s : Sig) → Maybe (CmpAt (Sig.sA s)) → MV ⌜ sdom s ⌝ → List SigOpEvent → FlatState → Set
  HaltC s mo x E fs = (inMem (SigOpInfo.conB (Sig.info s)) ≡ false) × ∀ d (wx : List W) → VW (LocState.heapMem (floc fs)) x wx → SlotsAt (slot fs) d wx
                → (exec-sigop-halts (Sig.info (opSig s mo)) (arg s fs d wx) ≡ true)
                  × (sigop-events (Sig.info (opSig s mo)) (arg s fs d wx) ≡ E)
                  × (AbstractExec.exec-sigop-faults {FS} (Sig.info (opSig s mo)) (arg s fs d wx) ≡ false)

  record HaltOut (E : List SigOpEvent) (m : Mem) (q : List W × Mem) : Set where
    field
      h-log : LocState.ev-log (Mem.loc (proj₂ q)) ≡ LocState.ev-log (Mem.loc m) ++ E
      h-hlt : LocState.halted (Mem.loc (proj₂ q)) ≡ true
      h-end : ending (Mem.loc (proj₂ q)) ≡ ending (Mem.loc m)

  -- the armed state of a halting op, and the contract there
  Armed-at : ∀ (s′ : Sig) {x : MV ⌜ sdom s′ ⌝} ws m K
           → LocState.halted (Mem.loc m) ≡ false → needOp s′ (length ws) K ≤ AllocState.frame-slots (Mem.alloc m)
           → VW (LocState.heapMem (Mem.loc m)) x ws → Armed s′ ws m (fsOf (bufIn 0 ws m))
  Armed-at s′ ws m K hm nd vx =
    armed s′ ws m hm (proj₁ N) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length ws) K) (proj₁ (proj₂ N))) vx
    where N = needs s′ (length ws) K (AllocState.frame-slots (Mem.alloc m)) nd

  R-at : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) {x : MV ⌜ sdom s ⌝} {E} ws m
       → Armed (opSig s mo) ws m (fsOf (bufIn 0 ws m))
       → (vx : VW (LocState.heapMem (Mem.loc m)) x ws)
       → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s mo x E fs)
       → (exec-sigop-halts (Sig.info (opSig s mo)) (arg s (fsOf (bufIn 0 ws m)) 0 ws) ≡ true)
         × (sigop-events (Sig.info (opSig s mo)) (arg s (fsOf (bufIn 0 ws m)) 0 ws) ≡ E)
         × (AbstractExec.exec-sigop-faults {FS} (Sig.info (opSig s mo)) (arg s (fsOf (bufIn 0 ws m)) 0 ws) ≡ false)
  R-at s mo ws m A vx C =
    proj₂ (C (fsOf (bufIn 0 ws m)) (Armed.a-log A)) 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A)

  private
    or-true : ∀ {h} g → h ≡ true → h ∨ g ≡ true
    or-true g refl = refl

    -- the sigop halts at the armed state: whatever the answer's read-out leaves of it
    halt-core : ∀ (s′ : Sig) {E} ws m K fs → Armed s′ ws m fs
              → proj₂ (ansOut (kind (SigOpInfo.conB (Sig.info s′))) (length ws) K
                    (run (instr-sigop (Sig.info s′)) (ansM (kind (SigOpInfo.conB (Sig.info s′))) (length ws) (mem (arg s′ fs 0 ws) (falloc fs)))))
                ≡ run (instr-sigop (Sig.info s′)) (mem (arg s′ fs 0 ws) (falloc fs))
              → exec-sigop-halts (Sig.info s′) (arg s′ fs 0 ws) ≡ true → sigop-events (Sig.info s′) (arg s′ fs 0 ws) ≡ E
              → AbstractExec.exec-sigop-faults {FS} (Sig.info s′) (arg s′ fs 0 ws) ≡ false
              → sigop-gate (falloc fs) (Sig.info s′) (arg s′ fs 0 ws) ≡ true
              → HaltOut E m (opRun s′ ws K m)
    halt-core s′ ws m K fs A ke h0 ev fl gt = record
      { h-log = trans (cong (λ q → LocState.ev-log (Mem.loc (proj₂ q))) (Armed.a-run A K))
                      (trans (cong (λ z → LocState.ev-log (Mem.loc z)) ke) (cong₂ _++_ (Armed.a-log A) ev))
      ; h-hlt = trans (cong (λ q → LocState.halted (Mem.loc (proj₂ q))) (Armed.a-run A K))
                      (trans (cong (λ z → LocState.halted (Mem.loc z)) ke) (or-true _ h0))
      ; h-end = trans (cong (λ q → ending (Mem.loc (proj₂ q))) (Armed.a-run A K))
                      (trans (cong (λ z → ending (Mem.loc z)) ke)
                             (trans (cong₂ (λ a g → LocState.left (arg s′ fs 0 ws) , (a ∨ (not g ∨ LocState.faulted (arg s′ fs 0 ws)))) fl gt)
                                    (Armed.a-end A))) }

    in-mem : true ≡ false → Data.Empty.⊥
    in-mem ()

  private
    haltN : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {E} ws m K
             → LocState.halted (Mem.loc m) ≡ false
             → needOp (opSig s nothing) (length ws) K ≤ AllocState.frame-slots (Mem.alloc m)
             → VW (LocState.heapMem (Mem.loc m)) x ws
             → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s nothing x E fs)
             → HaltOut E m (opRun (opSig s nothing) ws K m)
    haltJ : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {E} ws m K
             → LocState.halted (Mem.loc m) ≡ false
             → needOp (opSig s (just o)) (length ws) K ≤ AllocState.frame-slots (Mem.alloc m)
             → VW (LocState.heapMem (Mem.loc m)) x ws
             → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s (just o) x E fs)
             → HaltOut E m (opRun (opSig s (just o)) ws K m)
    haltN (sig (mk-info' nm c bA (ST.b-var {i = ()} _)))
    haltN s@(sig (mk-info' nm c bA ST.b-Int)) ws m K hm nd vx C =
      halt-core s ws m K _ (Armed-at s ws m K hm nd vx) refl (proj₁ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C)) (proj₁ (proj₂ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C))) (proj₂ (proj₂ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C))) (cong (λ g → g ∧ true) (Armed.a-range (Armed-at s ws m K hm nd vx)))
    haltN s@(sig (mk-info' nm c bA ST.b-Float)) ws m K hm nd vx C =
      halt-core s ws m K _ (Armed-at s ws m K hm nd vx) refl (proj₁ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C)) (proj₁ (proj₂ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C))) (proj₂ (proj₂ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C))) (cong (λ g → g ∧ true) (Armed.a-range (Armed-at s ws m K hm nd vx)))
    haltN s@(sig (mk-info' nm c bA ST.b-Unit)) ws m K hm nd vx C =
      halt-core s ws m K _ (Armed-at s ws m K hm nd vx) refl (proj₁ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C)) (proj₁ (proj₂ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C))) (proj₂ (proj₂ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C))) (cong (λ g → g ∧ true) (Armed.a-range (Armed-at s ws m K hm nd vx)))
    haltN s@(sig (mk-info' nm c bA ST.b-Void)) ws m K hm nd vx C =
      halt-core s ws m K _ (Armed-at s ws m K hm nd vx) refl (proj₁ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C)) (proj₁ (proj₂ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C))) (proj₂ (proj₂ (R-at s nothing ws m (Armed-at s ws m K hm nd vx) vx C))) (cong (λ g → g ∧ true) (Armed.a-range (Armed-at s ws m K hm nd vx)))
    haltN s@(sig (mk-info' nm c bA (ST.b-* _ _))) ws m K hm nd vx C =
      Data.Empty.⊥-elim (in-mem (proj₁ (C (fsOf (bufIn 0 ws m)) (Armed.a-log (Armed-at s ws m K hm nd vx)))))
    haltN s@(sig (mk-info' nm c bA (ST.b-+ _ _))) ws m K hm nd vx C =
      Data.Empty.⊥-elim (in-mem (proj₁ (C (fsOf (bufIn 0 ws m)) (Armed.a-log (Armed-at s ws m K hm nd vx)))))
    haltJ s@(sig (mk-info' nm c (ST.b-* ST.b-Int ST.b-Int) bB)) o@(int-c op) ws m K hm nd vx C =
      halt-core (opSig s (just o)) ws m K _ (Armed-at (opSig s (just o)) ws m K hm nd vx) refl (proj₁ (R-at s (just o) ws m (Armed-at (opSig s (just o)) ws m K hm nd vx) vx C)) (proj₁ (proj₂ (R-at s (just o) ws m (Armed-at (opSig s (just o)) ws m K hm nd vx) vx C))) (proj₂ (proj₂ (R-at s (just o) ws m (Armed-at (opSig s (just o)) ws m K hm nd vx) vx C))) (cong (λ g → g ∧ true) (Armed.a-range (Armed-at (opSig s (just o)) ws m K hm nd vx)))
    haltJ s@(sig (mk-info' nm c (ST.b-* ST.b-Float ST.b-Float) bB)) o@(flt-c op) ws m K hm nd vx C =
      halt-core (opSig s (just o)) ws m K _ (Armed-at (opSig s (just o)) ws m K hm nd vx) refl (proj₁ (R-at s (just o) ws m (Armed-at (opSig s (just o)) ws m K hm nd vx) vx C)) (proj₁ (proj₂ (R-at s (just o) ws m (Armed-at (opSig s (just o)) ws m K hm nd vx) vx C))) (proj₂ (proj₂ (R-at s (just o) ws m (Armed-at (opSig s (just o)) ws m K hm nd vx) vx C))) (cong (λ g → g ∧ true) (Armed.a-range (Armed-at (opSig s (just o)) ws m K hm nd vx)))

  -- ★★ A HALTING OP ON THE MACHINE: by the contract at the machine's history, the machine halts, its events logged
  halt-run : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) {x : MV ⌜ sdom s ⌝} {E} ws m K
           → LocState.halted (Mem.loc m) ≡ false
           → needOp (opSig s mo) (length ws) K ≤ AllocState.frame-slots (Mem.alloc m)
           → VW (LocState.heapMem (Mem.loc m)) x ws
           → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s mo x E fs)
           → HaltOut E m (opRun (opSig s mo) ws K m)
  halt-run s nothing  = haltN s
  halt-run s (just o) = haltJ s o


  private
    -- the contract's halt at an armed buffer is no word SigOp's
    halt-word : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) {x : MV ⌜ sdom s ⌝} {E} ws m
              → Armed (opSig s mo) ws m (fsOf (bufIn 0 ws m))
              → (vx : VW (LocState.heapMem (Mem.loc m)) x ws)
              → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s mo x E fs)
              → pureW (opSig s mo) ≡ true → Data.Empty.⊥
    halt-word s mo ws m A vx C q =
      t≢f (trans (sym (proj₁ R))
            (trans (cong (λ e → AbstractExec.exec-sigop-halts-of {FS} e si st) pe)
              (trans (cong (λ e → AbstractExec.exec-sigop-faults-of {FS} e si st) (sym pe)) (proj₂ (proj₂ R)))))
      where
        si = Sig.info (opSig s mo)
        st = arg s (fsOf (bufIn 0 ws m)) 0 ws
        R  = R-at s mo ws m A vx C
        pe : effect si ≡ Pure
        pe = pure-ef (effect si) (∧ˡ (pureS (effect si)) q)
        t≢f : true ≡ false → Data.Empty.⊥
        t≢f ()

    halt-wordless : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) {x : MV ⌜ sdom s ⌝} {E} ws m K
                  → LocState.halted (Mem.loc m) ≡ false → needOp (opSig s mo) (length ws) K ≤ AllocState.frame-slots (Mem.alloc m)
                  → (vx : VW (LocState.heapMem (Mem.loc m)) x ws)
                  → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s mo x E fs)
                  → Armed (opSig s mo) ws m (fsOf (bufIn 0 ws m))
                  → HaltOut E m (vopRun (opSig s mo) ws K m)
    halt-wordless s mo {x} {E} ws m K hm nd vx C A = go (pureW (opSig s mo)) refl
      where
        go : ∀ b → pureW (opSig s mo) ≡ b → HaltOut E m (if b then wordRun (opSig s mo) ws m else opRun (opSig s mo) ws K m)
        go false _ = halt-run s mo ws m K hm nd vx C
        go true  q = Data.Empty.⊥-elim (halt-word s mo ws m A vx C q)


  -- ★ (D816) …at the VCode step: a halting SigOp is no word SigOp (a pure one halts only where it faults,
  -- `exec-sigop-halts-of Pure`, and the contract's halt is no fault)
  halt-runV : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) {x : MV ⌜ sdom s ⌝} {E} ws m K
            → LocState.halted (Mem.loc m) ≡ false → needOp (opSig s mo) (length ws) K ≤ AllocState.frame-slots (Mem.alloc m)
            → VW (LocState.heapMem (Mem.loc m)) x ws
            → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s mo x E fs)
            → HaltOut E m (vopRun (opSig s mo) ws K m)
  halt-runV s nothing  {x} {E} ws m K hm nd vx C = halt-wordless s nothing ws m K hm nd vx C (Armed-at s ws m K hm nd vx)
  halt-runV s@(sig (mk-info' nm c (ST.b-* ST.b-Int ST.b-Int) bB)) (just o@(int-c op)) ws m K hm nd vx C =
    halt-wordless s (just o) ws m K hm nd vx C (Armed-at (opSig s (just o)) ws m K hm nd vx)
  halt-runV s@(sig (mk-info' nm c (ST.b-* ST.b-Float ST.b-Float) bB)) (just o@(flt-c op)) ws m K hm nd vx C =
    halt-wordless s (just o) ws m K hm nd vx C (Armed-at (opSig s (just o)) ws m K hm nd vx)

  -- ★ (route 1) …with no frame: the contract's halt at a ghost memory holding the buffer
  private
    notW-at : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) {x : MV ⌜ sdom s ⌝} {E} ws m K
            → LocState.halted (Mem.loc m) ≡ false
            → (vx : VW (LocState.heapMem (Mem.loc m)) x ws)
            → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s mo x E fs)
            → (∀ n → LocState.halted (Mem.loc n) ≡ false → needOp (opSig s mo) (length ws) K ≤ AllocState.frame-slots (Mem.alloc n)
                   → VW (LocState.heapMem (Mem.loc n)) x ws → Armed (opSig s mo) ws n (fsOf (bufIn 0 ws n)))
            → pureW (opSig s mo) ≡ false
    notW-at s mo {x} {E} ws m K hm vx C arm = go (pureW (opSig s mo)) refl
      where
        m′ : Mem
        m′ = record m { alloc = record (Mem.alloc m) { frame-slots = needOp (opSig s mo) (length ws) K } }
        go : ∀ b → pureW (opSig s mo) ≡ b → b ≡ false
        go false _ = refl
        go true  q = Data.Empty.⊥-elim (halt-word s mo {x} {E} ws m′ (arm m′ hm Data.Nat.Properties.≤-refl vx) vx C q)

  halt-notW : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) {x : MV ⌜ sdom s ⌝} {E} ws m (K : ℕ)
            → LocState.halted (Mem.loc m) ≡ false
            → VW (LocState.heapMem (Mem.loc m)) x ws
            → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → HaltC s mo x E fs)
            → pureW (opSig s mo) ≡ false
  halt-notW s nothing {x} {E} ws m K hm vx C = notW-at s nothing {x} {E} ws m K hm vx C (λ n h nd v → Armed-at s ws n K h nd v)
  halt-notW s@(sig (mk-info' nm c (ST.b-* ST.b-Int ST.b-Int) bB)) (just o@(int-c op)) {x} {E} ws m K hm vx C =
    notW-at s (just o) {x} {E} ws m K hm vx C (λ n h nd v → Armed-at (opSig s (just o)) ws n K h nd v)
  halt-notW s@(sig (mk-info' nm c (ST.b-* ST.b-Float ST.b-Float) bB)) (just o@(flt-c op)) {x} {E} ws m K hm vx C =
    notW-at s (just o) {x} {E} ws m K hm vx C (λ n h nd v → Armed-at (opSig s (just o)) ws n K h nd v)

