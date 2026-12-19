-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.SigOpFrame  (plan 0.123 α′ (e))
--
-- WHAT AN ARITH SIGOP'S RUN MUST DO, arch-free. The abstract step writes the
-- SigOp's result to `Output` and changes nothing else a correspondence reads
-- (`exec-abstract (instr-sigop si)`: alloc, memory, `Input1`, the frames and the
-- link all stand). The concrete run — the block's subroutine (D394) — may write
-- its result to the out register, and memory only inside its own frame
-- `[sp − W, sp)` below the stack pointer. With the room `hfront + W ≤ sp` the
-- room check guarantees (D393), that frame is above every live heap cell and
-- below every live frame, so the whole compiled correspondence carries over.
--
-- The arch owes `ArithRun` of its dispatch (its registers, its frame) and the
-- value (`ar-out`, the block's meaning); everything else is here, once.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Bool using (Bool)
import Data.Bool
import Data.List
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; Clob; above-block; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-hd)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (Label)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.SigOpFrame
  (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  ⦃ slot-size-nz : NonZero slot-size ⦄
  (word-eq : frame-word FS ≡ slot-size)
  (Reg : Set)
  (roles : RegRoles Reg)
  (State : Set)
  (rreg : State → Reg → ℕ)
  (memory : State → (ℕ → Maybe ℕ))
  (xhalted : State → Bool)
  (heap-base : ℕ)            -- D472: the allocator record's address
  (link-claim : State → ℕ → ℕ → Set)
  (xpc : State → ℕ)
  (Program : Set)
  (compile-trace : AbstractTrace → Program)
  (find-label : Program → Label → Maybe ℕ)
  (blk-off : AbstractTrace → ℕ → ℕ)
  (blk-len : AbstractInstr → ℕ)
  (exec : ℕ → Program → State → Maybe State)
  (modulus : ℕ)
  where

open import Data.Nat.Base using (suc; _+_; _∸_; _≤_; _<_)
open import Data.Nat.Properties using (≤-trans; <-≤-trans; m≤m+n; m+n≤o⇒m≤o∸n; ≤-reflexive)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; subst; cong)
open import Once.SigOp.Info using (SigOpInfo)
import Data.Bool.Properties
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; flat-exec-instr; fetch; module FlatState)
open FlatState using (flink; floc; fpc; falloc; fret)
open AbstractExec {FS} using (exec-sigop-output; exec-sigop-halts; decode-at; sigop-gate)
open AllocState using (current-frame; frame-slots; saved-frames)
open LocState using (regs; halted; heapMem; stackMem)
open FrameSemantics FS using (Frame; frame-base)
open RegRoles roles using (reg-of; sp-reg; out-reg; Realised)

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence as CC
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RL
open import Once.SigOp.Info using (effect; Pure; Internal; internal-pure)
open SigOpInfo using (baseA; sem)
open import Data.Bool using (false; true)
open import Data.Product.Base using (∃)
private
  module CFC = FC FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
    using (AddrMap; HeapView; Memory; RetAddrs; StackWindows; amap; enc-sv; frames-of; readMem; slots; windows-above; windows-lower; windows-reanchor; RecDef; rec-cell-addr; module FlatCorr; module HeapView)
  module CCC = CC o FS slot-size word-eq Reg roles State rreg memory xhalted heap-base link-claim
                 xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (CompiledCorr; module CompiledCorr)
open CFC using (HeapView; Memory; readMem; StackWindows; RetAddrs; frames-of; amap; enc-sv; slots
               ; windows-above; windows-reanchor; windows-lower)
open CFC.HeapView using (hfront; haddr; lo; dom-below; base-front; rec-dom)
open CCC using (CompiledCorr)
open CCC.CompiledCorr using (ret-eq; code-eq; dataCorr)

------------------------------------------------------------------------
-- The concrete run, as seen from the correspondence. `W` is the frame's size
-- in BYTES below the caller's stack pointer.
------------------------------------------------------------------------
-- Plan 0.166 step 5 B (D790): the run keeps every realised role but `Output` and the caller-saved block's
-- `Gp` (`RegRoles.Clob`), whose bits the SigOp clears (D788).
record ArithRun (s s′ : State) (W : ℕ) (v : ℕ) : Set where
  field
    ar-out  : rreg s′ out-reg ≡ v
    ar-role : ∀ ρ → {Realised ρ} → ¬ (ρ ≡ role-out) → ¬ Clob (FrameSemantics.fs-sclob FS) ρ
            → rreg s′ (reg-of ρ) ≡ rreg s (reg-of ρ)
    ar-mem  : ∀ a → (a < rreg s sp-reg ∸ W) ⊎ (rreg s sp-reg ≤ a)
            → readMem (memory s′) a ≡ readMem (memory s) a
    ar-halt : xhalted s′ ≡ xhalted s
open ArithRun

------------------------------------------------------------------------
-- The pending returns ride across a memory that agrees above the floor, when
-- no link is pending (`ret-agree-above` without its head premise, which the
-- `nothing` row never reads).
------------------------------------------------------------------------
private
  ret-keep : ∀ (xoff : ℕ → ℕ) {am : CFC.AddrMap} (mem mem′ : Memory)
               (LK LK′ : ℕ → ℕ → Set) (stk : StackMem FS)
               (fl : ℕ) (fr : List (Frame × ℕ)) (rs : List ℕ)
           → (∀ (a : ℕ) → fl ≤ a → readMem mem′ a ≡ readMem mem a)
           → StackWindows am mem stk fl fr
           → RetAddrs xoff mem LK nothing fr rs → RetAddrs xoff mem′ LK′ nothing fr rs
  ret-keep xoff mem mem′ LK LK′ stk fl fr             []       ag sw r = _
  ret-keep xoff mem mem′ LK LK′ stk fl []             (x ∷ rs) ag sw ()
  ret-keep xoff mem mem′ LK LK′ stk fl ((f , b) ∷ fr) (x ∷ rs) ag (bd , win , rest) (h , g , t) =
    trans (ag (frame-base f + slots b) up) h
    , g
    , ret-keep xoff mem mem′ LK LK′ stk (frame-base f + slots b) fr rs
        (λ a le → ag a (≤-trans up le)) rest t
    where up = ≤-trans bd (m≤m+n (frame-base f) (slots b))

------------------------------------------------------------------------
-- THE FRAME LEMMA.
------------------------------------------------------------------------
-- D451: the sigop's step at a memory `x` (its own store, or none)
private
  -- (`ob`: `Output`'s bit after, D769 — the machine register holds the answer either way)
  sigop-at : ∀ (fs : FlatState) {A B} (si : SigOpInfo A B) → LocState FS → Bool → FlatState
  sigop-at fs si x ob = record fs
    { floc   = record (floc fs)
        { regs     = record (writeReg (regs (floc fs)) Output (exec-sigop-output si (floc fs)))
                       { out-ok = ob ; gp-ok = sclob-ok {FS} (Registers.gp-ok (regs (floc fs))) }
        ; stackMem = stackMem x
        ; heapMem  = heapMem x
        ; halted   = exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs))
        ; faulted  = AbstractExec.exec-sigop-faults {FS} si (floc fs) Data.Bool.∨ (Data.Bool.not (sigop-gate (falloc fs) si (floc fs)) Data.Bool.∨ LocState.faulted (floc fs))
        ; ev-log   = LocState.ev-log (floc fs) Data.List.++ AbstractExec.sigop-events {FS} si (floc fs) }
    ; falloc = falloc fs
    ; fpc    = suc (fpc fs) }

sigop-arith-corr₀ : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State)
                     {A B} (si : SigOpInfo A B) {W v : ℕ} (ob : Bool)
                 → CompiledCorr hv prog fs s
                 → hfront hv + W ≤ rreg s sp-reg
                 → flink fs ≡ nothing
                 → ArithRun s s′ W v
                 → v ≡ enc-sv hv (exec-sigop-output si (floc fs))
                 → (exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs))) ≡ halted (floc fs)
                 → xpc s′ ≡ blk-off prog (suc (fpc fs))
                 → CompiledCorr hv prog (sigop-at fs si (floc fs) ob) s′
sigop-arith-corr₀ {hv} prog fs s s′ si {W} {v} ob cc rm lk ar val hl pc′ = record
  { dataCorr = record
      { in1-eq      = λ ok → trans (ar-role ar role-in1 (λ ()) (λ ())) (CFC.FlatCorr.in1-eq corr ok)
      -- a bit still set after the SigOp is above the block (`sclob-ok`), so the run kept its register
      ; gp-eq       = λ i re ok → trans (ar-role ar (role-gp i) {re} (λ ()) (above-block {FS} (Registers.gp-ok (regs (floc fs))) i ok))
                                        (CFC.FlatCorr.gp-eq corr i re (sclob-le {FS} (Registers.gp-ok (regs (floc fs))) i ok))
      ; out-eq      = λ _ → trans (ar-out ar) val
      ; clos-eq     = trans (ar-role ar role-clos (λ ()) (λ ())) (CFC.FlatCorr.clos-eq corr)
      ; halt-eq     = trans (ar-halt ar) (trans (CFC.FlatCorr.halt-eq corr) (sym hl))
      ; sp-eq       = trans (ar-role ar role-sp (λ ()) (λ ())) (CFC.FlatCorr.sp-eq corr)
      ; frontier-eq = trans (ar-role ar role-heap (λ ()) (λ ())) (CFC.FlatCorr.frontier-eq corr)
      ; dom-fresh   = CFC.FlatCorr.dom-fresh corr
      ; dom-written = CFC.FlatCorr.dom-written corr
      ; dom-sized   = CFC.FlatCorr.dom-sized corr
      ; heap-eq     = λ hl′ im d → trans (ar-mem ar (haddr hv hl′) (inj₁ (below hl′ d))) (CFC.FlatCorr.heap-eq corr hl′ im d)
      ; head-eq     = λ on e → trans (ar-role ar role-hd {on} (λ ()) (λ ())) (CFC.FlatCorr.head-eq corr on e)
      ; lo-le       = subst (lo hv ≤_) (sym (ar-role ar role-sp (λ ()) (λ ()))) (CFC.FlatCorr.lo-le corr)
      ; stack-eq    = stack′
      -- D488: the limit's word is below the block's frame, as the heap is
      ; lim-eq      = λ e → trans (ar-mem ar heap-base (inj₁ (<-≤-trans (base-front hv) (m+n≤o⇒m≤o∸n (hfront hv) rm))))
                                  (CFC.FlatCorr.lim-eq corr e)
      -- D769: a record word stored dead is a mapped cell's, below the frame too
      ; rdead-def   = λ k im e → rec-keep k (CFC.FlatCorr.rdead-def corr k im e)
      }
  ; pc-off  = pc′
  ; ret-eq  = subst (λ l → RetAddrs (blk-off prog) (memory s′) (link-claim s′) l
                               (frames-of (falloc fs)) (fret fs)) (sym lk)
                (ret-keep (blk-off prog) (memory s) (memory s′) (link-claim s) (link-claim s′)
                   (stackMem (floc fs)) sp (frames-of (falloc fs)) (fret fs) above sw-sp
                   (subst (λ l → RetAddrs (blk-off prog) (memory s) (link-claim s) l
                                   (frames-of (falloc fs)) (fret fs)) lk (ret-eq cc)))
  ; code-eq = code-eq cc
  }
  where
    corr = dataCorr cc
    sp   = rreg s sp-reg
    -- every live heap cell is below the block's frame
    below : ∀ hl′ {w} → heapMem (floc fs) hl′ ≡ just w → haddr hv hl′ < sp ∸ W
    below hl′ d = <-≤-trans (dom-below hv (CFC.FlatCorr.dom-written corr hl′ d))
                            (m+n≤o⇒m≤o∸n (hfront hv) rm)
    rec-keep : ∀ k → CFC.RecDef (memory s) k → CFC.RecDef (memory s′) k
    rec-keep k (rw , w , d) =
      rw , w , trans (ar-mem ar _ (inj₁ (subst (_< sp ∸ W) (CFC.rec-cell-addr hv k (rec-dom hv k rw))
                                            (<-≤-trans (dom-below hv (rec-dom hv k rw)) (m+n≤o⇒m≤o∸n (hfront hv) rm)))))
                 d
    above : ∀ a → sp ≤ a → readMem (memory s′) a ≡ readMem (memory s) a
    above a le = ar-mem ar a (inj₂ le)
    -- the windows, re-anchored at the stack pointer (the current frame's base)
    sw-sp : StackWindows (amap hv) (memory s) (stackMem (floc fs)) sp (frames-of (falloc fs))
    sw-sp = windows-reanchor (lo hv) sp (current-frame (falloc fs)) (frame-slots (falloc fs))
              (saved-frames (falloc fs)) (≤-reflexive (CFC.FlatCorr.sp-eq corr)) (CFC.FlatCorr.stack-eq corr)
    stack′ : StackWindows (amap hv) (memory s′) (stackMem (floc fs)) (lo hv) (frames-of (falloc fs))
    stack′ = windows-lower sp (lo hv) (frames-of (falloc fs)) (CFC.FlatCorr.lo-le corr)
               (windows-above (memory s) (memory s′) (stackMem (floc fs)) (stackMem (floc fs)) sp
                  (frames-of (falloc fs)) above (λ _ _ _ → refl) sw-sp)

------------------------------------------------------------------------
-- …at a compiler-owned SigOp of a run. What the frame lemma asks of the
-- abstract side, the run supplies: no link is pending there (it is not an
-- entry), and its Pure argument decoded (D392), so it does not halt.
------------------------------------------------------------------------
-- D451: a sigop whose answer is not in memory stores none (`sigop-store-id`);
-- D769: an internal one's registers are its write alone (`sigop-regs-int`)
sigop-arith-corr : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State)
                     {A B} (si : SigOpInfo A B) {W v : ℕ}
                 → Internal (sem si) → in-memory? B ≡ false
                 → CompiledCorr hv prog fs s
                 → hfront hv + W ≤ rreg s sp-reg
                 → flink fs ≡ nothing
                 → ArithRun s s′ W v
                 → v ≡ enc-sv hv (exec-sigop-output si (floc fs))
                 → (exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs))) ≡ halted (floc fs)
                 → xpc s′ ≡ blk-off prog (suc (fpc fs))
                 → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) s′
sigop-arith-corr {hv} prog fs s s′ {B = B} si int nm cc rm lk ar val hl pc′ =
  subst (λ R → CompiledCorr hv prog (sigop-on R) s′)
        (sym (sigop-regs-int si int b₀ (writeReg (regs (floc fs)) Output (exec-sigop-output si (floc fs)))))
    (subst (λ x → CompiledCorr hv prog (sigop-at fs si x (ans-word B Data.Bool.∨ b₀)) s′) (sym (AbstractExec.sigop-store-id {FS} si (floc fs) nm))
      (sigop-arith-corr₀ prog fs s s′ si (ans-word B Data.Bool.∨ b₀) cc rm lk ar val hl pc′))
  where
    b₀ = Registers.out-ok (regs (floc fs))
    sigop-on : Registers FS → FlatState
    sigop-on R = record (sigop-at fs si (AbstractExec.sigop-store {FS} si (floc fs)) true) { floc = record (floc (sigop-at fs si (AbstractExec.sigop-store {FS} si (floc fs)) true)) { regs = R } }

private
  module CRL = RL o FS slot-size word-eq
    using (RunLow; run-link-nothing; sigop-decodes; sigop-gated)

sigop-halts-pure : ∀ {A B} (si : SigOpInfo A B) (ls : LocState FS)
                 → effect si ≡ Pure
                 → ∃ (λ a → decode-at (baseA si) (readReg (regs ls) Input1) ls ≡ just a)
                 → exec-sigop-halts si ls ≡ false
sigop-halts-pure si ls pe (a , d) rewrite pe | d = refl

sigop-arith-step : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State)
                     {A B} (si : SigOpInfo A B) {W v : ℕ}
                 → CRL.RunLow prog fs → Internal (sem si) → in-memory? B ≡ false
                 → CompiledCorr hv prog fs s
                 → fetch prog (fpc fs) ≡ just (instr-sigop si)
                 → halted (floc fs) ≡ false
                 → hfront hv + W ≤ rreg s sp-reg
                 → ArithRun s s′ W v
                 → v ≡ enc-sv hv (exec-sigop-output si (floc fs))
                 → xpc s′ ≡ blk-off prog (suc (fpc fs))
                 → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) s′
sigop-arith-step prog fs s s′ si r int nm cc ftq h rm ar val pc′ =
  sigop-arith-corr prog fs s s′ si int nm cc rm
    (CRL.run-link-nothing prog fs r ftq (λ _ ()) (λ ℓ bb fe → clash (trans (sym ftq) fe)))
    ar val
    (trans (cong (λ g → exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not g) (CRL.sigop-gated prog fs si r h ftq))
    (trans (Data.Bool.Properties.∨-identityʳ _)
    (trans (sigop-halts-pure si (floc fs) (internal-pure int)
              (CRL.sigop-decodes prog fs si r h ftq))
           (sym h))))
    pc′
  where
    clash : ∀ {ℓ bb} → just (instr-sigop si) ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
    clash ()
