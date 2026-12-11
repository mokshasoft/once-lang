-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalCall (plan 0.111 S4 (c))
--
-- AN EXTERNAL CALL THAT RETURNED, arch-free. `PreservesCaller s s′` is what
-- Once's generated code needs of it (`FlatCore.PreservesCaller`): its role registers kept (all but the two
-- the call uses), and every word of its memory that it may read again — the
-- heap below the frontier, the stack from the stack pointer up to the loader's.
-- An arch has it from the contract (`Spec.ABI.Call.Frame`). With it, and the
-- answer in the out register, the compiled correspondence carries over.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Bool using (Bool)
import Data.Bool
import Data.List
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; role-sp; role-clos; role-heap; role-out; role-in1; role-gp)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (Label)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalCall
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
import Data.Nat.Base
import Data.Nat.Properties
open import Data.Nat.Base using (_*_; z≤n; zero)
open import Data.Nat.Properties using (≤-trans; <-≤-trans; ≤-<-trans; <-irrefl; <⇒≤; m≤m+n; ≤-reflexive; ≤-refl; +-monoʳ-≤; *-monoˡ-≤; *-distribʳ-+; +-identityʳ; +-cancelʳ-≡; +-comm)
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
import Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds as FB
open import Once.SigOp.Info using (External; SigOpSem; sigop-owner; ext-ffi; ext-calls; ext-emits; ext-halts)
open import Once.Spec.Type using (Type)
open SigOpInfo using (sem)
open Registers using (in1-ok)
open import Data.Bool using (false; true)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
private
  module CFC = FC FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
    using (AddrMap; HeapView; Memory; RetAddrs; StackWindows; amap; enc-sv; frames-of; readMem; slots; windows-lower; windows-reanchor; RecDef; rec-cell-addr; Slotted; slotted-+; module FlatCorr; module HeapView)
  module CCC = CC o FS slot-size word-eq Reg roles State rreg memory xhalted heap-base link-claim
                 xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (CompiledCorr; module CompiledCorr)
  module FBo = FB o FS slot-size word-eq using (In; FramesIn)
open CFC using (HeapView; Memory; readMem; StackWindows; RetAddrs; frames-of; amap; enc-sv; slots; Slotted; slotted-+
               ; windows-reanchor; windows-lower)
open CFC.HeapView using (hfront; haddr; lo; dom-below; base-front; front-pos; front-lo; rec-dom; rec-addr; dom-slotted)
open CCC using (CompiledCorr)
open CCC.CompiledCorr using (ret-eq; code-eq; dataCorr)
open FBo using (In; FramesIn)

open import Once.Adequacy.ArchCorrectness.FlatCore.PreservesCaller slot-size Reg roles State rreg memory xhalted
  using (PreservesCaller; module PreservesCaller; CallerWord)
open PreservesCaller

------------------------------------------------------------------------
-- The stack's words, kept
------------------------------------------------------------------------
module Kept {mem mem′ : Memory} (sp top : ℕ) (spos : 0 < sp)
            (ag : ∀ a → Slotted a → sp ≤ a → a ≤ top → readMem mem′ a ≡ readMem mem a) where

  -- a live frame is above 0, so it ends at or below the top
  ends : ∀ f b → In top (f , b) → sp ≤ frame-base f → frame-base f + slots b ≤ top
  ends f b (_ , inj₁ z) le = ⊥-elim (<-irrefl refl (<-≤-trans spos (subst (sp ≤_) z le)))
  ends f b (_ , inj₂ e) _ = e

  windows-kept : ∀ {am : CFC.AddrMap} (stk : StackMem FS) (fl : ℕ) (fr : List (Frame × ℕ)) → sp ≤ fl → All (In top) fr
               → StackWindows am mem stk fl fr → StackWindows am mem′ stk fl fr
  windows-kept stk fl []             le _        w                = _
  windows-kept stk fl ((f , b) ∷ fr) le (i ∷ is) (bd , win , rest) =
    bd
    , (λ k k<b v ev → trans (ag (frame-base f + k * slot-size) (slotted-+ k (proj₁ i)) (≤-trans at (m≤m+n (frame-base f) (k * slot-size)))
                               (≤-trans (+-monoʳ-≤ (frame-base f) (*-monoˡ-≤ slot-size (<⇒≤ k<b))) (ends f b i at)))
                            (win k k<b v ev))
    , windows-kept stk (frame-base f + slots b) fr (≤-trans at (m≤m+n (frame-base f) (slots b))) is rest
    where at = ≤-trans le bd

  rets-kept : ∀ (xoff : ℕ → ℕ) {am : CFC.AddrMap} (LK LK′ : ℕ → ℕ → Set) (stk : StackMem FS)
                (fl : ℕ) (fr : List (Frame × ℕ)) (rs : List ℕ) → sp ≤ fl → All (In top) fr
            → StackWindows am mem stk fl fr
            → RetAddrs xoff mem LK nothing fr rs → RetAddrs xoff mem′ LK′ nothing fr rs
  rets-kept xoff LK LK′ stk fl fr             []       le is sw r = _
  rets-kept xoff LK LK′ stk fl []             (x ∷ rs) le is sw ()
  rets-kept xoff LK LK′ stk fl ((f , b) ∷ fr) (x ∷ rs) le (i ∷ is) (bd , win , rest) (h , g , t) =
    trans (ag (frame-base f + slots b) (slotted-+ b (proj₁ i)) up (ends f b i at)) h
    , g
    , rets-kept xoff LK LK′ stk (frame-base f + slots b) fr rs up is rest t
    where at = ≤-trans le bd
          up = ≤-trans at (m≤m+n (frame-base f) (slots b))

------------------------------------------------------------------------
-- THE LEMMA, for an answer that is not in memory: the machine's registers
-- after the call are `R`, the write of the answer with `Input1` unreadable
-- and `Output` readable when the answer has a word.
------------------------------------------------------------------------
private
  after : FlatState → Registers FS → Bool → Bool → List _ → FlatState
  after fs R hb fb lg = record fs
    { floc = record (floc fs) { regs = R ; halted = hb ; faulted = fb ; ev-log = lg } ; fpc = suc (fpc fs) }

  ext-regs : Registers FS → StoredValue FS → Bool → Registers FS
  ext-regs r v ob = record (writeReg r Output v) { in1-ok = false ; out-ok = ob }

returned-corr : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State) (v : StoredValue FS) (ob hb fb : Bool) lg
                {top : Frame}
              → CompiledCorr hv prog fs s
              → All (In (frame-base top)) (frames-of (falloc fs))
              → flink fs ≡ nothing
              → PreservesCaller (hfront hv) (frame-base top) (λ _ → ⊥) s s′
              → (ob ≡ true → rreg s′ out-reg ≡ enc-sv hv v)
              → hb ≡ halted (floc fs)
              → xpc s′ ≡ blk-off prog (suc (fpc fs))
              → CompiledCorr hv prog (after fs (ext-regs (regs (floc fs)) v ob) hb fb lg) s′
returned-corr {hv} prog fs s s′ v ob hb fb lg {top} cc ins lk pv val hl pc′ = record
  { dataCorr = record
      { in1-eq      = λ ()
      ; gp-eq       = λ i re ok → trans (pv-role pv (role-gp i) {re} (λ ()) (λ ())) (CFC.FlatCorr.gp-eq corr i re ok)
      ; out-eq      = val
      ; clos-eq     = trans (pv-role pv role-clos (λ ()) (λ ())) (CFC.FlatCorr.clos-eq corr)
      ; halt-eq     = trans (pv-halt pv) (trans (CFC.FlatCorr.halt-eq corr) (sym hl))
      ; sp-eq       = trans spk (CFC.FlatCorr.sp-eq corr)
      ; frontier-eq = trans (pv-role pv role-heap (λ ()) (λ ())) (CFC.FlatCorr.frontier-eq corr)
      ; dom-fresh   = CFC.FlatCorr.dom-fresh corr
      ; dom-written = CFC.FlatCorr.dom-written corr
      ; dom-sized   = CFC.FlatCorr.dom-sized corr
      ; heap-eq     = λ hl′ d → trans (cell (dom-slotted hv (wr hl′ d)) (dom-below hv (wr hl′ d))) (CFC.FlatCorr.heap-eq corr hl′ d)
      ; lo-le       = subst (lo hv ≤_) (sym spk) (CFC.FlatCorr.lo-le corr)
      ; stack-eq    = windows-lower sp (lo hv) (frames-of (falloc fs)) (CFC.FlatCorr.lo-le corr)
                        (K.windows-kept (stackMem (floc fs)) sp (frames-of (falloc fs)) ≤-refl ins sw-sp)
      ; lim-eq      = λ e → trans (cell base-slotted (base-front hv)) (CFC.FlatCorr.lim-eq corr e)
      ; rdead-def   = λ k e → rec-keep k (CFC.FlatCorr.rdead-def corr k e)
      }
  ; pc-off  = pc′
  ; ret-eq  = subst (λ l → RetAddrs (blk-off prog) (memory s′) (link-claim s′) l (frames-of (falloc fs)) (fret fs)) (sym lk)
                (K.rets-kept (blk-off prog) (link-claim s) (link-claim s′) (stackMem (floc fs)) sp (frames-of (falloc fs)) (fret fs) ≤-refl ins sw-sp
                   (subst (λ l → RetAddrs (blk-off prog) (memory s) (link-claim s) l (frames-of (falloc fs)) (fret fs)) lk (ret-eq cc)))
  ; code-eq = code-eq cc
  }
  where
    corr = dataCorr cc
    sp   = rreg s sp-reg
    spk  = pv-role pv role-sp (λ ()) (λ ())
    wr : ∀ hl′ {w} → heapMem (floc fs) hl′ ≡ just w → _
    wr hl′ d = CFC.FlatCorr.dom-written corr hl′ d
    cell : ∀ {a} → Slotted a → a < hfront hv → readMem (memory s′) a ≡ readMem (memory s) a
    cell {a} sl lt = pv-mem pv a (sl , inj₁ lt) (λ ())
    -- the record's base: one word below its word 1, a mapped cell
    base-slotted : Slotted heap-base
    base-slotted = pred (subst Slotted (rec-addr hv) (dom-slotted hv (rec-dom hv 1 (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s z≤n)))))
      where
        pred : Slotted (heap-base + slot-size) → Slotted heap-base
        pred (zero , e)  = ⊥-elim (<-irrefl refl (<-≤-trans (Data.Nat.Base.>-nonZero⁻¹ slot-size)
                              (subst (slot-size ≤_) e (Data.Nat.Properties.m≤n+m slot-size heap-base))))
        pred (suc k , e) = k , +-cancelʳ-≡ slot-size heap-base (k * slot-size) (trans e (+-comm slot-size (k * slot-size)))
    rec-keep : ∀ k → CFC.RecDef (memory s) k → CFC.RecDef (memory s′) k
    rec-keep k (rw , w , d) =
      rw , w , trans (cell (subst Slotted (CFC.rec-cell-addr hv k (rec-dom hv k rw)) (dom-slotted hv (rec-dom hv k rw)))
                           (subst (_< hfront hv) (CFC.rec-cell-addr hv k (rec-dom hv k rw)) (dom-below hv (rec-dom hv k rw)))) d
    sw-sp : StackWindows (amap hv) (memory s) (stackMem (floc fs)) sp (frames-of (falloc fs))
    sw-sp = windows-reanchor (lo hv) sp (current-frame (falloc fs)) (frame-slots (falloc fs))
              (saved-frames (falloc fs)) (≤-reflexive (CFC.FlatCorr.sp-eq corr)) (CFC.FlatCorr.stack-eq corr)
    module K = Kept {memory s} {memory s′} sp (frame-base top)
                 (<-≤-trans (front-pos hv) (≤-trans (front-lo hv) (CFC.FlatCorr.lo-le corr)))
                 (λ a sl l u → pv-mem pv a (sl , inj₂ (l , u)) (λ ()))

-- an external SigOp's registers: its answer in `Output`, `Input1` unreadable
sigop-regs-ext : ∀ {A B : Type} (si : SigOpInfo A B) → External (sem si) → ∀ b₀ (r : Registers FS) (v : StoredValue FS)
               → sigop-regs si b₀ (writeReg r Output v) ≡ ext-regs r v (ans-word B)
sigop-regs-ext {B = B} si x b₀ r v = go (sem si) x
  where go : ∀ (c : SigOpSem _ B) → External c
           → record (writeReg r Output v) { in1-ok = bit-after (sigop-owner c) (in1-ok (writeReg r Output v)) false
                                          ; out-ok = bit-after (sigop-owner c) (ans-word B Data.Bool.∨ b₀) (ans-word B) } ≡ ext-regs r v (ans-word B)
        go _ ext-ffi   = refl
        go _ ext-calls = refl
        go _ ext-emits = refl
        go _ ext-halts = refl

-- AT THE SIGOP, its answer not in memory
external-returned : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State) {A B} (si : SigOpInfo A B) {top : Frame}
                  → External (sem si) → in-memory? B ≡ false
                  → CompiledCorr hv prog fs s
                  → All (In (frame-base top)) (frames-of (falloc fs))
                  → flink fs ≡ nothing
                  → PreservesCaller (hfront hv) (frame-base top) (λ _ → ⊥) s s′
                  → (ans-word B ≡ true → rreg s′ out-reg ≡ enc-sv hv (exec-sigop-output si (floc fs)))
                  → (exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs))) ≡ halted (floc fs)
                  → xpc s′ ≡ blk-off prog (suc (fpc fs))
                  → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) s′
external-returned {hv} prog fs s s′ {B = B} si {top} x nm cc ins lk pv val hl pc′ =
  subst (λ r → CompiledCorr hv prog (stepped r (AbstractExec.sigop-store {FS} si (floc fs))) s′)
        (sym (sigop-regs-ext si x (Registers.out-ok (regs (floc fs))) (regs (floc fs)) (exec-sigop-output si (floc fs))))
    (subst (λ m → CompiledCorr hv prog (stepped (ext-regs (regs (floc fs)) (exec-sigop-output si (floc fs)) (ans-word B)) m) s′)
           (sym (AbstractExec.sigop-store-id {FS} si (floc fs) nm))
      (returned-corr prog fs s s′ (exec-sigop-output si (floc fs)) (ans-word B) _ _ _ {top} cc ins lk pv val hl pc′))
  where
    stepped : Registers FS → LocState FS → FlatState
    stepped r m = record fs
      { floc = record (floc fs)
          { regs = r ; stackMem = stackMem m ; heapMem = heapMem m
          ; halted = exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs))
          ; faulted = AbstractExec.exec-sigop-faults {FS} si (floc fs) Data.Bool.∨ (Data.Bool.not (sigop-gate (falloc fs) si (floc fs)) Data.Bool.∨ LocState.faulted (floc fs))
          ; ev-log = LocState.ev-log (floc fs) Data.List.++ AbstractExec.sigop-events {FS} si (floc fs) }
      ; fpc = suc (fpc fs) }
