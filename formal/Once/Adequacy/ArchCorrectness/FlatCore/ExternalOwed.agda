-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalOwed (plan 0.111 S4 (c))
--
-- WHAT THE JOINT READS (`ExternalJoint.Owed`), from the two halves of an
-- external call: the caller's (`ExternalCaller`: the run, and the machine's
-- state at the call) and the declaration's (`Meant`: the callee reached is the
-- one declared, and the abstract machine's answer is the one it is declared to
-- give). What is left for the targets is how their call moves the machine.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; NonZero; suc; _≤_)
open import Data.Bool using (Bool; true)
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (Label)
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention; module Call)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; module RegRoles; role-out; role-in1)

open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (yes)
open import Once.CCC.Codegen.StackDepth using (sigop-need)

import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalOwed
  (o : CanonicalName)
  (FS : FrameSemantics)
  {Reg P : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) (roles : RegRoles P) (xreg : Machine.State M → P → ℕ)
  ⦃ slot-size-nz : NonZero (Convention.word-bytes κ) ⦄
  (word-eq : frame-word FS ≡ Convention.word-bytes κ)
  (xhalted : Machine.State M → Bool)
  (heap-base : ℕ)
  (link-claim : Machine.State M → ℕ → ℕ → Set)
  (xpc : Machine.State M → ℕ)
  (Program : Set)
  (compile-trace : AbstractTrace → Program)
  (find-label : Program → Label → Maybe ℕ)
  (blk-off : AbstractTrace → ℕ → ℕ)
  (blk-len : AbstractInstr → ℕ)
  (exec : ℕ → Program → Machine.State M → Maybe (Machine.State M))
  (modulus : ℕ)
  (out-is  : ∀ s → xreg s (RegRoles.out-reg roles) ≡ Machine.reg M s (Convention.ret κ))
  (sp-is   : ∀ s → xreg s (RegRoles.sp-reg roles) ≡ Machine.reg M s (Convention.sp κ))
  (saved   : Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove.Saved M κ roles xreg (FrameSemantics.fs-sclob FS))
  (align   : suc (FrameSemantics.frame-align FS) ≡ Convention.sp-align-words κ)
  (limit   : ℕ)
  (owned   : ∀ {a} → a ≤ limit → Machine.Owned M a)
  (below   : ∀ f → FrameSemantics.frame-base FS f ≤ limit)
  where

open import Data.Bool.Base using (false; true)
import Data.Bool
open import Data.Nat.Base using (_+_; _*_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just; nothing)
import Data.Maybe.Relation.Unary.All as MA
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Type using (Type; Base; ∅ₖ)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; EffectShape; Pure; Emits; Halts; Answers; External)
open SigOpInfo using (sem; baseA)
import Once.Spec.Signature as S
open S using (BTy; ⟦_⟧ᵇ; NotEmpty; notEmpty?)
open import Once.Spec.ABI using (place; by-ref; in-reg)
open import Once.Spec.ABI.Layout using (Layout; Written)
open import Once.Spec.Boundary using (readAt)
open import Once.IR.Semantics.Event using (baseOf; valOf)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; fetch; module FlatState; flat-exec-instr)
open FlatState using (floc; fpc; falloc)
open LocState using (regs)
open AbstractExec {FS} using (exec-sigop-output; exec-sigop-output-of; exec-sigop-halts; sigop-answer; sigop-store-id; decode-at; sigop-gate; arg-words)
open ExecFinal {FS} using (range-ok; live-frames)
open import Once.Adequacy.CPU.Observed M κ using (argument)
open Machine M using (State; reg)
open Convention κ using (word-bytes; dst; preserved)
open Call M κ tn using (F; Asks; Post; Callee; _⊩ᵃ_∋_; _∈ʷ_)
open RegRoles roles using (reg-of)
open import Once.Adequacy.CPU.Callees using (called)

open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMeant FS M κ tn using (Meant; module Meant)
open import Once.Adequacy.SpecInterp using (fromB)
open import Once.Spec.Float.Encoding using (encode)
open import Once.Spec.Float.Value using (fitV)
open import Once.Metatheory.Float.Range using (fitV-idem)
open import Once.Type using (fits-int; fits-float)
open import Once.Spec.ABI.Layout using (l-int; l-float)
open import Data.Sum.Base using (inj₁; inj₂)
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalJoint as EJ
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalCaller as EX
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalCall as EC
import Once.Adequacy.ArchCorrectness.FlatCore.ArgumentAsked as AA
import Once.Adequacy.ArchCorrectness.FlatCore.AnswerEncoded as AE
import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence as CC
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RL
private
  module CFC = FC FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base
    using (HeapView; module HeapView; enc-sv; regs-off)
  module CCC = CC o FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base link-claim
                 xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (CompiledCorr; module CompiledCorr)
  module E = EC o FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base link-claim
               xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (external-returned)
  module J = EJ o FS M κ tn roles xreg word-eq xhalted heap-base link-claim xpc Program compile-trace find-label blk-off blk-len exec modulus out-is
    using (Owed; joint)
  module X = EX o FS M κ tn roles xreg word-eq xhalted heap-base sp-is saved align limit owned below
    using (module Caller)
  module AAo = AA FS M κ tn roles xreg word-eq xhalted heap-base using (argument-asked; argument-read)
  module RLo = RL o FS word-bytes word-eq using (RunLow; sigop-gated; sigop-decodes; run-ptr-bounds)
open CFC using (HeapView; enc-sv)
open CCC using (CompiledCorr)
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove M κ roles xreg using (Moved; module Moved)

ty : BTy → Type
ty = S.⌜_⌝ {0}

-- THE TARGET: how its call moves the machine
record Steps (prog : AbstractTrace) (pc : ℕ) (s₁ : State) (halt : State → State) : Set where
  field
    next     : ∀ {s′} → Machine.Resumes M s₁ s′ → (xpc s′ ≡ blk-off prog (suc pc)) × (xhalted s′ ≡ false)
    halt-reg : ∀ r → reg (halt s₁) r ≡ reg s₁ r
    halt-mem : ∀ a → Machine.load M (halt s₁) a ≡ Machine.load M s₁ a
    halt-pc  : xpc (halt s₁) ≡ blk-off prog (suc pc)
    halt-set : xhalted (halt s₁) ≡ true

private
  -- an answer in memory is at the address `Output` has: the SigOp leaves it there
  output-kept : ∀ {X} b (si : SigOpInfo X (ty b)) ls → place b ≡ by-ref → exec-sigop-output si ls ≡ readReg (regs ls) Output
  output-kept S.unit    si ls ()
  output-kept S.void    si ls ()
  output-kept S.int     si ls ()
  output-kept S.float   si ls ()
  output-kept (a S.* b) si ls _ = go (effect si)
    where go : ∀ e → exec-sigop-output-of e si ls ≡ readReg (regs ls) Output
          go Pure       = refl
          go Answers    = refl
          go (Emits ())
          go (Halts ())
  output-kept (a S.+ b) si ls _ = go (effect si)
    where go : ∀ e → exec-sigop-output-of e si ls ≡ readReg (regs ls) Output
          go Pure       = refl
          go Answers    = refl
          go (Emits ())
          go (Halts ())

-- THE EVENT'S ARGUMENT: in range, decoded, and held by the machine at the call
Held : ∀ {X b} → FlatState → State → SigOpInfo X (ty b) → Set
Held {X} fs s₁ si = (range-ok (live-frames (falloc fs)) (arg-words (baseA si)) (readReg (regs (floc fs)) Input1) ≡ true)
                  × (Σ ⟦ X ⟧ λ x → decode-at (baseA si) (readReg (regs (floc fs)) Input1) (floc fs) ≡ just x)
                  × (∀ a (bt : Base ∅ₖ (ty a)) {x} → range-ok (live-frames (falloc fs)) (arg-words bt) (readReg (regs (floc fs)) Input1) ≡ true
                     → decode-at bt (readReg (regs (floc fs)) Input1) (floc fs) ≡ just x → argument a s₁ ≡ just x)

module _ {hv : HeapView} {prog fs} {s s₁ : State} {X} {b : BTy} (si : SigOpInfo X (ty b)) {halt : State → State} {reached : Maybe Callee}
  (rl  : RLo.RunLow prog fs) (run : LocState.halted (floc fs) ≡ false) (ftq : fetch prog (fpc fs) ≡ just (instr-sigop si))
  (ext : External (sem si)) (cc : CompiledCorr hv prog fs s) (roomy : CFC.HeapView.hfront hv + sigop-need (FrameSemantics.fs-rooms FS) si * word-bytes ≤ xreg s (RegRoles.sp-reg roles))
  (mv : Moved b s s₁) (st : Steps prog (fpc fs) s₁ halt)
  (meant : ∀ x → decode-at (baseA si) (readReg (regs (floc fs)) Input1) (floc fs) ≡ just x → Meant (floc fs) s₁ b si reached x) where

  private
    module C = X.Caller {hv} {prog} {fs} {s} {s₁} {X} {b} si rl run ftq ext (CCC.CompiledCorr.dataCorr cc) roomy mv
      using (top; frames; no-link; in-ok; arg-range; handle; asks; kept; buffer-at)
    D = RLo.sigop-decodes prog fs si rl run ftq
    x = proj₁ D
    open Meant (meant x (proj₂ D))
    open Steps st

    module A = AE FS M κ tn (enc-sv hv) (λ _ → refl) (λ _ → refl) (λ _ → refl) using (stored)

    -- an interpretation's value, read at the target, is stored as it is
    stored-read : ∀ c (v : ⟦ c ⟧ᵇ) → fromB tn c (readAt tn c v) ≡ A.stored c (readAt tn c v)
    stored-read S.unit    v        = refl
    stored-read S.void    v        = refl
    stored-read S.int     v        = refl
    stored-read S.float   v        = cong (encode F) (fitV-idem F v)
    stored-read (c S.* d) (x , y)  = cong₂ _,_ (stored-read c x) (stored-read d y)
    stored-read (c S.+ d) (inj₁ x) = cong inj₁ (stored-read c x)
    stored-read (c S.+ d) (inj₂ y) = cong inj₂ (stored-read d y)

    -- a word's answer is its value's word
    word-of : ∀ c (v : ⟦ c ⟧ᵇ) (out : StoredValue FS) {w} → (∀ f → out ≡ SV-Lit f (fromB tn c (readAt tn c v)))
            → place c ≡ in-reg → Layout (Written F) c (readAt tn c v) (just w ∷ []) → w ≡ enc-sv hv out
    word-of S.unit    v out e ()
    word-of S.void    v out e ()
    word-of S.int     v out e _ l-int          = sym (cong (enc-sv hv) (e fits-int))
    word-of S.float   v out e _ (l-float refl) = trans (sym (stored-read S.float v)) (sym (cong (enc-sv hv) (e fits-float)))
    word-of (_ S.* _) v out e ()
    word-of (_ S.+ _) v out e ()

    gated : (exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs))) ≡ exec-sigop-halts si (floc fs)
    gated = trans (cong (λ g → exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not g) (RLo.sigop-gated prog fs si rl run ftq)) (or-false (exec-sigop-halts si (floc fs)))
      where or-false : ∀ q → (q Data.Bool.∨ false) ≡ q
            or-false true  = refl
            or-false false = refl

    false≢true : ¬ (false ≡ true)
    false≢true ()

  -- ★ what the joint reads
  owed : J.Owed {hv} prog fs s s₁ b si halt reached
  owed = record
    { v       = valOf F X (baseA si) x
    ; meaning = meaning
    ; callee  = callee
    ; found   = found
    ; tracked = tracked
    ; asks    = C.asks fits (AAo.argument-asked (CCC.CompiledCorr.dataCorr cc) C.in-ok (Moved.mo-arg mv) (Moved.mo-mem mv)
                   (CFC.regs-off (CCC.CompiledCorr.dataCorr cc) (RLo.run-ptr-bounds prog fs rl)) (baseA si) C.arg-range (proj₂ D))
    ; top     = C.top
    ; corr    = cc
    ; frames  = C.frames
    ; no-link = C.no-link
    ; kept    = C.kept fits
    ; next    = next
    ; goes    = λ p → trans gated (runs p)
    ; scalar  = λ p yp r l → word-of b (meaning p) (exec-sigop-output si (floc fs)) (scalar p yp) r l
    ; handle  = λ ref → trans (C.handle ref) (cong (enc-sv hv) (sym (output-kept b si (floc fs) ref)))
    ; buffer  = λ p yp ref e → let (f , j , a , l , d) = C.buffer-at ref e in
                  record { frame = f ; slot = j ; address = a ; live = l ; answer = trans (answer p yp ref) (cong just (stored-read b (meaning p))) ; dest = d }
    ; stops   = λ n → let (v , h) = halts n in
        E.external-returned prog fs s (halt s₁) si {top = C.top} ext
          (sigop-store-id si (floc fs) (cong (λ c → in-memory? (ty c)) v)) cc C.frames C.no-link
          (record { pv-role = λ ρ {re} no ni nc → let (r , m , e) = saved ρ re no ni nc in trans (e (halt s₁)) (trans (halt-reg r) (trans (Moved.mo-reg mv m) (sym (e s))))
                  ; pv-mem  = λ a _ _ → trans (halt-mem a) (Moved.mo-mem mv a) })
          (λ e → ⊥-elim (false≢true (trans (sym (cong (λ c → ans-word (ty c)) v)) e)))
          (trans halt-set (sym (trans gated h))) halt-pc }

  -- ★ the machine, after the external call
  external : MA.All (CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs)) (called halt reached s₁)
  external = J.joint ext owed

  -- ★ the event's argument is held
  held : Held fs s₁ si
  held = C.arg-range , D , λ a bt g d → AAo.argument-read (CCC.CompiledCorr.dataCorr cc) C.in-ok (Moved.mo-arg mv) (Moved.mo-mem mv)
                   (CFC.regs-off (CCC.CompiledCorr.dataCorr cc) (RLo.run-ptr-bounds prog fs rl)) a bt g d
