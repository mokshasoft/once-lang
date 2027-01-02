-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalJoint (plan 0.111 S4 (c))
--
-- ★ THE JOINT: an external call, run as its declaration's callee
-- (`CPU.Callees.call-by`), leaves the CPU where the abstract machine's step
-- leaves it. Proved from `Owed`, the record of exactly what it reads; each
-- arch's `external-sigop-call` is this, with `Owed` filled in.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; NonZero)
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
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; module RegRoles)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalJoint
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
  (out-is : ∀ s → xreg s (RegRoles.out-reg roles) ≡ Machine.reg M s (Convention.ret κ))
  where


open import Data.Nat.Base using (zero; suc; _+_; _*_; _<_; _≤_)
open import Data.Nat.Properties using (+-identityʳ; <-≤-trans; <-irrefl; m+n≡0⇒m≡0; m+n≡0⇒n≡0)
import Data.Bool
open import Data.Bool.Base using (false; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (just; nothing)
import Data.Maybe.Relation.Unary.All as MA
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (yes)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
open SigOpInfo using (sem)
import Once.Spec.Signature as S
open S using (BTy; ⟦_⟧ᵇ; NotEmpty; notEmpty?)
open import Once.Spec.Signature using (Event)
open import Once.Spec.ABI using (place; absent; by-ref; in-reg; inMemory)
open import Once.Spec.ABI.Layout using (Layout; Written; words; l-int; l-float)
open import Once.Spec.Boundary using (readAt)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; flat-exec-instr; module FlatState)
open FlatState using (flink; floc; fpc; falloc)
open LocState using (regs; halted)
open FrameSemantics FS using (Frame; frame-base)
open AbstractExec {FS} using (exec-sigop-output; exec-sigop-halts; sigop-gate; sigop-answer; sigop-store; sigop-store-at; sigop-store-id; writeTyped; tsize)
open ExecFinal {FS} using (in-window)
open Convention κ using (word-bytes; dst; ret)
open Machine M using (State; reg)
open Call M κ tn using (F; WordsAt; At; at-reg; at-mem; Asks; Post; answered; no-answer; ran-out; Outcome; returns; halts; exhausts; Callee; module Callee; _∈ʷ_; dst-window; _⨾_⊩ʳ_∋_)
module C = Call M κ tn using (Frame; module Frame)
open RegRoles roles using (out-reg)
open import Once.Adequacy.CPU.Callees using (called; left)

import Once.Adequacy.ArchCorrectness.FlatCore.ExternalAnswer as EA
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalCall as EC
import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence as CC
import Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds as FB
import Once.Adequacy.ArchCorrectness.FlatCore.AnswerEncoded as AE
private
  module CFC = FC FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base
    using (HeapView; module HeapView; enc-sv; frames-of)
  module CCC = CC o FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base link-claim
                 xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (CompiledCorr)
  module FBo = FB o FS word-bytes word-eq using (In)
  module E = EC o FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base link-claim
               xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (external-returned)
  module A = EA o FS M κ tn roles xreg word-eq xhalted heap-base link-claim xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (external-answered)
open CFC using (HeapView; enc-sv; frames-of)
open CFC.HeapView using (hfront)
open CCC using (CompiledCorr)
open FBo using (In)
open import Once.Adequacy.ArchCorrectness.FlatCore.PreservesCaller word-bytes P roles State xreg (Machine.load M) xhalted (FrameSemantics.fs-sclob FS)
  using (PreservesCaller; module PreservesCaller)

ty : BTy → _
ty = S.⌜_⌝ {0}

module _ {hv : HeapView} where
  open AE FS M κ tn (enc-sv hv) (λ _ → refl) (λ _ → refl) (λ _ → refl) using (stored; words-tsize)

  -- an answer of `suc last` words in memory: `Output` has its buffer's address, in a live frame, and the machine its value
  record Buffer (fs : FlatState) (s₁ : State) {X} (b : BTy) (si : SigOpInfo X (ty b)) (v : ⟦ b ⟧ᵇ) (last : ℕ) : Set where
    field
      frame   : Frame
      slot    : ℕ
      address : readReg (regs (floc fs)) Output ≡ SV-Ptr (AtStack frame slot)
      live    : in-window (frames-of (falloc fs)) frame (last + slot) ≡ true
      answer  : sigop-answer si (floc fs) ≡ just (stored b v)
      dest    : reg s₁ dst ≡ frame-base frame + slot * word-bytes

  -- ★ WHAT THE JOINT READS, at a SigOp `si` whose call the CPU makes at `s₁`
  -- (`s`, past the move of the answer's destination)
  record Owed (prog : AbstractTrace) (fs : FlatState) (s s₁ : State) {X} (b : BTy) (si : SigOpInfo X (ty b))
              (halt : State → State) (reached : Maybe Callee) : Set₁ where
    field
      -- the call: what it is asked at, and what it means
      {a}     : BTy
      v       : ⟦ a ⟧ᵇ
      meaning : NotEmpty b → ⟦ b ⟧ᵇ
      callee  : Callee
      -- …it reaches its declaration's code (the boundary, 4)
      found   : reached ≡ just callee
      -- …which behaves as declared (the Spec: `Conforms`) when asked
      tracked : Asks a b (Callee.stack callee) s₁ v → Post b (Callee.stack callee) s₁ meaning (Callee.run callee s₁)
      asks    : Asks a b (Callee.stack callee) s₁ v

      -- where the caller stands
      top     : Frame
      corr    : CompiledCorr hv prog fs s
      frames  : All (In (frame-base top)) (frames-of (falloc fs))
      no-link : flink fs ≡ nothing
      -- what the callee keeps, the caller keeps
      kept    : ∀ {s′} → C.Frame b (Callee.stack callee) s₁ s′ → PreservesCaller (hfront hv) (frame-base top) (λ x → x ∈ʷ dst-window b s₁) s s′
      next    : ∀ {s′} → Machine.Resumes M s₁ s′ → (xpc s′ ≡ blk-off prog (suc (fpc fs))) × (xhalted s′ ≡ false)

      -- what the abstract machine's step is, when an answer exists
      goes    : NotEmpty b → (exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs))) ≡ false
      -- …its answer, in the register
      scalar  : ∀ p {w} → notEmpty? b ≡ yes p → place b ≡ in-reg → Layout (Written F) b (readAt tn b (meaning p)) (just w ∷ []) → w ≡ enc-sv hv (exec-sigop-output si (floc fs))
      -- …its answer, in memory: the buffer
      handle  : place b ≡ by-ref → reg s₁ dst ≡ enc-sv hv (exec-sigop-output si (floc fs))
      buffer  : ∀ p {m} → notEmpty? b ≡ yes p → place b ≡ by-ref → tsize (ty b) ≡ suc m → Buffer fs s₁ b si (readAt tn b (meaning p)) m
      -- …and when none does
      stops   : ¬ NotEmpty b → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) (halt s₁)

  private
    -- an answer's kind: not passed, a word, or a block
    data Kind (b : BTy) : Set where
      none    : place b ≡ absent → in-memory? (ty b) ≡ false → ans-word (ty b) ≡ false → Kind b
      word    : place b ≡ in-reg → in-memory? (ty b) ≡ false → Kind b
      blocked : place b ≡ by-ref → in-memory? (ty b) ≡ true → Kind b

    kind : ∀ b → Kind b
    kind S.unit    = none refl refl refl
    kind S.void    = none refl refl refl
    kind S.int     = word refl refl
    kind S.float   = word refl refl
    kind (a S.* b) = blocked refl refl
    kind (a S.+ b) = blocked refl refl

    false≢true : ¬ (false ≡ true)
    false≢true ()

    -- an answer of no words is written nowhere
    write-none : ∀ b v loc s → tsize (ty b) ≡ 0 → writeTyped (ty b) v loc s ≡ s
    write-none S.unit    v loc s e = refl
    write-none S.void    v loc s e = refl
    write-none S.int     v loc s ()
    write-none S.float   v loc s ()
    write-none (a S.* b) (x , y) loc s e =
      trans (write-none b y _ _ (m+n≡0⇒n≡0 (tsize (ty a)) e)) (write-none a x loc s (m+n≡0⇒m≡0 (tsize (ty a)) e))
    write-none (a S.+ b) v loc s ()

    store-none : ∀ {X b} (si : SigOpInfo X (ty b)) s → tsize (ty b) ≡ 0 → sigop-store si s ≡ s
    store-none {b = b} si s e = go (in-memory? (ty b)) (sv-as-loc (readReg (regs s) Output)) (sigop-answer si s)
      where go : ∀ q l a → sigop-store-at {B = ty b} q l a s ≡ s
            go false _          _        = refl
            go true  nothing    _        = refl
            go true  (just loc) nothing  = refl
            go true  (just loc) (just v) = write-none b v loc s e

    -- fewer words written, as much kept
    keeps : ∀ {front top s s′} {D D′ : ℕ → Set} → (∀ {x} → D x → D′ x) → PreservesCaller front top D s s′ → PreservesCaller front top D′ s s′
    keeps sub pv = record
      { pv-role = PreservesCaller.pv-role pv
      ; pv-mem  = λ x c n → PreservesCaller.pv-mem pv x c (λ d → n (sub d)) }

  module _ {prog fs s s₁ X b} {si : SigOpInfo X (ty b)} {halt reached} (ext : External (sem si))
           (O : Owed prog fs s s₁ b si halt reached) where
    open Owed O
    private
      Done : State → Set
      Done = CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs)

      -- an answer not in memory: no word of the caller's is the callee's to write
      in-register : ∀ {s′} (p : NotEmpty b) → sigop-store si (floc fs) ≡ floc fs → inMemory (place b) (words b) ≡ 0
                  → (ans-word (ty b) ≡ true → xreg s′ out-reg ≡ enc-sv hv (exec-sigop-output si (floc fs)))
                  → C.Frame b (Callee.stack callee) s₁ s′ → Done s′
      in-register p unwritten z val fr =
        E.external-returned prog fs s _ si {top = top} ext unwritten corr frames no-link
          (keeps (λ { {x} (lo , hi) → <-irrefl refl (<-≤-trans (subst (x <_) (trans (cong (λ n → reg s₁ dst + n * word-bytes) z) (+-identityʳ (reg s₁ dst))) hi) lo) }) (kept fr))
          val (trans (proj₂ (next (C.Frame.resumes fr))) (sym (goes p))) (proj₁ (next (C.Frame.resumes fr)))

      -- an answer in memory, of `m` words
      in-block : ∀ {s′} (p : NotEmpty b) → notEmpty? b ≡ yes p → place b ≡ by-ref → in-memory? (ty b) ≡ true
               → s₁ ⨾ s′ ⊩ʳ b ∋ readAt tn b (meaning p) → C.Frame b (Callee.stack callee) s₁ s′ → Done s′
      in-block {s′} p yp ref mem (ws , lay , at) fr = by (tsize (ty b)) refl (subst (λ q → At s′ ret (reg s₁ dst) q ws) ref at)
        where
          by : ∀ m → tsize (ty b) ≡ m → At s′ ret (reg s₁ dst) by-ref ws → Done s′
          by zero    e (at-mem r w) =
            in-register p (store-none si (floc fs) e) (trans (cong (λ q → inMemory q (words b)) ref) (trans (words-tsize b) e))
              (λ _ → trans (trans (out-is s′) r) (handle ref)) fr
          by (suc m) e (at-mem r w) =
            A.external-answered prog fs s s′ si {top = top} frame slot m ext mem e corr frames no-link address live answer lay
              (subst (λ x → WordsAt s′ x ws) dest w)
              (keeps (λ { {x} (lo , hi) → subst (_≤ x) dest lo
                                        , subst (x <_) (cong₂ (λ z n → z + n * word-bytes) dest (trans (cong (λ q → inMemory q (words b)) ref) (trans (words-tsize b) e))) hi }) (kept fr))
              (λ _ → trans (trans (out-is s′) r) (handle ref)) (trans (proj₂ (next (C.Frame.resumes fr))) (sym (goes p))) (proj₁ (next (C.Frame.resumes fr)))
            where open Buffer (buffer p yp ref e)

      -- where the callee's answer leaves the machine
      back : ∀ {s′} (p : NotEmpty b) → notEmpty? b ≡ yes p → s₁ ⨾ s′ ⊩ʳ b ∋ readAt tn b (meaning p) → C.Frame b (Callee.stack callee) s₁ s′ → Done s′
      back {s′} p yp r@(ws , lay , at) fr = by (kind b)
        where
          by : Kind b → Done s′
          by (none a m w) = in-register p (sigop-store-id si (floc fs) m) (cong (λ q → inMemory q (words b)) a) (λ e → ⊥-elim (false≢true (trans (sym w) e))) fr
          by (word a m)   = in-register p (sigop-store-id si (floc fs) m) (cong (λ q → inMemory q (words b)) a)
                              (λ _ → trans (out-is s′) (held (subst (λ q → At s′ ret (reg s₁ dst) q ws) a at) lay)) fr
            where held : ∀ {cs} → At s′ ret (reg s₁ dst) in-reg cs → Layout (Written F) b (readAt tn b (meaning p)) cs → reg s′ ret ≡ enc-sv hv (exec-sigop-output si (floc fs))
                  held (at-reg e) l = trans e (scalar p yp a l)
          by (blocked a m) = in-block p yp a m r fr

      outcome : ∀ o → Post b (Callee.stack callee) s₁ meaning o → MA.All Done (left halt s₁ o)
      outcome _ (answered p yp r fr) = MA.just (back p yp r fr)
      outcome _ (no-answer n)     = MA.just (stops n)
      outcome _ ran-out           = MA.nothing

    -- ★ the machine, after the call
    joint : MA.All Done (called halt reached s₁)
    joint = subst (λ c → MA.All Done (called halt c s₁)) (sym found) (outcome (Callee.run callee s₁) (tracked asks))
