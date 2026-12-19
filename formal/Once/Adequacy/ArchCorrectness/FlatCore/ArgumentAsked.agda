-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ArgumentAsked (plan 0.111 S4 (c))
--
-- AT AN EXTERNAL CALL THE ARGUMENT IS WHERE THE CONTRACT ASKS
-- (`Spec.ABI.Call.Asks.argument`): the value the abstract machine decodes
-- from `Input1` is the one the convention's argument register holds, or
-- points at. From the correspondence, on any target whose `Input1` role is
-- the convention's argument register.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Bool.Base using (Bool; true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Machine.SMCore
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention; module Call)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; module RegRoles)

module Once.Adequacy.ArchCorrectness.FlatCore.ArgumentAsked
  (FS : FrameSemantics)
  {Reg P : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) (roles : RegRoles P) (xreg : Machine.State M → P → ℕ)
  ⦃ slot-size-nz : NonZero (Convention.word-bytes κ) ⦄
  (word-eq : frame-word FS ≡ Convention.word-bytes κ)
  (xhalted : Machine.State M → Bool)
  (heap-base : ℕ)
  where

open import Data.Nat.Base using (_+_; _*_)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; subst)
open import Once.Type using (fits-int; fits-float)
open import Once.Spec.Type using (Type; Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
import Once.Spec.Signature as S
open import Once.Spec.ABI.Layout using (l-unit; l-int; l-float)
open import Once.IR.Semantics.Event using (baseOf; valOf)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (offsetHL)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (floc; falloc)
open LocState using (regs)
open AbstractExec {FS} using (decode-at; arg-words; tsize; readTyped)
open ExecFinal {FS} using (range-ok; live-frames)
open Machine M using (State; reg)
open Convention κ using (word-bytes; arg)
open Call M κ tn using (F; WordsAt; []; _∷_; At; at-none; at-reg; at-mem; _⊩ᵃ_∋_)
open RegRoles roles using (in1-reg)
open import Once.Adequacy.CPU.Observed M κ using (ty; argument)

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
private
  module C = FC FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base
    using (HeapView; module HeapView; FlatCorr; module FlatCorr; enc-sv; haddr-offset; range-win; stack-arg-read; RegsOff)
open C using (HeapView; FlatCorr; enc-sv)
open C.HeapView using (haddr)

module _ {hv : HeapView} {fs : FlatState} {s s₁ : State} (corr : FlatCorr hv fs s)
         -- the SigOp's gate checked `Input1`'s bit (`gate-io`)
         (io : reg-ok (regs (floc fs)) Input1 ≡ true)
         -- `s₁`: the machine at the call, past the move of the argument into its register
         (at : reg s₁ arg ≡ xreg s in1-reg) (mem : ∀ x → Machine.load M s₁ x ≡ Machine.load M s x)
         -- D818: no register points into the record (`FlatCorrespondence.regs-off`)
         (roff : C.RegsOff fs) where

  open import Once.Adequacy.ArchCorrectness.FlatCore.ArgumentEncoded FS M κ tn
    (enc-sv hv) (λ _ → refl) (λ _ → refl) (λ _ → refl)
    using (Encodes; encodes; LaidOut; laid-out; words-tsize; mem-read)

  private
    ls = floc fs
    in1 = readReg (regs ls) Input1

    holds : ∀ {sv} → in1 ≡ sv → reg s₁ arg ≡ enc-sv hv sv
    holds e = trans at (trans (C.FlatCorr.in1-eq corr io) (cong (enc-sv hv) e))

    -- the words an address in `Input1` points at: a heap block's cells…
    heap-words : ∀ hl n → in1 ≡ SV-Ptr (AtDynamic hl) → Encodes s₁ ls (AtDynamic hl) (reg s₁ arg) n
    heap-words hl n e = encodes λ i lt r →
      trans (mem _) (trans (cong (Machine.load M s) (trans (cong (_+ i * word-bytes) (holds e)) (sym (C.haddr-offset hv hl i))))
            (C.FlatCorr.heap-eq corr (offsetHL hl i) (roff Input1 hl e i) r))

    -- …a live frame's slots
    stack-words-at : ∀ f j n → in1 ≡ SV-Ptr (AtStack f j) → range-ok (live-frames (falloc fs)) n (SV-Ptr (AtStack f j)) ≡ true
                   → Encodes s₁ ls (AtStack f j) (reg s₁ arg) n
    stack-words-at f j n e g = encodes λ i lt r →
      trans (mem _) (trans (cong (λ a → Machine.load M s (a + i * word-bytes)) at)
            (proj₁ (C.stack-arg-read i f j _ corr io e (C.range-win (live-frames (falloc fs)) n f j i lt g) r)))

    pair-arg : ∀ {a b v} → LaidOut s₁ (reg s₁ arg) (a S.* b) v → s₁ ⊩ᵃ (a S.* b) ∋ v
    pair-arg (ws , p , w) = ws , p , at-mem refl w

    sum-arg : ∀ {a b v} → LaidOut s₁ (reg s₁ arg) (a S.+ b) v → s₁ ⊩ᵃ (a S.+ b) ∋ v
    sum-arg (ws , p , w) = ws , p , at-mem refl w

    decoded : ∀ {A} (bt : Base ∅ₖ A) sv → in1 ≡ sv → range-ok (live-frames (falloc fs)) (arg-words bt) sv ≡ true
            → ∀ {v} → decode-at bt sv ls ≡ just v → s₁ ⊩ᵃ baseOf A bt ∋ valOf F A bt v
    decoded (b-var {i = ()} _)
    decoded b-Unit  sv e g d = [] , l-unit , at-none
    decoded b-Int   (SV-Lit fits-int v)   e g refl = just v ∷ [] , l-int , at-reg (holds e)
    decoded b-Float (SV-Lit fits-float v) e g refl = just v ∷ [] , l-float refl , at-reg (holds e)
    decoded (b-* a b) (SV-Ptr (AtDynamic hl)) e g d = pair-arg (laid-out (b-* a b) (AtDynamic hl) (heap-words hl _ e) d)
    decoded (b-* a b) (SV-Ptr (AtStack f j))  e g d = pair-arg (laid-out (b-* a b) (AtStack f j) (stack-words-at f j _ e g) d)
    decoded (b-+ a b) (SV-Ptr (AtDynamic hl)) e g d = sum-arg (laid-out (b-+ a b) (AtDynamic hl) (heap-words hl _ e) d)
    decoded (b-+ a b) (SV-Ptr (AtStack f j))  e g d = sum-arg (laid-out (b-+ a b) (AtStack f j) (stack-words-at f j _ e g) d)

  -- the decoded argument is asked at
  argument-asked : ∀ {A} (bt : Base ∅ₖ A) {v} → range-ok (live-frames (falloc fs)) (arg-words bt) in1 ≡ true
                 → decode-at bt in1 ls ≡ just v → s₁ ⊩ᵃ baseOf A bt ∋ valOf F A bt v
  argument-asked bt g d = decoded bt in1 refl g d

  private
    here-read : ∀ a (bt : Base ∅ₖ (ty a)) sv → in1 ≡ sv → range-ok (live-frames (falloc fs)) (arg-words bt) sv ≡ true
              → ∀ {v} → decode-at bt sv ls ≡ just v → argument a s₁ ≡ just v
    here-read S.unit  b-Unit  sv e g refl = refl
    here-read S.int   b-Int   (SV-Lit fits-int v)   e g refl = cong just (holds e)
    here-read S.float b-Float (SV-Lit fits-float v) e g refl = cong just (holds e)
    here-read (a S.* b) (b-* _ _) (SV-Ptr (AtDynamic hl)) e g d = mem-read (a S.* b) (AtDynamic hl) (heap-words hl _ e) d
    here-read (a S.* b) (b-* _ _) (SV-Ptr (AtStack f j))  e g d = mem-read (a S.* b) (AtStack f j) (stack-words-at f j _ e g) d
    here-read (a S.+ b) (b-+ _ _) (SV-Ptr (AtDynamic hl)) e g d = mem-read (a S.+ b) (AtDynamic hl) (heap-words hl _ e) d
    here-read (a S.+ b) (b-+ _ _) (SV-Ptr (AtStack f j))  e g d = mem-read (a S.+ b) (AtStack f j) (stack-words-at f j _ e g) d

  -- …and the machine reads it there (`CPU.Observed.argument`)
  argument-read : ∀ a (bt : Base ∅ₖ (ty a)) {v} → range-ok (live-frames (falloc fs)) (arg-words bt) in1 ≡ true
                → decode-at bt in1 ls ≡ just v → argument a s₁ ≡ just v
  argument-read a bt g d = here-read a bt in1 refl g d
