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
  {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) (roles : RegRoles Reg)
  ⦃ slot-size-nz : NonZero (Convention.word-bytes κ) ⦄
  (word-eq : frame-word FS ≡ Convention.word-bytes κ)
  (xhalted : Machine.State M → Bool)
  (heap-base : ℕ)
  (arg-is : RegRoles.in1-reg roles ≡ Convention.arg κ)
  where

open import Data.Nat.Base using (zero; suc; _+_; _*_)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; subst)
open import Once.Type using (fits-int; fits-float)
open import Once.Spec.Type using (Type; Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
import Once.Spec.Signature as S
open import Once.Spec.ABI using (block)
open import Once.Spec.ABI.Layout using (words; l-unit; l-int; l-float)
open import Once.ABI.Laws using (layout-length)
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

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
private
  module C = FC FS word-bytes word-eq Reg roles State reg (Machine.load M) xhalted heap-base
    using (HeapView; module HeapView; FlatCorr; module FlatCorr; enc-sv; haddr-offset; range-win; stack-arg-read)
open C using (HeapView; FlatCorr; enc-sv)
open C.HeapView using (haddr)

module _ {hv : HeapView} {fs : FlatState} {s : State} (corr : FlatCorr hv fs s)
         -- the SigOp's gate checked `Input1`'s bit (`gate-io`)
         (io : reg-ok (regs (floc fs)) Input1 ≡ true) where

  open import Once.Adequacy.ArchCorrectness.FlatCore.ArgumentEncoded FS M κ tn
    (enc-sv hv) (λ _ → refl) (λ _ → refl) (λ _ → refl)
    using (Encodes; encodes; LaidOut; laid-out; words-tsize)

  private
    ls = floc fs
    in1 = readReg (regs ls) Input1

    holds : ∀ {sv} → in1 ≡ sv → reg s arg ≡ enc-sv hv sv
    holds e = trans (cong (reg s) (sym arg-is)) (trans (C.FlatCorr.in1-eq corr io) (cong (enc-sv hv) e))

    -- the words an address in `Input1` points at: a heap block's cells…
    heap-words : ∀ hl n → in1 ≡ SV-Ptr (AtDynamic hl) → Encodes s ls (AtDynamic hl) (reg s arg) n
    heap-words hl n e = encodes λ i lt r →
      trans (cong (Machine.load M s) (trans (cong (_+ i * word-bytes) (holds e)) (sym (C.haddr-offset hv hl i))))
            (C.FlatCorr.heap-eq corr (offsetHL hl i) r)

    -- …a live frame's slots
    stack-words-at : ∀ f j n → in1 ≡ SV-Ptr (AtStack f j) → range-ok (live-frames (falloc fs)) n (SV-Ptr (AtStack f j)) ≡ true
                   → Encodes s ls (AtStack f j) (reg s arg) n
    stack-words-at f j n e g = encodes λ i lt r →
      trans (cong (λ a → Machine.load M s (reg s a + i * word-bytes)) (sym arg-is))
            (proj₁ (C.stack-arg-read i f j _ corr io e (C.range-win (live-frames (falloc fs)) n f j i lt g) r))

    in-block : ∀ n ws → length ws ≡ n → WordsAt s (reg s arg) ws → At s arg (reg s arg) (block n) ws
    in-block zero    []       refl w = at-none
    in-block (suc n) (_ ∷ _)  _    w = at-mem refl w

    pair-arg : ∀ {a b v} → LaidOut s (reg s arg) (a S.* b) v → s ⊩ᵃ (a S.* b) ∋ v
    pair-arg {a} {b} (ws , p , w) = ws , p , in-block (words (a S.* b)) ws (layout-length p) w

    sum-arg : ∀ {a b v} → LaidOut s (reg s arg) (a S.+ b) v → s ⊩ᵃ (a S.+ b) ∋ v
    sum-arg (ws , p , w) = ws , p , at-mem refl w

    decoded : ∀ {A} (bt : Base ∅ₖ A) sv → in1 ≡ sv → range-ok (live-frames (falloc fs)) (arg-words bt) sv ≡ true
            → ∀ {v} → decode-at bt sv ls ≡ just v → s ⊩ᵃ baseOf A bt ∋ valOf F A bt v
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
                 → decode-at bt in1 ls ≡ just v → s ⊩ᵃ baseOf A bt ∋ valOf F A bt v
  argument-asked bt g d = decoded bt in1 refl g d
