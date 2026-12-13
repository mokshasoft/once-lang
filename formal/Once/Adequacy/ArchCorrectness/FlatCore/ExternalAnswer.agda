-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalAnswer (plan 0.111 S4 (c))
--
-- AN EXTERNAL CALL THAT RETURNED AN ANSWER IN MEMORY. `ExternalCall`'s
-- `external-returned` is the answer in the register; here the callee left a
-- block at the buffer `Output` points at, laid out as the contract says
-- (`Spec.ABI.Layout`), and the abstract machine wrote the value there in place
-- (`AnswerEncoded`).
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

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalAnswer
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
  where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _⊔_; _<_; _≤_)
open import Data.Nat.Properties using (+-comm; +-assoc; +-cancelʳ-<; m∸n+n≡m; *-distribʳ-+)
import Data.Bool
import Data.List
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
open SigOpInfo using (sem)
import Once.Spec.Signature as S
open import Once.Spec.ABI.Layout using (Layout; Written)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; flat-exec-instr; module FlatState)
open FlatState using (flink; floc; fpc; falloc)
open LocState using (regs; halted; heapMem; stackMem)
open FrameSemantics FS using (Frame; frame-base; _≟F_)
open MemOps {FS} using (readLoc; writeLoc; writeStackMem-aux)
open AbstractExec {FS} using (exec-sigop-output; exec-sigop-halts; sigop-gate; sigop-answer; sigop-store; sigop-store-at; writeTyped; writeZeros; zero-word; tsize)
open ExecFinal {FS} using (in-window)
open Convention κ using (word-bytes)
open Machine M using (State)
open Call M κ tn using (F; WordsAt)
open RegRoles roles using (out-reg)
open import Once.LinCore.Machine.ReadLocal {FS} using (typed-lo; typed-hi)

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence as CC
import Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds as FB
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalCall as EC
private
  module CFC = FC FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base
    using (HeapView; module HeapView; enc-sv; frames-of)
  module CCC = CC o FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base link-claim
                 xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (CompiledCorr; compiled-sclob)
  module FBo = FB o FS word-bytes word-eq using (In)
  module E = EC o FS word-bytes word-eq P roles State xreg (Machine.load M) xhalted heap-base link-claim
               xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (answered-corr; sigop-regs-ext)
open CFC using (HeapView; enc-sv; frames-of)
open CFC.HeapView using (hfront)
open CCC using (CompiledCorr)
open FBo using (In)
open import Once.Adequacy.ArchCorrectness.FlatCore.PreservesCaller word-bytes P roles State xreg (Machine.load M) xhalted
  using (PreservesCaller)

------------------------------------------------------------------------
-- A value written in place at a stack slot leaves the heap and the other frames
------------------------------------------------------------------------
private
  far-write : ∀ (s : LocState FS) g j w f k → ¬ (f ≡ g) → stackMem (writeLoc s (AtStack g j) w) f k ≡ stackMem s f k
  far-write s g j w f k ne = go (g ≟F f) (j Data.Nat.≟ k)
    where
      import Data.Nat
      go : ∀ (d : Dec (g ≡ f)) (e : Dec (j ≡ k)) → writeStackMem-aux d e (stackMem s f k) w ≡ stackMem s f k
      go (yes e) _ = ⊥-elim (ne (sym e))
      go (no _)  _ = refl

  zeros-far : ∀ n g j (s : LocState FS) f k → ¬ (f ≡ g) → stackMem (writeZeros n (AtStack g j) s) f k ≡ stackMem s f k
  zeros-far zero    g j s f k ne = refl
  zeros-far (suc n) g j s f k ne = trans (zeros-far n g (suc j) (writeLoc s (AtStack g j) zero-word) f k ne) (far-write s g j zero-word f k ne)

  zeros-heap : ∀ n g j (s : LocState FS) → heapMem (writeZeros n (AtStack g j) s) ≡ heapMem s
  zeros-heap zero    g j s = refl
  zeros-heap (suc n) g j s = zeros-heap n g (suc j) (writeLoc s (AtStack g j) zero-word)

  typed-far : ∀ b v g j (s : LocState FS) f k → ¬ (f ≡ g) → stackMem (writeTyped (S.⌜_⌝ {0} b) v (AtStack g j) s) f k ≡ stackMem s f k
  typed-far S.unit  v g j s f k ne = refl
  typed-far S.void  v g j s f k ne = refl
  typed-far S.int   v g j s f k ne = far-write s g j (SV-Lit Once.Type.fits-int v) f k ne
    where import Once.Type
  typed-far S.float v g j s f k ne = far-write s g j (SV-Lit Once.Type.fits-float v) f k ne
    where import Once.Type
  typed-far (a S.* b) (x , y) g j s f k ne = trans (typed-far b y g (tsize (S.⌜_⌝ {0} a) + j) (writeTyped (S.⌜_⌝ {0} a) x (AtStack g j) s) f k ne) (typed-far a x g j s f k ne)
  typed-far (a S.+ b) (inj₁ x) g j s f k ne =
    trans (zeros-far ((tsize (S.⌜_⌝ {0} a) ⊔ tsize (S.⌜_⌝ {0} b)) ∸ tsize (S.⌜_⌝ {0} a)) g (suc (tsize (S.⌜_⌝ {0} a)) + j) (writeTyped (S.⌜_⌝ {0} a) x (AtStack g (suc j)) (writeLoc s (AtStack g j) (SV-Tag 0))) f k ne)
      (trans (typed-far a x g (suc j) (writeLoc s (AtStack g j) (SV-Tag 0)) f k ne) (far-write s g j (SV-Tag 0) f k ne))
  typed-far (a S.+ b) (inj₂ y) g j s f k ne =
    trans (zeros-far ((tsize (S.⌜_⌝ {0} a) ⊔ tsize (S.⌜_⌝ {0} b)) ∸ tsize (S.⌜_⌝ {0} b)) g (suc (tsize (S.⌜_⌝ {0} b)) + j) (writeTyped (S.⌜_⌝ {0} b) y (AtStack g (suc j)) (writeLoc s (AtStack g j) (SV-Tag 1))) f k ne)
      (trans (typed-far b y g (suc j) (writeLoc s (AtStack g j) (SV-Tag 1)) f k ne) (far-write s g j (SV-Tag 1) f k ne))

  typed-heap : ∀ b v g j (s : LocState FS) → heapMem (writeTyped (S.⌜_⌝ {0} b) v (AtStack g j) s) ≡ heapMem s
  typed-heap S.unit  v g j s = refl
  typed-heap S.void  v g j s = refl
  typed-heap S.int   v g j s = refl
  typed-heap S.float v g j s = refl
  typed-heap (a S.* b) (x , y) g j s = trans (typed-heap b y g (tsize (S.⌜_⌝ {0} a) + j) (writeTyped (S.⌜_⌝ {0} a) x (AtStack g j) s)) (typed-heap a x g j s)
  typed-heap (a S.+ b) (inj₁ x) g j s = trans (zeros-heap ((tsize (S.⌜_⌝ {0} a) ⊔ tsize (S.⌜_⌝ {0} b)) ∸ tsize (S.⌜_⌝ {0} a)) g (suc (tsize (S.⌜_⌝ {0} a)) + j) (writeTyped (S.⌜_⌝ {0} a) x (AtStack g (suc j)) (writeLoc s (AtStack g j) (SV-Tag 0))))
      (typed-heap a x g (suc j) (writeLoc s (AtStack g j) (SV-Tag 0)))
  typed-heap (a S.+ b) (inj₂ y) g j s = trans (zeros-heap ((tsize (S.⌜_⌝ {0} a) ⊔ tsize (S.⌜_⌝ {0} b)) ∸ tsize (S.⌜_⌝ {0} b)) g (suc (tsize (S.⌜_⌝ {0} b)) + j) (writeTyped (S.⌜_⌝ {0} b) y (AtStack g (suc j)) (writeLoc s (AtStack g j) (SV-Tag 1))))
      (typed-heap b y g (suc j) (writeLoc s (AtStack g j) (SV-Tag 1)))

------------------------------------------------------------------------
-- AT THE SIGOP, its answer in memory
------------------------------------------------------------------------
module _ {hv : HeapView} where
  open import Once.Adequacy.ArchCorrectness.FlatCore.AnswerEncoded FS M κ tn
    (enc-sv hv) (λ _ → refl) (λ _ → refl) (λ _ → refl) using (ty; stored; answer-encoded)
  open import Once.Adequacy.ArchCorrectness.FlatCore.ArgumentEncoded FS M κ tn
    (enc-sv hv) (λ _ → refl) (λ _ → refl) (λ _ → refl) using (module Encodes)

  external-answered : ∀ (prog : AbstractTrace) (fs : FlatState) (s s′ : State) {A b} (si : SigOpInfo A (ty b)) {top : Frame}
                        (g : Frame) (j m : ℕ) {v ws}
                    → External (sem si) → in-memory? (ty b) ≡ true → tsize (ty b) ≡ suc m
                    → CompiledCorr hv prog fs s
                    → All (In (frame-base top)) (frames-of (falloc fs))
                    → flink fs ≡ nothing
                    -- the buffer: `Output`'s address, its last word in a live frame's window
                    → readReg (regs (floc fs)) Output ≡ SV-Ptr (AtStack g j)
                    → in-window (frames-of (falloc fs)) g (m + j) ≡ true
                    -- the answer, as the abstract machine has it and as the callee left it
                    → sigop-answer si (floc fs) ≡ just (stored b v)
                    → Layout (Written F) b v ws → WordsAt s′ (frame-base g + j * word-bytes) ws
                    → PreservesCaller (hfront hv) (frame-base top)
                        (λ a → (frame-base g + j * word-bytes ≤ a) × (a < frame-base g + j * word-bytes + suc m * word-bytes)) s s′
                    → (ans-word (ty b) ≡ true → xreg s′ out-reg ≡ enc-sv hv (exec-sigop-output si (floc fs)))
                    → xhalted s′ ≡ (exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs)))
                    → xpc s′ ≡ blk-off prog (suc (fpc fs))
                    → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) s′
  external-answered prog fs s s′ {b = b} si {top} g j m {v} {ws} x mem sz cc ins lk out win ans lay ws-at pv val hl pc′ =
    subst (λ r → CompiledCorr hv prog (stepped r (stackMem stored-ls) (heapMem stored-ls)) s′)
          (sym (E.sigop-regs-ext si x (Registers.out-ok (regs ls)) (regs ls) (exec-sigop-output si ls)))
      (subst (λ t → CompiledCorr hv prog (stepped R (stackMem t) (heapMem t)) s′) (sym store-is)
        (subst (λ h → CompiledCorr hv prog (stepped R (stackMem wrote) h) s′) (sym (typed-heap b (stored b v) g j ls))
          (CCC.compiled-sclob prog _ s′
          (E.answered-corr prog fs s s′ (exec-sigop-output si ls) (stackMem wrote) (ans-word (ty b)) _ _ _ {top} g j m cc ins lk win pv
            (λ f k ne → typed-far b (stored b v) g j ls f k ne)
            (λ k lt → typed-lo (ty b) (stored b v) g j ls (AtStack g k) lt)
            (λ k le → typed-hi (ty b) (stored b v) g j ls (AtStack g k) (subst (λ t → t + j ≤ k) (sym sz) le))
            new val hl pc′))))
    where
      ls        = floc fs
      wrote     = writeTyped (ty b) (stored b v) (AtStack g j) ls
      stored-ls = sigop-store si ls
      R         = record (writeReg (regs ls) Output (exec-sigop-output si ls)) { in1-ok = Data.Bool.false ; out-ok = ans-word (ty b)
                                                                                ; gp-ok = sclob-ok {FS} (Registers.gp-ok (regs ls)) }
      stepped : Registers FS → StackMem FS → HeapMem FS → FlatState
      stepped r stk h = record fs
        { floc = record ls
            { regs = r ; stackMem = stk ; heapMem = h
            ; halted = exec-sigop-halts si ls Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si ls)
            ; faulted = AbstractExec.exec-sigop-faults {FS} si ls Data.Bool.∨ (Data.Bool.not (sigop-gate (falloc fs) si ls) Data.Bool.∨ LocState.faulted ls)
            ; ev-log = LocState.ev-log ls Data.List.++ AbstractExec.sigop-events {FS} si ls }
        ; fpc = suc (fpc fs) }
      store-is : sigop-store si ls ≡ wrote
      store-is = trans (cong (λ q → sigop-store-at {B = ty b} q (sv-as-loc (readReg (regs ls) Output)) (sigop-answer si ls) ls) mem)
                   (cong₂ (λ l a → sigop-store-at {B = ty b} Data.Bool.true l a ls) (cong sv-as-loc out) ans)
      enc = answer-encoded {ls = ls} lay ws-at
      new : ∀ k {w} → j ≤ k → k < suc m + j → stackMem wrote g k ≡ just w → Machine.load M s′ (frame-base g + k * word-bytes) ≡ just (enc-sv hv w)
      new k {w} le lt e =
        trans (cong (Machine.load M s′) (trans (cong (λ t → frame-base g + t * word-bytes) (sym kj)) addr))
          (Encodes.word-at enc i (subst (i <_) (sym sz) (+-cancelʳ-< j i (suc m) (subst (_< suc m + j) (sym kj) lt)))
            (trans (cong (stackMem wrote g) kj) e))
        where
          i  = k ∸ j
          kj = m∸n+n≡m le
          addr : frame-base g + (i + j) * word-bytes ≡ (frame-base g + j * word-bytes) + i * word-bytes
          addr = trans (cong (frame-base g +_) (trans (*-distribʳ-+ word-bytes i j) (+-comm (i * word-bytes) (j * word-bytes))))
                   (sym (+-assoc (frame-base g) (j * word-bytes) (i * word-bytes)))
