-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FlatLeft — D320: ONLY `c-leave` LEAVES.
--
-- The machine's `left` flag says the run ended by the Host's `leave`; the run
-- observes it when it halts (`FlatEvents`). Only `c-leave` sets it; every
-- other step leaves it alone — the SigOp step included (it updates the
-- registers, the halt flag and the log). This module says so once, per
-- instruction, as `FlatLog` does for the log.
--
-- `LeftFree` excludes `c-leave` alone: the structured machine never sets the
-- flag (its control instructions are the identity there), so even the two
-- retired nested instructions, which run a nested trace, leave it alone.
------------------------------------------------------------------------

module Once.CCC.Machine.FlatLeft where

open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥)
import Data.Sum.Base
import Relation.Binary.PropositionalEquality
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List; []; _∷_)
open import Data.Bool.Base using (Bool; true; false; _∨_; not)
open import Once.SigOp.Info using (SigOpInfo; effect; EffectShape; Pure; Halts; Emits; Answers)
open import Once.Type using (fits-int; fits-float)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Nat.Base using (ℕ; suc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)

open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.ListOpKeeps
import Once.CCC.Machine.PushPop as PP
open import Once.Memory.HeapAddress using (sucHL)
open AllocState using (current-frame)
open LocState using (regs; heapMem; halted)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic; ValueLocation)
open import Once.CCC.Machine.Flat

LeftFree : AbstractInstr → Set
LeftFree (instr-ctrl c-leave)    = ⊥
{-# CATCHALL #-}
LeftFree _                       = ⊤

module LeftPres {FS : FrameSemantics} where
  open MemOps {FS}
  open ExecFinal {FS}
  open AbstractExec {FS}
  open FlatMachine {FS}
  open FlatState using (floc; fret; fclosure; falloc)

  private
    lft : LocState FS → Bool
    lft = LocState.left

  -- The helpers, each by its own cases (they dispatch on a read or a
  -- resolution, which a variable does not reduce).
  writeLoc-left : ∀ (s : LocState FS) loc v → lft (writeLoc s loc v) ≡ lft s
  writeLoc-left s (AtStack f k)  v                      = refl
  writeLoc-left s (AtDynamic hl) (SV-Ptr (AtStack _ _)) = refl
  writeLoc-left s (AtDynamic hl) (SV-Ptr (AtDynamic _)) = refl
  writeLoc-left s (AtDynamic hl) (SV-Tag _)             = refl
  writeLoc-left s (AtDynamic hl) (SV-Lit _ _)           = refl
  writeLoc-left s (AtDynamic hl) (SV-Code _)            = refl

  load-with-left : ∀ dst (mv : Maybe (StoredValue FS)) s → lft (exec-load-with-value dst mv s) ≡ lft s
  load-with-left dst (just v) s = refl
  load-with-left dst nothing  s = refl

  load-via-left : ∀ dst (ml : Maybe (ValueLocation FS)) s → lft (exec-load-via-resolved dst ml s) ≡ lft s
  load-via-left dst (just loc) s = load-with-left dst (readLoc s loc) s
  load-via-left dst nothing    s = refl

  store-via-left : ∀ (ml : Maybe (ValueLocation FS)) v s → lft (exec-store-via-resolved ml v s) ≡ lft s
  store-via-left (just loc) v s = writeLoc-left s loc v
  store-via-left nothing    v s = refl

  -- D769: the record's loads and stores (a cleared bit, a forgotten word)
  rec-load-left : ∀ dst k (ml : Maybe (ValueLocation FS)) s → lft (rec-load dst k ml s) ≡ lft s
  rec-load-left dst k (just loc) s = go (readLoc s loc) (LocState.rdead s k)
    where
      go : ∀ mv d → lft (rec-load-value dst mv d s) ≡ lft s
      go (just v) d     = refl
      go nothing  true  = refl
      go nothing  false = refl
  rec-load-left dst k nothing    s = refl

  rec-store-left : ∀ k (ml : Maybe (ValueLocation FS)) b v s → lft (rec-store k ml b v s) ≡ lft s
  rec-store-left k ml true  v s = store-via-left ml v s
  rec-store-left k (just (AtDynamic hl)) false v s = refl
  rec-store-left k (just (AtStack _ _))  false v s = refl
  rec-store-left k nothing               false v s = refl

  -- Plan 0.123 B.4 R1: the offset forms.
  load-at-left : ∀ k dst (ml : Maybe (ValueLocation FS)) s → lft (exec-load-at-resolved k dst ml s) ≡ lft s
  load-at-left k dst (just loc) s = load-with-left dst (readLoc s (offsetLoc loc k)) s
  load-at-left k dst nothing    s = refl

  store-in-block-left : ∀ ok (loc : ValueLocation FS) v s → lft (exec-store-in-block ok loc v s) ≡ lft s
  store-in-block-left true  loc v s = writeLoc-left s loc v
  store-in-block-left false loc v s = refl

  store-at-left : ∀ bs k (ml : Maybe (ValueLocation FS)) v s → lft (exec-store-at-resolved bs k ml v s) ≡ lft s
  store-at-left bs k (just loc) v s = store-in-block-left (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) v s
  store-at-left bs k nothing    v s = refl

  addr-in-block-left : ∀ dst ok (loc : ValueLocation FS) s → lft (exec-addr-in-block dst ok loc s) ≡ lft s
  addr-in-block-left dst true  loc s = refl
  addr-in-block-left dst false loc s = refl

  addr-at-left : ∀ dst bs k (ml : Maybe (ValueLocation FS)) s → lft (exec-addr-at-resolved dst bs k ml s) ≡ lft s
  addr-at-left dst bs k (just loc) s = addr-in-block-left dst (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) s
  addr-at-left dst bs k nothing    s = refl


  -- D527: a load or a store, by its operand, whichever register it uses
  src-left : ∀ (src : Src) r s alloc → lft (load-src src r s alloc) ≡ lft s
  src-left (s-reg _)          r s alloc = refl
  src-left (s-word (p-slot k))  r s alloc = load-with-left r (readLoc s (AtStack (current-frame alloc) k)) s
  src-left (s-word (p-at r′ k)) r s alloc = load-at-left k r (frame-gate alloc k (sv-as-loc (readReg (regs s) r′))) s
  src-left (s-word (p-rec k))   r s alloc = rec-load-left r k (rec-gate alloc k) s
  src-left (s-addr-slot _)    r s alloc = refl
  src-left (s-addr-at r′ k)   r s alloc = addr-at-left r (AllocState.block-size alloc) k (heap-gate (sv-as-loc (readReg (regs s) r′))) s
  src-left (s-tag _)          r s alloc = refl
  src-left (s-const _ _)      r s alloc = refl
  src-left (s-code _)         r s alloc = refl

  place-left : ∀ r (pl : Place) s alloc → lft (store-place r pl s alloc) ≡ lft s
  place-left r (p-slot k)  s alloc = writeLoc-left s (AtStack (current-frame alloc) k) (readReg (regs s) r)
  place-left r (p-at r′ k) s alloc = store-at-left (live-size alloc) k (frame-gate alloc k (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s
  place-left r (p-rec k)   s alloc = rec-store-left k (rec-gate alloc k) (reg-ok (regs s) r) (readReg (regs s) r) s

  -- THE LOOP leaves it alone if its body does (a fuel induction).

  -- ONE STEP OF THE STRUCTURED MACHINE leaves the flag alone — every step.
  abs-left   : ∀ (i : AbstractInstr) (s : LocState FS) alloc → lft (proj₁ (exec-abstract i s alloc)) ≡ lft s
  trace-left : ∀ (t : AbstractTrace) (s : LocState FS) alloc → lft (proj₁ (exec-trace t s alloc)) ≡ lft s
  trace-left []       s alloc = refl
  trace-left (i ∷ is) s alloc with halted s
  ... | true  = refl
  ... | false = trans (trace-left is (proj₁ (exec-abstract i s alloc)) (proj₂ (exec-abstract i s alloc))) (abs-left i s alloc)
  abs-left (instr-load src r) s alloc = guard-keeps (λ x → lft x ≡ lft s) (load-ok? src r s) s (load-src src r s alloc) refl (src-left src r s alloc)
  abs-left (instr-store r pl) s alloc = guard-keeps (λ x → lft x ≡ lft s) (store-ok? r pl s) s (store-place r pl s alloc) refl (place-left r pl s alloc)
  abs-left instr-call-closure s alloc = refl
  abs-left (instr-sigop si) s alloc = refl
  abs-left instr-save-closure-reg s alloc = refl
  abs-left (instr-alloc-heap ar n) s alloc = refl
  abs-left (instr-reg-op op) s alloc = refl
  abs-left (instr-free-heap n) s alloc = refl
  abs-left (instr-room n) s alloc = refl
  -- D633: the chain free writes the heap, or faults
  abs-left (instr-free-chain n cf cl) s alloc = chain-keeps lft (λ _ _ → refl) (λ _ → refl) n (suc (AllocState.next-heap-ref alloc)) (readReg (regs s) cf) (readReg (regs s) cl) s alloc
  abs-left (instr-ctrl c) s alloc = refl
  abs-left (instr-list k) s alloc = Once.CCC.Machine.ListOpKeeps.list-keeps lft (λ _ _ → refl) (λ _ _ _ → refl) (λ _ → refl) k s alloc

  exec-abstract-left : ∀ (i : AbstractInstr) → LeftFree i → ∀ s alloc → lft (proj₁ (exec-abstract i s alloc)) ≡ lft s
  exec-abstract-left i _ = abs-left i

  -- The control helpers of the flat machine, by their own cases.
  private
    flft : FlatState → Bool
    flft fs = lft (floc fs)

  do-jump-left : ∀ (mj : Maybe _) fs → flft (do-jump mj fs) ≡ flft fs
  do-jump-left (just pc') fs = refl
  do-jump-left nothing    fs = refl

  do-branch-at-left : ∀ b (mj : Maybe _) fs → flft (do-branch-at b mj fs) ≡ flft fs
  do-branch-at-left true  mj fs = do-jump-left mj fs
  do-branch-at-left false mj fs = refl

  -- D367: the guarded tag branch and `out-nz`
  do-test-left : ∀ (mb : Maybe Bool) n prog fs → flft (do-branch-test mb n prog fs) ≡ flft fs
  do-test-left (just b) n prog fs = do-branch-at-left b (find-label prog n) fs
  do-test-left nothing  n prog fs = refl

  do-nz-left : ∀ (v : StoredValue FS) fs → flft (do-nz v fs) ≡ flft fs
  do-nz-left (SV-Lit fits-int _)   fs = straight-keeps (λ t → flft t ≡ flft fs) (instr-reg-op out-nz) fs refl refl
  do-nz-left (SV-Lit fits-float _) fs = refl
  do-nz-left (SV-Tag _)            fs = refl
  do-nz-left (SV-Ptr _)            fs = refl
  do-nz-left (SV-Code _)           fs = refl

  do-ret-left : ∀ (b : ℕ) (rl : List _) fs → flft (do-ret b rl fs) ≡ flft fs
  do-ret-left b rl fs = do-ret-keeps (λ s → flft s ≡ flft fs) b rl fs refl (λ _ _ _ _ → refl)

  do-call-at-left : ∀ (mj : Maybe _) fs → flft (do-call-at mj fs) ≡ flft fs
  do-call-at-left (just j) fs = refl
  do-call-at-left nothing  fs = refl

  do-call-code-left : ∀ prog (mv : Maybe (StoredValue FS)) fs → flft (do-call-code prog mv fs) ≡ flft fs
  do-call-code-left prog (just (SV-Code ℓ))  fs = do-call-at-left (find-thunk prog ℓ) fs
  do-call-code-left prog (just (SV-Tag _))   fs = refl
  do-call-code-left prog (just (SV-Lit _ _)) fs = refl
  do-call-code-left prog (just (SV-Ptr _))   fs = refl
  do-call-code-left prog nothing             fs = refl

  do-call-sv-left : ∀ prog (v : StoredValue FS) fs → flft (do-call-sv prog v fs) ≡ flft fs
  do-call-sv-left prog (SV-Ptr (AtDynamic hl)) fs = do-call-code-left prog (heapMem (floc fs) (sucHL hl)) fs
  do-call-sv-left prog (SV-Ptr (AtStack _ _))  fs = refl
  do-call-sv-left prog (SV-Tag _)              fs = refl
  do-call-sv-left prog (SV-Lit _ _)            fs = refl
  do-call-sv-left prog (SV-Code _)             fs = refl

  -- ONE STEP OF THE FLAT MACHINE leaves the lft alone, unless it calls.
  flat-exec-instr-left : ∀ (i : AbstractInstr) → LeftFree i → ∀ prog fs
                      → flft (flat-exec-instr i prog fs) ≡ flft fs
  flat-exec-instr-left (instr-load src r) lf prog fs = straight-keeps (λ t → flft t ≡ flft fs) (instr-load src r) fs (exec-abstract-left (instr-load src r) lf (floc fs) (falloc fs)) refl
  flat-exec-instr-left (instr-store r pl) lf prog fs = straight-keeps (λ t → flft t ≡ flft fs) (instr-store r pl) fs (exec-abstract-left (instr-store r pl) lf (floc fs) (falloc fs)) refl
  flat-exec-instr-left (instr-ctrl (c-label _))               _ prog fs = refl
  flat-exec-instr-left (instr-ctrl (c-entry _ b))             _ prog fs = refl
  flat-exec-instr-left (instr-ctrl (c-start b rsv))             _ prog fs = refl
  flat-exec-instr-left (instr-ctrl c-leave)                   () prog fs
  flat-exec-instr-left (instr-ctrl (c-call-fn f))             _ prog fs = do-call-at-left (find-fn prog f) fs
  flat-exec-instr-left (instr-ctrl (c-ret b))                 _ prog fs = do-ret-left b (fret fs) fs
  flat-exec-instr-left (instr-ctrl (c-jmp n))                 _ prog fs = do-jump-left (find-label prog n) fs
  flat-exec-instr-left (instr-ctrl (c-branch-tag-zero n))     _ prog fs =
    do-test-left (tag-test (flat-read-tag (falloc fs) (floc fs))) n prog fs
  flat-exec-instr-left instr-call-closure                     _ prog fs = do-call-sv-left prog (fclosure fs) fs
  flat-exec-instr-left instr-save-closure-reg                 _ prog fs = save-keeps (λ t → flft t ≡ flft fs) (regRd (floc fs) Input1) fs refl refl
  flat-exec-instr-left (instr-sigop si)         lf prog fs = exec-abstract-left (instr-sigop si) lf (floc fs) (falloc fs)
  flat-exec-instr-left (instr-alloc-heap ar n)     lf prog fs = straight-keeps (λ t → flft t ≡ flft fs) (instr-alloc-heap ar n) fs (exec-abstract-left (instr-alloc-heap ar n) lf (floc fs) (falloc fs)) refl
  flat-exec-instr-left (instr-reg-op out-nz)    lf prog fs = do-nz-left (readReg (regs (floc fs)) Output) fs
  flat-exec-instr-left (instr-reg-op out-z)     lf prog fs = straight-keeps (λ t → flft t ≡ flft fs) (instr-reg-op out-z) fs refl refl
  flat-exec-instr-left (instr-reg-op (r-dead d₀))     lf prog fs = straight-keeps (λ t → flft t ≡ flft fs) (instr-reg-op (r-dead d₀)) fs refl refl
  flat-exec-instr-left (instr-free-heap n)      lf prog fs =
    straight-keeps (λ t → flft t ≡ flft fs) (instr-free-heap n) fs
      (exec-abstract-left (instr-free-heap n) lf (floc fs) (falloc fs))
      refl
  flat-exec-instr-left (instr-room n)           lf prog fs = exec-abstract-left (instr-room n) lf (floc fs) (falloc fs)
  -- D629/D628/D633: a register's test, a register SigOp, the chain free
  flat-exec-instr-left (instr-ctrl (c-branch-reg r z n)) _ prog fs =
    do-test-left (polar z (reg-test (falloc fs) (floc fs) r)) n prog fs
  flat-exec-instr-left (instr-reg-op (r-sigop si as d)) lf prog fs =
    straight-keeps (λ t → flft t ≡ flft fs) (instr-reg-op (r-sigop si as d)) fs
      (exec-abstract-left (instr-reg-op (r-sigop si as d)) lf (floc fs) (falloc fs)) refl
  flat-exec-instr-left (instr-free-chain n cf cl)     lf prog fs =
    straight-keeps (λ t → flft t ≡ flft fs) (instr-free-chain n cf cl) fs
      (exec-abstract-left (instr-free-chain n cf cl) lf (floc fs) (falloc fs)) refl
  -- plan 0.159: the words pushed, the free list held in the loop's registers
  flat-exec-instr-left (instr-ctrl (c-push r))      _ prog fs = PP.push-keeps (λ t → flft t ≡ flft fs) r fs (λ _ _ → refl) refl
  flat-exec-instr-left (instr-ctrl (c-keep r))      _ prog fs = PP.push-keeps (λ t → flft t ≡ flft fs) r fs (λ _ _ → refl) refl
  flat-exec-instr-left (instr-ctrl (c-push-at r k)) _ prog fs = PP.push-at-keeps (λ t → flft t ≡ flft fs) r k fs (λ _ _ → refl) refl refl
  flat-exec-instr-left (instr-ctrl (c-pop r))       _ prog fs =
    PP.pop-keeps (λ t → flft t ≡ flft fs) r fs (λ _ → PP.pop-mem-keeps lft (λ _ _ → refl) (λ _ → refl) r (LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0) (floc fs)) refl
  flat-exec-instr-left (instr-ctrl (c-call-top f))  _ prog fs = do-call-at-left (find-fn prog f) fs
  flat-exec-instr-left (instr-reg-op (r-bit d₀))    lf prog fs = straight-keeps (λ t → flft t ≡ flft fs) (instr-reg-op (r-bit d₀)) fs refl refl
  flat-exec-instr-left (instr-list k)               lf prog fs =
    straight-keeps (λ t → flft t ≡ flft fs) (instr-list k) fs (exec-abstract-left (instr-list k) lf (floc fs) (falloc fs)) refl

------------------------------------------------------------------------
-- D367: …AND A STEP THAT DOES NOT HALT DOES NOT FAULT. A fault sets `halted`
-- with `faulted` (`LocState.faulted`), so a step whose result is still running
-- leaves the flag as it found it — the twin of `flat-exec-instr-left`, with the
-- running result as the premise in place of `LeftFree` (every faulting arm is
-- a halting one, so its premise is `true ≡ false`).
------------------------------------------------------------------------
module FaultPres {FS : FrameSemantics} where
  open MemOps {FS}
  open ExecFinal {FS}
  open AbstractExec {FS}
  open FlatMachine {FS}
  open FlatState using (floc; fret; fclosure; falloc)

  private
    flt : LocState FS → Bool
    flt = LocState.faulted
    hlt : LocState FS → Bool
    hlt = LocState.halted

  writeLoc-fault : ∀ (s : LocState FS) loc v → flt (writeLoc s loc v) ≡ flt s
  writeLoc-fault s (AtStack f k)  v                      = refl
  writeLoc-fault s (AtDynamic hl) (SV-Ptr (AtStack _ _)) = refl
  writeLoc-fault s (AtDynamic hl) (SV-Ptr (AtDynamic _)) = refl
  writeLoc-fault s (AtDynamic hl) (SV-Tag _)             = refl
  writeLoc-fault s (AtDynamic hl) (SV-Lit _ _)           = refl
  writeLoc-fault s (AtDynamic hl) (SV-Code _)            = refl

  load-with-fault : ∀ dst (mv : Maybe (StoredValue FS)) s → hlt (exec-load-with-value dst mv s) ≡ false
                  → flt (exec-load-with-value dst mv s) ≡ flt s
  load-with-fault dst (just v) s _ = refl
  load-with-fault dst nothing  s ()

  load-via-fault : ∀ dst (ml : Maybe (ValueLocation FS)) s → hlt (exec-load-via-resolved dst ml s) ≡ false
                 → flt (exec-load-via-resolved dst ml s) ≡ flt s
  load-via-fault dst (just loc) s h = load-with-fault dst (readLoc s loc) s h
  load-via-fault dst nothing    s ()

  rec-load-fault : ∀ dst k (ml : Maybe (ValueLocation FS)) s → hlt (rec-load dst k ml s) ≡ false
                 → flt (rec-load dst k ml s) ≡ flt s
  rec-load-fault dst k (just loc) s h = go (readLoc s loc) (LocState.rdead s k) h
    where
      go : ∀ mv d → hlt (rec-load-value dst mv d s) ≡ false → flt (rec-load-value dst mv d s) ≡ flt s
      go (just v) d     _ = refl
      go nothing  true  _ = refl
      go nothing  false ()
  rec-load-fault dst k nothing    s ()

  store-via-fault : ∀ (ml : Maybe (ValueLocation FS)) v s → hlt (exec-store-via-resolved ml v s) ≡ false
                  → flt (exec-store-via-resolved ml v s) ≡ flt s
  store-via-fault (just loc) v s _ = writeLoc-fault s loc v
  store-via-fault nothing    v s ()

  rec-store-fault : ∀ k (ml : Maybe (ValueLocation FS)) b v s → hlt (rec-store k ml b v s) ≡ false
                  → flt (rec-store k ml b v s) ≡ flt s
  rec-store-fault k ml true  v s h = store-via-fault ml v s h
  rec-store-fault k (just (AtDynamic hl)) false v s _ = refl
  rec-store-fault k (just (AtStack _ _))  false v s ()
  rec-store-fault k nothing               false v s ()

  -- Plan 0.123 B.4 R1: the offset forms.
  load-at-fault : ∀ k dst (ml : Maybe (ValueLocation FS)) s → hlt (exec-load-at-resolved k dst ml s) ≡ false
                → flt (exec-load-at-resolved k dst ml s) ≡ flt s
  load-at-fault k dst (just loc) s h = load-with-fault dst (readLoc s (offsetLoc loc k)) s h
  load-at-fault k dst nothing    s ()

  store-in-block-fault : ∀ ok (loc : ValueLocation FS) v s → hlt (exec-store-in-block ok loc v s) ≡ false
                       → flt (exec-store-in-block ok loc v s) ≡ flt s
  store-in-block-fault true  loc v s _ = writeLoc-fault s loc v
  store-in-block-fault false loc v s ()

  store-at-fault : ∀ bs k (ml : Maybe (ValueLocation FS)) v s → hlt (exec-store-at-resolved bs k ml v s) ≡ false
                 → flt (exec-store-at-resolved bs k ml v s) ≡ flt s
  store-at-fault bs k (just loc) v s h = store-in-block-fault (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) v s h
  store-at-fault bs k nothing    v s ()

  addr-in-block-fault : ∀ dst ok (loc : ValueLocation FS) s → hlt (exec-addr-in-block dst ok loc s) ≡ false
                      → flt (exec-addr-in-block dst ok loc s) ≡ flt s
  addr-in-block-fault dst true  loc s _ = refl
  addr-in-block-fault dst false loc s ()

  addr-at-fault : ∀ dst bs k (ml : Maybe (ValueLocation FS)) s → hlt (exec-addr-at-resolved dst bs k ml s) ≡ false
                → flt (exec-addr-at-resolved dst bs k ml s) ≡ flt s
  addr-at-fault dst bs k (just loc) s h = addr-in-block-fault dst (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) s h
  addr-at-fault dst bs k nothing    s ()


  -- D527: by the operand, as for the flag above
  src-fault : ∀ (src : Src) r s alloc → hlt (load-src src r s alloc) ≡ false → flt (load-src src r s alloc) ≡ flt s
  src-fault (s-reg _)          r s alloc _ = refl
  src-fault (s-word (p-slot k))  r s alloc h = load-with-fault r (readLoc s (AtStack (current-frame alloc) k)) s h
  src-fault (s-word (p-at r′ k)) r s alloc h = load-at-fault k r (frame-gate alloc k (sv-as-loc (readReg (regs s) r′))) s h
  src-fault (s-word (p-rec k))   r s alloc h = rec-load-fault r k (rec-gate alloc k) s h
  src-fault (s-addr-slot _)    r s alloc _ = refl
  src-fault (s-addr-at r′ k)   r s alloc h = addr-at-fault r (AllocState.block-size alloc) k (heap-gate (sv-as-loc (readReg (regs s) r′))) s h
  src-fault (s-tag _)          r s alloc _ = refl
  src-fault (s-const _ _)      r s alloc _ = refl
  src-fault (s-code _)         r s alloc _ = refl

  place-fault : ∀ r (pl : Place) s alloc → hlt (store-place r pl s alloc) ≡ false → flt (store-place r pl s alloc) ≡ flt s
  place-fault r (p-slot k)  s alloc _ = writeLoc-fault s (AtStack (current-frame alloc) k) (readReg (regs s) r)
  place-fault r (p-at r′ k) s alloc h = store-at-fault (live-size alloc) k (frame-gate alloc k (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s h
  place-fault r (p-rec k)   s alloc h = rec-store-fault k (rec-gate alloc k) (reg-ok (regs s) r) (readReg (regs s) r) s h

  -- D392: a Pure SigOp faults exactly when it halts, so one that does not halt
  -- does not fault either; D454 (d): nor does its window check (`g`), which
  -- halts it when it fails
  or-fault : ∀ (u g f : Bool) → (u ∨ not g) ≡ false → (u ∨ (not g ∨ f)) ≡ f
  or-fault false true  f _ = refl
  or-fault false false f ()
  or-fault true  g     f ()

  sigop-fault : ∀ {A B} (si : SigOpInfo A B) (s : LocState FS) (g : Bool) → (exec-sigop-halts si s ∨ not g) ≡ false
              → (exec-sigop-faults si s ∨ (not g ∨ flt s)) ≡ flt s
  sigop-fault {B = B} si s g h = go (effect si) h
    where
      go : (e : EffectShape B) → (exec-sigop-halts-of e si s ∨ not g) ≡ false → (exec-sigop-faults-of e si s ∨ (not g ∨ flt s)) ≡ flt s
      go Pure      h′ = or-fault _ g (flt s) h′
      go (Halts _) ()
      go (Emits _) h′ = or-fault _ g (flt s) h′
      go Answers   h′ = or-fault _ g (flt s) h′

  -- plan 0.159 R4 (D530): a move past its register check faults as the plain move
  guard-flt : ∀ b (s x : LocState FS) → (hlt x ≡ false → flt x ≡ flt s) → hlt (reg-guard b s x) ≡ false → flt (reg-guard b s x) ≡ flt s
  guard-flt true  s x f h = f h
  guard-flt false s x f ()

  -- D813: `l-link` halts or keeps the fault flag (`ListOpKeeps.LinkOr`)
  link-flt : ∀ {s x : LocState FS} → (hlt x ≡ true) Data.Sum.Base.⊎ (flt x ≡ flt s) → hlt x ≡ false → flt x ≡ flt s
  link-flt (Data.Sum.Base.inj₁ e) h = ⊥-t (Relation.Binary.PropositionalEquality.trans (Relation.Binary.PropositionalEquality.sym e) h)
    where ⊥-t : ∀ {A : Set} → true ≡ false → A
          ⊥-t ()
  link-flt (Data.Sum.Base.inj₂ e) h = e

  abs-fault : ∀ (i : AbstractInstr) (s : LocState FS) alloc → hlt (proj₁ (exec-abstract i s alloc)) ≡ false
            → flt (proj₁ (exec-abstract i s alloc)) ≡ flt s
  abs-fault (instr-load src r) s alloc h = guard-flt (load-ok? src r s) s (load-src src r s alloc) (src-fault src r s alloc) h
  abs-fault (instr-store r pl) s alloc h = guard-flt (store-ok? r pl s) s (store-place r pl s alloc) (place-fault r pl s alloc) h
  abs-fault instr-call-closure s alloc _ = refl
  abs-fault (instr-sigop si) s alloc h = sigop-fault si s (sigop-gate alloc si s) h
  abs-fault instr-save-closure-reg s alloc _ = refl
  abs-fault (instr-alloc-heap ar n) s alloc _ = refl
  abs-fault (instr-free-heap n) s alloc _ = refl
  abs-fault (instr-room n) s alloc _ = refl
  abs-fault (instr-free-chain n cf cl) s alloc h =
    chain-flt n (suc (AllocState.next-heap-ref alloc)) (readReg (regs s) cf) (readReg (regs s) cl) s alloc h
  abs-fault (instr-reg-op op) s alloc _ = refl
  abs-fault (instr-ctrl c) s alloc _ = refl
  abs-fault (instr-list (l-link r h)) s alloc hp = link-flt {s} {proj₁ (exec-abstract (instr-list (l-link r h)) s alloc)} (Once.CCC.Machine.ListOpKeeps.LinkOr.link-or {FS} LocState.halted (λ _ → refl) flt (λ _ _ _ → refl) r h s alloc) hp
  abs-fault (instr-list (l-next r h)) s alloc hp = link-flt {s} {proj₁ (exec-abstract (instr-list (l-next r h)) s alloc)} (Once.CCC.Machine.ListOpKeeps.LinkOr.next-or {FS} LocState.halted (λ _ → refl) flt (λ _ _ _ → refl) r h s alloc) hp
  abs-fault (instr-list (l-take d n))  s alloc _ = refl
  abs-fault (instr-list (l-give r n))  s alloc _ = refl
  abs-fault (instr-list (l-bump r n))  s alloc _ = refl
  abs-fault (instr-list (l-bumpt r n)) s alloc _ = refl
  abs-fault (instr-list l-fits)        s alloc _ = refl
  abs-fault (instr-list (l-room n))    s alloc _ = refl

  private
    fflt : FlatState → Bool
    fflt fs = flt (floc fs)
    fhlt : FlatState → Bool
    fhlt fs = hlt (floc fs)

  do-jump-fault : ∀ (mj : Maybe _) fs → fflt (do-jump mj fs) ≡ fflt fs
  do-jump-fault (just pc') fs = refl
  do-jump-fault nothing    fs = refl

  do-branch-at-fault : ∀ b (mj : Maybe _) fs → fflt (do-branch-at b mj fs) ≡ fflt fs
  do-branch-at-fault true  mj fs = do-jump-fault mj fs
  do-branch-at-fault false mj fs = refl

  do-test-fault : ∀ (mb : Maybe Bool) n prog fs → fhlt (do-branch-test mb n prog fs) ≡ false
                → fflt (do-branch-test mb n prog fs) ≡ fflt fs
  do-test-fault (just b) n prog fs _ = do-branch-at-fault b (find-label prog n) fs
  do-test-fault nothing  n prog fs ()

  do-nz-fault : ∀ (v : StoredValue FS) fs → fhlt (do-nz v fs) ≡ false → fflt (do-nz v fs) ≡ fflt fs
  do-nz-fault (SV-Lit fits-int _)   fs h = straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-reg-op out-nz) fs (λ _ → refl) (λ ()) h
  do-nz-fault (SV-Lit fits-float _) fs ()
  do-nz-fault (SV-Tag _)            fs ()
  do-nz-fault (SV-Ptr _)            fs ()
  do-nz-fault (SV-Code _)           fs ()

  -- (B1.7b: a call or a return that fails FAULTS, and halts; one that does not halt keeps the flag)
  do-ret-fault : ∀ (b : ℕ) (rl : List _) fs → fhlt (do-ret b rl fs) ≡ false → fflt (do-ret b rl fs) ≡ fflt fs
  do-ret-fault b rl fs = do-ret-keeps (λ s → fhlt s ≡ false → fflt s ≡ fflt fs) b rl fs (λ ()) (λ _ _ _ _ _ → refl)

  do-call-at-fault : ∀ (mj : Maybe _) fs → fhlt (do-call-at mj fs) ≡ false → fflt (do-call-at mj fs) ≡ fflt fs
  do-call-at-fault (just j) fs _ = refl
  do-call-at-fault nothing  fs ()

  do-call-code-fault : ∀ prog (mv : Maybe (StoredValue FS)) fs → fhlt (do-call-code prog mv fs) ≡ false → fflt (do-call-code prog mv fs) ≡ fflt fs
  do-call-code-fault prog (just (SV-Code ℓ))  fs h = do-call-at-fault (find-thunk prog ℓ) fs h
  do-call-code-fault prog (just (SV-Tag _))   fs ()
  do-call-code-fault prog (just (SV-Lit _ _)) fs ()
  do-call-code-fault prog (just (SV-Ptr _))   fs ()
  do-call-code-fault prog nothing             fs ()

  do-call-sv-fault : ∀ prog (v : StoredValue FS) fs → fhlt (do-call-sv prog v fs) ≡ false → fflt (do-call-sv prog v fs) ≡ fflt fs
  do-call-sv-fault prog (SV-Ptr (AtDynamic hl)) fs h = do-call-code-fault prog (heapMem (floc fs) (sucHL hl)) fs h
  do-call-sv-fault prog (SV-Ptr (AtStack _ _))  fs ()
  do-call-sv-fault prog (SV-Tag _)              fs ()
  do-call-sv-fault prog (SV-Lit _ _)            fs ()
  do-call-sv-fault prog (SV-Code _)             fs ()

  pop-fault : ∀ r (mv : Maybe (StoredValue FS)) s → hlt (pop-mem r mv s) ≡ false → flt (pop-mem r mv s) ≡ flt s
  pop-fault r (just v) s _ = refl
  pop-fault r nothing  s ()

  flat-exec-instr-fault : ∀ (i : AbstractInstr) prog fs → fhlt (flat-exec-instr i prog fs) ≡ false
                        → fflt (flat-exec-instr i prog fs) ≡ fflt fs
  flat-exec-instr-fault (instr-load src r) prog fs h = straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-load src r) fs (abs-fault (instr-load src r) (floc fs) (falloc fs)) (λ ()) h
  flat-exec-instr-fault (instr-store r pl) prog fs h = straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-store r pl) fs (abs-fault (instr-store r pl) (floc fs) (falloc fs)) (λ ()) h
  flat-exec-instr-fault (instr-ctrl (c-label _))           prog fs _ = refl
  flat-exec-instr-fault (instr-ctrl (c-entry _ b))         prog fs _ = refl
  flat-exec-instr-fault (instr-ctrl (c-start b rsv))           prog fs _ = refl
  flat-exec-instr-fault (instr-ctrl c-leave)               prog fs _ = refl
  flat-exec-instr-fault (instr-ctrl (c-call-fn f))         prog fs h = do-call-at-fault (find-fn prog f) fs h
  flat-exec-instr-fault (instr-ctrl (c-ret b))             prog fs h = do-ret-fault b (fret fs) fs h
  flat-exec-instr-fault (instr-ctrl (c-jmp n))             prog fs _ = do-jump-fault (find-label prog n) fs
  flat-exec-instr-fault (instr-ctrl (c-branch-tag-zero n)) prog fs h =
    do-test-fault (tag-test (flat-read-tag (falloc fs) (floc fs))) n prog fs h
  flat-exec-instr-fault instr-call-closure                 prog fs h = do-call-sv-fault prog (fclosure fs) fs h
  flat-exec-instr-fault instr-save-closure-reg             prog fs h = save-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (regRd (floc fs) Input1) fs (λ _ → refl) (λ ()) h
  flat-exec-instr-fault (instr-sigop si)         prog fs h = abs-fault (instr-sigop si) (floc fs) (falloc fs) h
  flat-exec-instr-fault (instr-alloc-heap ar n)     prog fs h = straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-alloc-heap ar n) fs (abs-fault (instr-alloc-heap ar n) (floc fs) (falloc fs)) (λ ()) h
  flat-exec-instr-fault (instr-reg-op out-nz)    prog fs h = do-nz-fault (readReg (regs (floc fs)) Output) fs h
  flat-exec-instr-fault (instr-reg-op out-z)     prog fs h = straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-reg-op out-z) fs (λ _ → refl) (λ ()) h
  flat-exec-instr-fault (instr-reg-op (r-dead d₀))     prog fs h = straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-reg-op (r-dead d₀)) fs (λ _ → refl) (λ ()) h
  flat-exec-instr-fault (instr-free-heap n)      prog fs h = straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-free-heap n) fs (abs-fault (instr-free-heap n) (floc fs) (falloc fs)) (λ ()) h
  flat-exec-instr-fault (instr-room n)           prog fs h = abs-fault (instr-room n) (floc fs) (falloc fs) h
  flat-exec-instr-fault (instr-ctrl (c-branch-reg r z n)) prog fs h =
    do-test-fault (polar z (reg-test (falloc fs) (floc fs) r)) n prog fs h
  flat-exec-instr-fault (instr-reg-op (r-sigop si as d)) prog fs h =
    straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-reg-op (r-sigop si as d)) fs
      (abs-fault (instr-reg-op (r-sigop si as d)) (floc fs) (falloc fs)) (λ ()) h
  flat-exec-instr-fault (instr-free-chain n cf cl)     prog fs h =
    straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-free-chain n cf cl) fs
      (abs-fault (instr-free-chain n cf cl) (floc fs) (falloc fs)) (λ ()) h
  flat-exec-instr-fault (instr-ctrl (c-push r))      prog fs h = PP.push-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) r fs (λ _ _ _ → refl) (λ ()) h
  flat-exec-instr-fault (instr-ctrl (c-keep r))      prog fs h = PP.push-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) r fs (λ _ _ _ → refl) (λ ()) h
  flat-exec-instr-fault (instr-ctrl (c-push-at r k)) prog fs h =
    PP.push-at-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) r k fs (λ _ _ _ → refl) (λ _ → refl) (λ ()) h
  flat-exec-instr-fault (instr-ctrl (c-pop r))       prog fs h =
    PP.pop-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) r fs (λ _ → pop-fault r (LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0) (floc fs)) (λ ()) h
  flat-exec-instr-fault (instr-ctrl (c-call-top f))  prog fs h = do-call-at-fault (find-fn prog f) fs h
  flat-exec-instr-fault (instr-reg-op (r-bit d₀))    prog fs h = straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-reg-op (r-bit d₀)) fs (λ _ → refl) (λ ()) h
  flat-exec-instr-fault (instr-list k)               prog fs h =
    straight-keeps (λ t → fhlt t ≡ false → fflt t ≡ fflt fs) (instr-list k) fs (abs-fault (instr-list k) (floc fs) (falloc fs)) (λ ()) h
