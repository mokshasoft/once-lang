-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FlatLog — plan 0.105: WHAT GROWS THE EVENT LOG.
--
-- The machine's log (`LocState.ev-log`) is the history the interpretation
-- answers a call against, so a fragment's obligation states how its run grew
-- the log (`IRObsCorrect.Interface`, `ValueRealized.log`). Only a SigOp step
-- appends to it (`exec-abstract (instr-sigop si)`); every other instruction
-- leaves it alone. This module says so once, per instruction, so the
-- obligation clauses cite it instead of normalising through each
-- instruction's helpers.
--
-- `LogFree` excludes the SigOp step (it has its own equation).
------------------------------------------------------------------------

module Once.CCC.Machine.FlatLog where

open import Data.Unit.Base using (⊤)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Empty using (⊥)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List)
open import Data.Bool.Base using (Bool; true; false)
open import Once.Type using (fits-int; fits-float)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.ListOpKeeps
import Once.CCC.Machine.PushPop as PP
open import Once.Memory.HeapAddress using (sucHL)
open AllocState using (current-frame)
open LocState using (regs; heapMem)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic; ValueLocation)
open import Once.CCC.Machine.Flat

LogFree : AbstractInstr → Set
LogFree (instr-sigop _)         = ⊥
{-# CATCHALL #-}
LogFree _                       = ⊤

module LogPres {FS : FrameSemantics} where
  open MemOps {FS}
  open ExecFinal {FS}
  open AbstractExec {FS}
  open FlatMachine {FS}
  open FlatState using (floc; fret; fclosure; falloc)

  private
    log : LocState FS → List _
    log = LocState.ev-log

  -- The helpers, each by its own cases (they dispatch on a read or a
  -- resolution, which a variable does not reduce).
  writeLoc-log : ∀ (s : LocState FS) loc v → log (writeLoc s loc v) ≡ log s
  writeLoc-log s (AtStack f k)  v                      = refl
  writeLoc-log s (AtDynamic hl) (SV-Ptr (AtStack _ _)) = refl
  writeLoc-log s (AtDynamic hl) (SV-Ptr (AtDynamic _)) = refl
  writeLoc-log s (AtDynamic hl) (SV-Tag _)             = refl
  writeLoc-log s (AtDynamic hl) (SV-Lit _ _)           = refl
  writeLoc-log s (AtDynamic hl) (SV-Code _)            = refl

  load-with-log : ∀ dst (mv : Maybe (StoredValue FS)) s → log (exec-load-with-value dst mv s) ≡ log s
  load-with-log dst (just v) s = refl
  load-with-log dst nothing  s = refl

  load-via-log : ∀ dst (ml : Maybe (ValueLocation FS)) s → log (exec-load-via-resolved dst ml s) ≡ log s
  load-via-log dst (just loc) s = load-with-log dst (readLoc s loc) s
  load-via-log dst nothing    s = refl

  store-via-log : ∀ (ml : Maybe (ValueLocation FS)) v s → log (exec-store-via-resolved ml v s) ≡ log s
  store-via-log (just loc) v s = writeLoc-log s loc v
  store-via-log nothing    v s = refl

  -- D769: the record's loads and stores (a cleared bit, a forgotten word)
  rec-load-log : ∀ dst k (ml : Maybe (ValueLocation FS)) s → log (rec-load dst k ml s) ≡ log s
  rec-load-log dst k (just loc) s = go (readLoc s loc) (LocState.rdead s k)
    where
      go : ∀ mv d → log (rec-load-value dst mv d s) ≡ log s
      go (just v) d     = refl
      go nothing  true  = refl
      go nothing  false = refl
  rec-load-log dst k nothing    s = refl

  rec-store-log : ∀ k (ml : Maybe (ValueLocation FS)) b v s → log (rec-store k ml b v s) ≡ log s
  rec-store-log k ml true  v s = store-via-log ml v s
  rec-store-log k (just (AtDynamic hl)) false v s = refl
  rec-store-log k (just (AtStack _ _))  false v s = refl
  rec-store-log k nothing               false v s = refl

  -- Plan 0.123 B.4 R1: the offset forms.
  load-at-log : ∀ k dst (ml : Maybe (ValueLocation FS)) s → log (exec-load-at-resolved k dst ml s) ≡ log s
  load-at-log k dst (just loc) s = load-with-log dst (readLoc s (offsetLoc loc k)) s
  load-at-log k dst nothing    s = refl

  store-in-block-log : ∀ ok (loc : ValueLocation FS) v s → log (exec-store-in-block ok loc v s) ≡ log s
  store-in-block-log true  loc v s = writeLoc-log s loc v
  store-in-block-log false loc v s = refl

  store-at-log : ∀ bs k (ml : Maybe (ValueLocation FS)) v s → log (exec-store-at-resolved bs k ml v s) ≡ log s
  store-at-log bs k (just loc) v s = store-in-block-log (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) v s
  store-at-log bs k nothing    v s = refl

  addr-in-block-log : ∀ dst ok (loc : ValueLocation FS) s → log (exec-addr-in-block dst ok loc s) ≡ log s
  addr-in-block-log dst true  loc s = refl
  addr-in-block-log dst false loc s = refl

  addr-at-log : ∀ dst bs k (ml : Maybe (ValueLocation FS)) s → log (exec-addr-at-resolved dst bs k ml s) ≡ log s
  addr-at-log dst bs k (just loc) s = addr-in-block-log dst (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) s
  addr-at-log dst bs k nothing    s = refl

  -- D527: a load or a store, by its operand, whichever register it uses
  src-log : ∀ (src : Src) r s alloc → log (load-src src r s alloc) ≡ log s
  src-log (s-reg _)            r s alloc = refl
  src-log (s-word (p-slot k))  r s alloc = load-with-log r (readLoc s (AtStack (current-frame alloc) k)) s
  src-log (s-word (p-at r′ k)) r s alloc = load-at-log k r (ExecFinal.frame-gate {FS} alloc k (sv-as-loc (readReg (regs s) r′))) s
  src-log (s-word (p-rec k))   r s alloc = rec-load-log r k (ExecFinal.rec-gate {FS} alloc k) s
  src-log (s-addr-slot _)      r s alloc = refl
  src-log (s-addr-at r′ k)     r s alloc = addr-at-log r (AllocState.block-size alloc) k (ExecFinal.heap-gate {FS} (sv-as-loc (readReg (regs s) r′))) s
  src-log (s-tag _)            r s alloc = refl
  src-log (s-const _ _)        r s alloc = refl
  src-log (s-code _)           r s alloc = refl

  place-log : ∀ r (pl : Place) s alloc → log (store-place r pl s alloc) ≡ log s
  place-log r (p-slot k)  s alloc = writeLoc-log s (AtStack (current-frame alloc) k) (readReg (regs s) r)
  place-log r (p-at r′ k) s alloc = store-at-log (ExecFinal.live-size {FS} alloc) k (ExecFinal.frame-gate {FS} alloc k (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s
  place-log r (p-rec k)   s alloc = rec-store-log k (ExecFinal.rec-gate {FS} alloc k) (reg-ok (regs s) r) (readReg (regs s) r) s

  -- ONE STEP OF THE STRUCTURED MACHINE leaves the log alone, unless it calls.
  exec-abstract-log : ∀ (i : AbstractInstr) → LogFree i → ∀ s alloc
                    → log (proj₁ (exec-abstract i s alloc)) ≡ log s
  exec-abstract-log (instr-load src r) _ s alloc = guard-keeps (λ x → log x ≡ log s) (load-ok? src r s) s (load-src src r s alloc) refl (src-log src r s alloc)
  exec-abstract-log (instr-store r pl) _ s alloc = guard-keeps (λ x → log x ≡ log s) (store-ok? r pl s) s (store-place r pl s alloc) refl (place-log r pl s alloc)
  exec-abstract-log instr-call-closure       _ s alloc = refl
  exec-abstract-log (instr-sigop si)         () s alloc
  exec-abstract-log instr-save-closure-reg   _ s alloc = refl
  exec-abstract-log (instr-alloc-heap ar n)     _ s alloc = refl
  exec-abstract-log (instr-reg-op op)        _ s alloc = refl
  exec-abstract-log (instr-free-heap n)      _ s alloc = refl
  exec-abstract-log (instr-room n)      _ s alloc = refl
  -- D633: the chain free writes the heap, or faults
  exec-abstract-log (instr-free-chain n cf cl) _ s alloc = chain-keeps log (λ _ _ → refl) (λ _ → refl) n (suc (AllocState.next-heap-ref alloc)) (readReg (regs s) cf) (readReg (regs s) cl) s alloc
  exec-abstract-log (instr-ctrl c)           _ s alloc = refl
  exec-abstract-log (instr-list k)           _ s alloc = Once.CCC.Machine.ListOpKeeps.list-keeps log (λ _ _ → refl) (λ _ _ _ → refl) (λ _ → refl) k s alloc

  -- The control helpers of the flat machine, by their own cases.
  private
    flog : FlatState → List _
    flog fs = log (floc fs)

  do-jump-log : ∀ (mj : Maybe _) fs → flog (do-jump mj fs) ≡ flog fs
  do-jump-log (just pc') fs = refl
  do-jump-log nothing    fs = refl

  do-branch-at-log : ∀ b (mj : Maybe _) fs → flog (do-branch-at b mj fs) ≡ flog fs
  do-branch-at-log true  mj fs = do-jump-log mj fs
  do-branch-at-log false mj fs = refl

  -- D367: the guarded tag branch and `out-nz`
  do-test-log : ∀ (mb : Maybe Bool) n prog fs → flog (do-branch-test mb n prog fs) ≡ flog fs
  do-test-log (just b) n prog fs = do-branch-at-log b (find-label prog n) fs
  do-test-log nothing  n prog fs = refl

  do-nz-log : ∀ (v : StoredValue FS) fs → flog (do-nz v fs) ≡ flog fs
  do-nz-log (SV-Lit fits-int _)   fs = straight-keeps (λ t → flog t ≡ flog fs) (instr-reg-op out-nz) fs refl refl
  do-nz-log (SV-Lit fits-float _) fs = refl
  do-nz-log (SV-Tag _)            fs = refl
  do-nz-log (SV-Ptr _)            fs = refl
  do-nz-log (SV-Code _)           fs = refl

  do-ret-log : ∀ (b : ℕ) (rl : List _) fs → flog (do-ret b rl fs) ≡ flog fs
  do-ret-log b rl fs = do-ret-keeps (λ s → flog s ≡ flog fs) b rl fs refl (λ _ _ _ _ → refl)

  do-call-at-log : ∀ (mj : Maybe _) fs → flog (do-call-at mj fs) ≡ flog fs
  do-call-at-log (just j) fs = refl
  do-call-at-log nothing  fs = refl

  do-call-code-log : ∀ prog (mv : Maybe (StoredValue FS)) fs → flog (do-call-code prog mv fs) ≡ flog fs
  do-call-code-log prog (just (SV-Code ℓ))  fs = do-call-at-log (find-thunk prog ℓ) fs
  do-call-code-log prog (just (SV-Tag _))   fs = refl
  do-call-code-log prog (just (SV-Lit _ _)) fs = refl
  do-call-code-log prog (just (SV-Ptr _))   fs = refl
  do-call-code-log prog nothing             fs = refl

  do-call-sv-log : ∀ prog (v : StoredValue FS) fs → flog (do-call-sv prog v fs) ≡ flog fs
  do-call-sv-log prog (SV-Ptr (AtDynamic hl)) fs = do-call-code-log prog (heapMem (floc fs) (sucHL hl)) fs
  do-call-sv-log prog (SV-Ptr (AtStack _ _))  fs = refl
  do-call-sv-log prog (SV-Tag _)              fs = refl
  do-call-sv-log prog (SV-Lit _ _)            fs = refl
  do-call-sv-log prog (SV-Code _)             fs = refl

  -- ONE STEP OF THE FLAT MACHINE leaves the log alone, unless it calls.
  flat-exec-instr-log : ∀ (i : AbstractInstr) → LogFree i → ∀ prog fs
                      → flog (flat-exec-instr i prog fs) ≡ flog fs
  flat-exec-instr-log (instr-load src r) lf prog fs = straight-keeps (λ t → flog t ≡ flog fs) (instr-load src r) fs (exec-abstract-log (instr-load src r) lf (floc fs) (falloc fs)) refl
  flat-exec-instr-log (instr-store r pl) lf prog fs = straight-keeps (λ t → flog t ≡ flog fs) (instr-store r pl) fs (exec-abstract-log (instr-store r pl) lf (floc fs) (falloc fs)) refl
  flat-exec-instr-log (instr-ctrl (c-label _))               _ prog fs = refl
  flat-exec-instr-log (instr-ctrl (c-entry _ b))             _ prog fs = refl
  flat-exec-instr-log (instr-ctrl (c-start b rsv))             _ prog fs = refl
  flat-exec-instr-log (instr-ctrl c-leave)                   _ prog fs = refl
  flat-exec-instr-log (instr-ctrl (c-call-fn f))             _ prog fs = do-call-at-log (find-fn prog f) fs
  flat-exec-instr-log (instr-ctrl (c-ret b))                 _ prog fs = do-ret-log b (fret fs) fs
  flat-exec-instr-log (instr-ctrl (c-jmp n))                 _ prog fs = do-jump-log (find-label prog n) fs
  flat-exec-instr-log (instr-ctrl (c-branch-tag-zero n))     _ prog fs =
    do-test-log (tag-test (flat-read-tag (falloc fs) (floc fs))) n prog fs
  flat-exec-instr-log instr-call-closure                     _ prog fs = do-call-sv-log prog (fclosure fs) fs
  flat-exec-instr-log instr-save-closure-reg                 _ prog fs = save-keeps (λ t → flog t ≡ flog fs) (regRd (floc fs) Input1) fs refl refl
  flat-exec-instr-log (instr-sigop si)         () prog fs
  flat-exec-instr-log (instr-alloc-heap ar n)     lf prog fs = straight-keeps (λ t → flog t ≡ flog fs) (instr-alloc-heap ar n) fs (exec-abstract-log (instr-alloc-heap ar n) lf (floc fs) (falloc fs)) refl
  flat-exec-instr-log (instr-reg-op out-nz)    lf prog fs = do-nz-log (readReg (regs (floc fs)) Output) fs
  flat-exec-instr-log (instr-reg-op out-z)     lf prog fs = straight-keeps (λ t → flog t ≡ flog fs) (instr-reg-op out-z) fs refl refl
  flat-exec-instr-log (instr-reg-op (r-dead d₀))     lf prog fs = straight-keeps (λ t → flog t ≡ flog fs) (instr-reg-op (r-dead d₀)) fs refl refl
  flat-exec-instr-log (instr-free-heap n)      lf prog fs =
    straight-keeps (λ t → flog t ≡ flog fs) (instr-free-heap n) fs
      (exec-abstract-log (instr-free-heap n) lf (floc fs) (falloc fs))
      refl
  flat-exec-instr-log (instr-room n)           lf prog fs = exec-abstract-log (instr-room n) lf (floc fs) (falloc fs)
  -- D629/D628/D633: a register's test, a register SigOp, the chain free
  flat-exec-instr-log (instr-ctrl (c-branch-reg r z n)) _ prog fs =
    do-test-log (polar z (reg-test (falloc fs) (floc fs) r)) n prog fs
  flat-exec-instr-log (instr-reg-op (r-sigop si as d)) lf prog fs =
    straight-keeps (λ t → flog t ≡ flog fs) (instr-reg-op (r-sigop si as d)) fs
      (exec-abstract-log (instr-reg-op (r-sigop si as d)) lf (floc fs) (falloc fs)) refl
  flat-exec-instr-log (instr-free-chain n cf cl)     lf prog fs =
    straight-keeps (λ t → flog t ≡ flog fs) (instr-free-chain n cf cl) fs
      (exec-abstract-log (instr-free-chain n cf cl) lf (floc fs) (falloc fs)) refl
  -- plan 0.159: the words pushed, the free list held in the loop's registers
  flat-exec-instr-log (instr-ctrl (c-push r))      _ prog fs = PP.push-keeps (λ t → flog t ≡ flog fs) r fs (λ _ _ → refl) refl
  flat-exec-instr-log (instr-ctrl (c-keep r))      _ prog fs = PP.push-keeps (λ t → flog t ≡ flog fs) r fs (λ _ _ → refl) refl
  flat-exec-instr-log (instr-ctrl (c-push-at r k)) _ prog fs = PP.push-at-keeps (λ t → flog t ≡ flog fs) r k fs (λ _ _ → refl) refl refl
  flat-exec-instr-log (instr-ctrl (c-pop r))       _ prog fs =
    PP.pop-keeps (λ t → flog t ≡ flog fs) r fs (λ _ → PP.pop-mem-keeps log (λ _ _ → refl) (λ _ → refl) r (LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0) (floc fs)) refl
  flat-exec-instr-log (instr-ctrl (c-call-top f))  _ prog fs = do-call-at-log (find-fn prog f) fs
  flat-exec-instr-log (instr-reg-op (r-bit d₀))    lf prog fs = straight-keeps (λ t → flog t ≡ flog fs) (instr-reg-op (r-bit d₀)) fs refl refl
  flat-exec-instr-log (instr-list k)               lf prog fs =
    straight-keeps (λ t → flog t ≡ flog fs) (instr-list k) fs (exec-abstract-log (instr-list k) lf (floc fs) (falloc fs)) refl
