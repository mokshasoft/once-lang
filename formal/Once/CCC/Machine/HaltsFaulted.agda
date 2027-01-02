-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.HaltsFaulted — plan 0.159 step 4a (3f): ★ AN INSTRUCTION THAT IS NO SIGOP HALTS ONLY BY A FAULT. `Flt`:
-- halted, it has faulted; so at every state that runs, and each such instruction keeps both flags, or sets both. (A SigOp halts without one, an exit's.)
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Machine.HaltsFaulted {FS : FrameSemantics} where

open import Data.Nat.Base using (suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.FlatLog using (LogFree)
open MemOps {FS}
open ExecFinal {FS}
open AbstractExec {FS}
open LocState using (regs; halted; faulted)

Flt : LocState FS → Set
Flt s = halted s ≡ true → faulted s ≡ true

private
  write-e : ∀ s loc v → Flt s → Flt (writeLoc s loc v)
  write-e s (AtStack f k)  v                      e = e
  write-e s (AtDynamic hl) (SV-Ptr (AtStack _ _)) e = e
  write-e s (AtDynamic hl) (SV-Ptr (AtDynamic _)) e = e
  write-e s (AtDynamic hl) (SV-Tag _)             e = e
  write-e s (AtDynamic hl) (SV-Lit _ _)           e = e
  write-e s (AtDynamic hl) (SV-Code _)            e = e

  load-e : ∀ dst mv s → Flt s → Flt (exec-load-with-value dst mv s)
  load-e dst (just v) s e = e
  load-e dst nothing  s e = λ _ → refl

  load-at-e : ∀ k dst ml s → Flt s → Flt (exec-load-at-resolved k dst ml s)
  load-at-e k dst (just loc) s e = load-e dst (readLoc s (offsetLoc loc k)) s e
  load-at-e k dst nothing    s e = λ _ → refl

  rec-val-e : ∀ dst mv d s → Flt s → Flt (rec-load-value dst mv d s)
  rec-val-e dst (just v) d     s e = e
  rec-val-e dst nothing  true  s e = e
  rec-val-e dst nothing  false s e = λ _ → refl

  rec-ld-e : ∀ dst k ml s → Flt s → Flt (rec-load dst k ml s)
  rec-ld-e dst k (just loc) s e = rec-val-e dst (readLoc s loc) (LocState.rdead s k) s e
  rec-ld-e dst k nothing    s e = λ _ → refl

  addr-e : ∀ dst b loc s → Flt s → Flt (exec-addr-in-block dst b loc s)
  addr-e dst true  loc s e = e
  addr-e dst false loc s e = λ _ → refl

  addr-at-e : ∀ dst bs k ml s → Flt s → Flt (exec-addr-at-resolved dst bs k ml s)
  addr-at-e dst bs k (just loc) s e = addr-e dst (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) s e
  addr-at-e dst bs k nothing    s e = λ _ → refl

  store-in-e : ∀ b loc v s → Flt s → Flt (exec-store-in-block b loc v s)
  store-in-e true  loc v s e = write-e s loc v e
  store-in-e false loc v s e = λ _ → refl

  store-at-e : ∀ bs k ml v s → Flt s → Flt (exec-store-at-resolved bs k ml v s)
  store-at-e bs k (just loc) v s e = store-in-e (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) v s e
  store-at-e bs k nothing    v s e = λ _ → refl

  store-via-e : ∀ ml v s → Flt s → Flt (exec-store-via-resolved ml v s)
  store-via-e (just loc) v s e = write-e s loc v e
  store-via-e nothing    v s e = λ _ → refl

  rec-st-e : ∀ k ml b v s → Flt s → Flt (rec-store k ml b v s)
  rec-st-e k ml                    true  v s e = store-via-e ml v s e
  rec-st-e k (just (AtDynamic hl)) false v s e = e
  rec-st-e k (just (AtStack _ _))  false v s e = λ _ → refl
  rec-st-e k nothing               false v s e = λ _ → refl

  guard-e : ∀ b s x → Flt x → Flt (reg-guard b s x)
  guard-e b s x e = guard-keeps Flt b s x (λ _ → refl) e

  src-e : ∀ (o : Src) r s al → Flt s → Flt (load-src o r s al)
  src-e (s-reg _)            r s al e = e
  src-e (s-word (p-slot k))  r s al e = load-e r (readLoc s (AtStack (AllocState.current-frame al) k)) s e
  src-e (s-word (p-at r′ k)) r s al e = load-at-e k r (frame-gate al k (sv-as-loc (readReg (regs s) r′))) s e
  src-e (s-word (p-rec k))   r s al e = rec-ld-e r k (rec-gate al k) s e
  src-e (s-addr-slot _)      r s al e = e
  src-e (s-addr-at r′ k)     r s al e = addr-at-e r (AllocState.block-size al) k (heap-gate (sv-as-loc (readReg (regs s) r′))) s e
  src-e (s-tag _)            r s al e = e
  src-e (s-const _ _)        r s al e = e
  src-e (s-code _)           r s al e = e

  place-e : ∀ r (p : Place) s al → Flt s → Flt (store-place r p s al)
  place-e r (p-slot k)  s al e = write-e s (AtStack (AllocState.current-frame al) k) (readReg (regs s) r) e
  place-e r (p-at r′ k) s al e = store-at-e (live-size al) k (frame-gate al k (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s e
  place-e r (p-rec k)   s al e = rec-st-e k (rec-gate al k) (reg-ok (regs s) r) (readReg (regs s) r) s e

  link-val-e : ∀ r m s bs → Flt s → Flt (linkVal r m s bs)
  link-val-e r (just v) s bs e = guard-e (reg-rd s r) s _ (store-at-e bs free-link (heap-gate (sv-as-loc (readReg (regs s) r))) v s e)
  link-val-e r nothing  s bs e = λ _ → refl

  link-e : ∀ r h g s bs → Flt s → Flt (linkRec r h g s bs)
  link-e r h (just loc) s bs e = link-val-e r (readLoc s loc) s bs e
  link-e r h nothing    s bs e = λ _ → refl

  next-val-e : ∀ g m s → Flt s → Flt (nextVal g m s)
  next-val-e g (just v) s e = store-via-e g v s e
  next-val-e g nothing  s e = λ _ → refl

  next-e : ∀ g l s → Flt s → Flt (nextAt g l s)
  next-e g (just loc) s e = next-val-e g (readLoc s (offsetLoc loc free-link)) s e
  next-e g nothing    s e = λ _ → refl

-- ★ one instruction
halts-faulted : ∀ i → LogFree i → ∀ s al → Flt s → Flt (proj₁ (exec-abstract i s al))
halts-faulted (instr-load o r)          _ s al e = guard-e (load-ok? o r s) s (load-src o r s al) (src-e o r s al e)
halts-faulted (instr-store r p)         _ s al e = guard-e (store-ok? r p s) s (store-place r p s al) (place-e r p s al e)
halts-faulted instr-call-closure        _ s al e = e
halts-faulted (instr-sigop si)          () s al e
halts-faulted instr-save-closure-reg    _ s al e = e
halts-faulted (instr-alloc-heap r n)    _ s al e = e
halts-faulted (instr-reg-op op)         _ s al e = e
halts-faulted (instr-free-heap n)       _ s al e = e
halts-faulted (instr-room n)            _ s al e = e
halts-faulted (instr-free-chain n f l)  _ s al e =
  chain-ind (λ x _ → Flt x) (λ _ _ _ q → q) (λ _ _ _ _ → refl) n (suc (AllocState.next-heap-ref al)) (readReg (regs s) f) (readReg (regs s) l) s al e
halts-faulted (instr-ctrl c)            _ s al e = e
halts-faulted (instr-list (l-link r h)) _ s al e = link-e r h (rec-gate al h) s (live-size al) e
halts-faulted (instr-list (l-next r h)) _ s al e = guard-e (reg-rd s r) s _ (next-e (rec-gate al h) (heap-gate (sv-as-loc (readReg (regs s) r))) s e)
halts-faulted (instr-list (l-take d n)) _ s al e = e
halts-faulted (instr-list (l-give r n)) _ s al e = e
halts-faulted (instr-list (l-bump r n)) _ s al e = e
halts-faulted (instr-list (l-bumpt r n)) _ s al e = e
halts-faulted (instr-list l-fits)       _ s al e = e
halts-faulted (instr-list (l-room n))   _ s al e = e
