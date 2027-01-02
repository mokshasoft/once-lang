-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedFault — plan 0.159 step 4a (3f): ★ A FRAMED BODY'S STEP THAT HALTS HAS FAULTED
-- (`flt-steps`). None of its instructions is a SigOp through the buffer, and no other halts without a fault
-- (`Machine.HaltsFaulted`). So a segment that ends halted is a run into a fault, and the emission owes nothing for it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s)
open import Data.List.Base using (List; length)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (EntryId)
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.FramedFault (fmt : TargetNum) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (image : AbstractTrace) (owner : EntryId) where

import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Bool.Properties using (∧-zeroʳ)
open import Data.Nat.Base using (_≡ᵇ_)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.FlatLog using (LogFree)
open import Once.CCC.Machine.HaltsFaulted {FS} using (halts-faulted)
open import Once.LinCore.Core.Syntax fmt using (module Sig)
open Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; module VBlock; _⨾_; jmp; brt; ret; vpop)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst
  using (Framed; f-mov; f-ld; f-st; f-addr; f-alloc; f-freec; f-lit; f-tag; f-code; f-z; f-nz; f-bumpt; f-room; f-fits; f-op; FramedC; c-ins; c-jump; c-brt)
open import Once.LinCore.VCode.Emit.FramedKeep fmt {FS} ldConst fr VP k ro H image using (framed-step)
open import Once.LinCore.VCode.Emit.FramedGood fmt {FS} ldConst fr VP k ro H image owner using (Along)
open AbstractExec {FS} using (exec-abstract)
open FlatMachine {FS} using (gate-ok; tag-test; present)
open Assemble ldConst fr VP k ro H image using (LitC; lcEx)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; jumpS; faultS; blockAt; retS; leaveM; susp)

-- halted, it has faulted (a record: a goal unifies with a lemma's by the memory)
record Flt (m : Mem) : Set where
  constructor flt
  field is-fault : LocState.halted (Mem.loc m) ≡ true → LocState.faulted (Mem.loc m) ≡ true
open Flt

record Fltσ (σ : VState) : Set where
  constructor fltσ
  field at-mem : Flt (VState.vmem σ)
open Fltσ

-- a state that runs
running : ∀ {σ} → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false → Fltσ σ
running h = fltσ (flt (λ q → no (trans (sym h) q)))
  where
    no : ∀ {X : Set} → false ≡ true → X
    no ()

private
  broke : ∀ m → Flt (faultM m)
  broke (mem s al) = flt (λ _ → refl)

  run-flt : ∀ i m → LogFree i → Flt m → Flt (run i m)
  run-flt i (mem s al) l f = go (gate-ok i s al)
    where
      go : ∀ b → Flt (if b then mem (proj₁ (exec-abstract i s al)) (proj₂ (exec-abstract i s al)) else faultM (mem s al))
      go true  = flt (halts-faulted i l s al (is-fault f))
      go false = broke (mem s al)

  inp : ∀ x m → Flt m → Flt (withI x m)
  inp x m f = flt (is-fault f)

  out : ∀ x m → Flt m → Flt (withO x m)
  out x m f = flt (is-fault f)

  opd : ∀ {A : Set} (o : Maybe A) e m (f : A → Env × Mem) → (∀ x → Flt (proj₂ (f x))) → Flt (proj₂ (maybe′ f (e , faultM m) o))
  opd (just x) e m f h = h x
  opd nothing  e m f h = broke m

  if-flt : ∀ (b : Bool) m → Flt m → Flt (if b then m else faultM m)
  if-flt true  m f = f
  if-flt false m f = broke m

nz-flt : ∀ x m → Flt m → Flt (nzRun x m)
nz-flt (SV-Lit fits-int v)   m f = run-flt (instr-reg-op out-nz) (withO (SV-Lit fits-int v) m) _ (out (SV-Lit fits-int v) m f)
nz-flt (SV-Lit fits-float v) m f = broke m
nz-flt (SV-Tag t)            m f = broke m
nz-flt (SV-Ptr l)            m f = broke m
nz-flt (SV-Code c)           m f = broke m

-- ★ one instruction
flt-ins : LitC → ∀ {i} → Framed i → ∀ e m → Flt m → Flt (proj₂ (stepI i e m))
flt-ins lc (f-mov d s)     e m f = opd (e s) e m _ (λ x → f)
flt-ins lc (f-ld d p j)    e m f = opd (e p) e m _ (λ x → run-flt (load-at j) (withI x m) _ (inp x m f))
flt-ins lc (f-st p j s)    e m f = opd (e p) e m _ (λ x → opd (e s) e m _ (λ y → run-flt (store-at j) (withO y (withI x m)) _ (out y (withI x m) (inp x m f))))
flt-ins lc (f-addr d p j)  e m f = opd (e p) e m _ (λ x → run-flt (addr-at j) (withI x m) _ (inp x m f))
flt-ins lc (f-alloc d j)   e m f = run-flt (instr-alloc-heap Output j) m _ f
flt-ins lc (f-freec a l j) e m f =
  opd (e a) e m _ (λ x → opd (e l) e m _ (λ y → run-flt (instr-free-chain j Output Input1) (withI y (withO x m)) _ (inp y (withO x m) (out x m f))))
flt-ins lc (f-lit d v _)   e m f = run-flt (ldConst v) m (subst LogFree (sym (proj₂ (proj₂ (proj₂ (lcEx lc v))))) _) f
flt-ins lc (f-tag d t)     e m f = run-flt (instr-load-tag-lit t) m _ f
flt-ins lc (f-code d ℓ)    e m f = run-flt (instr-load-code-addr ℓ) m _ f
flt-ins lc (f-z d s)       e m f = opd (e s) e m _ (λ x → run-flt (instr-reg-op out-z) (withO x m) _ (out x m f))
flt-ins lc (f-nz d s)      e m f = opd (e s) e m _ (λ x → nz-flt x m f)
flt-ins lc (f-bumpt d j)   e m f = run-flt (instr-list (l-bumpt Output j)) m _ f
flt-ins lc (f-room j)      e m f = run-flt (instr-list (l-room j)) m _ f
flt-ins lc f-fits          e m f = run-flt (instr-list l-fits) m _ f
flt-ins lc (f-op s as rs q) e m f = opd (gets e as) e m _
  (λ ws → subst (λ r → Flt (proj₂ r)) (sym (cong (λ b → if b then wordRun s ws m else opRun s ws (length rs) m) q)) (if-flt (present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws)) m f))

private
  σ-if : ∀ (b : Bool) {σ τ} → Fltσ σ → Fltσ τ → Fltσ (if b then σ else τ)
  σ-if true  p q = p
  σ-if false p q = q

  faulted-at : ∀ σ → Fltσ (faultS σ)
  faulted-at σ = fltσ (broke (VState.vmem σ))

  jump-flt : ∀ σ l as → Fltσ σ → Fltσ (jumpS σ l as)
  jump-flt σ l as f = at (blockAt (VState.blocks σ) l)
    where
      at : ∀ o → Fltσ (maybe′ (λ b → maybe′ (λ ws → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws }) (faultS σ) (gets (VState.env σ) as)) (faultS σ) o)
      at (just b) = to (gets (VState.env σ) as)
        where
          to : ∀ o → Fltσ (maybe′ (λ ws → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws }) (faultS σ) o)
          to (just ws) = fltσ (at-mem f)
          to nothing   = faulted-at σ
      at nothing  = faulted-at σ

-- ★ one step
flt-step : LitC → ∀ {σ} → FramedC fr VP (VState.code σ) → Fltσ σ → Fltσ (stepS VP σ)
flt-step lc {vstate frm bl (i ⨾ c) e m st} (c-ins F) f =
  subst Fltσ (sym (framed-step F frm bl c e m st)) (σ-if (LocState.halted (Mem.loc m)) f (fltσ (flt-ins lc F e m (at-mem f))))
flt-step lc {σ@(vstate frm bl (jmp l as) e m st)} c-jump f = σ-if (LocState.halted (Mem.loc m)) f (jump-flt σ l as f)
flt-step lc {σ@(vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)} c-brt f = σ-if (LocState.halted (Mem.loc m)) f (go (e t))
  where
    two : ∀ o → Fltσ (maybe′ (λ z → if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) (faultS σ) o)
    two (just z) = σ-if z (jump-flt σ l₀ a₀ f) (jump-flt σ l₁ a₁ f)
    two nothing  = faulted-at σ
    go : ∀ o → Fltσ (maybe′ (λ x → maybe′ (λ z → if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) (faultS σ) (tag-test (just x))) (record σ { vmem = faultM m }) o)
    go (just x) = two (tag-test (just x))
    go nothing  = fltσ (broke m)

-- ★★ several
flt-steps : LitC → ∀ n {σ} → Along n σ → Fltσ σ → Fltσ (stepsS VP n σ)
flt-steps lc zero    L f = f
flt-steps lc (suc n) {σ} L f = flt-steps lc n (λ j l → L (suc j) (s≤s l)) (flt-step lc {σ} (L 0 (s≤s z≤n)) f)

----------------------------------------------------------------------
-- ★ a return, and a pop
----------------------------------------------------------------------

private
  leave-flt : ∀ b m → Flt m → Flt (leaveM b m)
  leave-flt b (mem s al) f = go (FlatMachine.by-call {FS} (AllocState.marks al) ∧ (b ≡ᵇ AllocState.frame-slots al))
    where
      go : ∀ c → Flt (if c then mem s (FlatMachine.leave-frame {FS} al) else faultM (mem s al))
      go true  = flt (is-fault f)
      go false = broke (mem s al)

  pop-flt : ∀ m → Flt m → Flt (popM m)
  pop-flt (mem s al) f = go ((AllocState.frame-slots al ≡ᵇ 1) ∧ FlatMachine.by-push {FS} (AllocState.saved-frames al) (AllocState.marks al))
    where
      word : ∀ o → Flt (mem (FlatMachine.pop-mem {FS} Output o s) (FlatMachine.leave-frame {FS} al))
      word (just _) = flt (is-fault f)
      word nothing  = flt (λ _ → refl)
      go : ∀ c → Flt (if c then mem (FlatMachine.pop-mem {FS} Output (LocState.stackMem s (AllocState.current-frame al) 0) s) (FlatMachine.leave-frame {FS} al) else faultM (mem s al))
      go true  = word (LocState.stackMem s (AllocState.current-frame al) 0)
      go false = broke (mem s al)

flt-ret : ∀ {frm bl xs e m st} → Fltσ (vstate frm bl (ret xs) e m st) → Fltσ (stepS VP (vstate frm bl (ret xs) e m st))
flt-ret {frm} {bl} {xs} {e} {m} {st} f = σ-if (LocState.halted (Mem.loc m)) f (to st (gets e xs))
  where
    σ = vstate frm bl (ret xs) e m st
    to : ∀ st′ o → Fltσ (retS σ st′ o)
    to []                      o         = faulted-at σ
    to (susp b bl′ e′ c rs ∷ _) nothing   = faulted-at σ
    to (susp b bl′ e′ c rs ∷ _) (just ws) = fltσ (leave-flt frm m (at-mem f))

flt-pop : ∀ {frm bl d c e m st} → Fltσ (vstate frm bl (vpop d ⨾ c) e m st) → Fltσ (stepS VP (vstate frm bl (vpop d ⨾ c) e m st))
flt-pop {m = m} f = σ-if (LocState.halted (Mem.loc m)) f (fltσ (pop-flt m (at-mem f)))

-- ★ a pop where the frame in force is no pushed one stops, a return where it is one
pop-stops : ∀ {frm bl d c e s al st} → FlatMachine.by-push {FS} (AllocState.saved-frames al) (AllocState.marks al) ≡ false
          → LocState.halted (Mem.loc (VState.vmem (stepS VP (vstate frm bl (vpop d ⨾ c) e (mem s al) st)))) ≡ true
pop-stops {frm} {bl} {d} {c} {e} {s} {al} {st} n = go (LocState.halted s) refl
  where
    m = mem s al
    m′ = popM m
    taken : Mem
    taken = mem (FlatMachine.pop-mem {FS} Output (LocState.stackMem s (AllocState.current-frame al) 0) s) (FlatMachine.leave-frame {FS} al)
    no : (AllocState.frame-slots al ≡ᵇ 1) ∧ FlatMachine.by-push {FS} (AllocState.saved-frames al) (AllocState.marks al) ≡ false
    no = trans (cong ((AllocState.frame-slots al ≡ᵇ 1) ∧_) n) (∧-zeroʳ _)
    go : ∀ b → LocState.halted s ≡ b
       → LocState.halted (Mem.loc (VState.vmem (if b then vstate frm bl (vpop d ⨾ c) e m st else vstate frm bl c (proj₁ (named d e m′)) m′ st))) ≡ true
    go true  h = h
    go false h = cong (λ c → LocState.halted (Mem.loc (if c then taken else faultM m))) no

ret-stops : ∀ {frm bl xs e s al st} → FlatMachine.by-call {FS} (AllocState.marks al) ≡ false
          → LocState.halted (Mem.loc (VState.vmem (stepS VP (vstate frm bl (ret xs) e (mem s al) st)))) ≡ true
ret-stops {frm} {bl} {xs} {e} {s} {al} {st} n = go (LocState.halted s) refl
  where
    σ = vstate frm bl (ret xs) e (mem s al) st
    to : ∀ st′ o → LocState.halted (Mem.loc (VState.vmem (retS σ st′ o))) ≡ true
    to []                      o         = refl
    to (susp b bl′ e′ c rs ∷ _) nothing   = refl
    to (susp b bl′ e′ c rs ∷ _) (just ws) = cong (λ c → LocState.halted (Mem.loc (if c ∧ (frm ≡ᵇ AllocState.frame-slots al) then mem s (FlatMachine.leave-frame {FS} al) else faultM (mem s al)))) n
    go : ∀ b → LocState.halted s ≡ b → LocState.halted (Mem.loc (VState.vmem (if b then σ else retS σ st (gets e xs)))) ≡ true
    go true  h = h
    go false h = to st (gets e xs)
