-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedGood — plan 0.159 step 4a (3e): SEVERAL VCODE STEPS, THE PUSHED FRAMES ON. The step theorem answers a
-- fused pair with a segment of two or three VCode steps, its relation at the ends only. With the frames on each step is the plain
-- one's (`FramedMem.stepS-onto`) where no name holds a stack pointer; that is kept by every step (`good-step`), or the machine has
-- halted and stays. So a segment runs alike (`steps-onto`), slot 0 of every frame kept (`steps-k0`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.List.Base using (List; []; _∷_; length)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.FramedGood (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
  (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ)) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ)
  (image : AbstractTrace) (owner : EntryId) where

import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.SigOp.Info using (module SigOpInfo; effect)
open import Once.Type using (fits-in-reg?)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.Syntax fmt using (module Sig)
open Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; module VBlock; VCode; _⨾_; jmp; brt)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-tag; ns-code; ns-lit; ns-heap; HeapNS; module Words)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.Load fmt {FS} using (module LoadStep)
open import Once.LinCore.VCode.Emit.Addr fmt {FS} using (module AddrStep)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open import Once.LinCore.VCode.Emit.Free fmt {FS} using (module FreeStep)
open import Once.LinCore.VCode.Emit.Z fmt {FS} using (module ZStep)
open import Once.LinCore.VCode.Emit.Nz fmt {FS} using (module NzStep)
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module VopStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst
  using (Framed; NSE; f-mov; f-ld; f-st; f-addr; f-alloc; f-freec; f-lit; f-tag; f-code; f-z; f-nz; f-bumpt; f-room; f-fits; f-op; FramedC; c-ins; c-jump; c-brt; ontoV; stepS-onto)
open import Once.LinCore.VCode.Emit.FramedKeep fmt {FS} ldConst fr VP k ro H image using (framed-step; step-framed)
open Assemble ldConst fr VP k ro H image using (LitC; lcEx)
open VStack ldConst using (Keep0; keep0-refl; keep0-trans)
open Words ldConst using (OutNS; run-ns; run-hns)
open LoadStep ldConst k ro 0 owner 0 (λ _ → 0) [] using (vld-ns; vld-hns)
open AddrStep ldConst k ro 0 owner 0 (λ _ → 0) [] using (vaddr-ns; vaddr-hns)
open StoreStep ldConst k ro 0 owner 0 (λ _ → 0) [] using (vst-hns)
open FreeStep ldConst k ro 0 owner 0 (λ _ → 0) [] using (vfreec-hns)
open ZStep ldConst k ro 0 owner 0 (λ _ → 0) [] using (z-ns; z-hns)
open NzStep ldConst k ro 0 owner 0 (λ _ → 0) [] using (nz-ns; nz-hns)
open VopStep ldConst k ro 0 owner 0 (λ _ → 0) [] using (gets-ns; wr-hns)
open OpStep ldConst k ro 0 owner 0 (λ _ → 0) [] using (sets-ns)
open RegAns ldConst using (rv-ns)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; stepI; set; sets; gets; outOf; named; run; withI; zRun; nzRun; opRun; faultM; vopRun; wordRun; pureW)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; jumpS; faultS; blockAt)

-- no name and no heap word a stack pointer, or halted
Good : Env → Mem → Set
Good e m = LocState.halted (Mem.loc m) ≡ true ⊎ (NSE e × HeapNS (Mem.loc m))

private
  set-ns : ∀ e d w → NSE e → NS w → NSE (set e d w)
  set-ns e d w n nw = sets-ns e (d ∷ []) (w ∷ []) n (nw ∷ [])

  -- an instruction that names its `Output`
  nam : ∀ d e m → OutNS m → NSE e → HeapNS (Mem.loc m) → Good (proj₁ (named d e m)) (proj₂ (named d e m))
  nam d e m o n h = by (LocState.halted (Mem.loc m)) refl
    where
      by : ∀ b → LocState.halted (Mem.loc m) ≡ b → Good (set e d (outOf m)) m
      by true  q = inj₁ q
      by false q = inj₂ (set-ns e d (outOf m) n (o q) , h)

  P2 : Env × Mem → Set
  P2 r = Good (proj₁ r) (proj₂ r)

  -- an operand's word, or a fault
  opd : ∀ e n m (f : StoredValue FS → Env × Mem) → (∀ x → e n ≡ just x → P2 (f x)) → P2 (maybe′ f (e , faultM m) (e n))
  opd e n m f h = go (e n) refl
    where
      go : ∀ o → e n ≡ o → P2 (maybe′ f (e , faultM m) o)
      go (just x) q = h x q
      go nothing  q = inj₁ refl

-- ★ one instruction
good-ins : LitC → ∀ {i} → Framed i → ∀ e m → NSE e → HeapNS (Mem.loc m) → P2 (stepI i e m)
good-ins lc (f-mov d s)     e m n h = opd e s m _ (λ x q → inj₂ (set-ns e d x n (n s x q) , h))
good-ins lc (f-ld d p j)    e m n h = opd e p m _ (λ x q → nam d e (run (load-at j) (withI x m)) (vld-ns x j m (n p x q) h) n (vld-hns x j m h))
good-ins lc (f-st p j s)    e m n h = opd e p m _ (λ x q → opd e s m _ (λ y r → inj₂ (n , vst-hns x y j m (n p x q) (n s y r) h)))
good-ins lc (f-addr d p j)  e m n h = opd e p m _ (λ x q → nam d e (run (addr-at j) (withI x m)) (vaddr-ns x j m) n (vaddr-hns x j m h))
good-ins lc (f-alloc d j)   e (mem s al) n h =
  nam d e (run (instr-alloc-heap Output j) (mem s al)) (run-ns (instr-alloc-heap Output j) s al (λ _ → ns-heap)) n (run-hns (instr-alloc-heap Output j) s al h (λ z → z))
good-ins lc (f-freec f l j) e m n h = opd e f m _ (λ x q → opd e l m _ (λ y r → inj₂ (n , vfreec-hns x y j m h)))
good-ins lc (f-lit d v _)   e (mem s al) n h =
  nam d e (run (ldConst v) (mem s al)) (subst (λ I → OutNS (run I (mem s al))) (sym eq) (run-ns (instr-load-const p x) s al (λ _ → ns-lit))) n
            (subst (λ I → HeapNS (Mem.loc (run I (mem s al)))) (sym eq) (run-hns (instr-load-const p x) s al h (λ z → z)))
  where
    L = lcEx lc v
    p = proj₁ (proj₂ L)
    x = proj₁ (proj₂ (proj₂ L))
    eq = proj₂ (proj₂ (proj₂ L))
good-ins lc (f-tag d t)     e (mem s al) n h =
  nam d e (run (instr-load-tag-lit t) (mem s al)) (run-ns (instr-load-tag-lit t) s al (λ _ → ns-tag)) n (run-hns (instr-load-tag-lit t) s al h (λ z → z))
good-ins lc (f-code d ℓ)    e (mem s al) n h =
  nam d e (run (instr-load-code-addr ℓ) (mem s al)) (run-ns (instr-load-code-addr ℓ) s al (λ _ → ns-code)) n (run-hns (instr-load-code-addr ℓ) s al h (λ z → z))
good-ins lc (f-z d s)       e m n h = opd e s m _ (λ x q → nam d e (zRun x m) (z-ns x m) n (z-hns x m h))
good-ins lc (f-nz d s)      e m n h = opd e s m _ (λ x q → nam d e (nzRun x m) (nz-ns x m) n (nz-hns x m h))
good-ins lc (f-bumpt d j)   e (mem s al) n h =
  nam d e (run (instr-list (l-bumpt Output j)) (mem s al)) (run-ns (instr-list (l-bumpt Output j)) s al (λ _ → ns-heap)) n (run-hns (instr-list (l-bumpt Output j)) s al h (λ z → z))
good-ins lc (f-room j)      e (mem s al) n h = inj₂ (n , run-hns (instr-list (l-room j)) s al h (λ z → z))
good-ins lc f-fits          e (mem s al) n h = inj₂ (n , run-hns (instr-list l-fits) s al h (λ z → z))
good-ins lc (f-op s as rs q) e m n h = go (gets e as)
  where
    si = Sig.info s
    go : ∀ o → P2 (maybe′ (λ ws → let r = vopRun s ws (length rs) m in sets e rs (proj₁ r) , proj₂ r) (e , faultM m) o)
    go nothing   = inj₁ refl
    go (just ws) = subst (λ r → P2 (sets e rs (proj₁ r) , proj₂ r)) (sym (cong (λ b → if b then wordRun s ws m else opRun s ws (length rs) m) q))
                         (inj₂ (sets-ns e rs (proj₁ (wordRun s ws m)) n (rv-ns si (effect si) (fits-in-reg? (Sig.sB s)) (decodeWs (SigOpInfo.baseA si) ws) ∷ []) , wr-hns s ws m h))

GoodS : VState → Set
GoodS σ = Good (VState.env σ) (VState.vmem σ)

private
  ite : ∀ {X : Set} {b} {x y : X} → b ≡ true → (if b then x else y) ≡ x
  ite refl = refl

  halt-good : ∀ b {σ τ} → LocState.halted (Mem.loc (VState.vmem σ)) ≡ b → (b ≡ false → GoodS τ) → GoodS (if b then σ else τ)
  halt-good true  q g = inj₁ q
  halt-good false q g = g refl

  faulted : ∀ σ → GoodS (faultS σ)
  faulted σ = inj₁ refl

  jump-good : ∀ σ l as → NSE (VState.env σ) → HeapNS (Mem.loc (VState.vmem σ)) → GoodS (jumpS σ l as)
  jump-good σ l as n h = at (blockAt (VState.blocks σ) l)
    where
      to : ∀ b o → gets (VState.env σ) as ≡ o → GoodS (maybe′ (λ ws → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws }) (faultS σ) o)
      to b (just ws) q = inj₂ (sets-ns (VState.env σ) (VBlock.params b) ws n (gets-ns (VState.env σ) as q n) , h)
      to b nothing   q = faulted σ
      at : ∀ o → GoodS (maybe′ (λ b → maybe′ (λ ws → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) ws }) (faultS σ) (gets (VState.env σ) as)) (faultS σ) o)
      at (just b) = to b _ refl
      at nothing  = faulted σ

-- ★ one step
good-step : LitC → ∀ {σ} → FramedC fr VP (VState.code σ) → GoodS σ → GoodS (stepS VP σ)
good-step lc {σ} F (inj₁ h) = subst GoodS (sym (ite h)) (inj₁ h)
good-step lc {σ@(vstate frm bl (i ⨾ c) e m st)} (c-ins F) (inj₂ (n , h)) =
  subst GoodS (sym (framed-step F frm bl c e m st))
        (halt-good (LocState.halted (Mem.loc m)) {σ} {vstate frm bl c (proj₁ (stepI i e m)) (proj₂ (stepI i e m)) st} refl (λ _ → good-ins lc F e m n h))
good-step lc {σ@(vstate frm bl (jmp l as) e m st)} c-jump (inj₂ (n , h)) =
  halt-good (LocState.halted (Mem.loc m)) {σ} {jumpS σ l as} refl (λ _ → jump-good σ l as n h)
good-step lc {σ@(vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)} c-brt (inj₂ (n , h)) =
  halt-good (LocState.halted (Mem.loc m)) {σ} {to (e t)} refl (λ _ → go (e t))
  where
    arm : Maybe Bool → VState
    arm = maybe′ (λ z → if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) (faultS σ)
    to : Maybe (StoredValue FS) → VState
    to = maybe′ (λ x → arm (FlatMachine.tag-test {FS} (just x))) (record σ { vmem = faultM m })
    two : ∀ o → GoodS (arm o)
    two (just true)  = jump-good σ l₀ a₀ n h
    two (just false) = jump-good σ l₁ a₁ n h
    two nothing      = faulted σ
    go : ∀ o → GoodS (to o)
    go (just x) = two (FlatMachine.tag-test {FS} (just x))
    go nothing  = inj₁ refl

----------------------------------------------------------------------
-- ★★ several steps, each of these forms or from a halted state
----------------------------------------------------------------------

Along : ℕ → VState → Set
Along n σ = ∀ j → j < n → FramedC fr VP (VState.code (stepsS VP j σ))

-- a step with the frames on
step-onto : ∀ A {σ} → FramedC fr VP (VState.code σ) → GoodS σ → stepS VP (ontoV fr VP A σ) ≡ ontoV fr VP A (stepS VP σ)
step-onto A F (inj₁ h)       = trans (ite h) (cong (ontoV fr VP A) (sym (ite h)))
step-onto A F (inj₂ (n , _)) = stepS-onto fr VP A F n

steps-onto : LitC → ∀ A n {σ} → Along n σ → GoodS σ → stepsS VP n (ontoV fr VP A σ) ≡ ontoV fr VP A (stepsS VP n σ)
steps-onto lc A zero    L g = refl
steps-onto lc A (suc n) {σ} L g =
  trans (cong (stepsS VP n) (step-onto A (L 0 (s≤s z≤n)) g))
        (steps-onto lc A n (λ j l → L (suc j) (s≤s l)) (good-step lc {σ} (L 0 (s≤s z≤n)) g))

-- slot 0 of every frame kept
steps-k0 : LitC → ∀ n {σ} → Along n σ → GoodS σ → Keep0 (VState.vmem σ) (VState.vmem (stepsS VP n σ))
steps-k0 lc zero    {σ} L g = keep0-refl (VState.vmem σ)
steps-k0 lc (suc n) {σ} L g =
  keep0-trans {VState.vmem σ} {VState.vmem (stepS VP σ)} {VState.vmem (stepsS VP (suc n) σ)} (one (L 0 (s≤s z≤n)) g)
              (steps-k0 lc n (λ j l → L (suc j) (s≤s l)) (good-step lc {σ} (L 0 (s≤s z≤n)) g))
  where
    one : FramedC fr VP (VState.code σ) → GoodS σ → Keep0 (VState.vmem σ) (VState.vmem (stepS VP σ))
    one F (inj₁ h)       = subst (λ τ → Keep0 (VState.vmem σ) (VState.vmem τ)) (sym (ite h)) (keep0-refl (VState.vmem σ))
    one F (inj₂ (n′ , _)) = step-framed lc {σ} F n′
