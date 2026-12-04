-- SPDX-License-Identifier: AGPL-3.0-or-later
------------------------------------------------------------------------
-- Plan 0.159 R4 (g) D586: WHERE THE VCODE MACHINE IS — every state's code is a
-- suffix of one function's entry or of one of its blocks, under that
-- function's blocks, and so is every suspended caller's. A fact of the VCode
-- machine alone (no flat machine), kept by every step; with it a running
-- state's buffer needs are its function's (`EmitStepSim.entry-buf`/`block-buf`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VPlaced (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Once.LinCore.Flat using (Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; LocState; module LocState; load-at)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode fmt using (VIns; VCode; VBlock; module VBlock; VFun; module VFun; module Machine; module Step;
  _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vlit; vtag; vcode; vop; vnz; vcall; vcallc)

-- a code's suffixes: itself, and its tail's
data Suffix {N : Set} : VCode N → VCode N → Set where
  here  : ∀ {c} → Suffix c c
  there : ∀ {i c c₀} → Suffix (i ⨾ c) c₀ → Suffix c c₀

-- a block among the blocks
data BlockIn {N : Set} (b : VBlock N) : List (VBlock N) → Set where
  bhere  : ∀ {bs} → BlockIn b (b ∷ bs)
  bthere : ∀ {b′ bs} → BlockIn b bs → BlockIn b (b′ ∷ bs)

-- ★ a code inside function `F`: a suffix of its entry, or of a block's body
Pos : ∀ {N : Set} → VFun N → VCode N → Set
Pos F c = Suffix c (VFun.entry F) ⊎ Σ _ λ b → BlockIn b (VFun.blocks F) × Suffix c (VBlock.body b)

-- under `F`'s blocks, at a position in `F`
PlacedIn : ∀ {N : Set} → VFun N → List (VBlock N) → VCode N → Set
PlacedIn F bl c = bl ≡ VFun.blocks F × Pos F c

pos-tail : ∀ {N} {F : VFun N} {i c} → Pos F (i ⨾ c) → Pos F c
pos-tail (inj₁ s)            = inj₁ (there s)
pos-tail (inj₂ (b , bi , s)) = inj₂ (b , bi , there s)

module Placed {FS : FrameSemantics} {N : Set} (_≟_ : DecidableEquality N)
              (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun N → ℕ) (VP : List (VFun N)) where
  open Machine {FS} {N} _≟_ ldConst fr using (VState; vstate; module VState; Susp; susp; module Susp; stepS;
    blockAt; jumpS; callS; retS; faultS; codeEntry; findFn)
  open Step {FS} {N} _≟_ ldConst using (gets; run; withI; Mem; module Mem)
  open FlatMachine {FS} using (tag-test)

  SPlaced : Susp → Set
  SPlaced sp = Σ _ λ F → PlacedIn F (Susp.sblocks sp) (Susp.scode sp)

  -- ★ THE INVARIANT
  record Placed (σ : VState) : Set where
    constructor placed
    field
      F   : VFun N
      at  : PlacedIn F (VState.blocks σ) (VState.code σ)
      stk : All SPlaced (VState.stack σ)

  private
    ifP : ∀ (Q : VState → Set) {b : Bool} {x y : VState} → Q x → Q y → Q (if b then x else y)
    ifP Q {true}  qx qy = qx
    ifP Q {false} qx qy = qy

    maybeP : ∀ {A : Set} (Q : VState → Set) {f : A → VState} {d : VState} (mb : Maybe A)
           → (∀ a → mb ≡ just a → Q (f a)) → Q d → Q (maybe′ f d mb)
    maybeP Q (just a) qf qd = qf a refl
    maybeP Q nothing  qf qd = qd

    blockAt-in : ∀ bs l {b} → blockAt bs l ≡ just b → BlockIn b bs
    blockAt-in (b ∷ bs) zero    refl = bhere
    blockAt-in (b ∷ bs) (suc l) e    = bthere (blockAt-in bs l e)
    blockAt-in []       l       ()

  -- the same code, blocks and callers: any frame, environment, memory
  same : ∀ {f f′ bl c e e′ m m′ st} → Placed (vstate f bl c e m st) → Placed (vstate f′ bl c e′ m′ st)
  same (placed F a s) = placed F a s

  -- a straight step: the tail
  next : ∀ {f f′ bl i c e e′ m m′ st} → Placed (vstate f bl (i ⨾ c) e m st) → Placed (vstate f′ bl c e′ m′ st)
  next (placed F (q , p) s) = placed F (q , pos-tail {F = F} p) s

  -- a jump: the block's body
  jumpP : ∀ {σ} l as → Placed σ → Placed (jumpS σ l as)
  jumpP {vstate f bl c e m st} l as (placed F (q , p) s) =
    maybeP Placed (blockAt bl l)
      (λ b eb → maybeP Placed (gets e as)
                  (λ ws _ → placed F (q , inj₂ (b , subst (BlockIn b) q (blockAt-in bl l eb) , here)) s)
                  (placed F (q , p) s))
      (placed F (q , p) s)

  -- a call: the callee's entry, the caller suspended at its code after the call
  callP : ∀ {f bl i c e m st} mf ws rs → Placed (vstate f bl (i ⨾ c) e m st)
        → Placed (callS (vstate f bl (i ⨾ c) e m st) mf ws c rs)
  callP nothing   ws rs P = same P
  callP (just g) ws rs (placed F (q , p) s) = placed g (refl , inj₁ here) ((F , q , pos-tail {F = F} p) ∷ s)

  -- a return: the caller's place
  retP : ∀ {f bl c e m} st mw → All SPlaced st → Placed (vstate f bl c e m st) → Placed (retS (vstate f bl c e m st) st mw)
  retP []                       mw        s        P = same P
  retP (susp b bl e c rs ∷ st)  nothing   s        P = same P
  retP (susp b bl e c rs ∷ st)  (just ws) ((G , a) ∷ s) P = placed G a s

  -- ★ every step keeps it
  step : ∀ σ → Placed σ → Placed (stepS VP σ)
  step (vstate f bl (vcall g as rs ⨾ c) e m st) P =
    ifP Placed {LocState.halted (Mem.loc m)} P (maybeP Placed (gets e as) (λ ws _ → callP (findFn VP (e-fn g)) ws rs P) (same P))
  step (vstate f bl (vcallc x w as rs ⨾ c) e m st) P =
    ifP Placed {LocState.halted (Mem.loc m)} P (maybeP Placed (e x)
      (λ p _ → maybeP Placed (gets e as)
                 (λ ws _ → maybeP Placed (codeEntry (run (load-at w) (withI p m)))
                             (λ q _ → callP (findFn VP q) ws rs (same P)) (same P))
                 (same P))
      (same P))
  step (vstate f bl (vmov d s ⨾ c) e m st)       P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vld d p k ⨾ c) e m st)      P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vst p k s ⨾ c) e m st)      P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vaddr d p k ⨾ c) e m st)    P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (valloc d k ⨾ c) e m st)     P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vfree p k ⨾ c) e m st)      P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vlit d v ⨾ c) e m st)       P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vtag d t ⨾ c) e m st)       P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vcode d ℓ ⨾ c) e m st)      P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vop s as rs ⨾ c) e m st)    P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vnz d s ⨾ c) e m st)        P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (jmp l as) e m st)           P = ifP Placed {LocState.halted (Mem.loc m)} P (jumpP l as P)
  step (vstate f bl (brt t l₀ a₀ l₁ a₁) e m st)  P =
    ifP Placed {LocState.halted (Mem.loc m)} P (maybeP Placed (e t)
      (λ x _ → maybeP Placed (tag-test (just x))
                 (λ z _ → ifP Placed {z} (jumpP l₀ a₀ P) (jumpP l₁ a₁ P)) (same P))
      (same P))
  step (vstate f bl (ret xs) e m st)             P =
    ifP Placed {LocState.halted (Mem.loc m)} P (retP st (gets e xs) (Placed.stk P) P)
  step (vstate f bl leave e m st)                P = ifP Placed {LocState.halted (Mem.loc m)} P (same P)
