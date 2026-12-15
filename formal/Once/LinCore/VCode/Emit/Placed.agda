-- SPDX-License-Identifier: AGPL-3.0-or-later
------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Placed (was `VPlaced`, T4b):
-- Plan 0.159 R4 (g) D586: WHERE THE VCODE MACHINE IS — every state's code is a
-- suffix of one function's entry or of one of its blocks, under that
-- function's blocks, and so is every suspended caller's. A fact of the VCode
-- machine alone (no flat machine), kept by every step; with it a running
-- state's buffer needs are its function's (`VCode.Emit.Step.entry-buf`/`block-buf`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Emit.Placed (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _⊔_)
import Data.Nat.Properties
import Once.LinCore.VCode.Compile.Emit
open import Data.Bool using (Bool; true; false; if_then_else_; T)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps; LocState; module LocState; load-at)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Syntax fmt using (VCode; VBlock; module VBlock; VFun; module VFun; module Machine; module Step; _⨾_; jmp; brt; ret; leave; vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc)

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
  step (vstate f bl (vfreec p g k ⨾ c) e m st)      P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vlit d v ⨾ c) e m st)       P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vtag d t ⨾ c) e m st)       P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vcode d ℓ ⨾ c) e m st)      P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vop s as rs ⨾ c) e m st)    P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vnz d s ⨾ c) e m st)        P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (vz d s ⨾ c)  e m st)         P = ifP Placed {LocState.halted (Mem.loc m)} P (next P)
  step (vstate f bl (jmp l as) e m st)           P = ifP Placed {LocState.halted (Mem.loc m)} P (jumpP l as P)
  step (vstate f bl (brt t l₀ a₀ l₁ a₁) e m st)  P =
    ifP Placed {LocState.halted (Mem.loc m)} P (maybeP Placed (e t)
      (λ x _ → maybeP Placed (tag-test (just x))
                 (λ z _ → ifP Placed {z} (jumpP l₀ a₀ P) (jumpP l₁ a₁ P)) (same P))
      (same P))
  step (vstate f bl (ret xs) e m st)             P =
    ifP Placed {LocState.halted (Mem.loc m)} P (retP st (gets e xs) (Placed.stk P) P)
  step (vstate f bl leave e m st)                P = ifP Placed {LocState.halted (Mem.loc m)} P (same P)

  ----------------------------------------------------------------------
  -- ★ (D587) in one function: a step but a call or a return stays in it
  ----------------------------------------------------------------------

  At : VFun N → VState → Set
  At F σ = PlacedIn F (VState.blocks σ) (VState.code σ)

  Stays : VCode N → Set
  Stays (vcall f as rs ⨾ c)    = ⊥
  Stays (vcallc x w as rs ⨾ c) = ⊥
  Stays (ret xs)               = ⊥
  {-# CATCHALL #-}
  Stays c                      = ⊤

  private
    sameA : ∀ {F f f′ bl c e e′ m m′ st st′} → At F (vstate f bl c e m st) → At F (vstate f′ bl c e′ m′ st′)
    sameA a = a

    jumpA : ∀ {F σ} l as → At F σ → At F (jumpS σ l as)
    jumpA {F} {vstate f bl c e m st} l as (q , p) =
      maybeP (At F) (blockAt bl l)
        (λ b eb → maybeP (At F) (gets e as)
                    (λ ws _ → q , inj₂ (b , subst (BlockIn b) q (blockAt-in bl l eb) , here))
                    (q , p))
        (q , p)

  stay : ∀ F σ → At F σ → Stays (VState.code σ) → At F (stepS VP σ)
  stay F (vstate f bl (vcall g as rs ⨾ c) e m st) a ()
  stay F (vstate f bl (vcallc x w as rs ⨾ c) e m st) a ()
  stay F (vstate f bl (ret xs) e m st) a ()
  stay F (vstate f bl (vmov d s ⨾ c) e m st)       (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vld d p′ k ⨾ c) e m st)     (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vst p′ k s ⨾ c) e m st)     (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vaddr d p′ k ⨾ c) e m st)   (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (valloc d k ⨾ c) e m st)     (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vfree p′ k ⨾ c) e m st)     (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vfreec p′ g′ k ⨾ c) e m st)     (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vlit d v ⨾ c) e m st)       (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vtag d t ⨾ c) e m st)       (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vcode d ℓ ⨾ c) e m st)      (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vop s as rs ⨾ c) e m st)    (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vnz d s ⨾ c) e m st)        (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (vz d s ⨾ c)  e m st)        (q , p) _ = ifP (At F) {LocState.halted (Mem.loc m)} (q , p) (q , pos-tail {F = F} p)
  stay F (vstate f bl (jmp l as) e m st)           a _ = ifP (At F) {LocState.halted (Mem.loc m)} a (jumpA {F} l as a)
  stay F (vstate f bl (brt t l₀ a₀ l₁ a₁) e m st)  a _ =
    ifP (At F) {LocState.halted (Mem.loc m)} a (maybeP (At F) (e t)
      (λ x _ → maybeP (At F) (tag-test (just x)) (λ z _ → ifP (At F) {z} (jumpA {F} l₀ a₀ a) (jumpA {F} l₁ a₁ a)) a)
      a)
  stay F (vstate f bl leave e m st)                a _ = ifP (At F) {LocState.halted (Mem.loc m)} a a

  AtS : VFun N → List Susp → VState → Set
  AtS F st σ = At F σ × VState.stack σ ≡ st

  private
    jumpAS : ∀ {F σ} l as → At F σ → AtS F (VState.stack σ) (jumpS σ l as)
    jumpAS {F} {vstate f bl c e m st} l as (q , p) =
      maybeP (AtS F st) (blockAt bl l)
        (λ b eb → maybeP (AtS F st) (gets e as)
                    (λ ws _ → (q , inj₂ (b , subst (BlockIn b) q (blockAt-in bl l eb) , here)) , refl)
                    ((q , p) , refl))
        ((q , p) , refl)

  -- (D606) … and its stack kept
  stayS : ∀ F σ → At F σ → Stays (VState.code σ) → AtS F (VState.stack σ) (stepS VP σ)
  stayS F (vstate f bl (vcall g as rs ⨾ c) e m st) a ()
  stayS F (vstate f bl (vcallc x w as rs ⨾ c) e m st) a ()
  stayS F (vstate f bl (ret xs) e m st) a ()
  stayS F (vstate f bl (vmov d s ⨾ c) e m st)       (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vld d p′ k ⨾ c) e m st)     (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vst p′ k s ⨾ c) e m st)     (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vaddr d p′ k ⨾ c) e m st)   (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (valloc d k ⨾ c) e m st)     (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vfree p′ k ⨾ c) e m st)     (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vfreec p′ g′ k ⨾ c) e m st)     (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vlit d v ⨾ c) e m st)       (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vtag d t ⨾ c) e m st)       (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vcode d ℓ ⨾ c) e m st)      (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vop s as rs ⨾ c) e m st)    (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vnz d s ⨾ c) e m st)        (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (vz d s ⨾ c)  e m st)        (q , p) _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} ((q , p) , refl) ((q , pos-tail {F = F} p) , refl)
  stayS F (vstate f bl (jmp l as) e m st)           a _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} (a , refl) (jumpAS {F} l as a)
  stayS F (vstate f bl (brt t l₀ a₀ l₁ a₁) e m st)  a _ =
    ifP (AtS F st) {LocState.halted (Mem.loc m)} (a , refl) (maybeP (AtS F st) (e t)
      (λ x _ → maybeP (AtS F st) (tag-test (just x)) (λ z _ → ifP (AtS F st) {z} (jumpAS {F} l₀ a₀ a) (jumpAS {F} l₁ a₁ a)) (a , refl))
      (a , refl))
  stayS F (vstate f bl leave e m st)                a _ = ifP (AtS F st) {LocState.halted (Mem.loc m)} (a , refl) (a , refl)

------------------------------------------------------------------------
-- ★★ (D585, moved D587) the buffer's size over a function's code: a placed code's needs within the function's
------------------------------------------------------------------------

module Sizes (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; sizeF; sizeBs; bufI; bufOf; retsC; retsF; inRegsN)


  ----------------------------------------------------------------------
  -- ★★ (D585) the buffer's size over a function's code: a suffix's no larger
  ----------------------------------------------------------------------


  buf-suffix : ∀ {c c₀} → Suffix c c₀ → proj₂ (sizeC c) ≤ proj₂ (sizeC c₀)
  buf-suffix here                = Data.Nat.Properties.≤-refl
  buf-suffix (there {i} {c} sfx) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (bufI i) (proj₂ (sizeC c))) (buf-suffix sfx)

  buf-head : ∀ i c → bufI i ≤ proj₂ (sizeC (i ⨾ c))
  buf-head i c = Data.Nat.Properties.m≤m⊔n (bufI i) (proj₂ (sizeC c))

  -- the function's buffer: past its entry's, every block's

  bs-acc : ∀ bs acc → proj₂ acc ≤ proj₂ (sizeBs bs acc)
  bs-acc []       acc = Data.Nat.Properties.≤-refl
  bs-acc (b ∷ bs) acc = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VBlock.params b) ⊔ proj₂ (sizeC (VBlock.body b))) (proj₂ acc))
                          (bs-acc bs _)

  bs-block : ∀ {b} bs acc → BlockIn b bs → proj₂ (sizeC (VBlock.body b)) ≤ proj₂ (sizeBs bs acc)
  bs-block {b} (b ∷ bs) acc bhere =
    Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VBlock.params b)) (proj₂ (sizeC (VBlock.body b))))
                                                              (Data.Nat.Properties.m≤m⊔n _ (proj₂ acc)))
      (bs-acc bs _)
  bs-block (b′ ∷ bs) acc (bthere bi) = bs-block bs _ bi

  entry-buf : ∀ f → proj₂ (sizeC (VFun.entry f)) ≤ bufOf f
  entry-buf f = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VFun.params f)) _)
                  (Data.Nat.Properties.≤-trans (bs-acc (VFun.blocks f) _) (Data.Nat.Properties.m≤n⊔m 1 (proj₂ (sizeF f))))

  -- (D778) the parameters, within the buffer (their fallback goes through it)
  params-buf : ∀ f → length (VFun.params f) ≤ bufOf f
  params-buf f = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length (VFun.params f)) _)
                   (Data.Nat.Properties.≤-trans (bs-acc (VFun.blocks f) _) (Data.Nat.Properties.m≤n⊔m 1 (proj₂ (sizeF f))))

  block-buf : ∀ f {b} → BlockIn b (VFun.blocks f) → proj₂ (sizeC (VBlock.body b)) ≤ bufOf f
  block-buf f bi = Data.Nat.Properties.≤-trans (bs-block (VFun.blocks f) _ bi) (Data.Nat.Properties.m≤n⊔m 1 (proj₂ (sizeF f)))

  -- the buffer is at least one word
  buf-pos : ∀ f → 0 < bufOf f
  buf-pos f = Data.Nat.Properties.m≤m⊔n 1 (proj₂ (sizeF f))

  -- ★ (D586) a placed code's buffer needs: within its function's buffer
  code-buf : ∀ F {c} → Pos F c → proj₂ (sizeC c) ≤ bufOf F
  code-buf F (inj₁ s)            = Data.Nat.Properties.≤-trans (buf-suffix s) (entry-buf F)
  code-buf F (inj₂ (b , bi , s)) = Data.Nat.Properties.≤-trans (buf-suffix s) (block-buf F bi)

  ins-buf : ∀ F {i c} → Pos F (i ⨾ c) → bufI i ≤ bufOf F
  ins-buf F {i} {c} p = Data.Nat.Properties.≤-trans (buf-head i c) (code-buf F p)

  ----------------------------------------------------------------------
  -- ★ (D778 stage B) a placed return's count: within its function's largest (`retsF`)
  ----------------------------------------------------------------------

  rets-suffix : ∀ {c c₀} → Suffix c c₀ → retsC c ≤ retsC c₀
  rets-suffix here       = Data.Nat.Properties.≤-refl
  rets-suffix (there sfx) = rets-suffix sfx

  rets-acc : ∀ bs (acc : ℕ) → acc ≤ Data.List.Base.foldr (λ b a → retsC (VBlock.body b) ⊔ a) acc bs
  rets-acc []       acc = Data.Nat.Properties.≤-refl
  rets-acc (b ∷ bs) acc = Data.Nat.Properties.≤-trans (rets-acc bs acc) (Data.Nat.Properties.m≤n⊔m (retsC (VBlock.body b)) _)

  rets-block : ∀ {b} bs (acc : ℕ) → BlockIn b bs → retsC (VBlock.body b) ≤ Data.List.Base.foldr (λ b′ a → retsC (VBlock.body b′) ⊔ a) acc bs
  rets-block (b ∷ bs) acc bhere       = Data.Nat.Properties.m≤m⊔n (retsC (VBlock.body b)) _
  rets-block (b′ ∷ bs) acc (bthere bi) = Data.Nat.Properties.≤-trans (rets-block bs acc bi) (Data.Nat.Properties.m≤n⊔m (retsC (VBlock.body b′)) _)

  code-rets : ∀ F {c} → Pos F c → retsC c ≤ retsF F
  code-rets F (inj₁ s)            = Data.Nat.Properties.≤-trans (rets-suffix s) (rets-acc (VFun.blocks F) (retsC (VFun.entry F)))
  code-rets F (inj₂ (b , bi , s)) = Data.Nat.Properties.≤-trans (rets-suffix s) (rets-block (VFun.blocks F) (retsC (VFun.entry F)) bi)

  -- (D778 stage B) `inRegsN` fails upward
  t-true : ∀ {b} → T b → b ≡ true
  t-true {true} _ = refl

  tf-elim : ∀ {A : Set} → true ≡ false → A
  tf-elim ()

  regs-up-go : ∀ m n → m ≤ n → inRegsN m ≡ false → ∀ b → inRegsN n ≡ b → inRegsN n ≡ false
  regs-up-go m n le f false e = e
  regs-up-go m n le f true  e = tf-elim (Relation.Binary.PropositionalEquality.Core.trans
    (Relation.Binary.PropositionalEquality.Core.sym (t-true (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-trans le
      (Data.Nat.Properties.≤ᵇ⇒≤ n k (subst T (Relation.Binary.PropositionalEquality.Core.sym e) tt))))))
    f)

  regs-up : ∀ m n → m ≤ n → inRegsN m ≡ false → inRegsN n ≡ false
  regs-up m n le f = regs-up-go m n le f (inRegsN n) refl

  -- a return that does not fit: the function keeps the area's address
  rets-keeps : ∀ F {xs} → Pos F (ret xs) → inRegsN (length xs) ≡ false → inRegsN (retsF F) ≡ false
  rets-keeps F {xs} p f = regs-up (length xs) (retsF F) (code-rets F p) f
