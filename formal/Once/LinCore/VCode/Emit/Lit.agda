-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Lit (was `EmitLit`, T4b) — plan 0.159 R4 (a)+(g) spike (D545): ★ THE FIRST
-- INSTRUCTION'S STEP, `vlit d v`, THE VCODE MACHINE AGAINST THE FLAT ONE.
--
-- The relation of a VCode memory `m` to a flat state `fs` (`MemRel`): the
-- allocators equal, the flags and log equal, and the memory equal at every
-- PUBLIC location — the heap (D550). The stack is the emission's own: the
-- names' slots and `Gp` registers (there the names live: `rdC`, read by
-- `VCode.Emit.Names.Def.NamesAt`), the save slot, and the buffer. The role registers
-- and the buffer are not related: within one instruction the VCode machine
-- writes each before it reads it (a sigop's answer is written whole,
-- `writeTyped` pads a sum), and the flat calls and jumps use the buffer as
-- their own scratch.
--
-- `vlit-step`: `litInto d (ldConst v)` (the emission's code) run from a related
-- running state leaves a related state, `d`'s colour holding the word the
-- VCode machine names `d`, every other colour as it was — what
-- `VCode.Emit.Names.Def.def-step` asks. The side conditions are the emission's
-- layout: a register colour is a register of the target, a slot colour's
-- slot is inside the frame's reservation.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤)
import Data.Nat
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (FitsInReg)
open import Once.Semantics.Machine using (LitPayload)
open import Once.LinCore.VCode.Compile.Slot using (slot; slot-apart)

module Once.LinCore.VCode.Emit.Lit (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)

------------------------------------------------------------------------
-- ★ the public locations, and the relation
------------------------------------------------------------------------

Pub : ValueLocation FS → Set
Pub (AtStack f j)  = ⊥
Pub (AtDynamic _)  = ⊤

module Rel (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf)

  cur : AllocState {FS} → FrameSemantics.Frame FS
  cur al = AllocState.current-frame al

  -- ★ the VCode memory against the flat state: allocators, flags, log, public memory
  record MemRel (B : ℕ) (m : Mem) (fs : FlatState) : Set where
    field
      al-eq  : Mem.alloc m ≡ falloc fs
      hlt-eq : LocState.halted (Mem.loc m) ≡ LocState.halted (floc fs)
      flt-eq : LocState.faulted (Mem.loc m) ≡ LocState.faulted (floc fs)
      lft-eq : LocState.left (Mem.loc m) ≡ LocState.left (floc fs)
      log-eq : LocState.ev-log (Mem.loc m) ≡ LocState.ev-log (floc fs)
      pub    : ∀ l → Pub l → readLoc (Mem.loc m) l ≡ readLoc (floc fs) l

  ----------------------------------------------------------------------
  -- ★ the names' locations: colour `c` a register below `k`, else slot `slot k B c` of the frame
  ----------------------------------------------------------------------

  -- a conditional's two branches, each equal under its own test
  if-eq : ∀ {X : Set} b {r r′ s s′ : X} → (b ≡ true → r ≡ r′) → (b ≡ false → s ≡ s′)
        → (if b then r else s) ≡ (if b then r′ else s′)
  if-eq true  t f = t refl
  if-eq false t f = f refl

  module Names (k B : ℕ) where
    rdC : FlatState → ℕ → Maybe (StoredValue FS)
    rdC fs c = if c <ᵇ k
               then (if reg-ok (LocState.regs (floc fs)) (Gp c) then just (readReg (LocState.regs (floc fs)) (Gp c)) else nothing)
               else readLoc (floc fs) (AtStack (cur (falloc fs)) (slot k B c))

    -- ★ a colour reads as it did where its register and, for a slot colour, its slot are as they were
    rdC-same : ∀ (fs fs′ : FlatState) c → falloc fs′ ≡ falloc fs
             → reg-ok (LocState.regs (floc fs′)) (Gp c) ≡ reg-ok (LocState.regs (floc fs)) (Gp c)
             → readReg (LocState.regs (floc fs′)) (Gp c) ≡ readReg (LocState.regs (floc fs)) (Gp c)
             → ((c <ᵇ k) ≡ false → readLoc (floc fs′) (AtStack (cur (falloc fs)) (slot k B c))
                                  ≡ readLoc (floc fs) (AtStack (cur (falloc fs)) (slot k B c)))
             → rdC fs′ c ≡ rdC fs c
    rdC-same fs fs′ c ea eo er el =
      trans (cong (λ a → if c <ᵇ k then (if reg-ok (LocState.regs (floc fs′)) (Gp c) then just (readReg (LocState.regs (floc fs′)) (Gp c)) else nothing)
                         else readLoc (floc fs′) (AtStack (cur a) (slot k B c))) ea)
            (if-eq (c <ᵇ k) (λ _ → trans (cong (λ o → if o then just (readReg (LocState.regs (floc fs′)) (Gp c)) else nothing) eo)
                                         (cong (λ r → if reg-ok (LocState.regs (floc fs)) (Gp c) then just r else nothing) er))
                            el)

------------------------------------------------------------------------
-- stack writes: the slot written reads the word, every other slot as it was
------------------------------------------------------------------------

open MemOps {FS} using (writeLocToStack; writeStackMem-aux)
open import Relation.Nullary using (Dec; yes; no)

stack-other : ∀ s f j w f′ j′ → j ≢ j′ → readLoc (writeLocToStack s f j w) (AtStack f′ j′) ≡ readLoc s (AtStack f′ j′)
stack-other s f j w f′ j′ ne = aux (FrameSemantics._≟F_ FS f f′) (Data.Nat._≟_ j j′)
  where
    aux : ∀ (df : Dec (f ≡ f′)) (dk : Dec (j ≡ j′)) → writeStackMem-aux df dk (LocState.stackMem s f′ j′) w ≡ LocState.stackMem s f′ j′
    aux (no _)  _        = refl
    aux (yes _) (yes e)  = ⊥-elim (ne e)
    aux (yes _) (no _)   = refl

-- (plan 0.159 arm 2) another frame reads as it did
stack-frame : ∀ s f j w f′ j′ → f ≢ f′ → readLoc (writeLocToStack s f j w) (AtStack f′ j′) ≡ readLoc s (AtStack f′ j′)
stack-frame s f j w f′ j′ ne = aux (FrameSemantics._≟F_ FS f f′)
  where
    aux : ∀ (df : Dec (f ≡ f′)) → writeStackMem-aux df (Data.Nat._≟_ j j′) (LocState.stackMem s f′ j′) w ≡ LocState.stackMem s f′ j′
    aux (no _)  = refl
    aux (yes e) = ⊥-elim (ne e)

stack-same : ∀ s f j w → readLoc (writeLocToStack s f j w) (AtStack f j) ≡ just w
stack-same s f j w = aux (FrameSemantics._≟F_ FS f f) (Data.Nat._≟_ j j)
  where
    aux : ∀ (df : Dec (f ≡ f)) (dk : Dec (j ≡ j)) → writeStackMem-aux df dk (LocState.stackMem s f j) w ≡ just w
    aux (yes _) (yes _)  = refl
    aux (yes _) (no ¬e)  = ⊥-elim (¬e refl)
    aux (no ¬e) _        = ⊥-elim (¬e refl)

------------------------------------------------------------------------
-- ★★ THE STEP OF `vlit d v`
------------------------------------------------------------------------

open import Once.CCC.Label using (EntryId)
open import Once.LinCore.VCode.Syntax fmt using (vlit)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
