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

module LitStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC; rdC-same)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (into; litInto; insC)

  -- what the step leaves: related, `d`'s colour its word, the other colours as they were, running
  record Post (m′ : Mem) (fs fs′ : FlatState) (d : ℕ) : Set where
    field
      rel    : MemRel B m′ fs′
      at-d   : rdC fs′ (col d) ≡ just (outOf m′)
      others : ∀ c → c ≢ col d → rdC fs′ c ≡ rdC fs c
      runs   : LocState.halted (floc fs′) ≡ false

  -- the layout's side conditions at `d`
  Fits : ℕ → FlatState → Set
  Fits d fs = ((col d <ᵇ k) ≡ true → (col d <ᵇ FrameSemantics.fs-gp FS) ≡ true)
            × ((col d <ᵇ k) ≡ false → (slot k B (col d) <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)

  -- ★ the literal's load, into `d`'s register, or through `Output` to its slot
  core : ∀ {A} (p : FitsInReg A) (x : LitPayload p) d m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → Fits d fs
       → Post (run (instr-load-const p x) m) fs (runS (into d (s-const p x)) fs) d
  core p x d m fs R h (fk , fsl) = go (col d <ᵇ k) refl
    where
      open AbstractExec {FS} using (lit-value; load-src; reg-guard)
      c = col d
      W : StoredValue FS
      W = SV-Lit p (lit-value p x)
      m′ = run (instr-load-const p x) m
      s₀ = floc fs
      rg₁ = writeReg (LocState.regs s₀) Output W
      fs₁ = flat-step-straight (instr-load-const p x) fs

      -- registers rewritten: memory as it was
      rd-regs : ∀ (s : LocState FS) rg l → readLoc (record s { regs = rg }) l ≡ readLoc s l
      rd-regs s rg (AtStack f j)  = refl
      rd-regs s rg (AtDynamic hl) = refl

      -- the literal's load reads nothing: the memory after it, related
      rel₁ : ∀ (fs′ : FlatState) → falloc fs′ ≡ falloc fs
           → LocState.halted (floc fs′) ≡ LocState.halted s₀ → LocState.faulted (floc fs′) ≡ LocState.faulted s₀
           → LocState.left (floc fs′) ≡ LocState.left s₀ → LocState.ev-log (floc fs′) ≡ LocState.ev-log s₀
           → (∀ l → Pub l → readLoc (floc fs′) l ≡ readLoc s₀ l)
           → MemRel B m′ fs′
      rel₁ fs′ ea eh ef el eg ep = record
        { al-eq  = trans (MemRel.al-eq R) (sym ea)
        ; hlt-eq = trans (MemRel.hlt-eq R) (sym eh)
        ; flt-eq = trans (MemRel.flt-eq R) (sym ef)
        ; lft-eq = trans (MemRel.lft-eq R) (sym el)
        ; log-eq = trans (MemRel.log-eq R) (sym eg)
        ; pub    = λ l pl → trans (rd-regs (Mem.loc m) _ l)
                              (trans (MemRel.pub R l pl) (sym (ep l pl))) }

      s₁ = floc fs₁
      al = falloc fs
      j = slot k B c

      -- rdC unchanged where the register and, for a slot colour, the slot are
      rdC-eq : ∀ (fs′ : FlatState) c′ → falloc fs′ ≡ al
             → reg-ok (LocState.regs (floc fs′)) (Gp c′) ≡ reg-ok (LocState.regs s₀) (Gp c′)
             → readReg (LocState.regs (floc fs′)) (Gp c′) ≡ readReg (LocState.regs s₀) (Gp c′)
             → ((c′ <ᵇ k) ≡ false → readLoc (floc fs′) (AtStack (cur al) (slot k B c′)) ≡ readLoc s₀ (AtStack (cur al) (slot k B c′)))
             → rdC fs′ c′ ≡ rdC fs c′
      rdC-eq fs′ c′ = rdC-same fs fs′ c′

      -- ★ a register colour
      rg₂ = writeReg (LocState.regs s₀) (Gp c) W
      fsR = record fs { floc = record s₀ { regs = rg₂ } ; fpc = suc (fpc fs) }

      postR : (c <ᵇ k) ≡ true → Post m′ fs fsR d
      postR e = record
        { rel    = rel₁ fsR refl refl refl refl refl (λ l _ → rd-regs s₀ rg₂ l)
        ; at-d   = subst (λ b → (if b then (if reg-ok rg₂ (Gp c) then just (readReg rg₂ (Gp c)) else nothing)
                                  else readLoc (record s₀ { regs = rg₂ }) (AtStack (cur al) j)) ≡ just W) (sym e)
                     (trans (cong (λ b → if b then just (readReg rg₂ (Gp c)) else nothing) (gp-upd-same c true (Registers.gp-ok (LocState.regs s₀))))
                            (cong just (gp-upd-same c W (Registers.gp (LocState.regs s₀)))))
        ; others = λ c′ ne → rdC-eq fsR c′ refl (gp-upd-other c c′ true (Registers.gp-ok (LocState.regs s₀)) ne) (gp-upd-other c c′ W (Registers.gp (LocState.regs s₀)) ne) (λ _ → refl)
        ; runs   = h }

      -- ★ a slot colour
      fsS = record fs₁ { floc = writeLocToStack s₁ (cur al) j W ; fpc = suc (fpc fs₁) }

      pub-write : ∀ l → Pub l → readLoc (writeLocToStack s₁ (cur al) j W) l ≡ readLoc s₁ l
      pub-write (AtStack f j′) ()
      pub-write (AtDynamic hl) _ = refl

      postS : (c <ᵇ k) ≡ false → Post m′ fs fsS d
      postS e = record
        { rel    = rel₁ fsS refl refl refl refl refl (λ l pl → trans (pub-write l pl) (rd-regs s₀ rg₁ l))
        ; at-d   = subst (λ b → (if b then (if reg-ok rg₁ (Gp c) then just (readReg rg₁ (Gp c)) else nothing)
                                  else readLoc (writeLocToStack s₁ (cur al) j W) (AtStack (cur al) j)) ≡ just W) (sym e)
                     (stack-same s₁ (cur al) j W)
        ; others = λ c′ ne → rdC-eq fsS c′ refl refl refl (λ e′ → stack-other s₁ (cur al) j W (cur al) (slot k B c′) (slot-apart k B e e′ ne))
        ; runs   = h }

      RL SL : AbstractTrace
      RL = instr-load (s-const p x) (Gp c) ∷ []
      SL = instr-load-const p x ∷ store-at-slot j ∷ []

      go : ∀ b → (c <ᵇ k) ≡ b → Post m′ fs (runS (if b then RL else SL) fs) d
      go true  e = subst (λ b′ → Post m′ fs (if b′ then fs else flat-step-straight (instr-load (s-const p x) (Gp c)) fs) d) (sym h)
                     (subst (λ X → Post m′ fs (record fs { floc = reg-guard X s₀ (record s₀ { regs = rg₂ }) ; fpc = suc (fpc fs) }) d) (sym (fk e)) (postR e))
      go false e = subst (λ b′ → Post m′ fs (if b′ then fs else (if b′ then fs₁ else flat-step-straight (store-at-slot j) fs₁)) d) (sym h)
                     (subst (λ X → Post m′ fs (straight-at X (store-at-slot j) fs₁) d) (sym (fsl e)) (postS e))

  ----------------------------------------------------------------------
  -- ★★ `vlit d v`: the VCode step against its code, the names kept
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  vlit-step : ∀ {b} (v : Lit b) {A} {p : FitsInReg A} {x : LitPayload p} → ldConst v ≡ instr-load-const p x
            → ∀ d e m fs {Lin out} → MemRel B m fs → LocState.halted (floc fs) ≡ false → Fits d fs
            → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
            → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
            → let r = stepI (vlit d v) e m ; fs′ = runS (insC (vlit d v)) fs in
              MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vlit-step v {p = p} {x} eq d e m fs {Lin} {out} R h F nm live sep =
    subst (λ i → let m′ = run i m ; fs′ = runS (litInto d i) fs in
                 MemRel B m′ fs′ × NamesAt (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false)
          (sym eq) (both (core p x d m fs R h F))
    where
      both : ∀ {m′ fs′} → Post m′ fs fs′ d
           → MemRel B m′ fs′ × NamesAt (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false
      both {m′} {fs′} P = Post.rel P , def-step {e} {fs} {fs′} {d} {outOf m′} {Lin} {out} nm (Post.at-d P) (Post.others P) live sep , Post.runs P
