-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitLit — plan 0.159 R4 (a)+(g) spike (D545): ★ THE FIRST
-- INSTRUCTION'S STEP, `vlit d v`, THE VCODE MACHINE AGAINST THE FLAT ONE.
--
-- The relation of a VCode memory `m` to a flat state `fs` (`MemRel`): the
-- allocators equal, the flags and log equal, and the memory equal at every
-- PUBLIC location — the heap and the current frame's buffer (slots below
-- `B`). The rest (the save slot, the names' slots, the `Gp` registers) is
-- the emission's own: there the names live (`rdC`, read by
-- `EmitNames.Def.NamesAt`). The role registers are not related: the VCode
-- machine writes each before it reads it, within one instruction.
--
-- `vlit-step`: `ldConst v ∷ put d` (the emission's code) run from a related
-- running state leaves a related state, `d`'s colour holding the word the
-- VCode machine names `d`, every other colour as it was — what
-- `EmitNames.Def.def-step` asks. The side conditions are the emission's
-- layout: a register colour is a register of the target, a slot colour's
-- slot is inside the frame's reservation.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.Nat
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Flat using (Lit)
open import Once.Type using (FitsInReg)
open import Once.Semantics.Machine using (LitPayload)

module Once.LinCore.EmitLit (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode fmt using (module Step)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)

------------------------------------------------------------------------
-- ★ the public locations, and the relation
------------------------------------------------------------------------

Pub : ℕ → FrameSemantics.Frame FS → ValueLocation FS → Set
Pub B cur (AtStack f j)  = (f ≡ cur) × (j < B)
Pub B cur (AtDynamic _)  = ⊤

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
      pub    : ∀ l → Pub B (cur (falloc fs)) l → readLoc (Mem.loc m) l ≡ readLoc (floc fs) l

  ----------------------------------------------------------------------
  -- ★ the names' locations: colour `c` a register below `k`, else slot `suc (B + c)` of the frame
  ----------------------------------------------------------------------

  module Names (k B : ℕ) where
    rdC : FlatState → ℕ → Maybe (StoredValue FS)
    rdC fs c = if c <ᵇ k
               then (if reg-ok (LocState.regs (floc fs)) (Gp c) then just (readReg (LocState.regs (floc fs)) (Gp c)) else nothing)
               else readLoc (floc fs) (AtStack (cur (falloc fs)) (suc (B + c)))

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

-- a public slot is below `B`, a name's slot is past it
pub-not-name : ∀ B c j → j < B → suc (B + c) ≢ j
pub-not-name B c j lt e = <-irrefl′ (subst (λ z → z < B) (sym e) lt)
  where
    <-irrefl′ : suc (B + c) < B → ⊥
    <-irrefl′ q = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-trans (Data.Nat.Properties.m≤m+n (suc B) c) q)
      where import Data.Nat.Properties

-- two colours' slots are apart
slot-apart : ∀ B c c′ → c′ ≢ c → suc (B + c) ≢ suc (B + c′)
slot-apart B c c′ ne e = ne (sym (Data.Nat.Properties.+-cancelˡ-≡ B c c′ (Data.Nat.Properties.suc-injective e)))
  where import Data.Nat.Properties

------------------------------------------------------------------------
-- ★★ THE STEP OF `vlit d v`
------------------------------------------------------------------------

open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.VCode fmt using (VIns; vlit)
import Once.LinCore.VEmit
open import Once.LinCore.EmitFlat {FS} using (runS)

module LitStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (owner : CanonicalName) (fb : ℕ) (col : ℕ → ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (put; insC)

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
            × ((col d <ᵇ k) ≡ false → (suc (B + col d) <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)

  -- ★ the literal's load, then `put d`
  core : ∀ {A} (p : FitsInReg A) (x : LitPayload p) d m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → Fits d fs
       → Post (run (instr-load-const p x) m) fs (runS (instr-load-const p x ∷ put d) fs) d
  core p x d m fs R h (fk , fsl) = subst (λ z → Post m′ fs z d) (sym (cong (λ b → if b then fs else runS (put d) fs₁) h)) (go (col d <ᵇ k) refl)
    where
      open AbstractExec {FS} using (lit-value; load-src; reg-guard)
      c = col d
      W : StoredValue FS
      W = SV-Lit p (lit-value p x)
      m′ = run (instr-load-const p x) m
      s₀ = floc fs
      rg₁ = writeReg (LocState.regs s₀) Output W
      fs₁ = flat-step-straight (instr-load-const p x) fs
      RL SL : AbstractTrace
      RL = instr-load (s-reg Output) (Gp c) ∷ []
      SL = store-at-slot (suc (B + c)) ∷ []

      -- registers rewritten: memory as it was
      rd-regs : ∀ (s : LocState FS) rg l → readLoc (record s { regs = rg }) l ≡ readLoc s l
      rd-regs s rg (AtStack f j)  = refl
      rd-regs s rg (AtDynamic hl) = refl

      -- the literal's load reads nothing: the memory after it, related
      rel₁ : ∀ (fs′ : FlatState) → falloc fs′ ≡ falloc fs
           → LocState.halted (floc fs′) ≡ LocState.halted s₀ → LocState.faulted (floc fs′) ≡ LocState.faulted s₀
           → LocState.left (floc fs′) ≡ LocState.left s₀ → LocState.ev-log (floc fs′) ≡ LocState.ev-log s₀
           → (∀ l → Pub B (cur (falloc fs)) l → readLoc (floc fs′) l ≡ readLoc s₀ l)
           → MemRel B m′ fs′
      rel₁ fs′ ea eh ef el eg ep = record
        { al-eq  = trans (MemRel.al-eq R) (sym ea)
        ; hlt-eq = trans (MemRel.hlt-eq R) (sym eh)
        ; flt-eq = trans (MemRel.flt-eq R) (sym ef)
        ; lft-eq = trans (MemRel.lft-eq R) (sym el)
        ; log-eq = trans (MemRel.log-eq R) (sym eg)
        ; pub    = λ l pl → trans (rd-regs (Mem.loc m) _ l)
                              (trans (MemRel.pub R l (subst (λ a → Pub B (cur a) l) ea pl)) (sym (ep l (subst (λ a → Pub B (cur a) l) ea pl)))) }

      s₁ = floc fs₁
      al = falloc fs
      j = suc (B + c)

      -- rdC unchanged where the register and the slot are
      rdC-eq : ∀ (fs′ : FlatState) c′ → falloc fs′ ≡ al
             → reg-ok (LocState.regs (floc fs′)) (Gp c′) ≡ reg-ok (LocState.regs s₀) (Gp c′)
             → readReg (LocState.regs (floc fs′)) (Gp c′) ≡ readReg (LocState.regs s₀) (Gp c′)
             → readLoc (floc fs′) (AtStack (cur al) (suc (B + c′))) ≡ readLoc s₀ (AtStack (cur al) (suc (B + c′)))
             → rdC fs′ c′ ≡ rdC fs c′
      rdC-eq fs′ c′ ea eo er el =
        trans (cong (λ a → if c′ <ᵇ k then (if reg-ok (LocState.regs (floc fs′)) (Gp c′) then just (readReg (LocState.regs (floc fs′)) (Gp c′)) else nothing)
                             else readLoc (floc fs′) (AtStack (cur a) (suc (B + c′)))) ea)
              (cong₃ (λ o r l → if c′ <ᵇ k then (if o then just r else nothing) else l) eo er el)
        where
          cong₃ : ∀ {X Y Z R : Set} (f : X → Y → Z → R) {x x′ y y′ z z′} → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
          cong₃ f refl refl refl = refl

      -- ★ a register colour
      L = load-src (s-reg Output) (Gp c) s₁ al
      fsR = record fs₁ { floc = L ; fpc = suc (fpc fs₁) }
      rg₂ = LocState.regs L

      postR : (c <ᵇ k) ≡ true → Post m′ fs fsR d
      postR e = record
        { rel    = rel₁ fsR refl refl refl refl refl (λ l _ → trans (rd-regs s₁ rg₂ l) (rd-regs s₀ rg₁ l))
        ; at-d   = subst (λ b → (if b then (if reg-ok rg₂ (Gp c) then just (readReg rg₂ (Gp c)) else nothing)
                                  else readLoc L (AtStack (cur al) j)) ≡ just W) (sym e)
                     (trans (cong (λ b → if b then just (readReg rg₂ (Gp c)) else nothing) (gp-upd-same c true (Registers.gp-ok rg₁)))
                            (cong just (gp-upd-same c W (Registers.gp rg₁))))
        ; others = λ c′ ne → rdC-eq fsR c′ refl (gp-upd-other c c′ true (Registers.gp-ok rg₁) ne) (gp-upd-other c c′ W (Registers.gp rg₁) ne) refl
        ; runs   = h }

      -- ★ a slot colour
      fsS = record fs₁ { floc = writeLocToStack s₁ (cur al) j W ; fpc = suc (fpc fs₁) }

      pub-write : ∀ l → Pub B (cur al) l → readLoc (writeLocToStack s₁ (cur al) j W) l ≡ readLoc s₁ l
      pub-write (AtStack f j′) (_ , lt) = stack-other s₁ (cur al) j W f j′ (pub-not-name B c j′ lt)
      pub-write (AtDynamic hl) _        = refl

      postS : (c <ᵇ k) ≡ false → Post m′ fs fsS d
      postS e = record
        { rel    = rel₁ fsS refl refl refl refl refl (λ l pl → trans (pub-write l pl) (rd-regs s₀ rg₁ l))
        ; at-d   = subst (λ b → (if b then (if reg-ok rg₁ (Gp c) then just (readReg rg₁ (Gp c)) else nothing)
                                  else readLoc (writeLocToStack s₁ (cur al) j W) (AtStack (cur al) j)) ≡ just W) (sym e)
                     (stack-same s₁ (cur al) j W)
        ; others = λ c′ ne → rdC-eq fsS c′ refl refl refl (stack-other s₁ (cur al) j W (cur al) (suc (B + c′)) (slot-apart B c c′ ne))
        ; runs   = h }

      go : ∀ b → (c <ᵇ k) ≡ b → Post m′ fs (runS (if b then RL else SL) fs₁) d
      go true  e = subst (λ b′ → Post m′ fs (if b′ then fs₁ else flat-step-straight (instr-load (s-reg Output) (Gp c)) fs₁) d) (sym h)
                     (subst (λ X → Post m′ fs (record fs₁ { floc = reg-guard X s₁ L ; fpc = suc (fpc fs₁) }) d) (sym (fk e)) (postR e))
      go false e = subst (λ b′ → Post m′ fs (if b′ then fs₁ else flat-step-straight (store-at-slot j) fs₁) d) (sym h)
                     (subst (λ X → Post m′ fs (straight-at X (store-at-slot j) fs₁) d) (sym (fsl e)) (postS e))

  ----------------------------------------------------------------------
  -- ★★ `vlit d v`: the VCode step against its code, the names kept
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI)
  open import Once.LinCore.EmitNames fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VAlloc fmt using (memN)

  vlit-step : ∀ {b} (v : Lit b) {A} {p : FitsInReg A} {x : LitPayload p} → ldConst v ≡ instr-load-const p x
            → ∀ d e m fs {Lin out} → MemRel B m fs → LocState.halted (floc fs) ≡ false → Fits d fs
            → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
            → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
            → let r = stepI (vlit d v) e m ; fs′ = runS (insC (vlit d v)) fs in
              MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vlit-step v {p = p} {x} eq d e m fs {Lin} {out} R h F nm live sep =
    subst (λ i → let m′ = run i m ; fs′ = runS (i ∷ put d) fs in
                 MemRel B m′ fs′ × NamesAt (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false)
          (sym eq) (both (core p x d m fs R h F))
    where
      both : ∀ {m′ fs′} → Post m′ fs fs′ d
           → MemRel B m′ fs′ × NamesAt (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false
      both {m′} {fs′} P = Post.rel P , def-step {e} {fs} {fs′} {d} {outOf m′} {Lin} {out} nm (Post.at-d P) (Post.others P) live sep , Post.runs P
