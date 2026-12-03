-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitPost — plan 0.159 R4 (g) (D547): ★ WHAT A STRAIGHT-LINE
-- STEP LEAVES, SHARED BY THE INSTRUCTIONS.
--
-- Every straight-line instruction's code ends writing its defined name's
-- location: the register `Gp (col d)` (`postGp`) or the slot `suc (B + col d)`
-- (`postSl`), from a state whose registers and memory are the step's start's
-- but for `Output`. Both leave the relation (`MemRel`), `d`'s colour holding
-- its word, every other colour as it was (`Post`) — `EmitNames`' step lemmas'
-- premises.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Nat
import Data.Nat.Properties
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.EmitPost (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode fmt using (module Step)
open import Once.LinCore.EmitLit fmt {FS} using (Pub; module Rel; stack-other; stack-same; pub-not-name; slot-apart)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (load-src; reg-guard)
open ExecFinal {FS} using (exec-load-with-value)

-- a register read that gave a word: the register valid, holding it
okval : ∀ {X : Set} b (v x : X) → (if b then just v else nothing) ≡ just x → (b ≡ true) × (v ≡ x)
okval true  v x refl = refl , refl
okval false v x ()

∧-t : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-t refl refl = refl

module P (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (col : ℕ → ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)

  gpN = FrameSemantics.fs-gp FS

  record Post (m : Mem) (fs fs′ : FlatState) (d : ℕ) (x : StoredValue FS) : Set where
    field
      rel    : MemRel B m fs′
      at-d   : rdC fs′ (col d) ≡ just x
      others : ∀ c → c ≢ col d → rdC fs′ c ≡ rdC fs c
      runs   : LocState.halted (floc fs′) ≡ false

  -- the layout at a colour: a register of the target, or a slot inside the reservation
  FitsC : ℕ → FlatState → Set
  FitsC c fs = ((c <ᵇ k) ≡ true → (c <ᵇ gpN) ≡ true)
             × ((c <ᵇ k) ≡ false → (suc (B + c) <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)

  -- registers rewritten: memory as it was
  rd-regs : ∀ (s′ : LocState FS) rg′ l → readLoc (record s′ { regs = rg′ }) l ≡ readLoc s′ l
  rd-regs s′ rg′ (AtStack f j)  = refl
  rd-regs s′ rg′ (AtDynamic hl) = refl

  -- ★ the VCode machine's registers are not related: a step writing only them keeps the relation
  rel-regs : ∀ {m fs} rg′ → MemRel B m fs → MemRel B (mem (record (Mem.loc m) { regs = rg′ }) (Mem.alloc m)) fs
  rel-regs {m} rg′ R = record
    { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R
    ; pub = λ l pl → trans (rd-regs (Mem.loc m) rg′ l) (MemRel.pub R l pl) }

  module At (m : Mem) (fs : FlatState) (R : MemRel B m fs) (h : LocState.halted (floc fs) ≡ false) (d : ℕ) (x : StoredValue FS) where
    s₀ = floc fs
    rg = LocState.regs s₀
    al = falloc fs
    cd = col d
    jd = suc (B + cd)

    rel-keep : ∀ (fs′ : FlatState) → falloc fs′ ≡ al
             → LocState.halted (floc fs′) ≡ LocState.halted s₀ → LocState.faulted (floc fs′) ≡ LocState.faulted s₀
             → LocState.left (floc fs′) ≡ LocState.left s₀ → LocState.ev-log (floc fs′) ≡ LocState.ev-log s₀
             → (∀ l → Pub B (cur al) l → readLoc (floc fs′) l ≡ readLoc s₀ l)
             → MemRel B m fs′
    rel-keep fs′ ea eh ef el eg ep = record
      { al-eq  = trans (MemRel.al-eq R) (sym ea)
      ; hlt-eq = trans (MemRel.hlt-eq R) (sym eh)
      ; flt-eq = trans (MemRel.flt-eq R) (sym ef)
      ; lft-eq = trans (MemRel.lft-eq R) (sym el)
      ; log-eq = trans (MemRel.log-eq R) (sym eg)
      ; pub    = λ l pl → trans (MemRel.pub R l (subst (λ a → Pub B (cur a) l) ea pl)) (sym (ep l (subst (λ a → Pub B (cur a) l) ea pl))) }

    rdC-eq : ∀ (fs′ : FlatState) c′ → falloc fs′ ≡ al
           → reg-ok (LocState.regs (floc fs′)) (Gp c′) ≡ reg-ok rg (Gp c′)
           → readReg (LocState.regs (floc fs′)) (Gp c′) ≡ readReg rg (Gp c′)
           → readLoc (floc fs′) (AtStack (cur al) (suc (B + c′))) ≡ readLoc s₀ (AtStack (cur al) (suc (B + c′)))
           → rdC fs′ c′ ≡ rdC fs c′
    rdC-eq fs′ c′ ea eo er el =
      trans (cong (λ a → if c′ <ᵇ k then (if reg-ok (LocState.regs (floc fs′)) (Gp c′) then just (readReg (LocState.regs (floc fs′)) (Gp c′)) else nothing)
                           else readLoc (floc fs′) (AtStack (cur a) (suc (B + c′)))) ea)
            (cong₃ (λ o r l → if c′ <ᵇ k then (if o then just r else nothing) else l) eo er el)
      where
        cong₃ : ∀ {X Y Z Q : Set} (f : X → Y → Z → Q) {x x′ y y′ z z′} → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
        cong₃ f refl refl refl = refl

    -- ★ `d` a register: `Gp cd` written
    postGp : ∀ x′ → x′ ≡ x → (cd <ᵇ k) ≡ true → ∀ n → Post m fs (record fs { floc = record s₀ { regs = writeReg rg (Gp cd) x′ } ; fpc = n }) d x
    postGp x′ xe ed n = record
      { rel    = rel-keep fG refl refl refl refl refl (λ l _ → rd-regs s₀ _ l)
      ; at-d   = subst (λ b → (if b then (if reg-ok (writeReg rg (Gp cd) x′) (Gp cd) then just (readReg (writeReg rg (Gp cd) x′) (Gp cd)) else nothing)
                                else readLoc (record s₀ { regs = writeReg rg (Gp cd) x′ }) (AtStack (cur al) jd)) ≡ just x) (sym ed)
                   (trans (cong (λ b → if b then just (readReg (writeReg rg (Gp cd) x′) (Gp cd)) else nothing) (gp-upd-same cd true (Registers.gp-ok rg)))
                          (cong just (trans (gp-upd-same cd x′ (Registers.gp rg)) xe)))
      ; others = λ c′ ne → rdC-eq fG c′ refl (gp-upd-other cd c′ true (Registers.gp-ok rg) ne) (gp-upd-other cd c′ x′ (Registers.gp rg) ne) refl
      ; runs   = h }
      where
        fG : FlatState
        fG = record fs { floc = record s₀ { regs = writeReg rg (Gp cd) x′ } ; fpc = n }

    -- ★ `d` a slot: slot `jd` written, the registers `rgB` (as `rg` but for `Output`)
    postSl : ∀ rgB → Registers.gp rgB ≡ Registers.gp rg → Registers.gp-ok rgB ≡ Registers.gp-ok rg
           → ∀ x′ → x′ ≡ x → (cd <ᵇ k) ≡ false → ∀ n
           → Post m fs (record fs { floc = writeLocToStack (record s₀ { regs = rgB }) (cur al) jd x′ ; fpc = n }) d x
    postSl rgB eg eo x′ xe ed n = record
      { rel    = rel-keep fS refl refl refl refl refl (λ l pl → trans (pub-write l pl) (rd-regs s₀ rgB l))
      ; at-d   = subst (λ b → (if b then (if reg-ok rgB (Gp cd) then just (readReg rgB (Gp cd)) else nothing)
                                else readLoc (writeLocToStack sB (cur al) jd x′) (AtStack (cur al) jd)) ≡ just x) (sym ed)
                   (trans (stack-same sB (cur al) jd x′) (cong just xe))
      ; others = λ c′ ne → rdC-eq fS c′ refl (cong (λ f → f c′) eo) (cong (λ f → f c′) eg)
                             (trans (stack-other sB (cur al) jd x′ (cur al) (suc (B + c′)) (slot-apart B cd c′ ne)) (rd-regs s₀ rgB (AtStack (cur al) (suc (B + c′)))))
      ; runs   = h }
      where
        sB = record s₀ { regs = rgB }
        fS : FlatState
        fS = record fs { floc = writeLocToStack sB (cur al) jd x′ ; fpc = n }
        pub-write : ∀ l → Pub B (cur al) l → readLoc (writeLocToStack sB (cur al) jd x′) l ≡ readLoc sB l
        pub-write (AtStack f j′) (_ , lt) = stack-other sB (cur al) jd x′ f j′ (pub-not-name B cd j′ lt)
        pub-write (AtDynamic hl) _        = refl

