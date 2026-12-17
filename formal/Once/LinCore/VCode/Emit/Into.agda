-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Into (was `EmitInto`, T4b) — plan 0.159 R4 (g) (D547): ★ `vlit`, `vtag`,
-- `vcode`: A CONSTANT INTO A NAME.
--
-- The emission writes a literal, a tag or a code address as `into d src`: one load
-- into `d`'s register, or into `Output` and stored at `d`'s slot. A CONSTANT
-- source (`Const src w`: no slot, always readable, its load writes `w`, read
-- off no state) does the same on the VCode machine, which loads it into
-- `Output` and names that word `d` (`vlit-step`, `vtag-step`, `vcode-step`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
open import Data.Bool using (true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (FitsInReg)
open import Once.Semantics.Machine using (LitPayload)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Into (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vlit; vtag; vcode)
import Once.LinCore.VCode.Compile.Emit
import Once.CCC.Machine.InstrSlot
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (∧-t; module P)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (load-src; reg-guard; src-rd-to; lit-value)
open ExecFinal {FS} using (exec-load-with-value)

-- ★ a constant source: no slot, readable on any state, its load writing `w` alone
record Const (src : Src) (w : StoredValue FS) : Set where
  field
    c-slot : Once.CCC.Machine.InstrSlot.src-slot src ≡ nothing
    c-rd   : ∀ r s → src-rd-to src r s ≡ true
    c-ld   : ∀ r s al → load-src src r s al ≡ record s { regs = writeReg (LocState.regs s) r w }

c-tag : ∀ t → Const (s-tag t) (SV-Tag t)
c-tag t = record { c-slot = refl ; c-rd = λ _ _ → refl ; c-ld = λ _ _ _ → refl }

-- (plan 0.159) a literal: its word at the target's width
c-lit : ∀ {A} (p : FitsInReg A) (x : LitPayload p) → Const (s-const p x) (SV-Lit p (lit-value p x))
c-lit p x = record { c-slot = refl ; c-rd = λ _ _ → refl ; c-ld = λ _ _ _ → refl }

c-code : ∀ ℓ → Const (s-code ℓ) (SV-Code ℓ)
c-code ℓ = record { c-slot = refl ; c-rd = λ _ _ → refl ; c-ld = λ _ _ _ → refl }

module IntoStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (into; litInto)
  open P ldConst k ro B col using (Post; module Post; FitsC; module At; rel-regs)

  -- ★ the VCode machine's load of a constant: `Output` holds it
  run-const : ∀ {src w} → Const src w → ∀ m → run (instr-load src Output) m ≡ mem (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output w }) (Mem.alloc m)
  run-const {src} {w} C m =
    trans (cong (λ G → if G then (let r = AbstractExec.exec-abstract {FS} (instr-load src Output) (Mem.loc m) (Mem.alloc m) in mem (proj₁ r) (proj₂ r))
                       else Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m) gate)
          (cong (λ L → mem L (Mem.alloc m))
                (trans (cong (λ Y → reg-guard Y (Mem.loc m) (load-src src Output (Mem.loc m) (Mem.alloc m))) (cong (_∧ true) (Const.c-rd C Output (Mem.loc m))))
                       (Const.c-ld C Output (Mem.loc m) (Mem.alloc m))))
    where
      gate : FlatMachine.gate-ok {FS} (instr-load src Output) (Mem.loc m) (Mem.alloc m) ≡ true
      gate = cong (λ g → FlatMachine.gate-at {FS} g (instr-load src Output) (Mem.loc m) (Mem.alloc m)) (Const.c-slot C)

  -- ★★ the code `into d src` of a constant, from a related running state
  core : ∀ {src w} → Const src w → ∀ d m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs
       → Post m fs (runS (into d src) fs) d w
  core {src} {w} C d m fs R h Fd = go (col d <ᵇ k) refl
    where
      open At m fs R h d w using (postGp; postSl)
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cd = col d
      jd = slot k B cd
      ld : ∀ r → load-src src r s₀ al ≡ record s₀ { regs = writeReg rg r w }
      ld r = Const.c-ld C r s₀ al
      gate : ∀ r → FlatMachine.gate-ok {FS} (instr-load src r) s₀ al ≡ true
      gate r = cong (λ g → FlatMachine.gate-at {FS} g (instr-load src r) s₀ al) (Const.c-slot C)

      go : ∀ b → (cd <ᵇ k) ≡ b → Post m fs (runS (if b then instr-load src (Gp cd) ∷ [] else instr-load src Output ∷ store-at-slot jd ∷ []) fs) d w
      go true ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (instr-load src (Gp cd)) fs) d w) (sym h)
          (subst (λ G → Post m fs (straight-at G (instr-load src (Gp cd)) fs) d w) (sym (gate (Gp cd)))
            (subst (λ Y → Post m fs (record fs { floc = reg-guard Y s₀ (load-src src (Gp cd) s₀ al) ; fpc = suc (fpc fs) }) d w)
                   (sym (∧-t (Const.c-rd C (Gp cd) s₀) (proj₁ Fd ed)))
                   (subst (λ L → Post m fs (record fs { floc = L ; fpc = suc (fpc fs) }) d w) (sym (ld (Gp cd)))
                          (postGp w refl ed (suc (fpc fs))))))
      go false ed =
        subst (λ b′ → Post m fs (if b′ then fs else runS (store-at-slot jd ∷ []) (flat-step-straight (instr-load src Output) fs)) d w) (sym h)
          (subst (λ G → Post m fs (runS (store-at-slot jd ∷ []) (straight-at G (instr-load src Output) fs)) d w) (sym (gate Output))
            (subst (λ Y → Post m fs (runS (store-at-slot jd ∷ []) (record fs { floc = reg-guard Y s₀ (load-src src Output s₀ al) ; fpc = suc (fpc fs) })) d w)
                   (sym (∧-t (Const.c-rd C Output s₀) refl))
                   (subst (λ L → Post m fs (runS (store-at-slot jd ∷ []) (record fs { floc = L ; fpc = suc (fpc fs) })) d w) (sym (ld Output))
                     (subst (λ b′ → Post m fs (if b′ then f₁ else flat-step-straight (store-at-slot jd) f₁) d w) (sym h)
                       (subst (λ G → Post m fs (straight-at G (store-at-slot jd) f₁) d w) (sym (proj₂ Fd ed))
                          (postSl (writeReg rg Output w) refl refl w refl ed (suc (suc (fpc fs)))))))))
        where
          f₁ : FlatState
          f₁ = record fs { floc = record s₀ { regs = writeReg rg Output w } ; fpc = suc (fpc fs) }

  ----------------------------------------------------------------------
  -- ★★ the VCode step of a constant against its code, the names kept
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; set; Env)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
  open InFun owner B fb col us using (insC)

  const-step : ∀ {src w} → Const src w → ∀ d (e : Env) m fs {Lin out : List ℕ}
             → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs
             → NamesAt e fs Lin
             → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
             → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
             → let m′ = run (instr-load src Output) m ; fs′ = runS (into d src) fs in
               MemRel B m′ fs′ × NamesAt (set e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false
  const-step {src} {w} C d e m fs {Lin} {out} R h Fd nm live sep =
    subst (λ z → MemRel B z fs′) (sym (run-const C m)) (rel-regs _ (Post.rel P))
    , def-step {e} {fs} {fs′} {d} {outOf m′} {Lin} {out} nm (trans (Post.at-d P) (cong just (sym out-eq))) (Post.others P) live sep
    , Post.runs P
    where
      m′ = run (instr-load src Output) m
      fs′ = runS (into d src) fs
      P = core C d m fs R h Fd
      out-eq : outOf m′ ≡ w
      out-eq = cong outOf (run-const C m)

  -- ★ the three constant instructions (a literal's load as `ldConst` writes it)
  vlit-step : ∀ {b} (v : Lit b) {A} {p : FitsInReg A} {x : LitPayload p} → ldConst v ≡ instr-load-const p x
            → ∀ d (e : Env) m fs {Lin out : List ℕ}
            → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
            → let r = stepI (vlit d v) e m ; fs′ = runS (insC (vlit d v)) fs in
              MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vlit-step v {p = p} {x} eq d e m fs {Lin} {out} R h F nm live sep =
    subst (λ i → let m′ = run i m ; fs′ = runS (litInto d i) fs in
                 MemRel B m′ fs′ × NamesAt (set e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false)
          (sym eq) (const-step (c-lit p x) d e m fs {Lin} {out} R h F nm live sep)

  vtag-step : ∀ d t (e : Env) m fs {Lin out : List ℕ}
            → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
            → let r = stepI (vtag d t) e m ; fs′ = runS (insC (vtag d t)) fs in
              MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vtag-step d t = const-step (c-tag t) d

  vcode-step : ∀ d ℓ (e : Env) m fs {Lin out : List ℕ}
             → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → NamesAt e fs Lin
             → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
             → let r = stepI (vcode d ℓ) e m ; fs′ = runS (insC (vcode d ℓ)) fs in
               MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vcode-step d ℓ = const-step (c-code ℓ) d
