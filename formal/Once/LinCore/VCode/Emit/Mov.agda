-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Mov (was `EmitMov`, T4b) — plan 0.159 R4 (g) (D546): ★ `vmov d s`, THE
-- VCODE STEP AGAINST ITS CODE.
--
-- The emission writes a move as no code when the two names share a
-- location (`locN s ≡ᵇ locN d`: the colouring merged them — the walk draws
-- no edge between a move's two names), else one of four copies (register or
-- slot, to register or slot; slot to slot through `Output`). From a related
-- running state with `s`'s colour holding its word, each leaves the VCode
-- memory's relation, `d`'s colour holding that word, every other colour as it
-- was — what `VCode.Emit.Names.Def.copy-step` asks.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Nat
import Data.Nat.Properties
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-inj)

module Once.LinCore.VCode.Emit.Mov (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vmov)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (load-src; reg-guard)
open ExecFinal {FS} using (exec-load-with-value)

module MovStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC; locN)

  open P ldConst k ro B col using (Post; module Post; FitsC; module At)

  -- two names at one location have one colour
  locN-col : ∀ s d → (locN s ≡ᵇ locN d) ≡ true → col s ≡ col d
  locN-col s d e = go (col s <ᵇ k) refl (col d <ᵇ k) refl
    where
      eqN : ∀ {a b} → (a ≡ᵇ b) ≡ true → a ≡ b
      eqN {a} {b} q = Data.Nat.Properties.≡ᵇ⇒≡ a b (subst Data.Bool.T (sym q) _)
        where import Data.Bool
      L : ℕ → Bool → ℕ
      L n b = if b then col n else k + slot k B (col n)
      lt : ∀ {a} → (a <ᵇ k) ≡ true → a < k
      lt {a} q = Data.Nat.Properties.<ᵇ⇒< a k (subst Data.Bool.T (sym q) _)
        where import Data.Bool
      no-mix : ∀ a b → (a <ᵇ k) ≡ true → a ≢ k + slot k B b
      no-mix a b q r = Data.Nat.Properties.<-irrefl refl
                         (Data.Nat.Properties.<-≤-trans (lt q) (subst (k Data.Nat.≤_) (sym r) (Data.Nat.Properties.m≤m+n k _)))
      go : ∀ bs → (col s <ᵇ k) ≡ bs → ∀ bd → (col d <ᵇ k) ≡ bd → col s ≡ col d
      go true  es true  ed = eqN (subst (λ z → z ≡ true) (cong₂ (λ u v → L s u ≡ᵇ L d v) es ed) e)
      go false es false ed = slot-inj k B es ed
                               (Data.Nat.Properties.+-cancelˡ-≡ k _ _ (eqN (subst (λ z → z ≡ true) (cong₂ (λ u v → L s u ≡ᵇ L d v) es ed) e)))
      go true  es false ed = ⊥-elim (no-mix (col s) (col d) es (eqN (subst (λ z → z ≡ true) (cong₂ (λ u v → L s u ≡ᵇ L d v) es ed) e)))
      go false es true  ed = ⊥-elim (no-mix (col d) (col s) ed (sym (eqN (subst (λ z → z ≡ true) (cong₂ (λ u v → L s u ≡ᵇ L d v) es ed) e))))

  ----------------------------------------------------------------------
  -- ★★ THE MOVE'S CODE, from a related running state with `s`'s colour holding `x`
  ----------------------------------------------------------------------

  core : ∀ d s x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col s) fs
       → rdC fs (col s) ≡ just x → Post m fs (runS (insC (vmov d s)) fs) d x
  core d s x m fs R h Fd Fs rs = top (locN s ≡ᵇ locN d) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cs = col s
      cd = col d
      js = slot k B cs
      jd = slot k B cd

      open At m fs R h d x using (postGp; postSl)

      -- what `s`'s colour holding `x` says: a valid register holding it, or a slot holding it
      regS : (cs <ᵇ k) ≡ true → (Registers.gp-ok rg cs ≡ true) × (Registers.gp rg cs ≡ x)
      regS es = okval (Registers.gp-ok rg cs) (Registers.gp rg cs) x
                  (subst (λ b → (if b then (if Registers.gp-ok rg cs then just (Registers.gp rg cs) else nothing) else readLoc s₀ (AtStack (cur al) js)) ≡ just x) es rs)

      slotS : (cs <ᵇ k) ≡ false → readLoc s₀ (AtStack (cur al) js) ≡ just x
      slotS es = subst (λ b → (if b then (if Registers.gp-ok rg cs then just (Registers.gp rg cs) else nothing) else readLoc s₀ (AtStack (cur al) js)) ≡ just x) es rs

      RR RS SR SS REST : AbstractTrace
      RR = instr-load (s-reg (Gp cs)) (Gp cd) ∷ []
      RS = instr-store (Gp cs) (p-slot jd) ∷ []
      SR = instr-load (s-word (p-slot js)) (Gp cd) ∷ []
      SS = instr-load (s-word (p-slot js)) Output ∷ store-at-slot jd ∷ []
      REST = if cs <ᵇ k then (if cd <ᵇ k then RR else RS) else (if cd <ᵇ k then SR else SS)

      mid : ∀ bs → (cs <ᵇ k) ≡ bs → ∀ bd → (cd <ᵇ k) ≡ bd → Post m fs (runS (if bs then (if bd then RR else RS) else (if bd then SR else SS)) fs) d x
      mid true es true ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (instr-load (s-reg (Gp cs)) (Gp cd)) fs) d x) (sym h)
          (subst (λ Y → Post m fs (record fs { floc = reg-guard Y s₀ (load-src (s-reg (Gp cs)) (Gp cd) s₀ al) ; fpc = suc (fpc fs) }) d x)
                 (sym (∧-t (∧-t (proj₁ Fs es) (proj₁ (regS es))) (proj₁ Fd ed)))
                 (postGp (Registers.gp rg cs) (proj₂ (regS es)) ed (suc (fpc fs))))
      mid true es false ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (instr-store (Gp cs) (p-slot jd)) fs) d x) (sym h)
          (subst (λ G → Post m fs (straight-at G (instr-store (Gp cs) (p-slot jd)) fs) d x) (sym (proj₂ Fd ed))
            (subst (λ Y → Post m fs (record fs { floc = reg-guard Y s₀ (writeLocToStack s₀ (cur al) jd (Registers.gp rg cs)) ; fpc = suc (fpc fs) }) d x)
                   (sym (∧-t (∧-t (proj₁ Fs es) (proj₁ (regS es))) refl))
                   (postSl rg refl refl (Registers.gp rg cs) (proj₂ (regS es)) ed (suc (fpc fs)))))
      mid false es true ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (instr-load (s-word (p-slot js)) (Gp cd)) fs) d x) (sym h)
          (subst (λ G → Post m fs (straight-at G (instr-load (s-word (p-slot js)) (Gp cd)) fs) d x) (sym (proj₂ Fs es))
            (subst (λ Y → Post m fs (record fs { floc = reg-guard Y s₀ (exec-load-with-value (Gp cd) (readLoc s₀ (AtStack (cur al) js)) s₀) ; fpc = suc (fpc fs) }) d x)
                   (sym (proj₁ Fd ed))
                   (subst (λ mv → Post m fs (record fs { floc = exec-load-with-value (Gp cd) mv s₀ ; fpc = suc (fpc fs) }) d x) (sym (slotS es))
                          (postGp x refl ed (suc (fpc fs))))))
      mid false es false ed =
        subst (λ b′ → Post m fs (if b′ then fs else runS (store-at-slot jd ∷ []) (flat-step-straight (instr-load (s-word (p-slot js)) Output) fs)) d x) (sym h)
          (subst (λ G → Post m fs (runS (store-at-slot jd ∷ []) (straight-at G (instr-load (s-word (p-slot js)) Output) fs)) d x) (sym (proj₂ Fs es))
            (subst (λ mv → Post m fs (runS (store-at-slot jd ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) d x) (sym (slotS es))
              (subst (λ b′ → Post m fs (if b′ then f₁ else flat-step-straight (store-at-slot jd) f₁) d x) (sym h)
                (subst (λ G → Post m fs (straight-at G (store-at-slot jd) f₁) d x) (sym (proj₂ Fd ed))
                   (postSl (writeReg rg Output x) refl refl x refl ed (suc (suc (fpc fs))))))))
        where
          f₁ : FlatState
          f₁ = record fs { floc = record s₀ { regs = writeReg rg Output x } ; fpc = suc (fpc fs) }

      top : ∀ b → (locN s ≡ᵇ locN d) ≡ b → Post m fs (runS (if b then [] else REST) fs) d x
      top true  e = record
        { rel = R
        ; at-d = trans (cong (rdC fs) (sym (locN-col s d e))) rs
        ; others = λ _ _ → refl
        ; runs = h }
      top false e = mid (cs <ᵇ k) refl (cd <ᵇ k) refl

  ----------------------------------------------------------------------
  -- ★★ `vmov d s`: the VCode step against its code, the names kept
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; set; Env)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; copy-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  vmov-step : ∀ d s (e : Env) m fs {Lin out : List ℕ} {x} → e s ≡ just x → memN s Lin ≡ true
            → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col s) fs
            → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
            → (∀ n → memN n out ≡ true → n ≢ d → n ≢ s → col n ≢ col d)
            → let r = stepI (vmov d s) e m ; fs′ = runS (insC (vmov d s)) fs in
              MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vmov-step d s e m fs {Lin} {out} {x} es sL R h Fd Fs nm live sep =
    subst (λ o → let r = Data.Maybe.maybe′ (λ w → set e d w , m) (e , Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m) o in
                 MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false)
          (sym es)
          (Post.rel P , copy-step {e} {fs} {fs′} {d} {s} {x} {Lin} {out} nm es (Post.at-d P) (Post.others P) live sep , Post.runs P)
    where
      fs′ = runS (insC (vmov d s)) fs
      P = core d s x m fs R h Fd Fs (nm s sL x es)
