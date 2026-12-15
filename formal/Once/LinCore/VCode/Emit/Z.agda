-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Z — plan 0.159 (the bool L1 prototype's `vz`): ★ `vz d s`, A TAG FLIPPED.
--
-- The emission loads `s`'s word into `Output`, runs `out-z`, then `put d`. Unlike `out-nz` (`do-nz`),
-- `out-z` is a straight step: its gate is `Output` written and in `out-z`'s domain (`Flat.z-dom`: a tag
-- or an `Int` word; decided 2026-12-15), and the VCode machine's `zRun` runs the same instruction under
-- the same gate. So the flat run is `runS` of the whole code, and the step is `put-core` from the
-- state after `out-z`, or both fault alike (`Nz`'s shape, without the word cases).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_)
import Data.Maybe
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (fits-int; fits-float)
open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Z (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vz)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-halted)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.LoadSameWord fmt {FS} using (module ValStep)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open import Once.LinCore.VCode.Emit.Output fmt {FS} using (module OutStep)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; flat-fault; z-dom)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (reg-guard)
open ExecFinal {FS} using (exec-load-with-value)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped; ns-tag; HeapNS; module Words)

module ZStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; withO; zRun; faultM; outOf)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (Post; module Post; FitsC; rel-regs)
  open ValStep ldConst k ro B owner fb col us using (Res; from-fs)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open OutStep ldConst k ro B owner fb col us using (put-core)
  open Stopped ldConst using (Stop)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (get; put)
  open Words ldConst using (OutNS; run-ns; run-hns)

  -- the code after the load
  zT : ℕ → List AbstractInstr
  zT d = instr-reg-op out-z ∷ put d

  -- ★ `vz d s`'s flat run: the load, `out-z`, `put d`, straight
  vzF : ℕ → ℕ → FlatState → FlatState
  vzF d s fs = runS (get Output s ∷ zT d) fs

  -- ★ running, it holds a tag (`sv-z`'s), no stack pointer; it writes no heap
  z-ns : ∀ x m → OutNS (zRun x m)
  z-ns (SV-Lit fits-int n)   m = run-ns (instr-reg-op out-z) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Lit fits-int n) }) (Mem.alloc m) (λ _ → ns-tag)
  z-ns (SV-Lit fits-float n) m = run-ns (instr-reg-op out-z) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Lit fits-float n) }) (Mem.alloc m) (λ _ → ns-tag)
  z-ns (SV-Tag t)            m = run-ns (instr-reg-op out-z) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Tag t) }) (Mem.alloc m) (λ _ → ns-tag)
  z-ns (SV-Ptr l)            m = run-ns (instr-reg-op out-z) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Ptr l) }) (Mem.alloc m) (λ _ → ns-tag)
  z-ns (SV-Code c)           m = run-ns (instr-reg-op out-z) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Code c) }) (Mem.alloc m) (λ _ → ns-tag)

  z-hns : ∀ x m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (zRun x m))
  z-hns x m H = run-hns (instr-reg-op out-z) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output x }) (Mem.alloc m) H (λ H′ → H′)

  -- the step past the gate, or both faulting alike
  module ZCore (d : ℕ) (m : Mem) (fsB : FlatState) (R : MemRel B m fsB) (h : LocState.halted (floc fsB) ≡ false)
               (Fd : FitsC (col d) fsB) where
    sB  = floc fsB
    rgB = LocState.regs sB
    x   = readReg rgB Output
    lm  = Mem.loc m
    alm = Mem.alloc m
    m₁ : Mem
    m₁ = mem (record lm { regs = writeReg (writeReg (LocState.regs lm) Output x) Output (sv-z x) }) alm
    fs₁ : FlatState
    fs₁ = record fsB { floc = record sB { regs = writeReg rgB Output (sv-z x) } ; fpc = suc (fpc fsB) }
    off : floc (runS (put d) (flat-fault fsB)) ≡ record sB { halted = true ; faulted = true }
    off = cong floc (runS-halted (put d) (flat-fault fsB) refl)
    word : ∀ b → Res (if b then m₁ else faultM (withO x m)) fsB (runS (put d) (straight-at b (instr-reg-op out-z) fsB)) d
    word false = inj₂ (record
      { v-halted = refl
      ; f-halted = cong LocState.halted off
      ; end-eq   = trans (cong (λ b → b , true) (MemRel.lft-eq R)) (sym (cong ending off))
      ; log-eq   = trans (MemRel.log-eq R) (sym (cong LocState.ev-log off)) })
    word true  =
      from-fs {fsB = fs₁} {fs = fsB} (λ c → refl)
        (inj₁ (put-core d m₁ fs₁ (rel-flat (rel-regs _ R) (writeReg rgB Output (sv-z x)) (suc (fpc fsB))) h Fd refl))

  -- ★★ from a state whose `Output` holds the word: `out-z`, then `put d`
  z-core : ∀ d m fsB → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → FitsC (col d) fsB
         → Registers.out-ok (LocState.regs (floc fsB)) ≡ true
         → Res (zRun (readReg (LocState.regs (floc fsB)) Output) m) fsB (runS (zT d) fsB) d
  z-core d m fsB R h Fd oo =
    subst (λ b′ → Res (zRun (readReg (LocState.regs (floc fsB)) Output) m) fsB
                      (if b′ then fsB else runS (put d) (flat-step-straight (instr-reg-op out-z) fsB)) d) (sym h)
      (subst (λ G → Res (zRun (readReg (LocState.regs (floc fsB)) Output) m) fsB (runS (put d) (straight-at G (instr-reg-op out-z) fsB)) d)
             (sym (cong (λ b → b ∧ z-dom (readReg (LocState.regs (floc fsB)) Output)) oo))
             (ZCore.word d m fsB R h Fd (z-dom (readReg (LocState.regs (floc fsB)) Output))))

  -- the load of `s`'s colour, then `zT d`
  module VzCore (d s : ℕ) (x : StoredValue FS) (m : Mem) (fs : FlatState) (R : MemRel B m fs) (h : LocState.halted (floc fs) ≡ false)
                (Fd : FitsC (col d) fs) (Fs : FitsC (col s) fs) (rs : rdC fs (col s) ≡ just x) where
    s₀ = floc fs
    rg = LocState.regs s₀
    al = falloc fs
    cs = col s
    js = slot k B cs
    Q : FlatState → FlatState
    Q f = runS (zT d) f
    rd : ∀ b → (cs <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cs then just (Registers.gp rg cs) else nothing)
                                  else readLoc s₀ (AtStack (cur al) js)) ≡ just x
    rd b es = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cs then just (Registers.gp rg cs) else nothing)
                               else readLoc s₀ (AtStack (cur al) js)) ≡ just x) es rs
    fsW : StoredValue FS → FlatState
    fsW w = record fs { floc = record s₀ { regs = writeReg rg Output w } ; fpc = suc (fpc fs) }
    after : ∀ w → w ≡ x → Res (zRun x m) fs (Q (fsW w)) d
    after w e = subst (λ z → Res (zRun z m) fs (Q (fsW w)) d) e
                  (from-fs {fsB = fsW w} {fs = fs} (λ c → refl) (z-core d m (fsW w) (rel-flat R (writeReg rg Output w) (suc (fpc fs))) h Fd refl))
    go : ∀ b → (cs <ᵇ k) ≡ b
       → Res (zRun x m) fs (runS ((if b then instr-load (s-reg (Gp cs)) Output else instr-load (s-word (p-slot js)) Output) ∷ zT d) fs) d
    go true es =
      let ov = okval (Registers.gp-ok rg cs) (Registers.gp rg cs) x (rd true es) in
      subst (λ b′ → Res (zRun x m) fs (if b′ then fs else Q (flat-step-straight (instr-load (s-reg (Gp cs)) Output) fs)) d) (sym h)
        (subst (λ Y → Res (zRun x m) fs (Q (record fs { floc = reg-guard Y s₀ (record s₀ { regs = writeReg rg Output (Registers.gp rg cs) }) ; fpc = suc (fpc fs) })) d)
               (sym (∧-t (∧-t (proj₁ Fs es) (proj₁ ov)) refl))
               (after (Registers.gp rg cs) (proj₂ ov)))
    go false es =
      subst (λ b′ → Res (zRun x m) fs (if b′ then fs else Q (flat-step-straight (instr-load (s-word (p-slot js)) Output) fs)) d) (sym h)
        (subst (λ G → Res (zRun x m) fs (Q (straight-at G (instr-load (s-word (p-slot js)) Output) fs)) d) (sym (proj₂ Fs es))
          (subst (λ mv → Res (zRun x m) fs (Q (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) d)
                 (sym (rd false es))
                 (after x refl)))

  -- ★★ `vz d s`'s run, from a related running state with `s`'s colour holding `x`
  vz-core : ∀ d s x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col s) fs
          → rdC fs (col s) ≡ just x → Res (zRun x m) fs (vzF d s fs) d
  vz-core d s x m fs R h Fd Fs rs = VzCore.go d s x m fs R h Fd Fs rs (col s <ᵇ k) refl

  ----------------------------------------------------------------------
  -- ★★ `vz d s` with the names: kept, or both stopped alike
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; set; Env)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  zFin : ∀ d (e : Env) fs {Lin out : List ℕ} {m′ fs′} → NamesAt e fs Lin
       → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
       → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
       → Res m′ fs fs′ d
       → (MemRel B m′ fs′ × NamesAt (set e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop m′ fs′
  zFin d e fs {Lin} {out} {m′} {fs′} nm live sep (inj₁ Q) =
    inj₁ (Post.rel Q , def-step {e} {fs} {fs′} {d} {outOf m′} {Lin} {out} nm (Post.at-d Q) (Post.others Q) live sep , Post.runs Q)
  zFin d e fs nm live sep (inj₂ S) = inj₂ S

  vz-step : ∀ d s (e : Env) m fs {Lin out : List ℕ} {x} → e s ≡ just x → memN s Lin ≡ true
          → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col s) fs
          → NamesAt e fs Lin
          → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
          → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
          → let r = stepI (vz d s) e m ; fs′ = vzF d s fs in
            (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′
  vz-step d s e m fs {Lin} {out} {x} es sL R h Fd Fs nm live sep =
    subst (λ o → let r = Data.Maybe.maybe′ (λ w → set e d (outOf (zRun w m)) , zRun w m) (e , faultM m) o in
                 (MemRel B (proj₂ r) (vzF d s fs) × NamesAt (proj₁ r) (vzF d s fs) out × LocState.halted (floc (vzF d s fs)) ≡ false)
                 ⊎ Stop (proj₂ r) (vzF d s fs))
          (sym es) (zFin d e fs {Lin} {out} nm live sep (vz-core d s x m fs R h Fd Fs (nm s sL x es)))
