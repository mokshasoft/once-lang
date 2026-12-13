-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Nz (was `EmitNz`, T4b) — plan 0.159 R4 (g) (D555): ★ `vnz d s`, AN
-- INTEGER'S NONZERO TAG.
--
-- The emission loads `s`'s word into `Output`, runs `out-nz`, then `put d`.
-- `out-nz` is no straight step: the flat machine runs it as `do-nz`, the
-- integer test then the step, a fault on any other word — as the VCode
-- machine's `nzRun`. So the flat run is three parts (`vnzF`: `runS` of the
-- load, `nzF`, `runS` of `put d`), and the step is `put-core` from the state
-- after `out-nz`, or both stopped alike.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
open import Data.Bool using (true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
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

module Once.LinCore.VCode.Emit.Nz (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vnz)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-halted)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.LoadSameWord fmt {FS} using (module ValStep)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open import Once.LinCore.VCode.Emit.Output fmt {FS} using (module OutStep)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; do-nz; flat-fault)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (reg-guard; reg-rd)
open ExecFinal {FS} using (exec-load-with-value)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped; ns-tag; HeapNS; module Words)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

-- ★ the flat machine's `out-nz`, stopping at a halt
nzF : FlatState → FlatState
nzF fs = if LocState.halted (floc fs) then fs else do-nz (readReg (LocState.regs (floc fs)) Output) fs

module NzStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; withO; nzRun; faultM; outOf)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (Post; module Post; FitsC; rel-regs)
  open ValStep ldConst k ro B owner fb col us using (Res; from-fs)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open OutStep ldConst k ro B owner fb col us using (put-core)
  open Stopped ldConst using (Stop)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (get; put)

  -- ★ `vnz d s`'s flat run: the load, `out-nz`, `put d`
  vnzF : ℕ → ℕ → FlatState → FlatState
  vnzF d s fs = runS (put d) (nzF (runS (get Output s ∷ []) fs))

  open Words ldConst using (OutNS; run-ns; run-hns)

  -- ★ D558: running, it holds a tag, no stack pointer; it writes no heap
  nz-ns : ∀ x m → OutNS (nzRun x m)
  nz-ns (SV-Lit fits-int n)   m = run-ns (instr-reg-op out-nz) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Lit fits-int n) }) (Mem.alloc m) (λ _ → ns-tag)
  nz-ns (SV-Lit fits-float n) m = λ ()
  nz-ns (SV-Tag t)            m = λ ()
  nz-ns (SV-Ptr l)            m = λ ()
  nz-ns (SV-Code c)           m = λ ()

  nz-hns : ∀ x m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (nzRun x m))
  nz-hns (SV-Lit fits-int n)   m H = run-hns (instr-reg-op out-nz) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Lit fits-int n) }) (Mem.alloc m) H (λ H′ → H′)
  nz-hns (SV-Lit fits-float n) m H = H
  nz-hns (SV-Tag t)            m H = H
  nz-hns (SV-Ptr l)            m H = H
  nz-hns (SV-Code c)           m H = H

  -- ★★ from a state whose `Output` holds the word: `out-nz`, then `put d`
  nz-core : ∀ d m fsB → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → FitsC (col d) fsB
          → Registers.out-ok (LocState.regs (floc fsB)) ≡ true
          → Res (nzRun (readReg (LocState.regs (floc fsB)) Output) m) fsB (runS (put d) (nzF fsB)) d
  nz-core d m fsB R h Fd oo =
    subst (λ b′ → Res (nzRun x m) fsB (runS (put d) (if b′ then fsB else do-nz x fsB)) d) (sym h) (at x refl)
    where
      sB  = floc fsB
      rgB = LocState.regs sB
      x   = readReg rgB Output
      lm  = Mem.loc m
      alm = Mem.alloc m
      stop : ∀ (fs′ : FlatState) → floc fs′ ≡ record sB { halted = true ; faulted = true } → Stop (faultM m) fs′
      stop fs′ e = record
        { v-halted = refl
        ; f-halted = cong LocState.halted e
        ; end-eq   = trans (cong (λ b → b , true) (MemRel.lft-eq R)) (sym (cong ending e))
        ; log-eq   = trans (MemRel.log-eq R) (sym (cong LocState.ev-log e)) }
      -- a fault: `put d` runs nothing more
      bad : Res (faultM m) fsB (runS (put d) (flat-fault (record fsB { fpc = suc (fpc fsB) }))) d
      bad = inj₂ (stop _ (cong floc (runS-halted (put d) (flat-fault (record fsB { fpc = suc (fpc fsB) })) refl)))
      at : ∀ z → x ≡ z → Res (nzRun z m) fsB (runS (put d) (do-nz z fsB)) d
      -- D769: `out-nz` checks `Output`'s bit, set on the flat side (`oo`)
      at (SV-Lit fits-int n) e =
        subst (λ G → Res (nzRun (SV-Lit fits-int n) m) fsB (runS (put d) (straight-at G (instr-reg-op out-nz) fsB)) d)
              (sym (trans (cong (λ b → b ∧ sv-word x) oo) (cong sv-word e))) (word (sv-word {FS} (SV-Lit fits-int n)))
        where
          z  = SV-Lit fits-int n
          m₁ : Mem
          m₁ = mem (record lm { regs = writeReg (writeReg (LocState.regs lm) Output z) Output (sv-nz z) }) alm
          fs₁ : FlatState
          fs₁ = record fsB { floc = record sB { regs = writeReg rgB Output (sv-nz x) } ; fpc = suc (fpc fsB) }
          -- D773: a word, or both fault
          word : ∀ b → Res (if b then m₁ else faultM (withO z m)) fsB (runS (put d) (straight-at b (instr-reg-op out-nz) fsB)) d
          word false = inj₂ (record
            { v-halted = refl
            ; f-halted = cong LocState.halted off
            ; end-eq   = trans (cong (λ b → b , true) (MemRel.lft-eq R)) (sym (cong ending off))
            ; log-eq   = trans (MemRel.log-eq R) (sym (cong LocState.ev-log off)) })
            where
              off : floc (runS (put d) (flat-fault fsB)) ≡ record sB { halted = true ; faulted = true }
              off = cong floc (runS-halted (put d) (flat-fault fsB) refl)
          word true  =
            from-fs {fsB = fs₁} {fs = fsB} (λ c → refl)
              (inj₁ (subst (λ w → Post m₁ fs₁ (runS (put d) fs₁) d (sv-nz w)) e
                   (put-core d m₁ fs₁ (rel-flat (rel-regs _ R) (writeReg rgB Output (sv-nz x)) (suc (fpc fsB))) h Fd refl)))
      at (SV-Lit fits-float n) e = bad
      at (SV-Tag n)            e = bad
      at (SV-Ptr l)            e = bad
      at (SV-Code c)           e = bad

  -- ★★ `vnz d s`'s run, from a related running state with `s`'s colour holding `x`
  vnz-core : ∀ d s x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col s) fs
           → rdC fs (col s) ≡ just x → Res (nzRun x m) fs (vnzF d s fs) d
  vnz-core d s x m fs R h Fd Fs rs = go (col s <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cs = col s
      js = slot k B cs
      Q : FlatState → FlatState
      Q f = runS (put d) (nzF f)
      rd : ∀ b → (cs <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cs then just (Registers.gp rg cs) else nothing)
                                    else readLoc s₀ (AtStack (cur al) js)) ≡ just x
      rd b es = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cs then just (Registers.gp rg cs) else nothing)
                                 else readLoc s₀ (AtStack (cur al) js)) ≡ just x) es rs
      after : ∀ w → w ≡ x → Res (nzRun x m) fs (Q (record fs { floc = record s₀ { regs = writeReg rg Output w } ; fpc = suc (fpc fs) })) d
      after w e = subst (λ z → Res (nzRun z m) fs (Q fsB) d) e
                    (from-fs {fsB = fsB} {fs = fs} (λ c → refl) (nz-core d m fsB (rel-flat R (writeReg rg Output w) (suc (fpc fs))) h Fd refl))
        where
          fsB : FlatState
          fsB = record fs { floc = record s₀ { regs = writeReg rg Output w } ; fpc = suc (fpc fs) }
      go : ∀ b → (cs <ᵇ k) ≡ b
         → Res (nzRun x m) fs (Q (runS ((if b then instr-load (s-reg (Gp cs)) Output else instr-load (s-word (p-slot js)) Output) ∷ []) fs)) d
      go true es =
        let ov = okval (Registers.gp-ok rg cs) (Registers.gp rg cs) x (rd true es) in
        subst (λ b′ → Res (nzRun x m) fs (Q (if b′ then fs else flat-step-straight (instr-load (s-reg (Gp cs)) Output) fs)) d) (sym h)
          (subst (λ Y → Res (nzRun x m) fs (Q (record fs { floc = reg-guard Y s₀ (record s₀ { regs = writeReg rg Output (Registers.gp rg cs) }) ; fpc = suc (fpc fs) })) d)
                 (sym (∧-t (∧-t (proj₁ Fs es) (proj₁ ov)) refl))
                 (after (Registers.gp rg cs) (proj₂ ov)))
      go false es =
        subst (λ b′ → Res (nzRun x m) fs (Q (if b′ then fs else flat-step-straight (instr-load (s-word (p-slot js)) Output) fs)) d) (sym h)
          (subst (λ G → Res (nzRun x m) fs (Q (straight-at G (instr-load (s-word (p-slot js)) Output) fs)) d) (sym (proj₂ Fs es))
            (subst (λ mv → Res (nzRun x m) fs (Q (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) d)
                   (sym (rd false es))
                   (after x refl)))

  ----------------------------------------------------------------------
  -- ★★ `vnz d s` with the names: kept, or both stopped alike
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; set; Env)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  vnz-step : ∀ d s (e : Env) m fs {Lin out : List ℕ} {x} → e s ≡ just x → memN s Lin ≡ true
           → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col s) fs
           → NamesAt e fs Lin
           → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
           → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
           → let r = stepI (vnz d s) e m ; fs′ = vnzF d s fs in
             (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′
  vnz-step d s e m fs {Lin} {out} {x} es sL R h Fd Fs nm live sep =
    subst (λ o → let r = Data.Maybe.maybe′ (λ w → set e d (outOf (nzRun w m)) , nzRun w m) (e , faultM m) o in
                 (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′)
          (sym es) (fin (vnz-core d s x m fs R h Fd Fs (nm s sL x es)))
    where
      fs′ = vnzF d s fs
      m′ = nzRun x m
      fin : Res m′ fs fs′ d
          → (MemRel B m′ fs′ × NamesAt (set e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop m′ fs′
      fin (inj₁ Q) = inj₁ (Post.rel Q , def-step {e} {fs} {fs′} {d} {outOf m′} {Lin} {out} nm (Post.at-d Q) (Post.others Q) live sep , Post.runs Q)
      fin (inj₂ S) = inj₂ S
