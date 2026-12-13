-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Load (was `EmitLoad`, T4b) — plan 0.159 R4 (g)+(e) (D551): ★ `vld d p j`, A
-- LOAD THROUGH A NAME'S POINTER.
--
-- The emission writes a load as the pointer's register (`base p`: its
-- register, or its slot reloaded into `Input1`), then `into d` of the word
-- at the offset. The VCode machine sets `Input1` to the pointer and loads.
-- The pointer no stack pointer (`VCode.Emit.Stop.NS`), both read the heap at the
-- same location — the same word or a fault on both (`Res`: `Post`, or both
-- stopped alike).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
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

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Load (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vld)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (load-src; reg-guard; src-rd; reg-rd)
open ExecFinal {FS} using (exec-load-with-value; exec-load-at-resolved; frame-gate)
open import Once.LinCore.VCode.Emit.LoadSameWord fmt {FS} using (module ValStep)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; heapOf; gate-ns; ldOut; ld-res; heap-same; module Stopped; HeapNS; ld-ns; lw-hns; lw-ns; module Words)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

module LoadStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf; withI)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (into)
  open P ldConst k ro B col using (module Post; FitsC; rd-regs)
  open Stopped ldConst using (Stop)
  open ValStep ldConst k ro B owner fb col us using (Res; val-core; from-fs)

  -- ★ the VCode machine's load through `x`
  vldM : StoredValue FS → ℕ → Mem → Mem
  vldM x j m = run (load-at j) (withI x m)

  -- ★ through a no-stack-pointer word: the word at offset `j` on the heap, or a fault
  vld-eq : ∀ x j m → NS x → vldM x j m ≡ mem (exec-load-with-value Output (ldOut j (heapOf x) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Input1 x })) (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Input1 x })) (Mem.alloc m)
  vld-eq x j m ns = cong (λ L → mem L alm)
      (trans (cong (λ G → exec-load-at-resolved j Output G s′) (gate-ns ns alm j)) (ld-res j Output (heapOf x) s′))
    where
      alm = Mem.alloc m
      s′  = record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Input1 x }

  open Words ldConst using (OutNS; run-hns)

  -- ★ D556: running, it holds a heap word, no stack pointer; it writes no heap
  vld-ns : ∀ x j m → NS x → HeapNS (Mem.loc m) → OutNS (vldM x j m)
  vld-ns x j m ns H = subst OutNS (sym (vld-eq x j m ns)) (lw-ns (ldOut j (heapOf x) s′) s′ (ld-ns ns j s′ H))
    where
      s′ = record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Input1 x }

  vld-hns : ∀ x j m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (vldM x j m))
  vld-hns x j m H = run-hns (load-at j) s′ alm H
      (λ H′ → subst HeapNS (sym (ld-res j Output (frame-gate alm j (sv-as-loc x)) s′)) (lw-hns Output (ldOut j (frame-gate alm j (sv-as-loc x)) s′) s′ H′))
    where
      alm = Mem.alloc m
      s′  = record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Input1 x }

  -- ★★ from a state whose register `r` holds the pointer: `into d` of the word at offset `j`
  tail-core : ∀ x j d r m fsB → NS x → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → FitsC (col d) fsB
            → reg-rd (floc fsB) r ≡ true → readReg (LocState.regs (floc fsB)) r ≡ x
            → Res (vldM x j m) fsB (runS (into d (s-word (p-at r j))) fsB) d
  tail-core x j d r m fsB ns R h Fd Hr Hx =
    subst (λ z → Res z fsB (runS (into d (s-word (p-at r j))) fsB) d) (sym vm-eq)
      (val-core (s-word (p-at r j)) MV d m fsB (writeReg (LocState.regs lm) Input1 x) R h Fd refl (λ _ → Hr) ld-flat)
    where
      sB  = floc fsB
      rgB = LocState.regs sB
      al  = falloc fsB
      cd  = col d
      jd  = slot k B cd
      lm  = Mem.loc m
      alm = Mem.alloc m
      s′  = record lm { regs = writeReg (LocState.regs lm) Input1 x }
      MV  = ldOut j (heapOf x) s′
      mv-eq : ldOut j (heapOf x) sB ≡ MV
      mv-eq = heap-same ns j sB s′ (λ l pl → sym (trans (rd-regs lm _ l) (MemRel.pub R l pl)))
      vm-eq : vldM x j m ≡ mem (exec-load-with-value Output MV s′) alm
      vm-eq = vld-eq x j m ns
      -- the flat load into `dst`: the same word, or a fault
      ld-flat : ∀ dst → exec-load-at-resolved j dst (frame-gate al j (sv-as-loc (readReg rgB r))) sB ≡ exec-load-with-value dst MV sB
      ld-flat dst = trans (cong (λ z → exec-load-at-resolved j dst (frame-gate al j (sv-as-loc z)) sB) Hx)
                      (trans (cong (λ G → exec-load-at-resolved j dst G sB) (gate-ns ns al j))
                        (trans (ld-res j dst (heapOf x) sB) (cong (λ v → exec-load-with-value dst v sB) mv-eq)))

  open InFun owner B fb col us using (insC)

  -- ★★ `vld d p j`'s code, from a related running state with `p`'s colour holding `x`
  vld-core : ∀ d p j x m fs → NS x → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col p) fs
           → rdC fs (col p) ≡ just x → Res (vldM x j m) fs (runS (insC (vld d p j)) fs) d
  vld-core d p j x m fs ns R h Fd Fp rp = go (col p <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cp = col p
      jp = slot k B cp
      T : AbstractReg → AbstractTrace
      T r = into d (s-word (p-at r j))
      fsB : FlatState
      fsB = record fs { floc = record s₀ { regs = writeReg rg Input1 x } ; fpc = suc (fpc fs) }
      RB : MemRel B m fsB
      RB = record
        { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R
        ; pub = λ l pl → trans (MemRel.pub R l pl) (sym (rd-regs s₀ _ l)) }
      bse : Bool → AbstractTrace × AbstractReg
      bse b = if b then ([] , Gp cp) else (restore-input jp ∷ [] , Input1)
      go : ∀ b → (cp <ᵇ k) ≡ b
         → Res (vldM x j m) fs (runS (proj₁ (bse b) ++ T (proj₂ (bse b))) fs) d
      go true ep =
        let ov = okval (Registers.gp-ok rg cp) (Registers.gp rg cp) x
                   (subst (λ b → (if b then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                   else readLoc s₀ (AtStack (cur al) jp)) ≡ just x) ep rp)
        in tail-core x j d (Gp cp) m fs ns R h Fd (∧-t (proj₁ Fp ep) (proj₁ ov)) (proj₂ ov)
      go false ep =
        subst (λ b′ → Res (vldM x j m) fs (if b′ then fs else runS (T Input1) (flat-step-straight (restore-input jp) fs)) d) (sym h)
          (subst (λ G → Res (vldM x j m) fs (runS (T Input1) (straight-at G (restore-input jp) fs)) d) (sym (proj₂ Fp ep))
            (subst (λ mv → Res (vldM x j m) fs (runS (T Input1) (record fs { floc = exec-load-with-value Input1 mv s₀ ; fpc = suc (fpc fs) })) d)
                   (sym slotP)
                   (from-fs (λ c → refl) (tail-core x j d Input1 m fsB ns RB h Fd refl refl))))
        where
          slotP : readLoc s₀ (AtStack (cur al) jp) ≡ just x
          slotP = subst (λ b → (if b then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jp)) ≡ just x) ep rp

  ----------------------------------------------------------------------
  -- ★★ `vld d p j` with the names: kept, or both stopped alike
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; set; Env; faultM)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  vld-step : ∀ d p j (e : Env) m fs {Lin out : List ℕ} {x} → e p ≡ just x → memN p Lin ≡ true → NS x
           → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col p) fs
           → NamesAt e fs Lin
           → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
           → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
           → let r = stepI (vld d p j) e m ; fs′ = runS (insC (vld d p j)) fs in
             (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′
  vld-step d p j e m fs {Lin} {out} {x} ep pL ns R h Fd Fp nm live sep =
    subst (λ o → let r = Data.Maybe.maybe′ (λ w → set e d (outOf (vldM w j m)) , vldM w j m) (e , faultM m) o in
                 (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′)
          (sym ep) (fin (vld-core d p j x m fs ns R h Fd Fp (nm p pL x ep)))
    where
      fs′ = runS (insC (vld d p j)) fs
      m′ = vldM x j m
      fin : Res m′ fs fs′ d
          → (MemRel B m′ fs′ × NamesAt (set e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop m′ fs′
      fin (inj₁ Q) = inj₁ (Post.rel Q , def-step {e} {fs} {fs′} {d} {outOf m′} {Lin} {out} nm (Post.at-d Q) (Post.others Q) live sep , Post.runs Q)
      fin (inj₂ S) = inj₂ S
