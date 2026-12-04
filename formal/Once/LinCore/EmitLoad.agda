-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitLoad — plan 0.159 R4 (g)+(e) (D551): ★ `vld d p j`, A
-- LOAD THROUGH A NAME'S POINTER.
--
-- The emission writes a load as the pointer's register (`base p`: its
-- register, or its slot reloaded into `Input1`), then `into d` of the word
-- at the offset. The VCode machine sets `Input1` to the pointer and loads.
-- The pointer no stack pointer (`EmitStop.NS`), both read the heap at the
-- same location — the same word or a fault on both (`Res`: `Post`, or both
-- stopped alike).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Nat
import Data.Nat.Properties
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.EmitLoad (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode fmt using (module Step; vld)
import Once.LinCore.VEmit
import Once.CCC.Machine.InstrSlot
open import Once.LinCore.EmitFlat {FS} using (runS)
open import Once.LinCore.EmitLit fmt {FS} using (module Rel)
open import Once.LinCore.EmitPost fmt {FS} using (okval; ∧-t; module P)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (load-src; reg-guard; src-rd; reg-rd)
open ExecFinal {FS} using (exec-load-with-value; exec-load-at-resolved; frame-gate)
open import Once.LinCore.EmitStop fmt {FS} using (NS; heapOf; gate-ns; ldOut; ld-res; heap-same; module Stopped)

open import Data.Sum using (_⊎_; inj₁; inj₂)

module LoadStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf; withI)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (into)
  open P ldConst k B col using (Post; module Post; FitsC; module At; rel-regs; rd-regs)
  open Stopped ldConst using (Stop)

  gpN = FrameSemantics.fs-gp FS

  -- what a step leaves: related and running, or both stopped alike
  Res : Mem → FlatState → FlatState → ℕ → Set
  Res m′ fs fs′ d = Post m′ fs fs′ d (outOf m′) ⊎ Stop m′ fs′

  -- ★ the VCode machine's load through `x`
  vldM : StoredValue FS → ℕ → Mem → Mem
  vldM x j m = run (load-at j) (withI x m)

  -- ★★ from a state whose register `r` holds the pointer: `into d` of the word at offset `j`
  tail-core : ∀ x j d r m fsB → NS x → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → FitsC (col d) fsB
            → reg-rd (floc fsB) r ≡ true → readReg (LocState.regs (floc fsB)) r ≡ x
            → Res (vldM x j m) fsB (runS (into d (s-word (p-at r j))) fsB) d
  tail-core x j d r m fsB ns R h Fd Hr Hx =
    subst (λ z → Res z fsB (runS (into d (s-word (p-at r j))) fsB) d) (sym vm-eq) (go (col d <ᵇ k) refl)
    where
      sB  = floc fsB
      rgB = LocState.regs sB
      al  = falloc fsB
      cd  = col d
      jd  = suc (B + cd)
      lm  = Mem.loc m
      alm = Mem.alloc m
      s′  = record lm { regs = writeReg (LocState.regs lm) Input1 x }
      MV  = ldOut j (heapOf x) s′
      mv-eq : ldOut j (heapOf x) sB ≡ MV
      mv-eq = heap-same ns j sB s′ (λ l pl → sym (trans (rd-regs lm _ l) (MemRel.pub R l pl)))
      vm-eq : vldM x j m ≡ mem (exec-load-with-value Output MV s′) alm
      vm-eq = cong (λ L → mem L alm)
                (trans (cong (λ G → exec-load-at-resolved j Output G s′) (gate-ns ns alm j)) (ld-res j Output (heapOf x) s′))
      -- the flat load into `dst`: the same word, or a fault
      ld-flat : ∀ dst → exec-load-at-resolved j dst (frame-gate al j (sv-as-loc (readReg rgB r))) sB ≡ exec-load-with-value dst MV sB
      ld-flat dst = trans (cong (λ z → exec-load-at-resolved j dst (frame-gate al j (sv-as-loc z)) sB) Hx)
                      (trans (cong (λ G → exec-load-at-resolved j dst G sB) (gate-ns ns al j))
                        (trans (ld-res j dst (heapOf x) sB) (cong (λ v → exec-load-with-value dst v sB) mv-eq)))
      R₂ : ∀ v → MemRel B (mem (record s′ { regs = writeReg (writeReg (LocState.regs lm) Input1 x) Output v }) alm) fsB
      R₂ v = rel-regs _ R
      stop : ∀ (fs′ : FlatState) → floc fs′ ≡ record sB { halted = true ; faulted = true }
           → Stop (mem (exec-load-with-value Output nothing s′) alm) fs′
      stop fs′ e = record
        { v-halted = refl
        ; f-halted = cong LocState.halted e
        ; end-eq   = trans (cong (λ b → b , true) (MemRel.lft-eq R)) (sym (cong ending e))
        ; log-eq   = trans (MemRel.log-eq R) (sym (cong LocState.ev-log e)) }

      Mv : Maybe (StoredValue FS) → Mem
      Mv mv = mem (exec-load-with-value Output mv s′) alm

      -- ★ `d` a register
      fin-reg : (cd <ᵇ k) ≡ true → ∀ mv → Res (mem (exec-load-with-value Output mv s′) alm) fsB
                                             (record fsB { floc = exec-load-with-value (Gp cd) mv sB ; fpc = suc (fpc fsB) }) d
      fin-reg ed (just v) = inj₁ (At.postGp (Mv (just v)) fsB (R₂ v) h d v v refl ed (suc (fpc fsB)))
      fin-reg ed nothing  = inj₂ (stop _ refl)

      -- ★ `d` a slot
      fin-slot : (cd <ᵇ k) ≡ false → ∀ mv → Res (mem (exec-load-with-value Output mv s′) alm) fsB
                   (runS (store-at-slot jd ∷ []) (record fsB { floc = exec-load-with-value Output mv sB ; fpc = suc (fpc fsB) })) d
      fin-slot ed (just v) =
        subst (λ b′ → Res (Mv (just v)) fsB (if b′ then f₁ else flat-step-straight (store-at-slot jd) f₁) d) (sym h)
          (subst (λ G → Res (Mv (just v)) fsB (straight-at G (store-at-slot jd) f₁) d) (sym (proj₂ Fd ed))
            (inj₁ (At.postSl (Mv (just v)) fsB (R₂ v) h d v (writeReg rgB Output v) refl refl v refl ed (suc (suc (fpc fsB))))))
        where
          f₁ : FlatState
          f₁ = record fsB { floc = record sB { regs = writeReg rgB Output v } ; fpc = suc (fpc fsB) }
      fin-slot ed nothing  = inj₂ (stop _ refl)

      I : AbstractReg → AbstractInstr
      I dst = instr-load (s-word (p-at r j)) dst

      go : ∀ b → (cd <ᵇ k) ≡ b → Res (mem (exec-load-with-value Output MV s′) alm) fsB
                                    (runS (if b then I (Gp cd) ∷ [] else I Output ∷ store-at-slot jd ∷ []) fsB) d
      go true ed =
        subst (λ b′ → Res (Mv MV) fsB (if b′ then fsB else flat-step-straight (I (Gp cd)) fsB) d) (sym h)
          (subst (λ Y → Res (Mv MV) fsB (record fsB { floc = reg-guard Y sB (load-src (s-word (p-at r j)) (Gp cd) sB al) ; fpc = suc (fpc fsB) }) d)
                 (sym (∧-t Hr (proj₁ Fd ed)))
                 (subst (λ L → Res (Mv MV) fsB (record fsB { floc = L ; fpc = suc (fpc fsB) }) d) (sym (ld-flat (Gp cd))) (fin-reg ed MV)))
      go false ed =
        subst (λ b′ → Res (Mv MV) fsB (if b′ then fsB else runS (store-at-slot jd ∷ []) (flat-step-straight (I Output) fsB)) d) (sym h)
          (subst (λ Y → Res (Mv MV) fsB (runS (store-at-slot jd ∷ []) (record fsB { floc = reg-guard Y sB (load-src (s-word (p-at r j)) Output sB al) ; fpc = suc (fpc fsB) })) d)
                 (sym (∧-t Hr refl))
                 (subst (λ L → Res (Mv MV) fsB (runS (store-at-slot jd ∷ []) (record fsB { floc = L ; fpc = suc (fpc fsB) })) d) (sym (ld-flat Output)) (fin-slot ed MV)))

  -- a `Post` from a state that differs from `fs` in `Input1` alone, as one from `fs`
  from-fs : ∀ {m′ fsB fs′ d w} {fs : FlatState} → (∀ c → rdC fsB c ≡ rdC fs c) → Post m′ fsB fs′ d w ⊎ Stop m′ fs′ → Post m′ fs fs′ d w ⊎ Stop m′ fs′
  from-fs same (inj₁ Q) = inj₁ (record { rel = Post.rel Q ; at-d = Post.at-d Q ; others = λ c ne → trans (Post.others Q c ne) (same c) ; runs = Post.runs Q })
  from-fs same (inj₂ S) = inj₂ S

  open InFun owner B fb col using (insC)

  -- ★★ `vld d p j`'s code, from a related running state with `p`'s colour holding `x`
  vld-core : ∀ d p j x m fs → NS x → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col p) fs
           → rdC fs (col p) ≡ just x → Res (vldM x j m) fs (runS (insC (vld d p j)) fs) d
  vld-core d p j x m fs ns R h Fd Fp rp = go (col p <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cp = col p
      jp = suc (B + cp)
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
  open import Once.LinCore.EmitNames fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VAlloc fmt using (memN)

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
