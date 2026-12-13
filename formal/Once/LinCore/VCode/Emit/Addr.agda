-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Addr (was `EmitAddr`, T4b) — plan 0.159 R4 (g) (D554): ★ `vaddr d p j`, THE
-- ADDRESS OF A CELL THROUGH A NAME'S POINTER.
--
-- The emission writes the pointer's base (its register, or its slot
-- reloaded into `Input1`), then `into d` of `s-addr-at`. The heap gate
-- faults on a stack pointer and a non-pointer alike, and the address
-- inside the block depends on the pointer and the allocator alone: so both
-- machines get the same word, or both fault, with no `NS` hypothesis
-- (`VCode.Emit.LoadSameWord.val-core`). The word is a heap pointer (R4 (e) keeps it).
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
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Addr (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vaddr)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.LoadSameWord fmt {FS} using (module ValStep)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (load-src; reg-rd)
open ExecFinal {FS} using (exec-load-with-value; exec-addr-at-resolved; exec-addr-in-block; in-block?; heap-gate)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped; NS; ns-heap; HeapNS; lw-ns; lw-hns; module Words)
open import Once.Memory.HeapAddress using (offsetHL)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

-- what an address resolves to: the word, or nothing (a fault)
adBlk : Bool → ValueLocation FS → Maybe (StoredValue FS)
adBlk true  loc = just (SV-Ptr loc)
adBlk false loc = nothing

adOut : (ℕ → ℕ) → ℕ → Maybe (ValueLocation FS) → Maybe (StoredValue FS)
adOut bs j (just loc) = adBlk (in-block? bs (offsetLoc loc j)) (offsetLoc loc j)
adOut bs j nothing    = nothing

ad-blk : ∀ dst b loc s → exec-addr-in-block dst b loc s ≡ exec-load-with-value dst (adBlk b loc) s
ad-blk dst true  loc s = refl
ad-blk dst false loc s = refl

ad-res : ∀ dst bs j G s → exec-addr-at-resolved dst bs j G s ≡ exec-load-with-value dst (adOut bs j G) s
ad-res dst bs j (just loc) s = ad-blk dst (in-block? bs (offsetLoc loc j)) (offsetLoc loc j) s
ad-res dst bs j nothing    s = refl

-- ★ D556: an address that resolves is a heap pointer, no stack pointer
ad-ns : ∀ bs j G w → adOut bs j (heap-gate G) ≡ just w → NS w
ad-ns bs j (just (AtDynamic hl)) w e = blk (in-block? bs (AtDynamic (offsetHL hl j))) e
  where
    blk : ∀ b → adBlk b (AtDynamic (offsetHL hl j)) ≡ just w → NS w
    blk true  refl = ns-heap
    blk false ()
ad-ns bs j (just (AtStack _ _)) w ()
ad-ns bs j nothing              w ()

module AddrStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf; withI)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (Post; module Post; FitsC)
  open ValStep ldConst k ro B owner fb col us using (Res; val-core; from-fs)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC)

  vadM : StoredValue FS → ℕ → Mem → Mem
  vadM x j m = run (addr-at j) (withI x m)

  open Words ldConst using (OutNS; run-ns; run-hns)

  -- ★ D556: running, it holds a heap pointer; it writes no heap
  vaddr-ns : ∀ x j m → OutNS (vadM x j m)
  vaddr-ns x j m = run-ns (addr-at j) s′ alm
      (subst (λ L → OutNS (mem L alm)) (sym (ad-res Output bs j (heap-gate G) s′)) (lw-ns (adOut bs j (heap-gate G)) s′ (ad-ns bs j G)))
    where
      alm = Mem.alloc m
      s′  = record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Input1 x }
      bs  = AllocState.block-size alm
      G   = sv-as-loc x

  vaddr-hns : ∀ x j m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (vadM x j m))
  vaddr-hns x j m H = run-hns (addr-at j) s′ alm H
      (λ H′ → subst HeapNS (sym (ad-res Output bs j (heap-gate G) s′)) (lw-hns Output (adOut bs j (heap-gate G)) s′ H′))
    where
      alm = Mem.alloc m
      s′  = record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Input1 x }
      bs  = AllocState.block-size alm
      G   = sv-as-loc x

  -- ★★ from a state whose register `r` holds the pointer: `into d` of the address at offset `j`
  tail-core : ∀ x j d r m fsB → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → FitsC (col d) fsB
            → reg-rd (floc fsB) r ≡ true → readReg (LocState.regs (floc fsB)) r ≡ x
            → Res (vadM x j m) fsB (runS (InFun.into owner B fb col us d (s-addr-at r j)) fsB) d
  tail-core x j d r m fsB R h Fd Hr Hx =
    subst (λ z → Res z fsB (runS (InFun.into owner B fb col us d (s-addr-at r j)) fsB) d) (sym vm-eq)
      (val-core (s-addr-at r j) MV d m fsB (writeReg (LocState.regs lm) Input1 x) R h Fd refl (λ _ → Hr) ld)
    where
      sB  = floc fsB
      al  = falloc fsB
      lm  = Mem.loc m
      alm = Mem.alloc m
      s′  = record lm { regs = writeReg (LocState.regs lm) Input1 x }
      MV  = adOut (AllocState.block-size al) j (heap-gate (sv-as-loc x))
      vm-eq : vadM x j m ≡ mem (exec-load-with-value Output MV s′) alm
      vm-eq = cong (λ L → mem L alm)
                (trans (ad-res Output (AllocState.block-size alm) j (heap-gate (sv-as-loc x)) s′)
                  (cong (λ a → exec-load-with-value Output (adOut (AllocState.block-size a) j (heap-gate (sv-as-loc x))) s′) (MemRel.al-eq R)))
      ld : ∀ dst → load-src (s-addr-at r j) dst sB al ≡ exec-load-with-value dst MV sB
      ld dst = trans (cong (λ z → exec-addr-at-resolved dst (AllocState.block-size al) j (heap-gate (sv-as-loc z)) sB) Hx)
                 (ad-res dst (AllocState.block-size al) j (heap-gate (sv-as-loc x)) sB)

  -- ★★ `vaddr d p j`'s code, from a related running state with `p`'s colour holding `x`
  vaddr-core : ∀ d p j x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col p) fs
             → rdC fs (col p) ≡ just x → Res (vadM x j m) fs (runS (insC (vaddr d p j)) fs) d
  vaddr-core d p j x m fs R h Fd Fp rp = go (col p <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cp = col p
      jp = slot k B cp
      T : AbstractReg → AbstractTrace
      T r = InFun.into owner B fb col us d (s-addr-at r j)
      bse : Bool → AbstractTrace × AbstractReg
      bse b = if b then ([] , Gp cp) else (restore-input jp ∷ [] , Input1)
      rd : ∀ b → (cp <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                    else readLoc s₀ (AtStack (cur al) jp)) ≡ just x
      rd b ep = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jp)) ≡ just x) ep rp
      go : ∀ b → (cp <ᵇ k) ≡ b → Res (vadM x j m) fs (runS (proj₁ (bse b) ++ T (proj₂ (bse b))) fs) d
      go true ep =
        let ov = okval (Registers.gp-ok rg cp) (Registers.gp rg cp) x (rd true ep)
        in tail-core x j d (Gp cp) m fs R h Fd (∧-t (proj₁ Fp ep) (proj₁ ov)) (proj₂ ov)
      go false ep =
        subst (λ b′ → Res (vadM x j m) fs (if b′ then fs else runS (T Input1) (flat-step-straight (restore-input jp) fs)) d) (sym h)
          (subst (λ G → Res (vadM x j m) fs (runS (T Input1) (straight-at G (restore-input jp) fs)) d) (sym (proj₂ Fp ep))
            (subst (λ mv → Res (vadM x j m) fs (runS (T Input1) (record fs { floc = exec-load-with-value Input1 mv s₀ ; fpc = suc (fpc fs) })) d)
                   (sym (rd false ep))
                   (from-fs {fsB = fsB} {fs = fs} (λ c → refl)
                     (tail-core x j d Input1 m fsB (rel-flat R (writeReg rg Input1 x) (suc (fpc fs))) h Fd refl refl))))
        where
          fsB : FlatState
          fsB = record fs { floc = record s₀ { regs = writeReg rg Input1 x } ; fpc = suc (fpc fs) }

  ----------------------------------------------------------------------
  -- ★★ `vaddr d p j` with the names: kept, or both stopped alike
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; set; Env; faultM)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  vaddr-step : ∀ d p j (e : Env) m fs {Lin out : List ℕ} {x} → e p ≡ just x → memN p Lin ≡ true
             → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col p) fs
             → NamesAt e fs Lin
             → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
             → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
             → let r = stepI (vaddr d p j) e m ; fs′ = runS (insC (vaddr d p j)) fs in
               (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stopped.Stop ldConst (proj₂ r) fs′
  vaddr-step d p j e m fs {Lin} {out} {x} ep pL R h Fd Fp nm live sep =
    subst (λ o → let r = Data.Maybe.maybe′ (λ w → set e d (outOf (vadM w j m)) , vadM w j m) (e , faultM m) o in
                 (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stopped.Stop ldConst (proj₂ r) fs′)
          (sym ep) (fin (vaddr-core d p j x m fs R h Fd Fp (nm p pL x ep)))
    where
      fs′ = runS (insC (vaddr d p j)) fs
      m′ = vadM x j m
      fin : Res m′ fs fs′ d
          → (MemRel B m′ fs′ × NamesAt (set e d (outOf m′)) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stopped.Stop ldConst m′ fs′
      fin (inj₁ Q) = inj₁ (Post.rel Q , def-step {e} {fs} {fs′} {d} {outOf m′} {Lin} {out} nm (Post.at-d Q) (Post.others Q) live sep , Post.runs Q)
      fin (inj₂ S) = inj₂ S
