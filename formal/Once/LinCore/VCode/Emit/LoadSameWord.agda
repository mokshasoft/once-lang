-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.LoadSameWord (was `EmitVal`, T4b) — plan 0.159 R4 (g) (D554): ★ `into d` OF A LOAD
-- THAT GIVES BOTH MACHINES THE SAME WORD.
--
-- A load whose source reads, on both machines, the same `Maybe` word (a word
-- through a heap pointer: `vld`; an address inside a block: `vaddr`) writes
-- it into `d`'s register, or `Output` then `d`'s slot; or both fault. From a
-- related running state, either `d` holds the word and nothing else moved
-- (`VCode.Emit.StraightPost.P.Post`), or both machines stopped alike (`VCode.Emit.Stop.Stop`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.LoadSameWord (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (∧-t; module P)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; gate-at)
open import Once.CCC.Machine.InstrSlot using (src-slot)
open FlatState using (floc; falloc; fpc)
open AbstractExec {FS} using (load-src; reg-guard; src-rd-to)
open ExecFinal {FS} using (exec-load-with-value)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

module ValStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Syntax.Step fmt {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; outOf)
  open Rel ldConst using (MemRel; module MemRel)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (into)
  open P ldConst k ro B col using (Post; FitsC; module At; rel-regs)
  open Stopped ldConst using (Stop)

  -- what a step leaves: related and running, or both stopped alike
  Res : Mem → FlatState → FlatState → ℕ → Set
  Res m′ fs fs′ d = Post m′ fs fs′ d (outOf m′) ⊎ Stop m′ fs′

  -- ★★ `into d src`, the source's load being `MV` on the flat machine, the VCode one's `Output` (its
  -- registers `rg′`) `MV` too
  val-core : ∀ src MV d m fsB rg′ → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → FitsC (col d) fsB
           → src-slot src ≡ nothing → (∀ dst → src-rd-to src dst (floc fsB) ≡ true)
           → (∀ dst → load-src src dst (floc fsB) (falloc fsB) ≡ exec-load-with-value dst MV (floc fsB))
           → Res (mem (exec-load-with-value Output MV (record (Mem.loc m) { regs = rg′ })) (Mem.alloc m)) fsB (runS (into d src) fsB) d
  val-core src MV d m fsB rg′ R h Fd nsl Hs ld = go (col d <ᵇ k) refl
    where
      sB  = floc fsB
      rgB = LocState.regs sB
      cd  = col d
      jd  = slot k B cd
      lm  = Mem.loc m
      alm = Mem.alloc m
      s′  = record lm { regs = rg′ }
      Mv : Maybe (StoredValue FS) → Mem
      Mv mv = mem (exec-load-with-value Output mv s′) alm
      stop : ∀ (fs′ : FlatState) → floc fs′ ≡ record sB { halted = true ; faulted = true } → Stop (Mv nothing) fs′
      stop fs′ e = record
        { v-halted = refl
        ; f-halted = cong LocState.halted e
        ; end-eq   = trans (cong (λ b → b , true) (MemRel.lft-eq R)) (sym (cong ending e))
        ; log-eq   = trans (MemRel.log-eq R) (sym (cong LocState.ev-log e)) }

      fin-reg : (cd <ᵇ k) ≡ true → ∀ mv → Res (Mv mv) fsB (record fsB { floc = exec-load-with-value (Gp cd) mv sB ; fpc = suc (fpc fsB) }) d
      fin-reg ed (just v) = inj₁ (At.postGp (Mv (just v)) fsB (rel-regs _ R) h d v v refl ed (suc (fpc fsB)))
      fin-reg ed nothing  = inj₂ (stop _ refl)

      fin-slot : (cd <ᵇ k) ≡ false → ∀ mv → Res (Mv mv) fsB
                   (runS (store-at-slot jd ∷ []) (record fsB { floc = exec-load-with-value Output mv sB ; fpc = suc (fpc fsB) })) d
      fin-slot ed (just v) =
        subst (λ b′ → Res (Mv (just v)) fsB (if b′ then f₁ else flat-step-straight (store-at-slot jd) f₁) d) (sym h)
          (subst (λ G → Res (Mv (just v)) fsB (straight-at G (store-at-slot jd) f₁) d) (sym (proj₂ Fd ed))
            (inj₁ (At.postSl (Mv (just v)) fsB (rel-regs _ R) h d v (writeReg rgB Output v) refl refl v refl ed (suc (suc (fpc fsB))))))
        where
          f₁ : FlatState
          f₁ = record fsB { floc = record sB { regs = writeReg rgB Output v } ; fpc = suc (fpc fsB) }
      fin-slot ed nothing  = inj₂ (stop _ refl)

      go : ∀ b → (cd <ᵇ k) ≡ b → Res (Mv MV) fsB
                                    (runS (if b then instr-load src (Gp cd) ∷ [] else instr-load src Output ∷ store-at-slot jd ∷ []) fsB) d
      go true ed =
        subst (λ b′ → Res (Mv MV) fsB (if b′ then fsB else flat-step-straight (instr-load src (Gp cd)) fsB) d) (sym h)
          (subst (λ o → Res (Mv MV) fsB (straight-at (gate-at o (instr-load src (Gp cd)) sB (falloc fsB)) (instr-load src (Gp cd)) fsB) d) (sym nsl)
          (subst (λ Y → Res (Mv MV) fsB (record fsB { floc = reg-guard Y sB (load-src src (Gp cd) sB (falloc fsB)) ; fpc = suc (fpc fsB) }) d)
                 (sym (∧-t (Hs (Gp cd)) (proj₁ Fd ed)))
                 (subst (λ L → Res (Mv MV) fsB (record fsB { floc = L ; fpc = suc (fpc fsB) }) d) (sym (ld (Gp cd))) (fin-reg ed MV))))
      go false ed =
        subst (λ b′ → Res (Mv MV) fsB (if b′ then fsB else runS (store-at-slot jd ∷ []) (flat-step-straight (instr-load src Output) fsB)) d) (sym h)
          (subst (λ o → Res (Mv MV) fsB (runS (store-at-slot jd ∷ []) (straight-at (gate-at o (instr-load src Output) sB (falloc fsB)) (instr-load src Output) fsB)) d) (sym nsl)
          (subst (λ Y → Res (Mv MV) fsB (runS (store-at-slot jd ∷ []) (record fsB { floc = reg-guard Y sB (load-src src Output sB (falloc fsB)) ; fpc = suc (fpc fsB) })) d)
                 (sym (∧-t (Hs Output) refl))
                 (subst (λ L → Res (Mv MV) fsB (runS (store-at-slot jd ∷ []) (record fsB { floc = L ; fpc = suc (fpc fsB) })) d) (sym (ld Output)) (fin-slot ed MV))))

  -- a `Res` from a state whose colours read as `fs`'s
  open Rel ldConst using (module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (module Post)

  from-fs : ∀ {m′ fsB fs′ d} {fs : FlatState} → (∀ c → rdC fsB c ≡ rdC fs c) → Res m′ fsB fs′ d → Res m′ fs fs′ d
  from-fs same (inj₁ Q) = inj₁ (record { rel = Post.rel Q ; at-d = Post.at-d Q ; others = λ c ne → trans (Post.others Q c ne) (same c) ; runs = Post.runs Q })
  from-fs same (inj₂ S) = inj₂ S
