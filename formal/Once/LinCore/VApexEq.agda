-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexEq — plan 0.159 (D743 item 7): ★ THE APEX INSTANCE'S
-- OPAQUE NAMES, UNSEALED ONCE. `VApexI.I`'s program `Pv` is `VFnOwed.F.Prog`
-- (`pvF≡`; its equality with the compiler's `ProgramV.vprog` spelling is
-- not proved here: D700, see VApexLO's block-evidence route), and the VCode
-- machine's start `VBaseE.EB.vstart m₀` is the emission's start
-- `VEmitStart.Start.v₀` (main's entry over the memory after `c-start`).
-- Each is `refl` under the unfolding: the same spelling, never two compared
-- (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Data.List using (List; [])
open import Data.Bool using (true)
open import Data.Maybe using (nothing)
open import Once.LinCore.Flat using (Base; Lit; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VApexEq (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (univ)
open import Once.LinCore.VLower (fs-numerics Mach) bw using (module ProgramV)
open import Once.LinCore.MachineLit Mach bw using (ldConst; wordOf)
open import Once.LinCore.VCode (fs-numerics Mach) using (VFun; module VFun)
import Once.LinCore.VEmit
import Once.LinCore.VBaseE
import Once.LinCore.VEmitStart
import Once.LinCore.VApexI
import Once.LinCore.VApexFacts
import Once.LinCore.VOwedApex
import Once.LinCore.VFnOwed
import Once.LinCore.VCheckSound
import Once.LinCore.EmitCall
import Once.LinCore.EmitAssemble

-- ★ the VCode machine's start is the emission's, at any image each runs (`c-start` reads none)
module G {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldC : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (wo : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ))
         (k : ℕ) (ro : RegOps) (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS) where

  v₀≡ : ∀ (image image′ : AbstractTrace)
      → Once.LinCore.VBaseE.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {FS} ds f ldC fr wo Pv
          (Once.LinCore.VOwedApex.Start.m₀ (fs-numerics Mach) (fs-ffi Mach) bw {FS} ds f ldC fr wo Pv entry-frame entry-regs image)
        ≡ Once.LinCore.VEmitStart.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr Pv k ro image′
            (ProgramV.mainV ds f (univ ds f) refl) entry-frame entry-regs
  v₀≡ image image′ = refl

-- ★ `VEmitStart.Init.ini` at `Start`'s own names (over a variable main: the module copies compared cheaply)
module S {FS : FrameSemantics} (ldC : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
         (k : ℕ) (ro : RegOps) (image : AbstractTrace)
         (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS)
         (mainF : VFun ℕ)
         (img : image ≡ Once.LinCore.VEmit.Emit.progC (fs-numerics Mach) ldC k ro mainF VP)
         (fq : fr mainF ≡ Once.LinCore.VEmit.Emit.frOf (fs-numerics Mach) ldC k ro mainF)
         (okM : Once.LinCore.VCheckSound.Valid.validF (fs-numerics Mach) ldC k ro mainF ≡ true)
         (rtM : Once.LinCore.VCheckSound.retF (fs-numerics Mach) nothing mainF ≡ true)
         (pmM : VFun.params mainF ≡ [])
         (P : Once.LinCore.EmitCall.Calls.FunP (fs-numerics Mach) {FS} ldC fr VP k ro image)
         (M : Once.LinCore.VEmitStart.Init.MainP (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr VP k ro image entry-frame entry-regs mainF
                img fq okM rtM pmM P) where

  ini : Once.LinCore.EmitAssemble.Assemble.Rel (fs-numerics Mach) {FS} ldC fr VP k ro image
          (Once.LinCore.VEmitStart.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr VP k ro image mainF entry-frame entry-regs)
          (Once.LinCore.VEmitStart.Start.fs₁ (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr VP k ro image mainF entry-frame entry-regs)
  ini = Once.LinCore.VEmitStart.Init.ini (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr VP k ro image entry-frame entry-regs mainF
          img fq okM rtM pmM P M

module Q {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  opaque
    unfolding Once.LinCore.VApexI.I.m₀ Once.LinCore.VApexI.I.Pv

    -- the instance's start memory, unsealed
    m₀≡ : Once.LinCore.VApexI.I.m₀ Mach bw ds f k ro entry-frame entry-regs image
        ≡ Once.LinCore.VOwedApex.Start.m₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst
            (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
            (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image) entry-frame entry-regs image
    m₀≡ = refl

    -- the instance's program, unsealed
    pvF≡ : Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image
         ≡ Once.LinCore.VFnOwed.F.Prog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst
             (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    pvF≡ = refl

  -- ★ the VCode machine's start (VBase's, over the instance's start memory) is the emission's, at any
  -- spelling `mainF` of main (moved along `mq`, never compared)
  vstart≡ : ∀ (image′ : AbstractTrace) (mainF : VFun ℕ) → ProgramV.mainV ds f (univ ds f) refl ≡ mainF
          → Once.LinCore.VBaseE.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst
              (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
              (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image)
              (Once.LinCore.VApexI.I.m₀ Mach bw ds f k ro entry-frame entry-regs image)
          ≡ Once.LinCore.VEmitStart.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst
              (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image)
              (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image) k ro image′
              mainF entry-frame entry-regs
  vstart≡ image′ .(ProgramV.mainV ds f (univ ds f) refl) refl =
    trans (cong (Once.LinCore.VBaseE.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst
                   (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
                   (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image)) m₀≡)
          (G.v₀≡ {Mach} ds f ldConst (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
                 (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image) k ro entry-frame entry-regs image image′)
