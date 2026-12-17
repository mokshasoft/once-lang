-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.InstanceUnsealed (was `VApexEq`, T4b) — plan 0.159 (D743 item 7): ★ THE APEX INSTANCE'S
-- OPAQUE NAMES, UNSEALED ONCE. `VCode.Apex.Instance.I`'s program `Pv` is `VCode.Sim.Owed.Function.F.Prog`
-- (`pvF≡`; its equality with the compiler's `ProgramV.vprog` spelling is
-- VImageEq.P.pv≡, D749), and the VCode
-- machine's start `VCode.Sim.Base.MainEnd.EB.vstart m₀` is the emission's start
-- `VCode.Emit.Start.Start.v₀` (main's entry over the memory after `c-start`).
-- Each is `refl` under the unfolding: the same spelling, never two compared
-- (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Data.List.Base using (List; [])
open import Data.Bool.Base using (Bool; true)
open import Once.CCC.Label using (EntryId)
open import Data.Maybe.Base using (nothing)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Apex.InstanceUnsealed (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (univ)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (module ProgramV)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module VFun)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Sim.Base.MainEnd
import Once.LinCore.VCode.Emit.Start
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Apex.OwedInstance
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.SuspendedCallers
import Once.LinCore.VCode.Emit.Assemble

-- ★ the VCode machine's start is the emission's, at any image each runs (`c-start` reads none)
module G {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldC : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (wo : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ))
         (k : ℕ) (ro : RegOps) (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS) where

  v₀≡ : ∀ (image image′ : AbstractTrace)
      → Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {FS} ds f ldC fr wo Pv
          (Once.LinCore.VCode.Apex.OwedInstance.Start.m₀ (fs-numerics Mach) (fs-ffi Mach) bw {FS} ds f ldC fr wo Pv entry-frame entry-regs image)
        ≡ Once.LinCore.VCode.Emit.Start.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr Pv k ro H image′
            (ProgramV.mainV ds f (univ ds f) refl) entry-frame entry-regs
  v₀≡ image image′ = refl

-- ★ `VCode.Emit.Start.Init.ini` at `Start`'s own names (over a variable main: the module copies compared cheaply)
module S {FS : FrameSemantics} (ldC : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
         (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) (image : AbstractTrace)
         (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS)
         (mainF : VFun ℕ)
         (img : image ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics Mach) ldC k ro H free mainF VP)
         (fq : fr mainF ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics Mach) ldC k ro H free mainF)
         (okM : Once.LinCore.VCode.Check.Soundness.Valid.validF (fs-numerics Mach) ldC k ro mainF ≡ true)
         (rtM : Once.LinCore.VCode.Check.Soundness.retF (fs-numerics Mach) nothing mainF ≡ true)
         (pmM : VFun.params mainF ≡ [])
         (P : Once.LinCore.VCode.Emit.SuspendedCallers.Calls.FunP (fs-numerics Mach) {FS} ldC fr VP k ro H image)
         (M : Once.LinCore.VCode.Emit.Start.Init.MainP (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr VP k ro H free image entry-frame entry-regs mainF
                img fq okM rtM pmM P) where

  ini : Once.LinCore.VCode.Emit.Assemble.Assemble.Rel (fs-numerics Mach) {FS} ldC fr VP k ro H image
          (Once.LinCore.VCode.Emit.Start.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr VP k ro H image mainF entry-frame entry-regs)
          (Once.LinCore.VCode.Emit.Start.Start.fs₁ (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr VP k ro H image mainF entry-frame entry-regs)
  ini = Once.LinCore.VCode.Emit.Start.Init.ini (fs-numerics Mach) (fs-ffi Mach) bw {FS} ldC fr VP k ro H free image entry-frame entry-regs mainF
          img fq okM rtM pmM P M

module Q {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  opaque
    unfolding Once.LinCore.VCode.Apex.Instance.I.m₀ Once.LinCore.VCode.Apex.Instance.I.Pv

    -- the instance's start memory, unsealed
    m₀≡ : Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image
        ≡ Once.LinCore.VCode.Apex.OwedInstance.Start.m₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst
            (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
            (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) entry-frame entry-regs image
    m₀≡ = refl

    -- the instance's program, unsealed
    pvF≡ : Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image
         ≡ Once.LinCore.VCode.Sim.Owed.Function.F.Prog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst
             (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    pvF≡ = refl

  -- ★ the VCode machine's start (VBase's, over the instance's start memory) is the emission's, at any
  -- spelling `mainF` of main (moved along `mq`, never compared)
  vstart≡ : ∀ (image′ : AbstractTrace) (mainF : VFun ℕ) → ProgramV.mainV ds f (univ ds f) refl ≡ mainF
          → Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst
              (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
              (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)
              (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image)
          ≡ Once.LinCore.VCode.Emit.Start.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst
              (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image)
              (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) k ro H image′
              mainF entry-frame entry-regs
  vstart≡ image′ .(ProgramV.mainV ds f (univ ds f) refl) refl =
    trans (cong (Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst
                   (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
                   (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)) m₀≡)
          (G.v₀≡ {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
                 (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) k ro entry-frame entry-regs image image′)
