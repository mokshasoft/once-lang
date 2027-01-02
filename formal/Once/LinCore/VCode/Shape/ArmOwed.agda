-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.ArmOwed — plan 0.159, the other tree walks: what lands an arm key's call that no arm's
-- proof covers yet, at the apex's instance: the caller's (`Shape.OwedArmLands`'s `arm-lands-owed`). The arms' land
-- modules (`Shape.WalkLands`, `Shape.FreeLands`) take it; its own module, so none of them loads another's cone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)

module Once.LinCore.VCode.Shape.ArmOwed (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; Key; BSig; _⊳_)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI)
open import Once.LinCore.VCode.Sim.Base.WhichCall (fs-numerics Mach) (fs-ffi Mach) bw using (ArmKey; NonRec)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Program; module In)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Apex.Instance

module AO {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
          (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where
  private
    U = Program.U ds f
    frI = Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf using (T₀)
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf

  -- what lands an arm key no arm's proof covers: the caller's
  Owed : Set
  Owed = ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
           {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
         → (ak : ArmKey κ) → NonRec ak → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
         → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
