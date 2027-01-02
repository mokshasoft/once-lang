-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.FreeLands — plan 0.159, the other tree walks, drop D3 G6: ★ A TREE'S FREE CALL LANDS, at
-- the apex's instance (`VCode.Apex.Instance`). A tree's free key (`Sim.Base.WhichCall.tree-key`: `treeOf` reads the
-- tree's fields) whose code facts the cover reads (`Arm.TreeWalk.FnFree.FF.covF?`, the first child's offset off the
-- link word) lands by `Arm.TreeWalk.FreeLand.FL.land-tfree`: its name finds the free's function
-- (`FnFree.FF.block-free`, `Sim.Owed.Function.F.find-prog`); elsewhere the caller's (`Shape.ArmOwed`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (_∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)

module Once.LinCore.VCode.Shape.FreeLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; LF; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; kfree; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (treeOf)
open import Once.LinCore.VCode.Sim.Base.WhichCall (fs-numerics Mach) (fs-ffi Mach) bw using (tree-key)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Program; module In; allK; univ; module ProgramW)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Arm.TreeWalk.FnFree
import Once.LinCore.VCode.Arm.TreeWalk.FreeLand
import Once.LinCore.VCode.Shape.ArmOwed
import Once.LinCore.VCode.Compile.Lower
import Data.Nat
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (module Machine)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum (fs-numerics Mach) (fs-ffi Mach) bw using (wCT)
open import Once.CCC.Label using (e-fn)

module FLs {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
           (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where
  private
    U = Program.U ds f
    NCTY = ProgramW.ncty ds f (univ ds f) refl
    frI = Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image
    PvI = Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module OF = Once.LinCore.VCode.Sim.Owed.Function.F (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf using (find-prog)
    module FFm = Once.LinCore.VCode.Arm.TreeWalk.FnFree.FF (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (CovF; block-free; covF?; free-run; freeF; module CovF)
    module FLm = Once.LinCore.VCode.Arm.TreeWalk.FreeLand.FL (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (land-tfree)

  module Lands (arm-lands-owed : Once.LinCore.VCode.Shape.ArmOwed.AO.Owed Mach bw ds f k ro entry-frame entry-regs image) where
    -- ★ a covered free's name finds its function, at the program `Pv` is (moved along the opaque `Pv-def`)
    fF : ∀ {G} (Cv : FFm.CovF G) (q : (bsig nothing (μt (Kone ⊕f G)) One , kfree (μt (Kone ⊕f G))) ∈ allK U)
       → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
         ≡ just (FFm.freeF (idx q) (Kone ⊕f G) (FFm.CovF.p Cv) (FFm.CovF.qs Cv))
    fF {G} Cv q =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (FFm.freeF (idx q) (Kone ⊕f G) (FFm.CovF.p Cv) (FFm.CovF.qs Cv)))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (FFm.block-free (idx q) _ Cv)))

    -- ★★ a tree's free at its fields: where the cover reads it and the first child's offset is off the link word, the
    -- free's land (`FreeLand.FL.land-tfree`); elsewhere owed
    free-at : ∀ {G p qs Es S U′} {kc : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ VR.T₀} {es : Slots Es} {a : MV (μt (Kone ⊕f G))}
                {os : Stk S} {n σ h k₀}
            → (t : treeOf (Kone ⊕f G) ≡ just (p , qs))
            → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kfree (μt (Kone ⊕f G))) ⨾ kc)
            → BR.BaseR (call (kfree (μt (Kone ⊕f G))) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
            → BR.L.Land PvI (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    free-at {G} {p} {qs} t inv C b = pick (FFm.covF? G p qs t)
      where
        pick2 : (Cv : FFm.CovF G)
              → Dec (Once.LinCore.VCode.Compile.Lower.Lowering.cellOff (fs-numerics Mach) bw U NCTY (wCT G) (FFm.CovF.p Cv) ≡ suc (FFm.CovF.p Cv))
              → BR.L.Land PvI _ _ _
        pick2 Cv (yes offP) = FLm.land-tfree (FFm.CovF.fG Cv , λ q → FFm.free-run Cv offP (idx q) (fF Cv q)) refl inv C b
        pick2 Cv (no _)     = arm-lands-owed (tree-key t) tt inv C b
        pick : Maybe (FFm.CovF G) → BR.L.Land PvI _ _ _
        pick (just Cv) = pick2 Cv (Once.LinCore.VCode.Compile.Lower.Lowering.cellOff (fs-numerics Mach) bw U NCTY (wCT G) (FFm.CovF.p Cv) Data.Nat.≟ suc (FFm.CovF.p Cv))
        pick nothing   = arm-lands-owed (tree-key t) tt inv C b

    private
      via : ∀ {F G pq Es S U′} {kc : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ VR.T₀} {es : Slots Es} {a : MV (μt F)}
              {os : Stk S} {n σ h k₀}
          → F ≡ Kone ⊕f G → (t : treeOf F ≡ just pq)
          → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kfree (μt F)) ⨾ kc)
          → BR.BaseR (call (kfree (μt F)) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
          → BR.L.Land PvI (StepI.i-call {κ = kfree (μt F)} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
      via {pq = p , qs} refl t = free-at t

    -- ★★ A TREE'S FREE CALL LANDS, at its key
    free-lands : ∀ {F pq Es S U′} {kc : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ VR.T₀} {es : Slots Es} {a : MV (μt F)}
                   {os : Stk S} {n σ h k₀}
               → (t : treeOf F ≡ just pq)
               → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kfree (μt F)) ⨾ kc)
               → BR.BaseR (call (kfree (μt F)) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → BR.L.Land PvI (StepI.i-call {κ = kfree (μt F)} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    free-lands {F} t = via (proj₂ (Once.LinCore.VCode.Arm.TreeWalk.FreeLand.tree-shape (fs-numerics Mach) (fs-ffi Mach) bw F t)) t
