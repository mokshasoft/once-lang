-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.ListFreeLands — plan 0.159, list-drop owned: ★ A LIST'S FREE CALL LANDS, at the apex's
-- instance (`VCode.Apex.Instance`). A list's free key (`Sim.Base.WhichCall.lfree-key`: no tree, `listOf`) whose code
-- facts the cover reads (`Arm.TreeWalk.FnListFree.LFF.covL`: the lowering's choice) lands by `Arm.TreeWalk.FreeLand.FL.land-tfree` at the
-- list free's run (`FnListFree.LFF.lfree-run`): its name finds `Lowering.listFree` (`Lowering.BlockChoice.block-list`,
-- `Sim.Owed.Function.F.find-prog`). Never owed: lent arms free their lists.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (true)
open import Data.List.Base using (_∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)

module Once.LinCore.VCode.Shape.ListFreeLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; LF; μt; Kone; Kzero; Kb; Kμ; Idf; _⊕f_; _⊗f_)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; kfree; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (treeOf; listOf)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Program; module In; allK; univ; module ProgramW)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Arm.TreeWalk.FnListFree
import Once.LinCore.VCode.Lowering.BlockChoice
import Once.LinCore.VCode.Arm.TreeWalk.FreeLand
import Once.LinCore.VCode.Compile.Lower
import Data.Nat
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (module Machine)
open import Once.CCC.Label using (e-fn)

-- (a list's layer a sum with a nil)
list-shape : ∀ F → listOf F ≡ true → Σ LF λ G → F ≡ Kone ⊕f G
list-shape (Kone ⊕f G)        _  = G , refl
list-shape Idf                ()
list-shape Kone               ()
list-shape Kzero              ()
list-shape (Kb _)             ()
list-shape (Kμ _)             ()
list-shape (Idf ⊕f _)         ()
list-shape (Kzero ⊕f _)       ()
list-shape (Kb _ ⊕f _)        ()
list-shape (Kμ _ ⊕f _)        ()
list-shape ((_ ⊕f _) ⊕f _)    ()
list-shape ((_ ⊗f _) ⊕f _)    ()
list-shape (_ ⊗f _)           ()

module LFLs {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
            (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where
  private
    U = Program.U ds f
    NCTY = ProgramW.ncty ds f (univ ds f) refl
    frI = Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image
    PvI = Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module OF = Once.LinCore.VCode.Sim.Owed.Function.F (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf using (find-prog)
    module LFm = Once.LinCore.VCode.Arm.TreeWalk.FnListFree.LFF (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (covL; lfree-run; module CovL)
    module FLm = Once.LinCore.VCode.Arm.TreeWalk.FreeLand.FL (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (land-tfree)
    module Ch = Once.LinCore.VCode.Lowering.BlockChoice (fs-numerics Mach) (fs-ffi Mach) bw using (module Choice)

  module Lands where
    -- ★ a list's free name finds the list free, at the program `Pv` is (moved along the opaque `Pv-def`)
    fF : ∀ {G} → treeOf (Kone ⊕f G) ≡ nothing → listOf (Kone ⊕f G) ≡ true
       → (q : (bsig nothing (μt (Kone ⊕f G)) One , kfree (μt (Kone ⊕f G))) ∈ allK U)
       → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
         ≡ just (Once.LinCore.VCode.Compile.Lower.Lowering.listFree (fs-numerics Mach) bw U NCTY (idx q) (Kone ⊕f G))
    fF {G} t l q =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (Once.LinCore.VCode.Compile.Lower.Lowering.listFree (fs-numerics Mach) bw U NCTY (idx q) (Kone ⊕f G)))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (Ch.Choice.block-list U NCTY (idx q) (Kone ⊕f G) _ t l)))

    -- ★★ a list's free at its fields: the free's land at the list free's run (the lowering's choice its code facts)
    lfree-at : ∀ {G Es S U′} {kc : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ VR.T₀} {es : Slots Es} {a : MV (μt (Kone ⊕f G))}
                 {os : Stk S} {n σ h k₀}
             → (t : treeOf (Kone ⊕f G) ≡ nothing) (l : listOf (Kone ⊕f G) ≡ true)
             → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kfree (μt (Kone ⊕f G))) ⨾ kc)
             → BR.BaseR (call (kfree (μt (Kone ⊕f G))) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
             → BR.L.Land PvI (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    lfree-at {G} t l inv C b =
      FLm.land-tfree (LFm.CovL.fG Cv , λ q → LFm.lfree-run Cv (idx q) (fF t l q)) refl inv C b
      where Cv = LFm.covL G l

    private
      via : ∀ {F G Es S U′} {kc : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ VR.T₀} {es : Slots Es} {a : MV (μt F)}
              {os : Stk S} {n σ h k₀}
          → F ≡ Kone ⊕f G → (t : treeOf F ≡ nothing) (l : listOf F ≡ true)
          → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kfree (μt F)) ⨾ kc)
          → BR.BaseR (call (kfree (μt F)) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
          → BR.L.Land PvI (StepI.i-call {κ = kfree (μt F)} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
      via refl t l = lfree-at t l

    -- ★★ A LIST'S FREE CALL LANDS, at its key
    lfree-lands : ∀ {F Es S U′} {kc : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ VR.T₀} {es : Slots Es} {a : MV (μt F)}
                    {os : Stk S} {n σ h k₀}
                → (t : treeOf F ≡ nothing) (l : listOf F ≡ true)
                → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kfree (μt F)) ⨾ kc)
                → BR.BaseR (call (kfree (μt F)) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                → BR.L.Land PvI (StepI.i-call {κ = kfree (μt F)} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    lfree-lands {F} t l = via (proj₂ (list-shape F l)) t l
