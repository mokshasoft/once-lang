-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.CopyLands — plan 0.159, the other tree walks, drop D2.4: ★ A TREE'S COPY CALL LANDS, at
-- the apex's instance (`VCode.Apex.Instance`). A tree's copy key (`Sim.Base.WhichCall.copy-key`: `treeOf` reads the
-- tree's fields) whose cover the identity fields give (`Arm.TreeWrite.CopyCover.CC.covCopy?`) and whose words are
-- plain lands by `Arm.TreeWrite.CopyLand.CPL.land-tcopy`: its name finds the copy's function
-- (`CopyCover.CC.block-copy`, `Sim.Owed.Function.F.find-prog`); elsewhere the caller's (`Shape.ArmOwed`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (true; false)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using ([]; _∷_; upTo)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)

module Once.LinCore.VCode.Shape.CopyLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; LF; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; kcopy; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; vw)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (treeOf)
open import Once.LinCore.VCode.Sim.Base.WhichCall (fs-numerics Mach) (fs-ffi Mach) bw using (copy-key)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Program; module In; allK; univ; module ProgramW)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV; mone)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Apex.OwedMachine
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Arm.TreeWrite.CoverRead
import Once.LinCore.VCode.Arm.TreeWrite.CopyCover
import Once.LinCore.VCode.Arm.TreeWrite.CopyLand
import Once.LinCore.VCode.Arm.TreeWalk.FreeLand
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Shape.ArmOwed
import Data.Nat
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (module Machine)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum (fs-numerics Mach) (fs-ffi Mach) bw using (wCT)
open import Once.CCC.Label using (e-fn)

module CLs {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
           (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace)
           (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f)
                   (ProgramW.ncty ds f (univ ds f) refl) wordOf ldConst
                   (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image)
                   (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)) where
  private
    U = Program.U ds f
    NCTY = ProgramW.ncty ds f (univ ds f) refl
    frI = Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image
    PvI = Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module OF = Once.LinCore.VCode.Sim.Owed.Function.F (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf using (find-prog)
    module EXM = Once.LinCore.VCode.Arm.Recursion.Expr.EX (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst frI PvI using (plainE)
    module OM = Once.LinCore.VCode.Apex.OwedMachine.M Mach bw (univ ds f) NCTY frI PvI using (lit-ok)
    module CCm = Once.LinCore.VCode.Arm.TreeWrite.CopyCover.CC (fs-numerics Mach) (fs-ffi Mach) bw U NCTY using (CovCopy; block-copy; covCopy?; module CovCopy)
    module CLm = Once.LinCore.VCode.Arm.TreeWrite.CopyLand.CPL (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (land-tcopy)
    module LW = Once.LinCore.VCode.Compile.Lower.Lowering (fs-numerics Mach) bw U NCTY using (module TreeWrite)
    module CR = Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR (fs-numerics Mach) (fs-ffi Mach) bw U NCTY using (module CopyCode; module CovCp; module CovR)

  module Lands (arm-lands-owed : Once.LinCore.VCode.Shape.ArmOwed.AO.Owed Mach bw ds f k ro entry-frame entry-regs image) where
    -- ★ a covered copy's name finds its function, at the program `Pv` is (moved along the opaque `Pv-def`)
    fC : ∀ {G} (Cc : CCm.CovCopy G) (q : (bsig (just (μt (Kone ⊕f G))) One (μt (Kone ⊕f G)) , kcopy (μt (Kone ⊕f G))) ∈ allK U)
       → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
         ≡ just (LW.TreeWrite.copyFun 0 (wCT G) (CR.CovR.p (CR.CovCp.rd (CCm.CovCopy.cp Cc))) (CR.CovR.qs (CR.CovCp.rd (CCm.CovCopy.cp Cc)))
                                      (CR.CovR.fs (CR.CovCp.rd (CCm.CovCopy.cp Cc))) (idx q) (0 ∷ upTo 0)
                                      (CR.CopyCode.is (CR.CovCp.cc (CCm.CovCopy.cp Cc)) , CR.CopyCode.fr (CR.CovCp.cc (CCm.CovCopy.cp Cc))))
    fC {G} Cc q =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (LW.TreeWrite.copyFun 0 (wCT G) (CR.CovR.p (CR.CovCp.rd (CCm.CovCopy.cp Cc))) (CR.CovR.qs (CR.CovCp.rd (CCm.CovCopy.cp Cc)))
                                                (CR.CovR.fs (CR.CovCp.rd (CCm.CovCopy.cp Cc))) (idx q) (0 ∷ upTo 0)
                                                (CR.CopyCode.is (CR.CovCp.cc (CCm.CovCopy.cp Cc)) , CR.CopyCode.fr (CR.CovCp.cc (CCm.CovCopy.cp Cc)))))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (CCm.block-copy (idx q) _ Cc)))

    -- ★★ a tree's copy at its fields: where the identity fields cover it and its words are plain, the copy's land
    -- (`CopyLand.CPL.land-tcopy`); elsewhere owed
    copy-at : ∀ {G p qs Es S U′} {kc : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ VR.T₀}
                {es : Slots (μt (Kone ⊕f G) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
            → (t : treeOf (Kone ⊕f G) ≡ just (p , qs))
            → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kcopy (μt (Kone ⊕f G))) ⨾ kc)
            → BR.BaseR (call (kcopy (μt (Kone ⊕f G))) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
            → BR.L.Land PvI (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    copy-at {G} {p} {qs} {es = vw t₀ es′} {a = mone} t inv C b = pick (CCm.covCopy? G p qs t)
      where
        pick : Maybe (CCm.CovCopy G) → BR.L.Land PvI _ _ _
        pick (just Cc) = byP (all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.words 0 (wCT G) (CR.CovR.p R) (CR.CovR.qs R) (CR.CovR.fs R))) refl
          where
            R = CR.CovCp.rd (CCm.CovCopy.cp Cc)
            byP : ∀ x → all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.words 0 (wCT G) (CR.CovR.p R) (CR.CovR.qs R) (CR.CovR.fs R)) ≡ x → BR.L.Land PvI _ _ _
            byP true  pl = CLm.land-tcopy OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) (Cc , tt , pl , fC Cc) refl inv C b
            byP false _  = arm-lands-owed (copy-key t) tt inv C b
        pick nothing   = arm-lands-owed (copy-key t) tt inv C b

    private
      via : ∀ {F G pq Es S U′} {kc : Codeᴵ (μt F ∷ Es ∣ μt F ∷ S) U′} {r : Ret U′ VR.T₀} {es : Slots (μt F ∷ Es)} {a : MV One}
              {os : Stk S} {n σ h k₀}
          → F ≡ Kone ⊕f G → (t : treeOf F ≡ just pq)
          → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kcopy (μt F)) ⨾ kc)
          → BR.BaseR (call (kcopy (μt F)) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
          → BR.L.Land PvI (StepI.i-call {κ = kcopy (μt F)} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
      via {pq = p , qs} refl t = copy-at t

    -- ★★ A TREE'S COPY CALL LANDS, at its key
    copy-lands : ∀ {F pq Es S U′} {kc : Codeᴵ (μt F ∷ Es ∣ μt F ∷ S) U′} {r : Ret U′ VR.T₀} {es : Slots (μt F ∷ Es)} {a : MV One}
                   {os : Stk S} {n σ h k₀}
               → (t : treeOf F ≡ just pq)
               → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kcopy (μt F)) ⨾ kc)
               → BR.BaseR (call (kcopy (μt F)) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → BR.L.Land PvI (StepI.i-call {κ = kcopy (μt F)} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    copy-lands {F} t = via (proj₂ (Once.LinCore.VCode.Arm.TreeWalk.FreeLand.tree-shape (fs-numerics Mach) (fs-ffi Mach) bw F t)) t
