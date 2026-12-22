-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Owed — plan 0.159 (P1–P11): ★★ WHAT THE PASSES OWE, as postulates in one place, each
-- only for the programs a pass (or an arm key) touches.
--
-- Between the lowering's program (simulated from the source, `VCode.Apex.MachineWorld`) and the one emitted
-- (`VCode.Passes.Compiled`) stand the accumulating loops (`Compile.Accumulate`) and the loops taken (`Emit.pickLoops`);
-- no VCode pass since D806 (plan 0.159 THE CLEANUP: the shapes are decided where the lowering makes them).
--   * `ops-kept`: they add no op — PROVED where no pass acts and every arm key is a rec key (`Passes.OpsKept.ops-narrow`,
--     over `Image.ProgramOps`: the lowering writes only the universe's ops; a rec key's functions, `Arm.Recursion.Ops`),
--     `ops-kept-owed` for the others;
--   * `pass-sim`: the lowering's program, run (`VCode.Apex.MachineWorld`, from the source), is the emitted program,
--     run: the same observables, the control steps within a factor, the residue's trace (`VCode.Passes.Follow.PassSim`).
--     PROVED where no pass acts (`Passes.Compiled.noPass?`: no accumulating entry, no loop form — list-sum): the
--     lowering runs at the emitted sizing (plan 0.159 route 1), so one program and one start (`Follow.pass-eq`); the
--     postulate `pass-sim-owed` covers only the programs a pass touches. `follows` (a covered program follows the
--     source) is proved from it (`Follow.follow`).
-- Each pass's proof discharges its part; the module goes with the last, before the branch lands on master.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Passes.Owed (FS : FrameSemantics) where

open import Data.List.Base using ([])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Once.CCC.Machine.SMCore using (RegOps; Registers)
open import Once.Denotation.Program using (Declared-at)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
open import Once.LinCore.Core.Syntax (fs-numerics FS) using (One; Defs; LTm; module Sig)
open import Once.LinCore.Image.Universe (fs-numerics FS) bw using (univ; module Univ; module Program)
import Once.IR.Semantics.Trace
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Apex.Lowered
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Layers
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Trace.LoweredWithTrace
import Once.LinCore.VCode.Passes.Follow
import Once.LinCore.VCode.Apex.MachineWorld
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Syntax
import Once.LinCore.Machine.Literals
import Data.Nat
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Passes.OpsKept
import Once.LinCore.VCode.Shape.OwedAccLands
import Once.LinCore.VCode.Shape.NoArm

module G {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) where
  private
    c = Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro
  open Once.LinCore.VCode.Passes.Compiled.Compiled c using (mainF; VP; H; free; N)

  -- ★★ the passes add no op, where they act or an arm key other than a rec key is there (`Passes.Compiled.NoPass`,
  -- `Shape.NoArm.RecArms`)
  postulate
    ops-kept-owed : ¬ (Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro × Once.LinCore.VCode.Shape.NoArm.RecArms (fs-numerics FS) (fs-ffi FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) × Once.LinCore.VCode.Shape.OwedAccLands.NoAcc.NoAcc FS bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) (Once.LinCore.Image.Universe.ProgramW.ncty (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)) → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (univ ds f) mainF VP

  private
    -- where no pass acts and every arm key is a rec key, the program is the lowering's, whose ops are the universe's
    -- (`Passes.OpsKept.ops-narrow`)
    byOps : Dec (Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro) → Dec (Once.LinCore.VCode.Shape.NoArm.RecArms (fs-numerics FS) (fs-ffi FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)) → Dec (Once.LinCore.VCode.Shape.OwedAccLands.NoAcc.NoAcc FS bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) (Once.LinCore.Image.Universe.ProgramW.ncty (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)) → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (univ ds f) mainF VP
    byOps (yes np) (yes na) (yes nc) = Once.LinCore.VCode.Passes.OpsKept.ops-narrow FS ds f k ro np na nc
    byOps (no ¬np) _        _        = ops-kept-owed (λ x → ¬np (proj₁ x))
    byOps (yes _)  (no ¬na) _        = ops-kept-owed (λ x → ¬na (proj₁ (proj₂ x)))
    byOps (yes _)  (yes _)  (no ¬nc) = ops-kept-owed (λ x → ¬nc (proj₂ (proj₂ x)))

  -- ★ the passes add no op: proved for a program no pass touches whose arm keys are rec keys (list-sum, tree-general),
  -- owed for the others
  ops-kept : Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (univ ds f) mainF VP
  ops-kept = byOps (Once.LinCore.VCode.Passes.Compiled.noPass? FS ds f k ro)
                   (Once.LinCore.VCode.Shape.NoArm.recArms? (fs-numerics FS) (fs-ffi FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
                   (Once.LinCore.VCode.Shape.OwedAccLands.NoAcc.noAcc? FS bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) (Once.LinCore.Image.Universe.ProgramW.ncty (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl))

  module _ (ok : Once.LinCore.VCode.Passes.Compiled.PushCovered FS c) (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS)
           (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics FS) {FS} ro) (kg : k ≤ FrameSemantics.fs-gp FS) where
    private
      module L = Once.LinCore.VCode.Apex.Lowered.L FS bw k ro H free N mainF VP ok entry-frame entry-regs I kg
      module T = Once.LinCore.VCode.Trace.LoweredWithTrace.T (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst L.fr
      module V = Once.LinCore.VCode.Layers (fs-numerics FS) (fs-ffi FS) bw

    -- the source's run followed, by this program from this start
    Follows : Set₁
    Follows = Σ (T.VLoweredT ds f (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics FS) (fs-ffi FS) bw (FrameSemantics.fs-interp FS)) [])
                λ VT → V.VLowered.vprog (T.VLoweredT.V VT) ≡ VP × V.VLowered.v-start (T.VLoweredT.V VT) ≡ L.v₀

    -- this program's ops declared by the machine's world
    Decl : Set
    Decl = ∀ {s} → s ∈ Univ.ops (Program.U ds f)
         → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp FS)) (Sig.info s) (SigOpInfo.sem (Sig.info s))

    private
      module MW = Once.LinCore.VCode.Apex.MachineWorld.W FS bw ds f k ro entry-frame entry-regs
      -- the lowering's frames (the machine is frame-polymorphic: a size is gated, never observed)
      fr₀ : Once.LinCore.VCode.Syntax.VFun (fs-numerics FS) ℕ → ℕ
      fr₀ = Once.LinCore.VCode.Apex.Instance.I.fr FS bw ds f k ro entry-frame entry-regs
              []
      Vw : Decl → V.VLowered {FS} ldConst fr₀ ds f (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics FS) (fs-ffi FS) bw (FrameSemantics.fs-interp FS)) []
      Vw decl = Once.LinCore.VCode.Trace.LoweredWithTrace.T.VLoweredT.V (MW.vloweredT decl)

    -- ★★ WHAT THE PASSES OWE where a pass acts (`Passes.Compiled.NoPass` fails: an accumulating loop's entry, a loop
    -- form): the lowering's program, run, is the emitted one, run (`VCode.Passes.Follow`)
    postulate
      pass-sim-owed : (decl : Decl) → ¬ Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro
                    → Once.LinCore.VCode.Passes.Follow.PassSim (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst fr₀ L.fr
                                   (V.VLowered.vprog (Vw decl)) VP (V.VLowered.v-start (Vw decl)) L.v₀

    private
      -- (plan 0.159 route 1) where no pass acts, none stands between: one sizing (`Apex.Instance.I.fr-eq`), one program
      -- (`Passes.Compiled.prog-vp`), one start (`Apex.Instance.I.start-eq` at `Passes.Compiled.compiled-main-eq`)
      byPass : (decl : Decl) → Dec (Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro)
             → Once.LinCore.VCode.Passes.Follow.PassSim (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst fr₀ L.fr
                                   (V.VLowered.vprog (Vw decl)) VP (V.VLowered.v-start (Vw decl)) L.v₀
      byPass decl (yes np) =
        Once.LinCore.VCode.Passes.Follow.pass-eq (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst
          (Once.LinCore.VCode.Apex.Instance.I.fr-eq FS bw ds f k ro entry-frame entry-regs [])
          (trans (MW.vprog-is decl) (trans (Once.LinCore.VCode.Apex.Instance.I.Pv-def FS bw ds f k ro entry-frame entry-regs [])
                 (Once.LinCore.VCode.Passes.Compiled.prog-vp FS ds f k ro fr₀ (Once.LinCore.Machine.Literals.wordOf FS bw) np)))
          (trans (cong (subst (Once.LinCore.VCode.Syntax.Machine.VState (fs-numerics FS) {FS} {ℕ} Data.Nat._≟_ ldConst)
                              (Once.LinCore.VCode.Apex.Instance.I.fr-eq FS bw ds f k ro entry-frame entry-regs []))
                       (MW.v-start-is decl))
          (Once.LinCore.VCode.Apex.Instance.I.start-eq FS bw ds f k ro entry-frame entry-regs [] VP L.image
             (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl mainF
             (Once.LinCore.VCode.Passes.Compiled.compiled-main-eq FS ds f k ro np)))
      byPass decl (no ¬np) = pass-sim-owed decl ¬np

    -- ★★ what the passes owe: the lowering's program, run, is the emitted one, run — `Follow.pass-eq` for a program no pass
    -- touches (list-sum), the postulate for the others
    pass-sim : (decl : Decl) → Once.LinCore.VCode.Passes.Follow.PassSim (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst fr₀ L.fr
                                   (V.VLowered.vprog (Vw decl)) VP (V.VLowered.v-start (Vw decl)) L.v₀
    pass-sim decl = byPass decl (Once.LinCore.VCode.Passes.Compiled.noPass? FS ds f k ro)

    -- ★ so the source's run is followed (the lowering's simulation, `VCode.Apex.MachineWorld`, and the passes')
    follows : Decl → Follows
    follows decl = Once.LinCore.VCode.Passes.Follow.follow (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst fr₀ L.fr (MW.vloweredT decl) VP L.v₀ (pass-sim decl)
                 , refl , refl
