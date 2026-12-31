-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Owed — plan 0.159 (P1–P11): ★★ WHAT THE PASSES OWE, as postulates in one place, each
-- only for the programs a pass (or an arm key) touches.
--
-- Between the lowering's program (simulated from the source, `VCode.Apex.MachineWorld`) and the one emitted
-- (`VCode.Passes.Compiled`) stand the loops taken (`Emit.pickLoops`; the accumulator entries are the lowering's own,
-- plan 0.159 arm 3); no VCode pass since D806 (plan 0.159 THE CLEANUP: the shapes are decided where the lowering makes them).
--   * `ops-kept`: they add no op — PROVED where no loop form is taken, every arm key is a rec key or a covered map's
--     (`Passes.OpsKept.mapArms?`, `Arm.ListMap.Ops`) and every key is covered
--     (`Passes.OpsKept.ops-narrow`, over `Image.ProgramOps`: the lowering writes only the universe's ops; a rec key's
--     functions, `Arm.Recursion.Ops`; a covered key's entry, `Arm.Walk.Ops`),
--     `ops-kept-owed` for the others;
--   * `pass-sim`: the lowering's program, run (`VCode.Apex.MachineWorld`, from the source), is the emitted program,
--     run: the same observables, the control steps within a factor, the residue's trace (`VCode.Passes.Follow.PassSim`).
--     PROVED where no loop form is taken (`Passes.Compiled.noPass?`): the arm blocks' sinking (`Lower.sinkFn`) alone
--     stands between (`Passes.SinkSim`), the lowering run at each function's emitted size; the postulate
--     `pass-sim-owed` covers only the programs a loop form is taken in. `follows` (a covered program follows the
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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; subst; sym)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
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
import Once.LinCore.VCode.Passes.SinkSim
import Once.LinCore.VCode.Emit.Start
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.Core.FlatTypes
import Once.LinCore.Core.Syntax
import Once.CCC.Machine.SMCore
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Trace.LoweredWithTrace
import Once.LinCore.VCode.Passes.Follow
import Once.LinCore.VCode.Apex.MachineWorld
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Syntax
import Once.LinCore.Machine.Literals
import Data.Nat
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Passes.OpsKept

module G {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) where
  private
    c = Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro
  open Once.LinCore.VCode.Passes.Compiled.Compiled c using (mainF; VP; H; free; N)

  -- ★★ the passes add no op, where a loop form is taken, an arm key other than a rec key or a covered map's is there, or a key with
  -- an entry is not a covered walk (`Passes.Compiled.NoPass`, `Passes.OpsKept.mapArms?`, `Passes.OpsKept.accC?`)
  postulate
    ops-kept-owed : (¬ Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro) ⊎ (Once.LinCore.VCode.Passes.OpsKept.mapArms? FS ds f ≡ nothing)
                  ⊎ (Once.LinCore.VCode.Passes.OpsKept.accC? FS ds f ≡ nothing) → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (univ ds f) mainF VP

  private
    -- where no loop form is taken, every arm key is a rec key or a covered map's and every key is covered, the program is
    -- the lowering's, sunk, whose ops are the universe's (`Passes.OpsKept.ops-narrow`)
    byOps : Dec (Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro)
          → (a : Maybe (Once.LinCore.VCode.Passes.OpsKept.MapArms FS ds f)) → a ≡ Once.LinCore.VCode.Passes.OpsKept.mapArms? FS ds f
          → (m : Maybe (Once.LinCore.VCode.Passes.OpsKept.AccC FS ds f)) → m ≡ Once.LinCore.VCode.Passes.OpsKept.accC? FS ds f
          → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (univ ds f) mainF VP
    byOps (yes np) (just na) _ (just nc) _ = Once.LinCore.VCode.Passes.OpsKept.ops-narrow FS ds f k ro np na nc
    byOps (no ¬np) _         _ _         _ = ops-kept-owed (inj₁ ¬np)
    byOps (yes _)  nothing   e _         _ = ops-kept-owed (inj₂ (inj₁ (sym e)))
    byOps (yes _)  (just _)  _ nothing   e = ops-kept-owed (inj₂ (inj₂ (sym e)))

  -- ★ the passes add no op: proved for a program with no loop form taken whose arm keys are rec keys or covered maps' and whose
  -- keys are covered (list-sum, tree-general, foldl, list-map), owed for the others
  ops-kept : Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (univ ds f) mainF VP
  ops-kept = byOps (Once.LinCore.VCode.Passes.Compiled.noPass? FS ds f k ro)
                   (Once.LinCore.VCode.Passes.OpsKept.mapArms? FS ds f) refl
                   (Once.LinCore.VCode.Passes.OpsKept.accC? FS ds f) refl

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

    -- ★★ WHAT THE PASSES OWE where a loop form is taken (`Passes.Compiled.NoPass` fails): the lowering's program, run, is
    -- the emitted one, run (`VCode.Passes.Follow`)
    postulate
      pass-sim-owed : (decl : Decl) → ¬ Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro
                    → Once.LinCore.VCode.Passes.Follow.PassSim (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst fr₀ L.fr
                                   (V.VLowered.vprog (Vw decl)) VP (V.VLowered.v-start (Vw decl)) L.v₀

    private
      -- a literal's word, loaded (`Apex.OwedMachine.M.lit-ok`, at any state)
      litW : ∀ {b} → Once.LinCore.Core.FlatTypes.Lit b → Once.CCC.Machine.SMCore.StoredValue FS
      litW v = Once.LinCore.Machine.Literals.wordOf FS bw (Once.LinCore.Core.Syntax.lit (fs-numerics FS) v)

      litE : ∀ {b} (v : Once.LinCore.Core.FlatTypes.Lit b) m
           → Once.LinCore.VCode.Syntax.Step.run (fs-numerics FS) {FS} {ℕ} Data.Nat._≟_ ldConst (ldConst v) m
             ≡ Once.LinCore.VCode.Syntax.Step.withO (fs-numerics FS) {FS} {ℕ} Data.Nat._≟_ ldConst (litW v) m
      litE {Once.LinCore.Core.FlatTypes.int}   v m = refl
      litE {Once.LinCore.Core.FlatTypes.float} v m = refl

      -- (plan 0.159 B4) no loop form taken: the sinking alone stands between (`Passes.SinkSim.sink-sim`), each function
      -- sized as its sunk form (`Apex.Instance.I.fr-eq`), the program (`Passes.Compiled.prog-vp`) and the start
      -- (`Apex.Instance.I.start-eq`, `Passes.Compiled.compiled-main-eq`) the lowering's, sunk
      byPass : (decl : Decl) → Dec (Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro)
             → Once.LinCore.VCode.Passes.Follow.PassSim (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst fr₀ L.fr
                                   (V.VLowered.vprog (Vw decl)) VP (V.VLowered.v-start (Vw decl)) L.v₀
      byPass decl (yes np) =
        Once.LinCore.VCode.Passes.Follow.pass-at (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst
          (Once.LinCore.VCode.Apex.Instance.I.fr-eq FS bw ds f k ro entry-frame entry-regs [])
          (trans (MW.vprog-is decl) (Once.LinCore.VCode.Apex.Instance.I.Pv-def FS bw ds f k ro entry-frame entry-regs []))
          (Once.LinCore.VCode.Passes.Compiled.prog-vp FS ds f k ro fr₀ (Once.LinCore.Machine.Literals.wordOf FS bw) np)
          (trans (cong (subst (Once.LinCore.VCode.Syntax.Machine.VState (fs-numerics FS) {FS} {ℕ} Data.Nat._≟_ ldConst)
                              (Once.LinCore.VCode.Apex.Instance.I.fr-eq FS bw ds f k ro entry-frame entry-regs []))
                       (MW.v-start-is decl))
                 (Once.LinCore.VCode.Apex.Instance.I.start-eq FS bw ds f k ro entry-frame entry-regs [] VP L.image (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl))
          (cong (λ m → Once.LinCore.VCode.Emit.Start.Start.v₀ (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst L.fr VP k ro H L.image m entry-frame entry-regs)
                (Once.LinCore.VCode.Passes.Compiled.compiled-main-eq FS ds f k ro))
          (Once.LinCore.VCode.Passes.SinkSim.sink-sim (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst litW litE L.fr
             (Once.LinCore.VCode.Sim.Owed.Function.F.Prog (fs-numerics FS) (fs-ffi FS) bw {FS} ds f ldConst fr₀ (Once.LinCore.Machine.Literals.wordOf FS bw))
             VP VP k ro H H L.image L.image
             (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) entry-frame entry-regs)
      byPass decl (no ¬np) = pass-sim-owed decl ¬np

    -- ★★ what the passes owe: the lowering's program, run, is the emitted one, run — the sinking's simulation for a program
    -- with no loop form taken, the postulate for the others
    pass-sim : (decl : Decl) → Once.LinCore.VCode.Passes.Follow.PassSim (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst fr₀ L.fr
                                   (V.VLowered.vprog (Vw decl)) VP (V.VLowered.v-start (Vw decl)) L.v₀
    pass-sim decl = byPass decl (Once.LinCore.VCode.Passes.Compiled.noPass? FS ds f k ro)

    -- ★ so the source's run is followed (the lowering's simulation, `VCode.Apex.MachineWorld`, and the passes')
    follows : Decl → Follows
    follows decl = Once.LinCore.VCode.Passes.Follow.follow (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst fr₀ L.fr (MW.vloweredT decl) VP L.v₀ (pass-sim decl)
                 , refl , refl
