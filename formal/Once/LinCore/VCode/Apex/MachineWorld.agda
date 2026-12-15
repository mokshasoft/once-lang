-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.MachineWorld (was `VApexW`, T4b) — plan 0.159 (D743 item 1): ★ THE APEX AT THE
-- MACHINE'S OWN WORLD. `VCode.Apex.BaseSimulation.Apex` with the world the machine runs against
-- (`ι = fs-interp Mach`) and the ops' contracts dispatched
-- (`Machine.Op.OM.Dispatch.o-op`/`o-opend`, as the slot path does:
-- `FlatTop.Top`'s `ARo`), at the instance's image parameter
-- `VCode.Apex.EmissionFacts.At.image₀` (the compiler's image; read only by main's
-- `c-start`, which reads no image).
--
-- What remains a premise here:
--   * `decl`: the program's ops are declared by the machine's world, for
--     THIS program `(ds , f)`: the one lowered, i.e. the program the
--     emission runs. (At the bridge's program `FlatTop.ExprApexL.decl` gives
--     it for `ExprApexL.ds`/`f₀`; the `--vcode` image is of
--     `CoreOpt.Pipeline.coreDefs ds`/`CoreOpt.Pipeline.coreTm ds f₀`, whose ops are not yet related
--     to the unoptimised program's: see the report.)
--   * `entry-frame`/`entry-regs`: master's start state's frame and
--     registers (as `FlatTop.Top`'s), free;
--   * `Rest` (`rsig`): the arch's (`Target.<arch>.VRSig`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace

module Once.LinCore.VCode.Apex.MachineWorld (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt.Recognise.Table (fs-numerics Mach) using (isOp)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Univ; module Program)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf; w-int; w-float)
import Once.LinCore.Machine.Op
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Layers
import Once.LinCore.VCode.Apex.BaseSimulation
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Apex.EmissionFacts
import Once.LinCore.VCode.Trace.LoweredWithTrace

module W {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         -- the emission's register count and the arch's register SigOps (`VCode.Compile.Emit.Emit`)
         (k : ℕ) (ro : RegOps)
         -- master's start state's frame and registers
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         -- ★ LINKED (D450): this program's ops are declared by the world the machine runs against
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s))) where

  -- ★ what is still owed at this instance: the arch's inline add (`VCode.Apex.BaseSimulation.Apex.Rest`)
  Rest : Set₁
  Rest = Once.LinCore.VCode.Apex.BaseSimulation.Apex.Rest Mach bw ds f k ro (FrameSemantics.fs-interp Mach)
           (λ {s} {x} {y₀} {tp} {L} {L′} → Once.LinCore.Machine.Op.OM.Dispatch.o-op Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {y₀} {tp} {L} {L′})
           (λ {s} {x} {tp} {L} {L′} → Once.LinCore.Machine.Op.OM.Dispatch.o-opend Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {tp} {L} {L′})
           entry-frame entry-regs (Once.LinCore.VCode.Apex.EmissionFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)

  -- `Rest` from the arch's `rsig` (`Target.<arch>.VRSig.rsig-<arch>`)
  rest : (∀ e (s : Sig) → isOp e s ≡ true → ∀ ls → FrameSemantics.fs-rsig Mach (Sig.info s) ls ≡ true) → Rest
  rest r = record { rsig = r }

  -- ★★ the lowering's run as LayerSim takes it, in the machine's world
  vlowered : Rest → Once.LinCore.VCode.Layers.VLowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst
                      (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs (Once.LinCore.VCode.Apex.EmissionFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)) ds f
                      (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  vlowered = Once.LinCore.VCode.Apex.BaseSimulation.Apex.vlowered Mach bw ds f k ro (FrameSemantics.fs-interp Mach)
               (λ {s} {x} {y₀} {tp} {L} {L′} → Once.LinCore.Machine.Op.OM.Dispatch.o-op Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {y₀} {tp} {L} {L′})
               (λ {s} {x} {tp} {L} {L′} → Once.LinCore.Machine.Op.OM.Dispatch.o-opend Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {tp} {L} {L′})
               entry-frame entry-regs (Once.LinCore.VCode.Apex.EmissionFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)

  -- ★★ (D744) with the residue's traces, in the machine's world
  vloweredT : Rest → Once.LinCore.VCode.Trace.LoweredWithTrace.T.VLoweredT (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst
                       (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs (Once.LinCore.VCode.Apex.EmissionFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)) ds f
                       (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  vloweredT = Once.LinCore.VCode.Apex.BaseSimulation.Apex.vloweredT Mach bw ds f k ro (FrameSemantics.fs-interp Mach)
               (λ {s} {x} {y₀} {tp} {L} {L′} → Once.LinCore.Machine.Op.OM.Dispatch.o-op Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {y₀} {tp} {L} {L′})
               (λ {s} {x} {tp} {L} {L′} → Once.LinCore.Machine.Op.OM.Dispatch.o-opend Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {tp} {L} {L′})
               entry-frame entry-regs (Once.LinCore.VCode.Apex.EmissionFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)
