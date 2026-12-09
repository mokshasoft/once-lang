-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexW — plan 0.159 (D743 item 1): ★ THE APEX AT THE
-- MACHINE'S OWN WORLD. `VApex.Apex` with the world the machine runs against
-- (`ι = fs-interp Mach`) and the ops' contracts dispatched
-- (`OpMachine.OM.Dispatch.o-op`/`o-opend`, as the slot path does:
-- `FlatTop.Top`'s `ARo`), at the instance's image parameter
-- `VApexFacts.At.image₀` (the compiler's image; read only by main's
-- `c-start`, which reads no image).
--
-- What remains a premise here:
--   * `decl`: the program's ops are declared by the machine's world, for
--     THIS program `(ds , f)`: the one lowered, i.e. the program the
--     emission runs. (At the bridge's program `FlatTop.ExprApexL.decl` gives
--     it for `ExprApexL.ds`/`f₀`; the `--vcode` image is of
--     `CoreOpt.optDefs ds`/`CoreOpt.opt f₀`, whose ops are not yet related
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
open import Once.LinCore.Flat using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace

module Once.LinCore.VApexW (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt (fs-numerics Mach) using (isAdd)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (module Univ; module Program)
open import Once.LinCore.MachineLit Mach bw using (ldConst; wordOf; w-int; w-float)
import Once.LinCore.OpMachine
import Once.LinCore.BudgetSound
import Once.LinCore.LayerSim
import Once.LinCore.VApex
import Once.LinCore.VApexI
import Once.LinCore.VApexFacts
import Once.LinCore.VRunTr

module W {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         -- the emission's register count and the arch's register SigOps (`VEmit.Emit`)
         (k : ℕ) (ro : RegOps)
         -- master's start state's frame and registers
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         -- ★ LINKED (D450): this program's ops are declared by the world the machine runs against
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s))) where

  -- ★ what is still owed at this instance: the arch's inline add (`VApex.Apex.Rest`)
  Rest : Set₁
  Rest = Once.LinCore.VApex.Apex.Rest Mach bw ds f k ro (FrameSemantics.fs-interp Mach)
           (λ {s} {x} {y₀} {tp} {L} {L′} → Once.LinCore.OpMachine.OM.Dispatch.o-op Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {y₀} {tp} {L} {L′})
           (λ {s} {x} {tp} {L} {L′} → Once.LinCore.OpMachine.OM.Dispatch.o-opend Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {tp} {L} {L′})
           entry-frame entry-regs (Once.LinCore.VApexFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)

  -- `Rest` from the arch's `rsig` (`Target.<arch>.VRSig.rsig-<arch>`)
  rest : (∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig Mach (Sig.info s) ≡ true) → Rest
  rest r = record { rsig = r }

  -- ★★ the lowering's run as LayerSim takes it, in the machine's world
  vlowered : Rest → Once.LinCore.LayerSim.VLowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst
                      (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs (Once.LinCore.VApexFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)) ds f
                      (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  vlowered = Once.LinCore.VApex.Apex.vlowered Mach bw ds f k ro (FrameSemantics.fs-interp Mach)
               (λ {s} {x} {y₀} {tp} {L} {L′} → Once.LinCore.OpMachine.OM.Dispatch.o-op Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {y₀} {tp} {L} {L′})
               (λ {s} {x} {tp} {L} {L′} → Once.LinCore.OpMachine.OM.Dispatch.o-opend Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {tp} {L} {L′})
               entry-frame entry-regs (Once.LinCore.VApexFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)

  -- ★★ (D744) with the residue's traces, in the machine's world
  vloweredT : Rest → Once.LinCore.VRunTr.T.VLoweredT (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst
                       (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs (Once.LinCore.VApexFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)) ds f
                       (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  vloweredT = Once.LinCore.VApex.Apex.vloweredT Mach bw ds f k ro (FrameSemantics.fs-interp Mach)
               (λ {s} {x} {y₀} {tp} {L} {L′} → Once.LinCore.OpMachine.OM.Dispatch.o-op Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {y₀} {tp} {L} {L′})
               (λ {s} {x} {tp} {L} {L′} → Once.LinCore.OpMachine.OM.Dispatch.o-opend Mach bw (Program.U ds f) wordOf w-int w-float decl {s} {x} {tp} {L} {L′})
               entry-frame entry-regs (Once.LinCore.VApexFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs)
