-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.Sim — plan 0.146 B1.7c (D465): ★
-- x86-32 AS AN ARCH (`Interface.ArchSim`).
--
-- Over its code generator (`Target.X86-32.Backend`); its flat machine and
-- entry are master's (`ArchCorrectness.X86-32`); its table is the
-- arch layer's (`ConcFlatSim.x86-32-arith-table`, at a block list's table:
-- D464); its theorem composes master's arch simulation (`events-agree-boot`,
-- generic in the image) with the boot's room check and the budget apex, from
-- the image's facts.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
import Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds as RB
open import Data.List.Base using (List; []; _∷_)
open import Once.Denotation.Program using (IRFun; runIR)
open import Once.IR.Semantics.Trace using (Interp; pureHalf)

import Once.Adequacy.CPU.X86-32.ABIMachine
import Once.Adequacy.CPU.Implements
module Once.Adequacy.ArchCorrectness.X86-32.Sim
  (o : CanonicalName) (tbl : List IRFun) (ι : Interp)
  (callees : Once.Adequacy.CPU.X86-32.ABIMachine.Callees) (implements : Once.Adequacy.CPU.Implements.Implements ι callees)
  where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Function.Base using (case_of_)
open import Once.Target.Arch using (x86-32; arch-numerics)
open import Once.Adequacy.BudgetApex (arch-numerics x86-32) using (budget-apex-⊑; budget-fact-of)
open import Once.Adequacy.CPU.X86-32 using (arch-semantics; ev-x86-32; block-env)
open import Once.Adequacy.ArchCorrectness.ArithSimX86-32 using (val-x86-32)
import Once.Arith.Backend.X86-32.RunTrace as RTx
import Once.CCC.Target.X86-32.Semantics as X
import Once.CCC.Target.X86-32.File as RFi
open import Once.CCC.Target.X86-32.Syntax using (slot-size)
open import Once.CCC.Target.X86-32.AbstractToX86-32 using (compile-trace; compile-trace-cnt-agrees)
open import Once.Compile.Emit using (entry-owner)
open import Once.Adequacy.CPU.Interface using (module ArchSemantics)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.Target.Backend using (file-table; module Backend)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.CCC.Machine.SMCore using (instr-ctrl; c-start)
open import Once.Adequacy.RoomChecksEvents using (module RoomEvents)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim)
import Once.Adequacy.CoreFileWF.X86-32
import Once.Target.X86-32.Backend

-- master's x86-32 apex: its machine, its entry, its arch simulation
open import Once.Adequacy.ArchCorrectness.X86-32.Entry o ι callees implements
  using (rooms; x86-32-frame-semantics; entry-frame-x86-32; entry-regs; start-flat; entry-corr; entry-wf; entry-like)
open import Once.Adequacy.ArchCorrectness.X86-32.ConcFlatSim o
  x86-32-frame-semantics refl refl refl (λ si ls → refl) (λ si ls → refl)
  (RB.frame-range o ι rooms) (RB.in-stack o ι rooms) refl refl
  (RB.tag-fits o ι rooms) (RB.lit-fits o ι rooms) (RB.float-fits o ι rooms) callees implements refl
 
  using (module Dispatch′; x86-32-arith-table)
open Dispatch′ using (events-agree-start; AgreeAt)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o x86-32-frame-semantics slot-size refl using (RunLow; low-start)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o x86-32-frame-semantics slot-size refl using (mkRunAt; reach-start)

private
  retarget : ∀ {A : ℕ → _} {o o′ c c′} → o ≡ o′ → c ≡ c′
           → Σ ℕ (λ M → AgreeAt (A M) o c M) → Σ ℕ (λ M → AgreeAt (A M) o′ c′ M)
  retarget refl refl x = x

  run-of = λ env → RTx.Run.δ val-x86-32 (RTx.ret-call-by callees) (ev-x86-32 callees) env

-- ★ x86-32
x86-32-sim : ArchSim o Once.Target.X86-32.Backend.backend
x86-32-sim = record
  { FS = x86-32-frame-semantics ; slot-size = slot-size ; word-eq = refl ; align-eq = refl ; memop-eq = refl ; rsig-eq = λ _ _ → refl ; rkill-eq = λ _ _ → refl
  ; entry-frame = entry-frame-x86-32 ; entry-regs = entry-regs
  ; block-env = block-env
  ; ArithTable = x86-32-arith-table
  ; table = λ prog bs nm em → bs , nm , refl , em
  ; Code = _ ; compile = compile-trace
  ; S = _ ; δ = run-of ; init = [] , X.initState
  -- plan 0.111 S2.3 (D769): the CPU's run of the file (`run-trace-x86-32`) at
  -- these callees (`VCodeCorrect`'s `run`: `refl`).
  ; run-file = λ F → Machine.trace (run-of (block-env (RFi.Image.blocks F)) (RFi.Image.code F)) ([] , ArchSemantics.initialState arch-semantics F)
  ; file-runs = λ t bs ex → cong (λ cd → Machine.trace (run-of (block-env (file-table (Backend.payload Once.Target.X86-32.Backend.backend) bs)) cd) ([] , X.initState))
                                 (cong proj₂ (compile-trace-cnt-agrees entry-owner 0 t))
  ; file-wf = λ b rsv t bs ex w _ → Once.Adequacy.CoreFileWF.X86-32.core-wf b rsv t bs ex w
  ; empty-wf = Once.Adequacy.CoreFileWF.X86-32.empty-wf
  ; entry-like = entry-like 0 ; entry-wf = entry-wf 0 ; entry-cl = tt
  ; sim = sim
  }
  where
    sim : _
    sim q b rsv tail env em tb snd fl =
      budget-apex-⊑ (run-of env (compile-trace (Rooms.room-checks rooms (instr-ctrl (c-start b rsv) ∷ tail)))) ([] , X.initState) ι (runIR (arch-numerics x86-32) (pureHalf ι) q) fact
      where
        image = instr-ctrl (c-start b rsv) ∷ tail
        P′ = Rooms.room-checks rooms image
        run₀ : RunLow P′ start-flat
        run₀ = low-start image start-flat (mkRunAt em (reach-start start-flat (entry-like 0) refl snd)) refl
        fact = λ k → case fl k of λ where
          (j , kj , N , e , c) →
            let open RoomEvents {x86-32-frame-semantics} image using (ev-start)
                boot = ev-start N start-flat
                agree₀ = events-agree-start (proj₁ boot) (ev-x86-32 callees) env P′ start-flat X.initState _ _ (entry-corr P′)
                           (entry-wf 0) tt tt refl tb run₀ refl (cong (λ p → FlatMachine.fetch {x86-32-frame-semantics} p 0) (Rooms.room-checks-∷ rooms _ tail)) refl refl refl refl refl
                agree = retarget (proj₁ (proj₂ boot)) (proj₂ (proj₂ boot)) agree₀
            in j , kj , budget-fact-of (run-of env (compile-trace P′)) ([] , X.initState) ι (runIR (arch-numerics x86-32) (pureHalf ι) q) j k (proj₁ agree) _
                 -- (the run's events named, so they are matched, not computed)
                 (RTx.RunTrace.run-events val-x86-32 (RTx.ret-call-by callees) (ev-x86-32 callees) env [] (proj₁ agree) (compile-trace P′) X.initState) _
                 (RTx.Run.runN-events val-x86-32 (RTx.ret-call-by callees) (ev-x86-32 callees) env (compile-trace P′) (proj₁ agree) [] X.initState)
                 (cong (RTx.Run.outObs val-x86-32 (RTx.ret-call-by callees) (ev-x86-32 callees) env (compile-trace P′)) e)
                 c (proj₂ agree)
