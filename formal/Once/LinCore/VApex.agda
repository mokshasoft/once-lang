-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApex — plan 0.159 R2b: ★ THE BASE SIMULATION AT THE APEX
-- INSTANCE. `VBase.BB` applied where the accepted apex facts (D739) are
-- proved: a machine `Mach` (the core's format and answers its own), its
-- literal load and words (`MachineLit`), the emission's sizing
-- (`VEmit.Emit.frOf`), the lowering's program (`VFnOwed.F.Prog`, the
-- recognised folds found by `find-fold`) and main's start memory after
-- `c-start` (`VOwedApex.Start.m₀`).
--
-- `owed` builds `BB.Owed` from the proved pieces; what is still owed is
-- the record `Rest` (the arch's inline add, `rsig`, which `VApexArch`
-- proves at each arch, and the cell cases of D740). As a case lands, its
-- field leaves `Rest` and `owed` takes the proof.
--
-- ★★ `vlowered`: with `Rest`, the lowering's run as `LayerSim` takes it
-- (`VLowered ds f Wι []`) at this instance.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VApex (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; toF; _⊗t_; Fn; many; once; Nu; Coalg; LoopL; copyPick; LF∙; μt)
open import Once.LinCore.CoreOpt (fs-numerics Mach) using (isAdd)
open import Once.LinCore.NbEPLinCore (fs-numerics Mach) (fs-ffi Mach) using (opF)
open import Once.LinCore.Image (fs-numerics Mach) bw using (Codeᴵ)
open import Once.LinCore.ImageRun (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Code (fs-numerics Mach) bw using (_∣_; Slots; Stk; see; Sh; Cfg)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (module Univ; module Program)
open import Once.LinCore.Values (fs-numerics Mach) bw using (MV; mvF; mfn; mnu; Lam)
open import Once.LinCore.Events (fs-numerics Mach) (fs-ffi Mach) bw using (er; OpPath; halted)
open import Once.LinCore.Total (fs-numerics Mach) (fs-ffi Mach) bw using (WTr)
open import Once.LinCore.StepOp (fs-numerics Mach) (fs-ffi Mach) bw using (module Agree; evsOf)
open import Once.LinCore.MachineLit Mach bw using (ldConst; wordOf)
import Once.LinCore.BudgetSound
import Once.LinCore.LayerSim
import Once.LinCore.VBase
import Once.LinCore.VApexI

module Apex {Γ} (ds : Defs Γ) (f : LTm Γ One One)
            -- the emission's register count and the arch's register SigOps (`VEmit.Emit`)
            (k : ℕ) (ro : RegOps)
            (ι : Interp)
            -- the world's contracts (`VBase.BB`'s own parameters: the machine's answers to an op)
            (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                  → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀)
                  → WTr (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) L tp L′
                  → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs) ≡ L
                  → Agree.OpVal {Mach} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
            (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                  → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted)
                  → WTr (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) L tp L′
                  → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs) ≡ L
                  → Agree.OpHalt {Mach} (Program.U ds f) wordOf s x (evsOf tp) fs)
            -- master's start state's frame and registers, and the image the flat machine runs
            (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  -- the instance's names are `VApexI.I`'s (applied in place: no module of the cone is applied here, an
  -- application copies its whole signature, and `VBase.BB`'s inner applications with it)

  T₀ : Sh
  T₀ = One ∷ [] ∣ One ∷ []

  -- `VBase.BB`'s case, at the instance
  Case : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n : ℕ} {t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀}
           {m′ : Cfg sh′} {n′ : ℕ} → StepI c r m n t c′ r′ m′ n′ → Set
  Case st = Once.LinCore.VBase.BB.Case (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι
              (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
              (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′})
              (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VApexI.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VApexI.I.fP Mach bw ds f k ro entry-frame entry-regs image) st

  -- ★ what is still owed: the arch's inline add, and the cell cases (D740)
  record Rest : Set₁ where
    field
      -- the arch computes a recognised add on registers (`VApexArch.rsig-x86-64` / `-x86-32` / `-riscv64`)
      rsig : ∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig Mach (Sig.info s) ≡ true
      o-ccopy : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U T₀}
                {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S} {n}
            → (q : see es ≡ mfn i lam x) → Case (StepI.i-ccopy {k = k} {r = r} {es = es} {os = os} {n = n} q)
      o-ncopy : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U T₀} {i} {p : MV (Coalg F S ⊗t S)}
                {es : Slots (Nu F ∷ Es)} {os : Stk S′} {n}
            → (q : see es ≡ mnu i p) → Case (StepI.i-ncopy {k = k} {r = r} {es = es} {os = os} {n = n} q)
      -- (D741) a copy's reclose: the fresh cell built (VLower.recloseIs), as a closure's header (D734)
      o-reclose : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U T₀}
                  {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {x′ : MV X} {os n}
              → (q : see es ≡ mfn i lam x) → Case (StepI.i-reclose {k = k} {r = r} {es = es} {x′ = x′} {os = os} {n = n} q)
      o-recloseν : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U T₀}
                   {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {p′ : MV (Coalg F S ⊗t S)} {os n}
               → (q : see es ≡ mnu i p) → Case (StepI.i-recloseν {k = k} {r = r} {es = es} {p′ = p′} {os = os} {n = n} q)

  -- ★★ `BB.Owed` at the instance: the proved apex facts (`VApexI`), and `Rest`
  owed : Rest → Once.LinCore.VBase.BB.Owed (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι
              (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
              (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′})
              (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VApexI.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VApexI.I.fP Mach bw ds f k ro entry-frame entry-regs image)
  owed R = record
    { arch        = Once.LinCore.VApexI.I.arch Mach bw ds f k ro entry-frame entry-regs image rsig
    ; o-lit       = Once.LinCore.VApexI.I.o-lit Mach bw ds f k ro entry-frame entry-regs image
    ; o-run₀      = Once.LinCore.VApexI.I.o-run₀ Mach bw ds f k ro entry-frame entry-regs image
    ; o-fs₀       = Once.LinCore.VApexI.I.o-fs₀ Mach bw ds f k ro entry-frame entry-regs image
    ; o-start-log = Once.LinCore.VApexI.I.o-start-log Mach bw ds f k ro entry-frame entry-regs image
    ; o-fr        = Once.LinCore.VApexI.I.o-fr Mach bw ds f k ro entry-frame entry-regs image
    ; o-made      = Once.LinCore.VApexI.I.o-made Mach bw ds f k ro entry-frame entry-regs image
    ; o-fn        = Once.LinCore.VApexI.I.o-fn Mach bw ds f k ro entry-frame entry-regs image
    ; o-tfn       = Once.LinCore.VApexI.I.o-tfn Mach bw ds f k ro entry-frame entry-regs image
    ; o-ccopy     = o-ccopy
    ; o-ncopy     = o-ncopy
    ; o-reclose   = o-reclose
    ; o-recloseν  = o-recloseν }
    where open Rest R

  -- ★★ the lowering's run as LayerSim takes it, at this instance (`VBase.BB.Sim.vlowered`)
  vlowered : Rest → Once.LinCore.LayerSim.VLowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) ds f
                      (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) []
  vlowered R = Once.LinCore.VBase.BB.Sim.vlowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι
              (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
              (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′})
              (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VApexI.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VApexI.I.fP Mach bw ds f k ro entry-frame entry-regs image) (owed R)
