-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.LoweredWithTrace (was `VRunTr`, T4b) — plan 0.159 R4 (D745): ★ VLOWERED WITH THE
-- RESIDUE'S TRACE. `VLoweredT`: a `VLowered` and, for each run it gives
-- (a whole run's end, a cut run), the trace `VCode.Trace.Residue.VR.Tr` of the VCode
-- machine's steps up to it — what the windowed emission (`VCode.Emit.StepSimulationWindowed`,
-- `VCode.LayersWindowed.lowered-ofG`) reads the residue `HypR` off, with no `Reach`.
--
-- `vloweredT`: a `VStepSim` (whose steps carry their traces) gives it, by
-- `VCode.Sim.Contract.VR.Whole`'s own induction (`Whole.ends-tr`, `Whole.from-tr`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; Interp)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Trace.LoweredWithTrace
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; sdom; scod; ⌜_⌝; toF; LTm; One; Defs)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; OpPath; halted)
open import Once.LinCore.Core.Values fmt bw using (MV; mvF)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; start)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI)
open import Once.LinCore.Events.Total fmt ans bw using (World; module World; WTr)
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree; evsOf)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; module Program)
open import Once.LinCore.Apex.Lowered fmt ans bw using (Final; f-end; f-halt; mainᴵ)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; VEndLeft; VLowered; module VLowered)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Sim.Contract fmt ans bw using (module VR)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Machine.Fate

------------------------------------------------------------------------
-- ★ THE RECORD
------------------------------------------------------------------------

module T {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where

  -- ★★ VLowered, each run it gives with the trace of the machine's steps to it
  record VLoweredT {Γ} (ds : Defs Γ) (f : LTm Γ One One) (W : World) (σ₀ : World.WSt W) : Set₁ where
    field
      V : VLowered {FS} ldConst fr ds f W σ₀
      ends-tr : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
              → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr W σ₀ t L′) → (fin : Final c′ r′)
              → Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr (VLowered.vprog V) (proj₁ (VLowered.ends V run w fin)) (VLowered.v-start V)
      from-tr : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
              → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr W σ₀ t L′)
              → Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr (VLowered.vprog V) (proj₁ (VLowered.from-startC V run w)) (VLowered.v-start V)
      -- ★ (4a, 3f) no run it gives has faulted at its end
      ends-nf : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
              → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr W σ₀ t L′) → (fin : Final c′ r′)
              → LocState.faulted (locOf {FS} ldConst fr (Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr (VLowered.vprog V) (proj₁ (VLowered.ends V run w fin)) (VLowered.v-start V))) ≡ false
      from-nf : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
              → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr W σ₀ t L′)
              → LocState.faulted (locOf {FS} ldConst fr (Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr (VLowered.vprog V) (proj₁ (VLowered.from-startC V run w)) (VLowered.v-start V))) ≡ false

------------------------------------------------------------------------
-- ★★ A SIMULATION GIVES IT
------------------------------------------------------------------------

module VT {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ι : Interp)
          (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀) → WTr (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpVal {FS} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
          (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted) → WTr (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpHalt {FS} (Program.U ds f) wordOf s x (evsOf tp) fs) where
  open VR {FS} ds f ldConst fr wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
          (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (VStepSim; module VStepSim; module Whole; agrees-allV)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState)
  open T {FS} ldConst fr using (VLoweredT)

  -- ★ (4a, 3f) no fault at a run's end: it runs there, or it left as a running state left (`Machine.Fate.not-faulted`)
  module NoFault {P : VProg} {v₀ : VState} (S : VStepSim P v₀) where
    open VStepSim S using (runs; start-nf)
    open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; before)
    private
      V = Whole.vlowered {P} {v₀} S
      σ : ℕ → VState
      σ N = Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr P N v₀
      lo : ℕ → LocState FS
      lo N = locOf {FS} ldConst fr (σ N)

      running : ∀ N → Tr N v₀ → LocState.halted (lo N) ≡ false → LocState.faulted (lo N) ≡ false
      running N t h = Once.LinCore.VCode.Machine.Fate.FT.not-faulted fmt {FS} ldConst fr P N v₀ t start-nf h

      -- …at a running state before the halted end
      earlier : ∀ N N₀ → Tr N v₀ → LocState.halted (lo N) ≡ true → LocState.halted (lo N₀) ≡ false → LocState.faulted (lo N₀) ≡ false
      earlier N N₀ t h h₀ = running N₀ (λ j lt → t j (Data.Nat.Properties.<-trans lt (before {N} {N₀} v₀ h h₀))) h₀

      end-nf : ∀ {T sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T} (fin : Final c′ r′) N → Tr N v₀ → LocState.halted (lo N) ≡ true
             → VEndLeft {FS} ldConst fr P v₀ fin N → LocState.faulted (lo N) ≡ false
      end-nf f-end  N t h (N₀ , h₀ , e) = trans (cong proj₂ e) (earlier N N₀ t h h₀)
      end-nf f-halt N t h (N₀ , h₀ , e) = trans (cong proj₂ e) (earlier N N₀ t h h₀)

    ends-nf : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
            → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) [] t L′) → (fin : Final c′ r′)
            → LocState.faulted (lo (proj₁ (VLowered.ends V run w fin))) ≡ false
    ends-nf run w fin =
      let E = VLowered.ends V run w fin
      in end-nf fin (proj₁ E) (Whole.ends-tr {P} {v₀} S run w fin) (proj₁ (proj₂ E)) (proj₂ (proj₂ (proj₂ E)))

    from-nf : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
            → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) [] t L′)
            → LocState.faulted (lo (proj₁ (VLowered.from-startC V run w))) ≡ false
    from-nf run w = go (proj₁ (Whole.from-start {P} {v₀} S run (agrees-allV run w))) (Whole.from-tr {P} {v₀} S run w)
      where
        go : ∀ {sh U′ E} {c : Codeᴵ sh U′} {r : Ret U′ (One ∷ [] ∣ One ∷ [])} {m n} (La : Whole.Lands {P} {v₀} S E c r m n v₀) → Tr (proj₁ La) v₀ → LocState.faulted (lo (proj₁ La)) ≡ false
        go (N , _ , inj₁ G , _) t                   = running N t (runs G)
        go (N , _ , inj₂ (_ , h , N₀ , h₀ , e) , _) t = trans (cong proj₂ e) (earlier N N₀ t h h₀)

  -- ★★ the joint, with the traces
  vloweredT : ∀ {P : VProg} {v₀ : VState} → VStepSim P v₀ → VLoweredT ds f (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) []
  vloweredT {P} {v₀} S = record
    { V       = Whole.vlowered {P} {v₀} S
    ; ends-tr = Whole.ends-tr {P} {v₀} S
    ; from-tr = Whole.from-tr {P} {v₀} S
    ; ends-nf = NoFault.ends-nf {P} {v₀} S
    ; from-nf = NoFault.from-nf {P} {v₀} S }
