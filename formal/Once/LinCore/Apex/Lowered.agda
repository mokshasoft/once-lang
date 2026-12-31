-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.Lowered (was `Lowered`, T4b) — plan 0.159 R0 (D524): ★ THE LOWERING AS THE APEX
-- CONSUMES IT.
--
-- The flat theorem (`FlatTop`) uses three things of a lowering of the image:
-- the flat code (`image`), the machine's first state (`start-fs`), and that
-- an image run from main's first point, the world answering its calls, is run
-- by the flat machine from that state — to a halted machine at the run's end
-- (`ends`), or, where the budget cut it, to a state with the run's events and
-- a control step per loop entry (`from-startC`). Any lowering that gives a
-- `Lowered` gets the flat theorem: the slot lowering (`Lower`, `FlatTop.Top`)
-- now, the register lowering (D524) when it is complete.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _≤_; _*_)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; LocState; ending)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)

module Once.LinCore.Apex.Lowered (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; LTm; One)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; start)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; end; halted; compᴵ)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; loops)
open import Once.LinCore.Events.Total fmt ans bw using (World; module World; WTr)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf)

-- where a whole image run ends: main's `end` with nothing to return to, or `halted`
data Final {T : Sh} : ∀ {sh U′} → Codeᴵ sh U′ → Ret U′ T → Set where
  f-end  : Final (end {sh = T}) []ʳ
  f-halt : ∀ {sh U′} {r : Ret U′ T} → Final (halted {sh} {U′}) r

-- main's code: the program's term, then its `end`
mainᴵ : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One) → Codeᴵ (One ∷ [] ∣ One ∷ []) (One ∷ [] ∣ One ∷ [])
mainᴵ ds f = compᴵ ds f {[]} {[]} end

module _ {FS : FrameSemantics} where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open FlatStepsAPI {FS} using (FlatSteps)
  open FlatEventTrace {FS} using (chain-ctrls)

  -- how the run's end left the machine: from a running state the start reaches, as it was, but
  -- for having left by the start's way out (main's `end`), or as the halting op left it
  EndLeft : AbstractTrace → FlatState → ∀ {T sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T} → Final c′ r′ → FlatState → Set
  EndLeft image start-fs f-end  fs′ = Σ FlatState λ fs₀ → Σ ℕ λ M → FlatSteps image M start-fs fs₀ × LocState.halted (floc fs₀) ≡ false
                                        × ending (floc fs′) ≡ (true , LocState.faulted (floc fs₀))
  EndLeft image start-fs f-halt fs′ = Σ FlatState λ fs₀ → Σ ℕ λ M → FlatSteps image M start-fs fs₀ × LocState.halted (floc fs₀) ≡ false
                                        × ending (floc fs′) ≡ ending (floc fs₀)

  -- ★ a lowering of program `f` over `ds`, against world `W` from its state `σ₀`
  record Lowered {Γ} (ds : Defs Γ) (f : LTm Γ One One) (W : World) (σ₀ : World.WSt W) : Set₁ where
    field
      image    : AbstractTrace
      start-fs : FlatState
      -- the machine starts running: it has neither left nor faulted
      start-ending : ending (floc start-fs) ≡ (false , false)
      -- …with an empty log
      start-log : LocState.ev-log (floc start-fs) ≡ []
      -- ★ a whole run the world answered: the flat machine halts with its events
      ends : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
           → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → WTr W σ₀ t L′ → (fin : Final c′ r′)
           → Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps image N start-fs fs′
               × LocState.halted (floc fs′) ≡ true × LocState.ev-log (floc fs′) ≡ evsOf t × EndLeft image start-fs fin fs′
      -- ★ a run cut anywhere: its events, and for every `suc rate` loop entries a control step at least (the passes over
      -- VCode join blocks: a loop's round may take no jump where the source's takes some, but never without bound), less
      -- one round's (plan 0.159 B3: a while's round pays at its test's `brt`, after the round has started)
      rate : ℕ
      from-startC : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
                  → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → WTr W σ₀ t L′
                  → Σ ℕ λ N → Σ FlatState λ fs′ → Σ (FlatSteps image (suc N) start-fs fs′) λ fl
                    → (LocState.ev-log (floc fs′) ≡ evsOf t) × (loops run ≤ suc rate * suc (chain-ctrls fl))
