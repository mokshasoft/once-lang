-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Layers (was `LayerSim`, T4b) — plan 0.159 RT (D536): ★ THE REGISTER PATH'S
-- LAYERS, STATED, AND THEIR JOINT PROVED.
--
-- The register lowering reaches `Lowered` (R0, what `FlatTop.ExprApexL`
-- turns into the apex's flat theorem) through two layers:
--
--   * `VLowered` — `Lowered`'s fields one layer up: the program's core runs
--     are the VCode machine's (`VCode.Syntax.Machine.stepsS` of VLower's program):
--     a whole run halts there with its events, a cut run has them and a
--     control step for every loop entry. (R2b, VLower's simulation.)
--   * `EmitSim` — the emission: every VCode run of `N` steps is a flat run of
--     the emitted image (one step more at least: the image's `c-start` is
--     before the VCode machine's start) leaving the same observables (halted,
--     ending, event log) and no fewer control steps. (R3b + R4: the colouring
--     checked, each instruction's code.)
--
-- `lowered-of` composes them into `Lowered`: the joint, proved here, so the
-- layers' contracts are exactly what the apex needs.
--
-- Both layers are at one frame sizing `fr` (D541): the emission's (`VCode.Compile.Emit`'s
-- layout: buffer, save slot, a slot per colour). R2b states `VLowered` for
-- every `fr` with `VFun.frame f ≤ fr f` (the VCode machine only gates frames;
-- no event shows a frame's size), so it never depends on the allocation.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-trans; *-monoʳ-≤)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; LocState; ending)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.IR.Semantics.Event using (SigOpEvent)
import Data.Nat

module Once.LinCore.VCode.Layers (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; LTm; One)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; start)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; loops)
open import Once.LinCore.Events.Total fmt ans bw using (World; module World; WTr)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf)
open import Once.LinCore.Apex.Lowered fmt ans bw using (Final; f-end; f-halt; mainᴵ; EndLeft; Lowered)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; _⨾_; jmp; brt; ret; leave; vcall; vcallc; module Machine; module Step)

-- (D541: `fr` the functions' frame sizes the VCode machine runs at)
module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open FlatStepsAPI {FS} using (FlatSteps)
  open FlatEventTrace {FS} using (chain-ctrls)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; module VState; stepS; stepsS)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (module Mem)

  ----------------------------------------------------------------------
  -- the VCode machine's observables: the flat machine's, of its memory
  ----------------------------------------------------------------------

  locOf : VState → LocState FS
  locOf σ = Mem.loc (VState.vmem σ)

  -- what a run leaves that the theorem reads: halted, how it ended (left, faulted), its events
  Obs : LocState FS → Bool × (Bool × Bool) × List SigOpEvent
  Obs s = LocState.halted s , ending s , LocState.ev-log s

  -- a control step: a jump, a branch, a call, a return, the leave (each emits a flat control instruction)
  ctrlC : VCode ℕ → ℕ
  ctrlC (vcall _ _ _ ⨾ _)    = 1
  ctrlC (vcallc _ _ _ _ ⨾ _) = 1
  {-# CATCHALL #-}
  ctrlC (_ ⨾ _)              = 0
  ctrlC (jmp _ _)            = 1
  ctrlC (brt _ _ _ _ _)      = 1
  ctrlC (ret _)              = 1
  ctrlC leave                = 1

  vctrl : VState → ℕ
  vctrl σ = if LocState.halted (locOf σ) then 0 else ctrlC (VState.code σ)

  -- the control steps of `n` steps from `σ`
  vctrls : VProg → ℕ → VState → ℕ
  vctrls P zero    σ = 0
  vctrls P (suc n) σ = vctrl σ + vctrls P n (stepS P σ)

  ----------------------------------------------------------------------
  -- ★ VLowered: `Lowered` on the VCode machine
  ----------------------------------------------------------------------

  -- how a VCode run's end left the machine (`Apex.Lowered.EndLeft`, one layer up)
  VEndLeft : VProg → VState → ∀ {T sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T} → Final c′ r′ → ℕ → Set
  VEndLeft P v₀ f-end  N = Σ ℕ λ N₀ → LocState.halted (locOf (stepsS P N₀ v₀)) ≡ false
                             × ending (locOf (stepsS P N v₀)) ≡ (true , LocState.faulted (locOf (stepsS P N₀ v₀)))
  VEndLeft P v₀ f-halt N = Σ ℕ λ N₀ → LocState.halted (locOf (stepsS P N₀ v₀)) ≡ false
                             × ending (locOf (stepsS P N v₀)) ≡ ending (locOf (stepsS P N₀ v₀))

  record VLowered {Γ} (ds : Defs Γ) (f : LTm Γ One One) (W : World) (σ₀ : World.WSt W) : Set₁ where
    field
      vprog   : VProg
      v-start : VState
      -- ★ a whole run the world answered: the VCode machine halts with its events
      ends : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
           → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → WTr W σ₀ t L′ → (fin : Final c′ r′)
           → Σ ℕ λ N → LocState.halted (locOf (stepsS vprog N v-start)) ≡ true
               × LocState.ev-log (locOf (stepsS vprog N v-start)) ≡ evsOf t × VEndLeft vprog v-start fin N
      -- ★ a run cut anywhere: its events, and for every `suc rate` loop entries a control step at least, less one round's
      -- (plan 0.159 B3: a while's round pays at its test's `brt`, after the round has started)
      rate : ℕ
      from-startC : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
                  → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → WTr W σ₀ t L′
                  → Σ ℕ λ N → (LocState.ev-log (locOf (stepsS vprog N v-start)) ≡ evsOf t) × (loops run ≤ suc rate * suc (vctrls vprog N v-start))

  ----------------------------------------------------------------------
  -- ★ EmitSim: the flat run of the image follows the VCode run
  ----------------------------------------------------------------------

  record EmitSim (P : VProg) (v₀ : VState) (image : AbstractTrace) (fs₀ : FlatState) : Set where
    field
      -- the flat machine starts running, with an empty log
      start-ending : ending (floc fs₀) ≡ (false , false)
      start-log    : LocState.ev-log (floc fs₀) ≡ []
      -- ★ `N` VCode steps: a flat run (the start's step at least) to the same observables, with no
      -- fewer control steps
      match : ∀ N → Σ ℕ λ M → Σ FlatState λ fs → Σ (FlatSteps image (suc M) fs₀ fs) λ ch
              → Obs (floc fs) ≡ Obs (locOf (stepsS P N v₀)) × vctrls P N v₀ ≤ chain-ctrls ch

  ----------------------------------------------------------------------
  -- ★★ THE JOINT: the two layers give `Lowered`
  ----------------------------------------------------------------------

  -- the observables' parts
  halted-of : ∀ {o o′ : Bool × (Bool × Bool) × List SigOpEvent} → o ≡ o′ → proj₁ o ≡ proj₁ o′
  halted-of e = cong proj₁ e

  ending-of : ∀ {o o′ : Bool × (Bool × Bool) × List SigOpEvent} → o ≡ o′ → proj₁ (proj₂ o) ≡ proj₁ (proj₂ o′)
  ending-of e = cong (λ x → proj₁ (proj₂ x)) e

  log-of : ∀ {o o′ : Bool × (Bool × Bool) × List SigOpEvent} → o ≡ o′ → proj₂ (proj₂ o) ≡ proj₂ (proj₂ o′)
  log-of e = cong (λ x → proj₂ (proj₂ x)) e

  module _ {Γ} {ds : Defs Γ} {f : LTm Γ One One} {W : World} {σ₀ : World.WSt W}
           (V : VLowered ds f W σ₀) {image : AbstractTrace} {fs₀ : FlatState}
           (E : EmitSim (VLowered.vprog V) (VLowered.v-start V) image fs₀) where
    open VLowered V using (vprog; v-start)
    open EmitSim E using (match)

    private
      σ : ℕ → VState
      σ N = stepsS vprog N v-start

      endLeft : ∀ {T sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T} (fin : Final c′ r′) {N fs′}
              → Obs (floc fs′) ≡ Obs (locOf (σ N)) → VEndLeft vprog v-start fin N → EndLeft image fs₀ fin fs′
      endLeft f-end {N} {fs′} o (N₀ , h₀ , e) =
        let (M₀ , fs₁ , ch₀ , o₀ , _) = match N₀
        in fs₁ , suc M₀ , ch₀ , trans (halted-of o₀) h₀
           , trans (ending-of o) (trans e (cong (λ b → (true , b)) (sym (cong proj₂ (ending-of o₀)))))
      endLeft f-halt {N} {fs′} o (N₀ , h₀ , e) =
        let (M₀ , fs₁ , ch₀ , o₀ , _) = match N₀
        in fs₁ , suc M₀ , ch₀ , trans (halted-of o₀) h₀ , trans (ending-of o) (trans e (sym (ending-of o₀)))

    -- ★★ the register path's `Lowered`, of its two layers
    lowered-of : Lowered {FS} ds f W σ₀
    lowered-of = record
      { image = image ; start-fs = fs₀
      ; start-ending = EmitSim.start-ending E ; start-log = EmitSim.start-log E
      ; ends = λ run w fin →
          let (N , h , lg , el) = VLowered.ends V run w fin
              (M , fs′ , ch , o , _) = match N
          in suc M , fs′ , ch , trans (halted-of o) h , trans (log-of o) lg , endLeft fin o el
      ; rate = VLowered.rate V
      ; from-startC = λ run w →
          let (N , lg , lp) = VLowered.from-startC V run w
              (M , fs′ , ch , o , c) = match N
          in M , fs′ , ch , trans (log-of o) lg , ≤-trans lp (*-monoʳ-≤ (suc (VLowered.rate V)) (s≤s c)) }
