-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.OptimisedFlat (was `ExprApexO`, T4b) — plan 0.159, D746: ★ THE COMPILED PROGRAM'S FLAT
-- THEOREM FROM A LOWERING OF ITS OPTIMISED CORE.
--
-- `Apex.FlatTheorem.ExprApexL` gives the flat theorem from a `Lowered` of the
-- bridge's core (`ds`, `f₀`). The `--vcode` image is of the core the
-- lowering receives, `CoreOpt.Pipeline.coreDefs ds`/`CoreOpt.Pipeline.coreTm ds f₀` (D747, T3b S6b:
-- `Compile.ImageAndFile.imageT`). Here the two compose (D746's choice):
--
--   * `declO`: the optimised program's ops are declared
--     (`CoreOpt.AtApex.decl-opt` of `ExprApexL.decl`) — what `VCode.Apex.MachineWorld.W` takes as
--     `decl` at the optimised program;
--   * `o-optᴹ`: the optimised program observes master's meaning
--     (`CoreOpt.AtApex.obs-opt` then `ExprApexL.o-bridge`);
--   * from a `Lowered` of the optimised program: `Gen` over it, linked by
--     `Linked.o-uncut` on `declO`, gives `flat-ir`/`flat-sound` with exactly
--     `ExprApexL`'s types (master's meaning of the ORIGINAL program), so its
--     consumers (`ApexOf.apexOf`'s flat fields) take them unchanged.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _≤_)
open import Data.List.Base using (List; [])
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans; cong)
open import Function.Base using (case_of_)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Type using (fits-int; fits-float)
open import Once.LinCore.Core.FlatTypes using (Base; int; float; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Lit)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.Denotation.Approx using (endAp)
open import Once.Denotation.Program using (IRFun; Declared-at)
open import Once.SigOp.Info using (module SigOpInfo)
import Once.IR.Semantics.Trace as TM
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Apex.FlatTheorem
import Once.LinCore.CoreOpt.AtApex

module Once.LinCore.VCode.Apex.OptimisedFlat (Mach : FrameSemantics) (bw : Base → ℕ) where

private
  fmt = fs-numerics Mach
  ans = fs-ffi Mach
  ι   = FrameSemantics.fs-interp Mach

open import Once.LinCore.Core.Syntax fmt using (module Sig)
open Sig using (info)
open import Once.LinCore.Image.Universe fmt bw using (module Program; module Univ)
open import Once.LinCore.CoreOpt.Pipeline fmt using (coreDefs; coreTm)
open import Once.LinCore.Apex.Lowered fmt ans bw using (Lowered; module Lowered)
open Once.LinCore.Apex.FlatTheorem Mach bw using (Wι; obsP; module Gen; module Linked)

module ExprApexO (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
                 (bf : Once.LinCore.Bridge.Program.Build.Bridged fmt (TM.Interp.sig ι) tbl ir)
                 (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue Mach)
                 (w-int   : ∀ (n : ⟦ int ⟧b)   → wordOf {int} n ≡ SV-Lit fits-int n)
                 (w-float : ∀ (n : ⟦ float ⟧b) → wordOf {float} n ≡ SV-Lit fits-float n) where
  private
    module XL = Once.LinCore.Apex.FlatTheorem.ExprApexL Mach bw tbl ir bf wordOf w-int w-float using (declT; ds; f₀; o-bridge; obsᴹ)
    module CO = Once.LinCore.CoreOpt.AtApex Mach bw using (decl-opt; obs-opt)

  -- the core the lowering receives (`Compile.ImageAndFile.imageT`'s)
  dsO = coreDefs XL.ds
  fO  = coreTm XL.ds XL.f₀

  -- ★ its ops are declared (for `VCode.Apex.MachineWorld.W`'s `decl` at the optimised program)
  declO : ∀ {s} → s ∈ Univ.ops (Program.U dsO fO) → Declared-at (TM.Interp.sig ι) (info s) (SigOpInfo.sem (info s))
  declO {s} m = CO.decl-opt XL.ds XL.f₀ XL.declT {s} m

  -- ★ its meaning is master's (the pass's, then the bridge's)
  o-optᴹ : ∀ k → obsP dsO fO k ≡ XL.obsᴹ k
  o-optᴹ k = trans (CO.obs-opt XL.ds XL.f₀ k) (XL.o-bridge k)

  module _ (Lw : Lowered {Mach} dsO fO Wι []) where
    open FlatEventTrace {Mach} using (flat-events; flat-ctrls)
    private
      module G = Gen dsO fO Lw (Linked.o-uncut dsO fO wordOf w-int w-float declO) using (flat-top; o-sound)

    -- ★★ THE FLAT THEOREM AT MASTER'S MEANING of the original program, of the
    -- optimised program's lowering (`ExprApexL.flat-ir`'s type)
    flat-ir : ∀ k → Σ ℕ λ j → k ≤ j × Σ ℕ λ N →
                             (flat-events (suc N) (Lowered.image Lw) (Lowered.start-fs Lw) ≡ (proj₁ (XL.obsᴹ j) , endAp (proj₂ (XL.obsᴹ j))))
                             × (endAp (proj₂ (XL.obsᴹ j)) ≡ nothing → k ≤ flat-ctrls (suc N) (Lowered.image Lw) (Lowered.start-fs Lw))
    flat-ir k = case G.flat-top k of λ where
      (j , kj , N , e , c) → j , kj , N , trans e (cong (λ r → (proj₁ r , endAp (proj₂ r))) (o-optᴹ j))
                      , λ z → c (trans (cong (λ r → endAp (proj₂ r)) (o-optᴹ j)) z)

    -- ★ the machine never faults
    flat-sound : FlatStepsAPI.Sound {Mach} (Lowered.image Lw) (Lowered.start-fs Lw)
    flat-sound = G.o-sound
