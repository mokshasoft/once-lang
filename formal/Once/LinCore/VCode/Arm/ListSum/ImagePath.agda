-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.ImagePath (was `SumFoldPath`, T4b) — plan 0.159 R2b (D673 (b)): ★ THE IMAGE'S
-- PREDICTED PATH THROUGH A RECOGNISED SUM FOLD. From any context, the image
-- of the fold (`compᴵ ds (lcata LIST owns alg)`: the call into the fold
-- block, its loop down and back) steps to the context's code with the fold's
-- value pushed (`OutI`, by `Image.SimulationRun.simI` on `VCode.Arm.ListSum.ImageRun.sumRun`'s run),
-- and its cell trace shows the world nothing. What the lag relation (D673
-- (c)) carries while VCode waits at its call.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
open import Data.Integer.Base using (ℤ)
open import Data.List.Base using ([])
open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.ListSum.ImagePath
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (ios; ios-weave)
open import Once.LinCore.Image.Configurations fmt bw using (_∥_; _∷ˢ_)
open import Once.LinCore.Image.Machine fmt bw using (compᴵ)
open import Once.LinCore.Image.Simulation fmt ans bw using (OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (Ctx)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (simI; ios-erase)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.VCode.Arm.ListSum.ImageRun fmt ans bw using (LIST; SumAlg; FOut; sumRun)
open import Once.SourcePath using (SrcPath)

-- ★ the fold's run, and the image's path through it from the context
record SumPath {Γ} (ds : Defs Γ) {E} (at : SrcPath) (alg : Tm Γ E (LF∙ LIST (Bt int)) (Bt int)) (s : Sig) (hf : Bool) (c : ℤ)
               (e : MV E) (v : MV (μt LIST)) (n : ℕ) (κ : Ctx e (Bt int)) : Set where
  constructor spath
  field
    fo   : FOut ds at alg s hf c e v n
    path : OutI (compᴵ ds (lcata LIST {at = at} owns alg) (Ctx.k κ)) (Ctx.ρ κ) (Ctx.es κ ∥ v ∷ˢ Ctx.os κ) n (FOut.t fo)
                (Ctx.k κ) (Ctx.ρ κ) (Ctx.es κ ∥ FOut.w fo ∷ˢ Ctx.os κ) (FOut.n′ fo) (rounds (FOut.run fo))
    nio  : ios (OutI.mt path) ≡ []

sumPath : ∀ {Γ} {ds : Defs Γ} {E} {at} {alg : Tm Γ E (LF∙ LIST (Bt int)) (Bt int)} {c s hf}
        → SumAlg ds alg c s hf → (e : MV E) (v : MV (μt LIST)) (n : ℕ) (κ : Ctx e (Bt int)) → SumPath ds at alg s hf c e v n κ
sumPath sa e v n κ =
  let fo = sumRun sa e v n
      p  = simI (FOut.run fo) (FOut.pl fo) κ
  in spath fo p (trans (ios-weave (OutI.woven p)) (trans (ios-erase (FOut.t fo)) (FOut.nio fo)))
