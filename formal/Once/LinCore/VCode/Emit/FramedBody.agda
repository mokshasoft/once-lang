-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedBody — plan 0.159 step 4a (3e): ★ THE CODE OF A FUNCTION WITH A FRAME REGISTER (`FBody`): instructions
-- that step alike whatever frames are on (`FramedMem.Framed`), pushes, pops, jumps, branches, returns; no call. So a stretch of its
-- steps that are neither push, pop nor return is one `FramedGood` carries, and it stays in the function (`along`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; s≤s; z≤n)
open import Data.List.Base using (List)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.FramedBody (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C : AbstractTrace) (owner : EntryId) where

import Data.Nat
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)
open Once.LinCore.VCode.Syntax fmt using (VCode; _⨾_; jmp; brt; ret; VFun; module VFun; module VBlock; module Machine; vpush; vpop; vpushz)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (kindC)
open import Once.LinCore.VCode.Emit.StepKind using (still)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst
  using (Framed; f-mov; f-ld; f-st; f-addr; f-alloc; f-freec; f-lit; f-tag; f-code; f-z; f-nz; f-bumpt; f-room; f-fits; f-op; FramedC; c-ins; c-jump; c-brt; ontoV)
open import Once.LinCore.VCode.Emit.FramedGood fmt {FS} ldConst fr VP k ro H C owner using (Along; GoodS; good-step; step-onto)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrls)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open Assemble ldConst fr VP k ro H C using (LitC)
import Once.LinCore.VCode.Emit.Placed
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepS; stepsS)
module PL = Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At; Stays; stay)

-- ★ its code
data FBody : VCode ℕ → Set where
  b-ins   : ∀ {i c} → Framed i → FBody c → FBody (i ⨾ c)
  b-push  : ∀ {s c} → FBody c → FBody (vpush s ⨾ c)
  b-pushz : ∀ {s j c} → FBody c → FBody (vpushz s j ⨾ c)
  b-pop   : ∀ {d c} → FBody c → FBody (vpop d ⨾ c)
  b-jmp   : ∀ {l as} → FBody (jmp l as)
  b-brt   : ∀ {t l₀ a₀ l₁ a₁} → FBody (brt t l₀ a₀ l₁ a₁)
  b-ret   : ∀ {xs} → FBody (ret xs)

-- … in every block
record FFun (F : VFun ℕ) : Set where
  field
    start : FBody (VFun.entry F)
    block : ∀ {b} → Once.LinCore.VCode.Emit.Placed.BlockIn fmt b (VFun.blocks F) → FBody (VBlock.body b)

private
  tail : ∀ {i c} → FBody (i ⨾ c) → FBody c
  tail (b-ins _ b) = b
  tail (b-push b)  = b
  tail (b-pushz b) = b
  tail (b-pop b)   = b

  suffix : ∀ {c c₀} → Once.LinCore.VCode.Emit.Placed.Suffix fmt c c₀ → FBody c₀ → FBody c
  suffix Once.LinCore.VCode.Emit.Placed.here      b = b
  suffix (Once.LinCore.VCode.Emit.Placed.there s) b = tail (suffix s b)

  -- a framed instruction stays in the function
  ins-stays : ∀ {i c} → Framed i → PL.Stays (i ⨾ c)
  ins-stays (f-mov _ _)     = tt
  ins-stays (f-ld _ _ _)    = tt
  ins-stays (f-st _ _ _)    = tt
  ins-stays (f-addr _ _ _)  = tt
  ins-stays (f-alloc _ _)   = tt
  ins-stays (f-freec _ _ _) = tt
  ins-stays (f-lit _ _ _)   = tt
  ins-stays (f-tag _ _)     = tt
  ins-stays (f-code _ _)    = tt
  ins-stays (f-z _ _)       = tt
  ins-stays (f-nz _ _)      = tt
  ins-stays (f-bumpt _ _)   = tt
  ins-stays (f-room _)      = tt
  ins-stays f-fits          = tt
  ins-stays (f-op _ _ _ _)  = tt

-- the code at a place of it
body-at : ∀ {F σ} → FFun F → PL.At F σ → FBody (VState.code σ)
body-at B (_ , inj₁ s)            = suffix s (FFun.start B)
body-at B (_ , inj₂ (_ , bi , s)) = suffix s (FFun.block B bi)

-- … that moves no frame
still-code : ∀ {c} → FBody c → kindC c ≡ still → FramedC fr VP c × PL.Stays c
still-code (b-ins f _) q = c-ins f , ins-stays f
still-code b-jmp       q = c-jump , tt
still-code b-brt       q = c-brt , tt
still-code (b-push _)  ()
still-code (b-pushz _) ()
still-code (b-pop _)   ()
still-code b-ret       ()

-- ★ a stretch that moves none
along : ∀ {F} → FFun F → ∀ n σ → PL.At F σ → (∀ j → j < n → kindC (VState.code (stepsS VP j σ)) ≡ still) → Along n σ × PL.At F (stepsS VP n σ)
along B zero    σ p q = (λ _ ()) , p
along {F} B (suc n) σ p q =
  let (c , s)  = still-code (body-at {F} {σ} B p) (q 0 (s≤s z≤n))
      (L , p′) = along B n (stepS VP σ) (PL.stay F σ p s) (λ j l → q (suc j) (s≤s l))
  in (λ { zero _ → c ; (suc j) (s≤s l) → L j l }) , p′

-- ★ its control steps, whatever frames are on
vctrls-onto : LitC → ∀ A n {σ} → Along n σ → GoodS σ → vctrls {FS} ldConst fr VP n (ontoV fr VP A σ) ≡ vctrls {FS} ldConst fr VP n σ
vctrls-onto lc A zero    L g = refl
vctrls-onto lc A (suc n) {σ} L g =
  cong₂ _+_ refl (trans (cong (vctrls {FS} ldConst fr VP n) (step-onto A (L 0 (s≤s z≤n)) g))
                        (vctrls-onto lc A n (λ j l → L (suc j) (s≤s l)) (good-step lc {σ} (L 0 (s≤s z≤n)) g)))
