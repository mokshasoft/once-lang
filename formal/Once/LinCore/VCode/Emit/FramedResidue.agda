-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedResidue — plan 0.159 step 4a (3e): A FRAMED FUNCTION'S RESIDUE, ITS PUSHED WORDS' FRAMES TAKEN OFF. What
-- a VCode run owes at a state (`Trace.Residue.VRes`) is, at the code of a framed function, a word SigOp's or a load's: of
-- the names and the memory, not of the frames (`res-peel`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.FramedResidue (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C : AbstractTrace) (owner : EntryId) where

import Data.Nat
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; trans)
open Once.LinCore.VCode.Syntax fmt using (VCode; _⨾_; vop; module Step; module Machine)
open import Once.LinCore.VCode.Machine.WordAnswer fmt {FS} ldConst using (word-mem)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst
  using (Framed; f-mov; f-ld; f-st; f-addr; f-alloc; f-freec; f-lit; f-tag; f-code; f-z; f-nz; f-bumpt; f-room; f-fits; f-op; ontoM; ontoV)
open import Once.LinCore.VCode.Emit.FramedBody fmt ans bw {FS} ldConst fr VP k ro H C owner using (FBody; b-ins; b-push; b-pushz; b-pop; b-jmp; b-brt; b-ret)
import Once.LinCore.VCode.Trace.Residue
open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr VP using (VResR; ResL; ResC; opx; module OpEx)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState)

private
  t≢f : true ≡ false → ⊥
  t≢f ()

  -- a load's word, whatever frames are on
  load-on : ∀ A p j {c} → FBody c → ∀ e m → ResL p j c e (ontoM A m) → ResL p j c e m
  load-on A p j (b-ins (f-op _ _ _ _) _) e m r = r
  load-on A p j (b-ins (f-mov _ _) _) e m _ = tt
  load-on A p j (b-ins (f-ld _ _ _) _) e m _ = tt
  load-on A p j (b-ins (f-st _ _ _) _) e m _ = tt
  load-on A p j (b-ins (f-addr _ _ _) _) e m _ = tt
  load-on A p j (b-ins (f-alloc _ _) _) e m _ = tt
  load-on A p j (b-ins (f-freec _ _ _) _) e m _ = tt
  load-on A p j (b-ins (f-lit _ _ _) _) e m _ = tt
  load-on A p j (b-ins (f-tag _ _) _) e m _ = tt
  load-on A p j (b-ins (f-code _ _) _) e m _ = tt
  load-on A p j (b-ins (f-z _ _) _) e m _ = tt
  load-on A p j (b-ins (f-nz _ _) _) e m _ = tt
  load-on A p j (b-ins (f-bumpt _ _) _) e m _ = tt
  load-on A p j (b-ins (f-room _) _) e m _ = tt
  load-on A p j (b-ins f-fits _) e m _ = tt
  load-on A p j (b-push _) e m _ = tt
  load-on A p j (b-pushz _) e m _ = tt
  load-on A p j (b-pop _) e m _ = tt
  load-on A p j b-jmp e m _ = tt
  load-on A p j b-brt e m _ = tt
  load-on A p j b-ret e m _ = tt

  peel : ∀ A {c} → FBody c → ∀ e m → ResC c e (ontoM A m) → ResC c e m
  peel A (b-ins (f-op s as rs w) _) e m (ws , g , x) =
    ws , g , opx (λ im → ⊥-elim (word-mem s w im)) (OpEx.x-dec x) (λ n → ⊥-elim (t≢f (trans (sym w) n)))
  peel A (b-ins (f-ld d p j) b) e m r = load-on A p j b e m r
  peel A (b-ins (f-mov _ _) _)     e m _ = tt
  peel A (b-ins (f-st _ _ _) _)    e m _ = tt
  peel A (b-ins (f-addr _ _ _) _)  e m _ = tt
  peel A (b-ins (f-alloc _ _) _)   e m _ = tt
  peel A (b-ins (f-freec _ _ _) _) e m _ = tt
  peel A (b-ins (f-lit _ _ _) _)   e m _ = tt
  peel A (b-ins (f-tag _ _) _)     e m _ = tt
  peel A (b-ins (f-code _ _) _)    e m _ = tt
  peel A (b-ins (f-z _ _) _)       e m _ = tt
  peel A (b-ins (f-nz _ _) _)      e m _ = tt
  peel A (b-ins (f-bumpt _ _) _)   e m _ = tt
  peel A (b-ins (f-room _) _)      e m _ = tt
  peel A (b-ins f-fits _)          e m _ = tt
  peel A (b-push _)                e m _ = tt
  peel A (b-pushz _)               e m _ = tt
  peel A (b-pop _)                 e m _ = tt
  peel A b-jmp                     e m _ = tt
  peel A b-brt                     e m _ = tt
  peel A b-ret                     e m _ = tt

-- ★ the residue of the state without them
res-peel : ∀ A {σ} → FBody (VState.code σ) → VResR (ontoV fr VP A σ) → VResR σ
res-peel A {σ} b r h = peel A b (VState.env σ) (VState.vmem σ) (r h)
