-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedDecided — plan 0.159 step 4a (3e): a function the check `Compile.FramedForms.framedB` takes is as the
-- proof of a framed one asks (`FramedBody.FFun`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.FramedDecided (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C : AbstractTrace) (owner : EntryId) where

open import Data.Bool.Base using (true; false; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.FramedForms fmt {FS} ldConst using (framedC; blocksB; framedB)
open import Once.LinCore.VCode.Emit.Placed fmt using (BlockIn; bhere; bthere)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (NoFrame)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst
  using (f-mov; f-ld; f-st; f-addr; f-alloc; f-freec; f-lit; f-tag; f-code; f-z; f-nz; f-bumpt; f-room; f-fits; f-op)
open import Once.LinCore.VCode.Emit.FramedBody fmt ans bw {FS} ldConst fr VP k ro H C owner using (FBody; b-ins; b-push; b-pushz; b-pop; b-jmp; b-brt; b-ret; FFun)

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true e = e

module _ (nf : ∀ {b} (v : Lit b) → NoFrame (ldConst v)) where

  body-of : ∀ c → framedC c ≡ true → FBody c
  body-of (vmov d s ⨾ c) e = b-ins (f-mov d s) (body-of c e)
  body-of (vld d p j ⨾ c) e = b-ins (f-ld d p j) (body-of c e)
  body-of (vst p j s ⨾ c) e = b-ins (f-st p j s) (body-of c e)
  body-of (vaddr d p j ⨾ c) e = b-ins (f-addr d p j) (body-of c e)
  body-of (valloc d j ⨾ c) e = b-ins (f-alloc d j) (body-of c e)
  body-of (vfreec f l j ⨾ c) e = b-ins (f-freec f l j) (body-of c e)
  body-of (vlit d v ⨾ c) e = b-ins (f-lit d v (nf v)) (body-of c e)
  body-of (vtag d t ⨾ c) e = b-ins (f-tag d t) (body-of c e)
  body-of (vcode d ℓ ⨾ c) e = b-ins (f-code d ℓ) (body-of c e)
  body-of (vz d s ⨾ c) e = b-ins (f-z d s) (body-of c e)
  body-of (vnz d s ⨾ c) e = b-ins (f-nz d s) (body-of c e)
  body-of (vbumpt d j ⨾ c) e = b-ins (f-bumpt d j) (body-of c e)
  body-of (vroom n ⨾ c) e = b-ins (f-room n) (body-of c e)
  body-of (vfits ⨾ c) e = b-ins f-fits (body-of c e)
  body-of (vop s as rs ⨾ c) e = b-ins (f-op s as rs (∧-l e)) (body-of c (∧-r _ e))
  body-of (vpush _ ⨾ c) e = b-push (body-of c e)
  body-of (vpushz _ _ ⨾ c) e = b-pushz (body-of c e)
  body-of (vpop _ ⨾ c) e = b-pop (body-of c e)
  body-of (jmp _ _) e = b-jmp
  body-of (brt _ _ _ _ _) e = b-brt
  body-of (ret _) e = b-ret
  body-of (vfree _ _ ⨾ _) ()
  body-of (vcall _ _ _ ⨾ _) ()
  body-of (vcallt _ _ _ ⨾ _) ()
  body-of (vcallc _ _ _ _ ⨾ _) ()
  body-of (vtake _ _ ⨾ _) ()
  body-of (vgive _ _ ⨾ _) ()
  body-of (vbump _ _ ⨾ _) ()
  body-of (vkeep _ ⨾ _) ()
  body-of leave ()

  -- ★ of every block
  fun-of : ∀ F → framedB F ≡ true → FFun F
  fun-of F e = record { start = body-of (VFun.entry F) (∧-l e) ; block = in-blocks (VFun.blocks F) (∧-r (framedC (VFun.entry F)) e) }
    where
      in-blocks : ∀ bs → blocksB bs ≡ true → ∀ {b} → BlockIn b bs → FBody (VBlock.body b)
      in-blocks (b ∷ bs) q bhere      = body-of (VBlock.body b) (∧-l q)
      in-blocks (b ∷ bs) q (bthere m) = in-blocks bs (∧-r (framedC (VBlock.body b)) q) m
