-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Inline.Meaning — plan 0.159, D753 (A), amended: ★★ INLINING
-- KEEPS THE PROGRAM'S MEANING, for every decider (every size/speed setting).
--
-- At a compiled program's sources (`Bridge.Program.Linked.ExprProgram`), the inlined
-- sources' table (`Inline.Bridged.At.tlᵢ`) and master's table of the program
-- (`ExprProgram.tbl-eq`: the sources') are related call for call
-- (`Inline.Table.table-rel`, from effect soundness at the table), so the
-- program's entry runs related in the two, and its trace is the same
-- (`TraceTr.RelS-tr`). The world answers the program's declarations
-- (`moduleSig m ≡ Interp.sig ι`): its pure FFI operations are silent
-- (`EffectSoundness.World`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.Inline.Meaning where

open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Trace using (_≈ᵗ⟨_⟩_)
open import Once.IR using (IR)
import Once.IRTy as II
open import Once.IR.Semantics.Trace using (Interp; pureHalf)
open import Once.Parser.Module.Core using (Resolved)
open import Once.Module using (moduleSig)
open import Once.Compile using (moduleTable)
open import Once.Denotation.Program using (irProgram)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.EvalRel using (eval-rel)
open import Once.Denotation.TraceTr using (RelS-tr)
open import Once.LinCore.Inline.Defs using (Decider)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Bridge.Program.Linked
import Once.LinCore.Inline.Bridged
import Once.LinCore.Inline.Table

-- ★★ the inlined sources' program has the program's trace
inline-meaning : ∀ (fmt : TargetNum) (ι : Interp) {m : Resolved} {ir : IR II.Unit II.Unit}
                 (EP : Once.LinCore.Bridge.Program.Linked.ExprProgram fmt m ir) (d : Decider) → moduleSig m ≡ Interp.sig ι
               → ⟦ just (irProgram (Once.LinCore.Bridge.Program.Build.tblOf fmt (Once.LinCore.Inline.Bridged.At.tlᵢ fmt EP d)) ir) ⟧IRᵗ fmt ι
                 ≈ᵗ⟨ _≡_ ⟩
                 ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ fmt ι
inline-meaning fmt ι {m} {ir} EP d ls =
  subst (λ tbl → ⟦ just (irProgram (Once.LinCore.Bridge.Program.Build.tblOf fmt (Once.LinCore.Inline.Bridged.At.tlᵢ fmt EP d)) ir) ⟧IRᵗ fmt ι
                 ≈ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ fmt ι)
        (sym EPm.tbl-eq)
        (RelS-tr fmt ι [] (eval-rel fmt (T.table-rel EPm.srcs bod EPm.names) ir {tt} {tt} tt))
  where
    module EPm = Once.LinCore.Bridge.Program.Linked.ExprProgram EP
    module T = Once.LinCore.Inline.Table fmt ι d
    bod : Once.LinCore.Bridge.Program.Linked.Walk.Bodies fmt (Interp.sig ι) (Once.LinCore.Bridge.Program.Build.srcOrder fmt EPm.srcs [])
    bod = subst (λ σ → Once.LinCore.Bridge.Program.Linked.Walk.Bodies fmt σ (Once.LinCore.Bridge.Program.Build.srcOrder fmt EPm.srcs [])) ls EPm.bod
