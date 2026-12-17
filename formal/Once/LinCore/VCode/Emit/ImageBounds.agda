-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.ImageBounds — plan 0.159 C12.4 (2026-12-17): ★ EACH FUNCTION'S CODE WITHIN ITS BOUND.
--
-- The program's image checked (`Compile.Bounds.heldT`): main's body, and each function's code past its entry, writes
-- below that function's bound and calls within it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.LinCore.VCode.Emit.ImageBounds (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; _≤_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.List.Base using (List; []; _∷_; drop; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁻ʳ)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId; _≟ᴱ_)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; module VFun)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (LdC)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (module Bounded)
import Once.LinCore.VCode.Emit.BoundsHeld
import Once.LinCore.VCode.Emit.ImageFacts
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Bounds

module ImageHeld (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (free : EntryId → Bool)
                 (fr : VFun ℕ → ℕ) (sclob : FrameSemantics.fs-sclob FS ≤ RegOps.sig-clob ro) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (inRegsN; retsF; saveIf; bufOf; usesF; module InFun)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; funsC; progC; frOf)
  open Once.LinCore.VCode.Compile.Bounds.Held H k using (boundE; heldT; instrᵇ; enter)
  open Once.LinCore.VCode.Emit.BoundsHeld.Sound {FS} H k (RegOps.sig-clob ro) sclob using (held-run; held-past)
  open Once.LinCore.VCode.Emit.ImageFacts.Entries fmt {FS} ldConst ld k ro H free fr using (bodyNE; restNE)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)

  cs : ℕ
  cs = RegOps.sig-clob ro

  -- the code of `f` past its entry, its body
  rest body : VFun ℕ → AbstractTrace
  rest f = drop 1 (funC f)
  body f = InFun.bodyC (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f

  Within : VFun ℕ → AbstractTrace → Set
  Within f = All (Bounded.Bl H k (boundE (VFun.name f)))

  private
    ∧-r : ∀ a {b} → (a Data.Bool.∧ b) ≡ true → b ≡ true
    ∧-r true e = e

    -- past one instruction
    tl : ∀ h i t → heldT cs h (i ∷ t) ≡ true → heldT cs (enter h i) t ≡ true
    tl h i t = ∧-r ((k Data.Nat.≤ᵇ enter h i) ∨ instrᵇ cs (enter h i) i)

  -- ★ the functions: the one `findFn` finds
  funs-held : ∀ h fs q {F} → heldT cs h (funsC fs) ≡ true → findFn fs q ≡ just F → Within F (rest F)
  funs-held h (f ∷ fs) q {F} hd e = go (does (VFun.name f ≟ᴱ q)) e
    where
      hd₁ : heldT cs (boundE (VFun.name f)) (rest f ++ funsC fs) ≡ true
      hd₁ = tl h (instr-ctrl (c-entry (VFun.name f) (frOf f))) (rest f ++ funsC fs) hd
      go : ∀ b → (if b then just f else findFn fs q) ≡ just F → Within F (rest F)
      go true  refl = held-run (boundE (VFun.name f)) (rest f) (funsC fs) (restNE f) hd₁
      go false e′   = let p = held-past (boundE (VFun.name f)) (rest f) (funsC fs) hd₁ in funs-held (proj₁ p) fs q (proj₂ p) e′

  -- ★★ the program: main's body, and a function's code
  module At (mainF : VFun ℕ) (VP : List (VFun ℕ)) (hd : heldT cs (boundE (VFun.name mainF)) (progC mainF VP) ≡ true) where
    private
      hd₁ : heldT cs (boundE (VFun.name mainF)) (body mainF ++ funsC VP) ≡ true
      hd₁ = tl (boundE (VFun.name mainF)) (instr-ctrl (c-start (frOf mainF) start-stack-words)) (body mainF ++ funsC VP) hd

    main-held : Within mainF (body mainF)
    main-held = held-run (boundE (VFun.name mainF)) (body mainF) (funsC VP) (bodyNE mainF) hd₁

    fun-held : ∀ q {F} → findFn VP q ≡ just F → Within F (rest F)
    fun-held q e = let p = held-past (boundE (VFun.name mainF)) (body mainF) (funsC VP) hd₁ in funs-held (proj₁ p) VP q (proj₂ p) e

    body-held : ∀ q {F} → findFn VP q ≡ just F → Within F (body F)
    body-held q {F} e =
      ++⁻ʳ (if inRegsN (Data.List.Base.length (VFun.params F))
            then InFun.regsToNames (VFun.name F) (bufOf F) (frOf F) (colOf F) [] (VFun.params F)
            else InFun.paramsIn (VFun.name F) (bufOf F) (frOf F) (colOf F) [] 0 (VFun.params F))
        (++⁻ʳ (saveIf (inRegsN (retsF F)) (bufOf F)) (fun-held q e))
