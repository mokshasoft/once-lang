-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Compile.Source — plan 0.146 B1.7 (D460, D461): a compiled
-- definition's SOURCE, the elaborator's graded expression (`Src`), its IR
-- (`srcIR`), and a module's definition with its source (`CompiledSrc`).
-- Moved out of `CompileSrc` word for word (plan 0.159 T4b): the linear
-- core's bridge (`LinCore.Bridge.Program.Build`) is stated over these, and so does not
-- load `CompileSrc`'s chain (the compile driver, the parser, the type checker,
-- D419).
------------------------------------------------------------------------

module Once.Compile.Source where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong)

import Once.Context as Srf
import Once.Spec.Context as SC
open import Once.Spec.Type using (Type)
import Once.Spec.Type
import Once.Surface.Syntax as SS
open import Once.IR using (IR; AllocMode)
open import Once.IRTy using (Unit; ⌊_⌋)
open import Once.Optimize using (optimize)
open import Once.Surface.Elaborate using (elaborateFull)
open import Once.Spec.Name using (CanonicalName)

------------------------------------------------------------------------
-- 1. A DEFINITION'S SOURCE, and its IR.
------------------------------------------------------------------------

-- the resolved expression a definition's IR is elaborated from
record Src (ty : Type) : Set where
  constructor src
  field
    {n}  : ℕ
    {Γ}  : SC.Ctx 0 n
    {Ψ}  : SC.Usage n
    δ    : Srf.⟦ Γ ⟧ᶜ ≡ Once.Spec.Type.Unit
    am   : AllocMode
    opt  : Bool
    expr : SS.Expr Γ Ψ ty
open Src

-- its IR, as `compileFunBody` builds it
srcIR : ∀ {ty} → Src ty → IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ ty ⌋
srcIR {ty} (src δ m doOpt e) =
  subst (λ X → IR X ⌊ ty ⌋) (cong ⌊_⌋ δ) (if doOpt then optimize (elaborateFull m e) else elaborateFull m e)

------------------------------------------------------------------------
-- 2. A MODULE'S DEFINITION, with its source (`CompileSrc.srcEntries` lists them).
------------------------------------------------------------------------

record CompiledSrc : Set where
  constructor mkCompiledSrc
  field
    csName : CanonicalName
    csType : Type
    csSrc  : Src csType
