-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.OpsKept — plan 0.159 (the narrowing of `Passes.Owed.ops-kept`): ★ WHERE NO PASS ACTS AND
-- NO KEY IS AN ARM, THE EMITTED PROGRAM'S OPS ARE THE UNIVERSE'S: it is the lowering's (`Passes.Compiled.compiled-vp-eq`,
-- `-main-eq`), whose ops are (`Image.ProgramOps.P.ops-at`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw)

module Once.LinCore.VCode.Passes.OpsKept (FS : FrameSemantics) where

import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.ProgramOps
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Shape.NoArm

ops-narrow : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
               (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps)
           → Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro
           → Once.LinCore.VCode.Shape.NoArm.NoArm (fs-numerics FS) (fs-ffi FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
           → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
               (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
               (Once.LinCore.VCode.Passes.Compiled.Compiled.VP (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
ops-narrow ds f k ro np na =
  Once.LinCore.VCode.Image.ProgramOps.P.ops-at (fs-numerics FS) (fs-ffi FS) bw {FS} ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl na
    (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
    (Once.LinCore.VCode.Passes.Compiled.Compiled.VP (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
    (Once.LinCore.VCode.Passes.Compiled.compiled-main-eq FS ds f k ro np)
    (Once.LinCore.VCode.Passes.Compiled.compiled-vp-eq FS ds f k ro np)
