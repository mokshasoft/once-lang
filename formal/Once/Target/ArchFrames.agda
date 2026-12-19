-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.ArchFrames — each arch's frame semantics (`CCC/Target/<arch>/FrameInstantiation`) at the interpretation
-- that declares nothing and no rooms: what the compiler needs to RUN a decision the proofs make at an arch (D821,
-- `VCode.Passes.Decided`). The decisions it is for read neither the interpretation nor the rooms (the root fixes
-- both; `VCode.Check.Program`, `Passes.Compiled.noPass?`, `Shape.NoArm.noArm?` use the frame semantics for its
-- numerics and in types only).
------------------------------------------------------------------------

module Once.Target.ArchFrames where

open import Data.List.Base using ([])
open import Once.IR.Semantics.Trace using (Interp; interp)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Target.Arch using (Arch; x86-64; x86-32; riscv64)
import Once.CCC.Target.X86-64.FrameInstantiation
import Once.CCC.Target.X86-32.FrameInstantiation
import Once.CCC.Target.RiscV64.FrameInstantiation

-- the interpretation that declares nothing (as `Certified.Models.no-world`)
no-world : Interp
no-world = interp [] (record { answerI = λ _ _ () ; pureI = λ _ () })

arch-frames : Arch → FrameSemantics
arch-frames x86-64  = Once.CCC.Target.X86-64.FrameInstantiation.x86-64-frame-semantics no-world (λ _ → 0)
arch-frames x86-32  = Once.CCC.Target.X86-32.FrameInstantiation.x86-32-frame-semantics no-world (λ _ → 0)
arch-frames riscv64 = Once.CCC.Target.RiscV64.FrameInstantiation.rv64-frame-semantics no-world (λ _ → 0)
