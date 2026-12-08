-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexArch — plan 0.159 R2b: ★ `rsig` AT EACH ARCH. The
-- three frame semantics' `fs-rsig` is their `RegSigop.reg-ops`' `inline`,
-- the two-address chain on x86-64/x86-32 and the three-address chain on
-- riscv64 (by refl), so `VApexRSig` gives `VOwedApex.Rx.rx2`'s `rsig`.
-- (Arch instances only: a home under Target/ is the arch-placement rule's.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Bool using (true)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Target.X86-64.FrameInstantiation using (x86-64-frame-semantics)
open import Once.CCC.Target.X86-32.FrameInstantiation using (x86-32-frame-semantics)
open import Once.CCC.Target.RiscV64.FrameInstantiation using (rv64-frame-semantics)
import Once.CCC.Target.X86-64.RegSigop
import Once.CCC.Target.X86-32.RegSigop
import Once.CCC.Target.RiscV64.RegSigop
import Once.LinCore.VApexRSig
import Once.LinCore.Core
import Once.LinCore.CoreOpt

module Once.LinCore.VApexArch where

rsig-x86-64 : ∀ (ι : Interp) (s : Once.LinCore.Core.Sig (fs-numerics (x86-64-frame-semantics ι)))
            → Once.LinCore.CoreOpt.isAdd (fs-numerics (x86-64-frame-semantics ι)) s ≡ true
            → FrameSemantics.fs-rsig (x86-64-frame-semantics ι) (Once.LinCore.Core.Sig.info s) ≡ true
rsig-x86-64 ι = Once.LinCore.VApexRSig.rsig-two (fs-numerics (x86-64-frame-semantics ι)) (x86-64-frame-semantics ι)
                  Once.CCC.Target.X86-64.RegSigop.arch (λ si → refl)

rsig-x86-32 : ∀ (ι : Interp) (s : Once.LinCore.Core.Sig (fs-numerics (x86-32-frame-semantics ι)))
            → Once.LinCore.CoreOpt.isAdd (fs-numerics (x86-32-frame-semantics ι)) s ≡ true
            → FrameSemantics.fs-rsig (x86-32-frame-semantics ι) (Once.LinCore.Core.Sig.info s) ≡ true
rsig-x86-32 ι = Once.LinCore.VApexRSig.rsig-two (fs-numerics (x86-32-frame-semantics ι)) (x86-32-frame-semantics ι)
                  Once.CCC.Target.X86-32.RegSigop.arch (λ si → refl)

rsig-riscv64 : ∀ (ι : Interp) (s : Once.LinCore.Core.Sig (fs-numerics (rv64-frame-semantics ι)))
             → Once.LinCore.CoreOpt.isAdd (fs-numerics (rv64-frame-semantics ι)) s ≡ true
             → FrameSemantics.fs-rsig (rv64-frame-semantics ι) (Once.LinCore.Core.Sig.info s) ≡ true
rsig-riscv64 ι = Once.LinCore.VApexRSig.rsig-three (fs-numerics (rv64-frame-semantics ι)) (rv64-frame-semantics ι)
                   Once.CCC.Target.RiscV64.RegSigop.arch (λ si → refl)
