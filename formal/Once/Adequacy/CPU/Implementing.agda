-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.Implementing — `CPU.Implements` on any target (plan
-- 0.111 S3c): the callees a target's run takes implement the world `ι`, and an
-- implementation's do.
------------------------------------------------------------------------

module Once.Adequacy.CPU.Implementing where

open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Data.List.Base using (map)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Once.Name using (showCanonical; WordName)
open import Once.Spec.Signature using (Signature; WellFormed; module Decl)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Target.Arch using (Arch; x86-64; x86-32; riscv64; arch-numerics)
open import Once.Target.ABI using (convention)
open import Once.Target.ABI.Window using (window-needs)
open import Once.Adequacy.SpecInterp using (toInterp)
open import Once.Adequacy.CPU using (CalleesOf; callees-at; abi-machine)
open import Once.Adequacy.CPU.Implements using (Implements)
import Once.Spec.ABI.Conform
import Once.Spec.Observation

Implementing : (arch : Arch) → Interp → CalleesOf arch → Set
Implementing x86-64  = Implements
Implementing x86-32  = Implements
Implementing riscv64 = Implements

implementing-at : (arch : Arch) (Σ : Signature) (wf : WellFormed Σ)
                  (uq : Unique (map (λ d → showCanonical (Decl.name d)) Σ)) (kw : All (λ d → WordName (Decl.name d)) Σ) (J : Once.Spec.Observation.Interp Σ)
                  (cs : Once.Spec.ABI.Conform.Callees Σ (abi-machine arch) (convention arch) (arch-numerics arch))
                → Once.Spec.ABI.Conform.Conforms Σ (abi-machine arch) (convention arch) (arch-numerics arch) J cs
                → Once.Spec.ABI.Conform.Within Σ (abi-machine arch) (convention arch) (arch-numerics arch) cs (window-needs arch)
                → Implementing arch (toInterp (arch-numerics arch) Σ wf J) (callees-at arch Σ cs)
implementing-at x86-64  Σ wf uq kw J cs cf wi = record { well-formed = wf ; distinct = uq ; words = kw ; meaning = J ; at-meaning = refl ; conforms = cf ; within = wi }
implementing-at x86-32  Σ wf uq kw J cs cf wi = record { well-formed = wf ; distinct = uq ; words = kw ; meaning = J ; at-meaning = refl ; conforms = cf ; within = wi }
implementing-at riscv64 Σ wf uq kw J cs cf wi = record { well-formed = wf ; distinct = uq ; words = kw ; meaning = J ; at-meaning = refl ; conforms = cf ; within = wi }
