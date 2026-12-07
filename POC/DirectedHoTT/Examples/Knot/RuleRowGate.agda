-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — the GATE of stage d2 (SPIKE-GENERIC-SYNTAX §7.4):
-- `⊢app`'s row read off the rule data (`Knot/RuleRow`) IS the generated
-- one (`Knot/JudgeRowsGen`), by `refl`, up to the conclusion's
-- instantiation: the generator's opaque `sub0` is `trav … (SINGLE J u)`,
-- the reading's `trav … (CONS J J u (WKN 0))`, the same environment
-- after one β.  Kept apart so `RuleRow` does not depend on the rows it
-- replaces.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.RuleRowGate (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl )
open import Agda.Builtin.Unit using ( tt )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Rules using ( rules )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( v₀ )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( tσ )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( ⌜Ty⌝ )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( w1 )
open import DirectedHoTT.Examples.Knot.Sub 𝒮 wf using ( trav )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( CONSᵒ; WKN )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( rowOf )
open import DirectedHoTT.Examples.Knot.JudgeRowsGen 𝒮 wf core using ( T⊢appA )

private
  variable
    Δ : Cx

gate-app : (q j p cl : RTm Δ) →
  let J = w1 (w1 j) ; F1 = w1 (w1 (fst (snd p))) in
  rowOf (rules `app tt) q j p cl
    ≡ tσ (⌜Ty⌝ j) (tσ (⌜Ty⌝ (nsuc (w1 j)))
        (T⊢appA J (w1 (w1 (fst cl))) (w1 (w1 (snd cl))) (w1 (w1 (fst p))) F1 (w1 v₀) v₀
                (trav 0 (nsuc J) v₀ J (CONSᵒ J J F1 (WKN 0))) (⌜Ty⌝ J)))
gate-app q j p cl = refl
