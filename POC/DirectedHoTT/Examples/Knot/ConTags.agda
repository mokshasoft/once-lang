-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★ STAGE D0 (SPIKE-GENERIC-SYNTAX §7.4): the Knot's
-- constructor TAGS and SHAPES read off the kernel's binding signature
-- `KBSig`.
--
-- A former's Knot shape IS its fields (`kshape`); its tag is its place in
-- `KCon`, written once in `kpos`, which is also the GATE: each entry is
-- `atʰ` at that tag, so it type-checks only if the generated `Knot/Sig`
-- shape there is exactly `kshape` of the former.  Stage D's readings of
-- rule data (`Knot/RuleRead`) name a constructor by `kix c`, never by a
-- per-former clause.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.ConTags (𝒮 : Defs) (wf : WfK 𝒮) where
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Syntax using ( Srt; KCon; kfields )
open Srt
open KCon
import DirectedHoTT.Spec.Bind as G
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( Fld; rec; nat; Shape; []ʰ; _∷ʰ_; Shapes; NthSh; NthG; atʰ; atᵍ )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( KSig; TyShs; TmShs )

-- a sort's Knot index
srtK : Srt → ℕ
srtK ty = 0
srtK tm = 1

fldK : G.Field Srt → Fld
fldK (G.fld s b) = rec (srtK s) b
fldK G.fnat      = nat

shOf : List (G.Field Srt) → Shape
shOf []       = []ʰ
shOf (f ∷ fs) = fldK f ∷ʰ shOf fs

-- ★ a former's Knot shape IS its fields
kshape : ∀ {s} → KCon s → Shape
kshape c = shOf (kfields c)

nK : Srt → ℕ
nK ty = 13
nK tm = 39

ShsK : (s : Srt) → Shapes (nK s)
ShsK ty = TyShs
ShsK tm = TmShs

-- the sort's place in the Knot's signature
kg : (s : Srt) → NthG KSig (srtK s) (ShsK s)
kg ty = atᵍ 0
kg tm = atᵍ 1

-- ★ THE ENUMERATION: each former's tag, and the GATE — its generated Knot
--   shape at that tag IS `kshape` of its fields (`atʰ` checks it)
record KPos {s : Srt} (c : KCon s) : Set where
  constructor kp
  field
    k   : ℕ
    pos : NthSh (ShsK s) k (kshape c)

kpos : ∀ {s} (c : KCon s) → KPos c
kpos `base    = kp _ (atʰ 0)
kpos `U       = kp _ (atʰ 1)
kpos `Π       = kp _ (atʰ 2)
kpos `Σ'      = kp _ (atʰ 3)
kpos `El      = kp _ (atʰ 4)
kpos `Hom     = kp _ (atʰ 5)
kpos `Unit    = kp _ (atʰ 6)
kpos `Nat     = kp _ (atʰ 7)
kpos `Id      = kp _ (atʰ 8)
kpos `IMu     = kp _ (atʰ 9)
kpos `Desc    = kp _ (atʰ 10)
kpos `DIh     = kp _ (atʰ 11)
kpos `Fin     = kp _ (atʰ 12)
kpos `lam     = kp _ (atʰ 1)
kpos `app     = kp _ (atʰ 2)
kpos `pair    = kp _ (atʰ 3)
kpos `absurd  = kp _ (atʰ 4)
kpos `ordtr   = kp _ (atʰ 5)
kpos `fst     = kp _ (atʰ 6)
kpos `snd     = kp _ (atʰ 7)
kpos `⌜base⌝  = kp _ (atʰ 8)
kpos `⌜Π⌝     = kp _ (atʰ 9)
kpos `⌜Σ⌝     = kp _ (atʰ 10)
kpos `⌜Hom⌝   = kp _ (atʰ 11)
kpos `hrefl   = kp _ (atʰ 12)
kpos `tr      = kp _ (atʰ 13)
kpos `ap      = kp _ (atʰ 14)
kpos `⌜Id⌝    = kp _ (atʰ 15)
kpos `idrefl  = kp _ (atʰ 16)
kpos `jsub    = kp _ (atʰ 17)
kpos `unit    = kp _ (atʰ 18)
kpos `nzero   = kp _ (atʰ 19)
kpos `nsuc    = kp _ (atʰ 20)
kpos `natrec  = kp _ (atʰ 21)
kpos `con     = kp _ (atʰ 22)
kpos `ielim   = kp _ (atʰ 23)
kpos `dι      = kp _ (atʰ 24)
kpos `dσ      = kp _ (atʰ 25)
kpos `dρ      = kp _ (atʰ 26)
kpos `dpay    = kp _ (atʰ 27)
kpos `dih     = kp _ (atʰ 28)
kpos `fzero   = kp _ (atʰ 29)
kpos `fsuc    = kp _ (atʰ 30)
kpos `fcase   = kp _ (atʰ 31)
kpos `fcase0  = kp _ (atʰ 32)
kpos `psplit  = kp _ (atʰ 33)
kpos `⌜Nat⌝   = kp _ (atʰ 34)
kpos `⌜IMu⌝   = kp _ (atʰ 35)
kpos `⌜Fin⌝   = kp _ (atʰ 36)
kpos `⌜Unit⌝  = kp _ (atʰ 37)
kpos `ref     = kp _ (atʰ 38)

kix : ∀ {s} → KCon s → ℕ
kix c = KPos.k (kpos c)
