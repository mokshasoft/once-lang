------------------------------------------------------------------------
-- The core, OPAQUE — for a module that only CARRIES `core`.
--
-- A Knot module takes `core : Core₀.Kc ⊑ᴰ 𝒮`.  That parameter's TYPE names
-- the concrete core, and some of Agda's index unifications reduce the whole
-- clause context, module parameters included: inverting the Spec's generic
-- judgment there (Knot/TypingAgree's `tr-Hom` clause) unfolded `Kc` —
-- 128 GB / 155 s for that one pattern, body a hole; 12 s with `core` over an
-- opaque `KcO`, the same as over an abstract `K` (S10 B, 2026-12-05).
--
-- So a module that never computes with the core's entries takes
-- `core : KcO ⊑ᴰ 𝒮` and applies the Knot's modules at `toKc core`.  Only
-- `toKc` may unfold `KcO`; it is the identity.  (Modules that DO compute
-- with the entries, `Knot/CoreRef`, keep the concrete `Kc`.)
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module DirectedHoTT.Examples.Knot.CoreO where

open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀

opaque
  KcO : Defs
  KcO = Core₀.Kc

opaque
  unfolding KcO

  toKc : {𝒮 : Defs} → KcO ⊑ᴰ 𝒮 → Core₀.Kc ⊑ᴰ 𝒮
  toKc c = c

  fromKc : {𝒮 : Defs} → Core₀.Kc ⊑ᴰ 𝒮 → KcO ⊑ᴰ 𝒮
  fromKc c = c
