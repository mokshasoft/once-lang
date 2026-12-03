-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — ★ NO HEAD RULE: refuted ONCE, for every former.
--
-- A contraction `_⊳_` fires only at a head in `hasHead?`.  Every other
-- former is inert at the root: `nohead refl r` refutes `r : node c xs ⊳ v`
-- for a concrete such `c` (one clause per FORMER: `h` absurd at a head with
-- rules, the contraction absurd elsewhere), and `noheadᴺ` makes a node with normal fields
-- normal.
--
-- ★ WHY (SPIKE-GENERIC-SYNTAX S6(d), 2026-12-03).  On the generic syntax an
--   absurd `(⟶head ())` at a concrete head makes Agda unify that head with
--   EVERY contraction's left side, through computed field types, AT EACH
--   SITE.  Here the contractions are refuted once, each against a Bool the
--   concrete head computes.  Measured: NormTy 169 s → 41 s (its 49 stuck
--   clauses); at the other 53 sites (Canonicity, SR/Red, LogicalRelation,
--   RedCong, Injectivity, Fundamental/Semantic) cost-neutral, inside noise
--   (LogicalRelation A/B 199/198 s → 185 s).  Kept there for the one form.
--   NOT for a `var` source (`var` is not a `node`): keep `(⟶head ())`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
module DirectedHoTT.Metatheory.NoHead (𝒮 : Defs) where

open import DirectedHoTT.Prelude using ( _≡_; ⊥ )
open import Agda.Builtin.Bool using ( Bool; true; false )
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Reduction 𝒮

-- the formers some contraction has at its root
hasHead? : ∀ {s} → KCon s → Bool
hasHead? `app    = true
hasHead? `fst    = true
hasHead? `snd    = true
hasHead? `ordtr  = true
hasHead? `tr     = true
hasHead? `hrefl  = true
hasHead? `ap     = true
hasHead? `jsub   = true
hasHead? `natrec = true
hasHead? `ielim  = true
hasHead? `dpay   = true
hasHead? `dih    = true
hasHead? `fcase  = true
hasHead? `psplit = true
hasHead? `ref    = true
hasHead? `El     = true
hasHead? `DIh    = true
hasHead? `Hom    = true
hasHead? _       = false

nohead : ∀ {s Γ} {c : KCon s} {xs : KS.⟦ kfields c ⟧ Γ} {v : KS.Tm s Γ} →
         hasHead? c ≡ false → KS.node c xs ⊳ v → ⊥
nohead {c = `base} _ ()
nohead {c = `U} _ ()
nohead {c = `Π} _ ()
nohead {c = `Σ'} _ ()
nohead {c = `El} () _
nohead {c = `Hom} () _
nohead {c = `Unit} _ ()
nohead {c = `Nat} _ ()
nohead {c = `Id} _ ()
nohead {c = `IMu} _ ()
nohead {c = `Desc} _ ()
nohead {c = `DIh} () _
nohead {c = `Fin} _ ()
nohead {c = `lam} _ ()
nohead {c = `app} () _
nohead {c = `pair} _ ()
nohead {c = `absurd} _ ()
nohead {c = `ordtr} () _
nohead {c = `fst} () _
nohead {c = `snd} () _
nohead {c = `⌜base⌝} _ ()
nohead {c = `⌜Π⌝} _ ()
nohead {c = `⌜Σ⌝} _ ()
nohead {c = `⌜Hom⌝} _ ()
nohead {c = `hrefl} () _
nohead {c = `tr} () _
nohead {c = `ap} () _
nohead {c = `⌜Id⌝} _ ()
nohead {c = `idrefl} _ ()
nohead {c = `jsub} () _
nohead {c = `unit} _ ()
nohead {c = `nzero} _ ()
nohead {c = `nsuc} _ ()
nohead {c = `natrec} () _
nohead {c = `con} _ ()
nohead {c = `ielim} () _
nohead {c = `dι} _ ()
nohead {c = `dσ} _ ()
nohead {c = `dρ} _ ()
nohead {c = `dpay} () _
nohead {c = `dih} () _
nohead {c = `fzero} _ ()
nohead {c = `fsuc} _ ()
nohead {c = `fcase} () _
nohead {c = `fcase0} _ ()
nohead {c = `psplit} () _
nohead {c = `⌜Nat⌝} _ ()
nohead {c = `⌜IMu⌝} _ ()
nohead {c = `⌜Fin⌝} _ ()
nohead {c = `⌜Unit⌝} _ ()
nohead {c = `ref} () _

-- a node with no head rule is normal when its fields are
noheadᴺ : ∀ {s Γ} {c : KCon s} {xs : KS.⟦ kfields c ⟧ Γ} →
          hasHead? c ≡ false → RedK.AllNormal (kfields c) xs → RedK.Normal (KS.node c xs)
noheadᴺ h a = RedK.node-normal (nohead h) a
