-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- ★ S10 C: ONE traversal (`Spec/Rule`'s `JMap`), not one clause per rule.
--
-- OCP-0009 · dHoTT — ★ DERIVATIONS MOVE TO A LARGER NAME BOUND.
--
-- The typing judgement is parameterised by the number of signature names
-- a derivation may use (`Spec/Typing`'s `n`; `⊢ref : d <ˢ n → …`).  Any
-- inclusion of name sets carries a derivation over, unchanged except at
-- `⊢ref`: the definition-context counterpart of renaming.  An entry is
-- typed at its prefix (n = d) and used at the full signature through this.
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_ )
module DirectedHoTT.Metatheory.SigMono (𝒮 : Defs) (m m' : ℕ)
  (inc : ∀ {d} → d <ˢ m → d <ˢ m') where
import DirectedHoTT.Spec.Typing 𝒮 m as A
import DirectedHoTT.Spec.Typing 𝒮 m' as B

open import DirectedHoTT.Spec.Rules using ( RIx; rules; module JMap )
open import DirectedHoTT.Spec.Reduction 𝒮 using ( _≅ᴷ_ )

-- the one rule that reads the bound: a name below `m` is below `m'`
prim : ∀ {G s t C} → A.Prim G s t C → B.Prim G s t C
prim (A.pref {d = d} lt eq) = B.pref {d = d} (inc {d} lt) eq

open JMap _≅ᴷ_ _≅ᴷ_ (λ c → c) RIx rules A.Prim B.Prim prim using ( jmap )

mono    : ∀ {Γ s t T} → A._⊢_∷_ Γ {s} t T → B._⊢_∷_ Γ {s} t T
mono = jmap

monoTy  : ∀ {Γ T} → A._⊢ty_ Γ T → B._⊢ty_ Γ T
monoTy = jmap

monoCtx : ∀ {Γ} → A.⊢ctx_ Γ → B.⊢ctx_ Γ
monoCtx A.c-◇         = B.c-◇
monoCtx (A.c-▹ x0 x1) = B.c-▹ (monoCtx x0) (monoTy x1)
