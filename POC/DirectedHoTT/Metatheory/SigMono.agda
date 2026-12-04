-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- ⚠ GENERATED (PLAN-REF): one clause per typing rule.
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

mutual
  mono    : ∀ {Γ t T} → A._⊢_∷_ Γ t T → B._⊢_∷_ Γ t T
  monoTy  : ∀ {Γ T} → A._⊢ty_ Γ T → B._⊢ty_ Γ T
  monoCtx : ∀ {Γ} → A.⊢ctx_ Γ → B.⊢ctx_ Γ
  mono (A.⊢varᵛ x0) = B.⊢var x0
  mono (A.⊢lamᵛ x0 x1) = B.⊢lam (monoTy x0) (mono x1)
  mono (A.⊢appᵛ x0 x1) = B.⊢app (mono x0) (mono x1)
  mono (A.⊢pairᵛ x0 x1 x2) = B.⊢pair (monoTy x0) (mono x1) (mono x2)
  mono (A.⊢absurdᵛ x0 x1) = B.⊢absurd (mono x0) (mono x1)
  mono (A.⊢ordtrᵛ x0 x1 x2 x3 x4) = B.⊢ordtr (mono x0) (mono x1) (mono x2) (mono x3) (mono x4)
  mono (A.⊢fstᵛ x0) = B.⊢fst (mono x0)
  mono (A.⊢sndᵛ x0) = B.⊢snd (mono x0)
  mono A.⊢⌜base⌝ᵛ = B.⊢⌜base⌝
  mono (A.⊢⌜Π⌝ᵛ x0 x1) = B.⊢⌜Π⌝ (mono x0) (mono x1)
  mono (A.⊢⌜Σ⌝ᵛ x0 x1) = B.⊢⌜Σ⌝ (mono x0) (mono x1)
  mono (A.⊢⌜Hom⌝ᵛ x0 x1 x2) = B.⊢⌜Hom⌝ (mono x0) (mono x1) (mono x2)
  mono (A.⊢hreflᵛ x0 x1) = B.⊢hrefl (mono x0) (mono x1)
  mono (A.⊢trUᵛ x0 x1 x2 x3) = B.⊢trU (mono x0) (mono x1) (mono x2) (mono x3)
  mono (A.⊢trᵛ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) = B.⊢tr (mono x0) (mono x1) (mono x2) x3 x4 x5 (mono x6) (mono x7) (mono x8) (mono x9)
  mono (A.⊢apᵛ x0 x1 x2 x3 x4 x5 x6) = B.⊢ap (mono x0) x1 (mono x2) (mono x3) (mono x4) (mono x5) (mono x6)
  mono (A.⊢⌜Id⌝ᵛ x0 x1 x2) = B.⊢⌜Id⌝ (mono x0) (mono x1) (mono x2)
  mono A.⊢⌜Nat⌝ᵛ = B.⊢⌜Nat⌝
  mono (A.⊢⌜IMu⌝ᵛ x0 x1 x2) = B.⊢⌜IMu⌝ (mono x0) (mono x1) (mono x2)
  mono (A.⊢⌜Fin⌝ᵛ x0) = B.⊢⌜Fin⌝ (mono x0)
  mono A.⊢⌜Unit⌝ᵛ = B.⊢⌜Unit⌝
  mono (A.⊢idreflᵛ x0 x1) = B.⊢idrefl (mono x0) (mono x1)
  mono (A.⊢jsubᵛ x0 x1 x2 x3 x4) = B.⊢jsub (mono x0) (mono x1) (mono x2) (mono x3) (mono x4)
  mono A.⊢unitᵛ = B.⊢unit
  mono A.⊢nzeroᵛ = B.⊢nzero
  mono (A.⊢nsucᵛ x0) = B.⊢nsuc (mono x0)
  mono (A.⊢natrecᵛ x0 x1 x2 x3) = B.⊢natrec (monoTy x0) (mono x1) (mono x2) (mono x3)
  mono (A.⊢dιᵛ x0) = B.⊢dι (mono x0)
  mono (A.⊢dσᵛ x0 x1 x2) = B.⊢dσ (mono x0) (mono x1) (mono x2)
  mono (A.⊢dρᵛ x0 x1 x2) = B.⊢dρ (mono x0) (mono x1) (mono x2)
  mono (A.⊢dpayᵛ x0 x1 x2) = B.⊢dpay (mono x0) (mono x1) (mono x2)
  mono (A.⊢conᵛ x0 x1 x2 x3) = B.⊢con (mono x0) (mono x1) (mono x2) (mono x3)
  mono (A.⊢dihᵛ x0 x1 x2 x3 x4 x5) = B.⊢dih (mono x0) (mono x1) (monoTy x2) (mono x3) (mono x4) (mono x5)
  mono (A.⊢ielimᵛ x0 x1 x2 x3 x4 x5) = B.⊢ielim (mono x0) (mono x1) (monoTy x2) (mono x3) (mono x4) (mono x5)
  mono (A.⊢fzeroᵛ x0) = B.⊢fzero (mono x0)
  mono (A.⊢fsucᵛ x0) = B.⊢fsuc (mono x0)
  mono (A.⊢fcaseᵛ x0 x1 x2 x3) = B.⊢fcase (monoTy x0) (mono x1) (mono x2) (mono x3)
  mono (A.⊢fcase0ᵛ x0 x1) = B.⊢fcase0 (monoTy x0) (mono x1)
  mono (A.⊢psplitᵛ x0 x1 x2 x3 x4) = B.⊢psplit (monoTy x0) (monoTy x1) (monoTy x2) (mono x3) (mono x4)
  mono (A.⊢refᵛ x0) = B.⊢ref (inc x0)
  mono (A.⊢convᵛ x0 x1) = B.⊢conv (mono x0) x1
  monoTy A.ty-baseᵛ = B.ty-base
  monoTy A.ty-Uᵛ = B.ty-U
  monoTy (A.ty-Πᵛ x0 x1) = B.ty-Π (monoTy x0) (monoTy x1)
  monoTy (A.ty-Σᵛ x0 x1) = B.ty-Σ (monoTy x0) (monoTy x1)
  monoTy (A.ty-Elᵛ x0) = B.ty-El (mono x0)
  monoTy (A.ty-Idᵛ x0 x1 x2) = B.ty-Id (monoTy x0) (mono x1) (mono x2)
  monoTy A.ty-Unitᵛ = B.ty-Unit
  monoTy A.ty-Natᵛ = B.ty-Nat
  monoTy (A.ty-IMuᵛ x0 x1 x2) = B.ty-IMu (mono x0) (mono x1) (mono x2)
  monoTy (A.ty-Descᵛ x0) = B.ty-Desc (mono x0)
  monoTy (A.ty-DIhᵛ x0 x1 x2 x3 x4) = B.ty-DIh (mono x0) (mono x1) (monoTy x2) (mono x3) (mono x4)
  monoTy (A.ty-Finᵛ x0) = B.ty-Fin (mono x0)
  monoTy (A.ty-Homᵛ x0 x1 x2) = B.ty-Hom (monoTy x0) (mono x1) (mono x2)
  monoCtx A.c-◇ = B.c-◇
  monoCtx (A.c-▹ x0 x1) = B.c-▹ (monoCtx x0) (monoTy x1)
