-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — gcd's THREE NESTED `natrec`s, ONCE.
--
-- ★ gcd's body is three nested `natrec`s, and every proof ABOUT it
--   (`StepExt`: two IHs give equal results; `IndG`: a motive holds of the
--   result) splits along them.  The splitting — the three split motives,
--   their contexts, split 3's `natrec`, split 2, the induction, and the
--   two boundary conversions between them — is the SAME for every such
--   proof.  It lives here, once, parameterised over the SPLIT-MOTIVE
--   FORMER `Mot μx f u₁ u₂`: "the property at a sub-call whose measure is
--   `μx`, whose recursor is `f`, at arguments `u₁`/`u₂`".
--
--   A customer supplies (`Customer`): `Mot`'s typing, substitution law and
--   reduction congruence; the four leaves; and split 3's motive with the
--   map `close₃` back to `Mot`.  It gets back `ind`.
--
-- ⚠ WHY SPLIT 3's MOTIVE IS THE CUSTOMER'S.  `IndG`'s split-3 motive is
--   `Π (IdN μAB v) (Mot …)` — the `natrec` branches carry no scrutinee
--   evidence, and its `le`/`gt` leaves need it (`natrec-branch-has-no-
--   scrutinee-evidence`).  `StepExt`'s is `Mot` itself.  Forcing the
--   premise on both would add a binder above `StepExt`'s two DEEP leaves
--   (context depth 10, ~1.7× per slot: `agda-cost-is-context-depth`).
--   So the customer states it, and `close₃` maps split 3's result to the
--   `Mot` form split 2 needs: `app … reflN` for `IndG`, one `Mot-sub`
--   cast for `StepExt`.
--
-- ⚠ THE TWO BOUNDARY CONVERSIONS ARE WRITTEN INLINE, AT THE `⊢conv`
--   ARGUMENT, WITH NO CONTEXT PINNED.  As lemmas over `{Γ : Cx}` their
--   endpoints were elaborated at `Γ ∙ ∙ ∙ ∙ ∙` while the splits carry
--   `⌊ Θ₃ˢ Γ ⌋`: convertible, not syntactically equal, so Agda unfolded
--   the gcd recursors on both sides (`context-form-mismatch-opaque`) — it
--   OOM-killed both customers before they were merged here (2026-12-01/02).
--   NOT in a `where` either: a where-definition is checked BEFORE the body
--   and lifted over `Γ`, so its forms cannot flow from the goal.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; nrs; single; wk-single; ⌊_⌋ )
module DirectedHoTT.Examples.Gcd.Splits where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong₂; subst )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; Nat; var; fst; snd; nzero; nsuc; natrec; subTm; subTy; Sub )
open Lib0.Spec-Typing
  using ( _⊢_∷_; _⊢ty_; ⊢var; ⊢fst; ⊢snd; ⊢nsuc; ⊢conv; _≅ᵀ_; csymᵀ; ctrnᵀ; _⟶*_ )
open Lib0.Metatheory-RedCong using ( red→≅ᵀ; doneᵀ )
open Lib0.Lib-Wk using ( cong₄; w²-single )
open Lib0.Lib-Pair using ( PairT )
open Lib0.Lib-Nat using ( plusTm; ⊢plus )
open Lib0.Lib-Monus using ( monusTm; ⊢monus )
open Lib0.Lib-Amrec using ( Prv; prv; prvOk; prv-cast )
open Lib0.Lib-Natrec using ( ⊢natrec-var; prvNatrec )
open import DirectedHoTT.Examples.Gcd.Step
  using ( msr; gcdBody; gcdG
        ; G1; ⊢G1; G1z; ⊢G1z; gcdInn1; ⊢gcdInn1
        ; G2; ⊢G2; G2z; ⊢G2z; gcdInn2; ⊢gcdInn2 )
open import DirectedHoTT.Examples.Gcd.StepExt
  using ( μ₁; f₁; μ₂; f₂; f₃; probe₁-s; probe₂-s )

-- a propositional equality of types, as a conversion
eq→≅ᵀ : {Γ : Cx} {T T' : RTy Γ} → T ≡ T' → T ≅ᵀ T'
eq→≅ᵀ refl = red→≅ᵀ doneᵀ

module Shape (Mot : {Γ : Cx} (μx f u₁ u₂ : RTm Γ) → RTy Γ) where

  ------------------------------------------------------------------------
  -- ★ THE SPLIT MOTIVES AND CONTEXTS — determined by `Mot` alone.
  ------------------------------------------------------------------------

  M₁ˢ : {Γ : Cx} → RTy (Γ ∙ ∙)
  M₁ˢ = Mot μ₁ f₁ (fst (var (vs vz))) (var vz)

  Θ₂ˢ : Ctx → Ctx
  Θ₂ˢ Γ = ((Γ ▹ PairT) ▹ Nat) ▹ M₁ˢ

  M₂ˢ : {Γ : Cx} → RTy (Γ ∙ ∙ ∙ ∙)
  M₂ˢ = Mot μ₂ f₂ (var vz) (nsuc (var (vs (vs vz))))

  Θ₃ˢ : Ctx → Ctx
  Θ₃ˢ Γ = (Θ₂ˢ Γ ▹ Nat) ▹ M₂ˢ

  -- split 3's arguments and its scrutinee
  uA₃ uB₃ μAB : {Γ : Cx} → RTm (Γ ∙ ∙ ∙ ∙ ∙)
  uA₃ = nsuc (var (vs vz))
  uB₃ = nsuc (var (vs (vs (vs vz))))
  μAB = monusTm uA₃ uB₃

  ------------------------------------------------------------------------
  -- ★ WHAT A CUSTOMER SUPPLIES.
  ------------------------------------------------------------------------

  record Customer : Set₁ where
    field
      ⊢Mot    : {Γ : Ctx} {μx f u₁ u₂ : RTm ⌊ Γ ⌋} →
                Γ ⊢ μx ∷ Nat → Γ ⊢ f ∷ gcdG μx →
                Γ ⊢ u₁ ∷ Nat → Γ ⊢ u₂ ∷ Nat → Γ ⊢ty Mot μx f u₁ u₂
      Mot-sub : {Γ Γ' : Cx} {σ : Sub Γ Γ'} (μ f u₁ u₂ : RTm Γ) →
                subTy σ (Mot μ f u₁ u₂)
              ≡ Mot (subTm σ μ) (subTm σ f) (subTm σ u₁) (subTm σ u₂)
      Mot-red : {Γ : Cx} {μ u₁ u₂ f g : RTm Γ} → f ⟶* g →
                Mot μ f u₁ u₂ ≅ᵀ Mot μ g u₁ u₂

      -- split 3's motive (see the header) and its way back to `Mot`
      M₃      : {Γ : Cx} → RTy (Γ ∙ ∙ ∙ ∙ ∙ ∙)
      ⊢M₃     : {Γ : Ctx} → (Θ₃ˢ Γ ▹ Nat) ⊢ty M₃
      close₃  : {Γ : Ctx} → Prv (Θ₃ˢ Γ) (subTy (single μAB) M₃) →
                Prv (Θ₃ˢ Γ) (Mot (plusTm uA₃ uB₃) (subTm (single μAB) f₃) uA₃ uB₃)

      -- ★★ THE FOUR LEAVES — the only place a customer does mathematics.
      leaf₁z  : {Γ : Ctx} →
                Prv (Γ ▹ PairT)
                    (Mot (plusTm (fst (var vz)) nzero)
                         (natrec G1z gcdInn1 nzero) (fst (var vz)) nzero)
      leaf₂z  : {Γ : Ctx} → Prv (Θ₂ˢ Γ) (subTy (single nzero) M₂ˢ)
      leaf₃z  : {Γ : Ctx} → Prv (Θ₃ˢ Γ) (subTy (single nzero) M₃)
      leaf₃s  : {Γ : Ctx} → Prv ((Θ₃ˢ Γ ▹ Nat) ▹ M₃) (subTy nrs M₃)

  ------------------------------------------------------------------------
  -- ★★ THE ASSEMBLY.
  ------------------------------------------------------------------------

  module Assemble (C : Customer) where
    open Customer C

    -- ⚠ EVERY implicit of `⊢Mot` and `⊢natrec-var` PINNED: they occur only
    --   under `w`/`renTm`/`subTy`, FUNCTIONS on the generic syntax, and
    --   solving them computed the renamings through `f₁`/`f₂` on both sides
    --   (`IndG`: a cut through these two OOM-killed; 0.9 GB pinned).
    ⊢M₁ : {Γ : Ctx} → ((Γ ▹ PairT) ▹ Nat) ⊢ty M₁ˢ
    ⊢M₁ = ⊢Mot {μx = μ₁} {f = f₁} {u₁ = fst (var (vs vz))} {u₂ = var vz}
               (⊢plus (⊢fst (⊢var (there here))) (⊢var here))
               (⊢natrec-var {M = G1} {z = G1z} {s = gcdInn1} ⊢G1 ⊢G1z ⊢gcdInn1)
               (⊢fst (⊢var (there here))) (⊢var here)

    ⊢M₂ : {Γ : Ctx} → (Θ₂ˢ Γ ▹ Nat) ⊢ty M₂ˢ
    ⊢M₂ = ⊢Mot {μx = μ₂} {f = f₂} {u₁ = var vz} {u₂ = nsuc (var (vs (vs vz)))}
               (⊢plus (⊢var here) (⊢nsuc (⊢var (there (there here)))))
               (⊢natrec-var {M = G2} {z = G2z} {s = gcdInn2} ⊢G2 ⊢G2z ⊢gcdInn2)
               (⊢var here) (⊢nsuc (⊢var (there (there here))))

    -- ⚠ `prvNatrec`'s `M`/`n` PINNED at all three splits: they occur only
    --   under `subTy (single n) M`, a FUNCTION on the generic syntax.
    split3 : {Γ : Ctx} → Prv (Θ₃ˢ Γ) (subTy (single μAB) M₃)
    split3 = prvNatrec {M = M₃} {n = μAB} ⊢M₃ leaf₃z leaf₃s
                       (⊢monus (⊢nsuc (⊢var (there here)))
                               (⊢nsuc (⊢var (there (there (there here))))))

    -- ⚠ the boundary conversion INLINE (header).  `probe₂-s` ends at
    --   `single (monusTm …)`, the goal at `single μAB`: equal only after
    --   `μAB` unfolds, so it is retargeted by a `refl` on the SMALL term.
    --   `Mot-red`'s `μ`/`u₁`/`u₂` PINNED to `Mot-sub`'s right-hand side.
    split2 : {Γ : Ctx} →
             Prv (Θ₂ˢ Γ) (subTy (single (fst (var (vs (vs vz))))) M₂ˢ)
    split2 =
      prvNatrec {M = M₂ˢ} {n = fst (var (vs (vs vz)))} ⊢M₂ leaf₂z
        (prv _ (⊢conv (prvOk (close₃ split3))
          (csymᵀ (ctrnᵀ (eq→≅ᵀ (Mot-sub {σ = nrs} μ₂ f₂ (var vz) (nsuc (var (vs (vs vz))))))
                        (Mot-red {μ = subTm nrs μ₂} {u₁ = subTm nrs (var vz)}
                                 {u₂ = subTm nrs (nsuc (var (vs (vs vz))))}
                                 (subst (λ x → subTm nrs f₂ ⟶* subTm (single x) f₃)
                                        {x = monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))}
                                        {y = μAB} refl probe₂-s))))))
        (⊢fst (⊢var (there (there here))))

    -- ★ THE INDUCTION.  `⊢natrec` lands at `subTy (single (snd (var vz))) M₁ˢ`;
    --   `Mot-sub` bridges it (and `leaf₁z`, stated SUBSTITUTED) to the
    --   `Mot` form.
    ind : {Γ : Ctx} →
          Prv (Γ ▹ PairT) (Mot msr gcdBody (fst (var vz)) (snd (var vz)))
    ind =
      prv-cast peel
        (prvNatrec {M = M₁ˢ} {n = snd (var vz)} ⊢M₁
                   (prv-cast (sym peelz) leaf₁z)
                   (prv _ (⊢conv (prvOk split2)
                     (csymᵀ (ctrnᵀ (eq→≅ᵀ (Mot-sub {σ = nrs} μ₁ f₁ (fst (var (vs vz))) (var vz)))
                       (ctrnᵀ (Mot-red {μ = subTm nrs μ₁} {u₁ = subTm nrs (fst (var (vs vz)))}
                                       {u₂ = subTm nrs (var vz)} probe₁-s)
                              (eq→≅ᵀ (sym (Mot-sub {σ = single (fst (var (vs (vs vz))))}
                                             μ₂ f₂ (var vz) (nsuc (var (vs (vs vz))))))))))))
                   (⊢snd (⊢var here)))
      where
        N = snd (var vz)
        peelz = Mot-sub {σ = single nzero} μ₁ f₁ (fst (var (vs vz))) (var vz)
        -- ⚠ `f₁`'s step to `gcdBody` by FUSION, not by `refl`: `refl` made
        --   Agda push `single N` through all of `gcdInn1` under two binders.
        ef : subTm (single N) f₁ ≡ gcdBody
        ef = cong₂ (λ z s → natrec z s (snd (var vz)))
                   (wk-single {v = N} G1z) (w²-single {x = N} gcdInn1)
        peel = trans (Mot-sub {σ = single N} μ₁ f₁ (fst (var (vs vz))) (var vz))
                     (cong₄ Mot refl ef refl refl)
