-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · LIBRARY — DIVISIBILITY, GAP B's MISSING PREDICATE.
--
-- ⚠ WHY GAP B EXISTS AT ALL.  `gcd` is currently a NAME, not a
--   specification: its type `Π PairT (El ⌜Nat⌝)` is equally consistent
--   with the term computing `min`.  Nothing anywhere in the development
--   says what gcd is FOR.  This module supplies the predicate that lets
--   the specification be stated.
--
-- ★ THE ENCODING, and it needs nothing new from the kernel:
--
--       d ∣ n   :=   Σ k : Nat.  n ≡ d * k
--
--   `Σ'` and `Id` are both present, so this is a definition rather than a
--   kernel extension.  `…LibMul` supplies the `*`, which did not exist
--   before gap B needed it.
--
-- ⚠⚠ THE ORIENTATION IS `n ≡ k * d`, NOT `n ≡ d * k`, AND IT IS FORCED.
--   `mulTm` recurses on its FIRST argument, so `k * d` COMPUTES when the
--   WITNESS is a numeral while `d` stays a variable — which is exactly the
--   direction the base cases need:
--
--     `d ∣ 0`  takes k := 0 and `mulTm nzero d ⟶* nzero`     — definitional
--     `d ∣ d`  takes k := 1 and reduces to `plus d 0`, closed by `⊢plus0`
--
--   Written `d * k` both would be STUCK at the variable `d` and each would
--   need its own induction.  Same predicate, and one choice is free where
--   the other is two proofs.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_; _<ˢ?_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; single; wk-single; ⌊_⌋ )
module DirectedHoTT.Lib.Dvd (𝒮 : Defs) (n : ℕ) where
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; Σ'; Nat; var; pair; fst; snd; subTy; nzero; nsuc; U; El; Id; ⌜Σ⌝; ⌜Id⌝; ⌜Nat⌝
        ; Sub; Ren; subTm; renTm; renTy; extS; extR )
open import DirectedHoTT.Prelude using ( _≡_; sym; trans; cong; cong₂ )
open import DirectedHoTT.Lib.Strong 𝒮 n using ( natAsEl; elAsNat )
open import DirectedHoTT.Spec.Typing 𝒮 n
  using ( ⊢⌜Σ⌝; ⊢⌜Id⌝; ⊢⌜Nat⌝; _⊢_∷_; _⊢ty_; ⊢var; ⊢pair; ⊢fst; ⊢snd; ⊢nzero
        ; ty-Nat; ty-Σ; _⟶*_; El-⌜Σ⌝; El-⌜Nat⌝; El-⌜Id⌝; ξ-Σˡ; ξ-Σʳ )
open import DirectedHoTT.Metatheory.RedCong 𝒮
  using ( _⟶ᵀ*_; stepᵀ; doneᵀ; ⟶*-⌜Σ⌝ʳ; ⟶*-⌜Id⌝ˡ; ⟶*-⌜Id⌝ʳ; ⟶*-ren )
open import DirectedHoTT.Metatheory.TySub 𝒮 n using ( ⊢wk; ⊢-cast )
open import DirectedHoTT.Lib.Wk 𝒮 n using ( w; sub-w; ren-w )
open import DirectedHoTT.Lib.Nat 𝒮 n using ( plusTm; ⊢plus )
open import DirectedHoTT.Lib.Mul 𝒮 n using ( mulTm; ⊢mul; mulTm-sub; mulTm-ren; mulTm-red )
open import DirectedHoTT.Lib.ArithComm 𝒮 n using ( IdN; ⊢tyIdN )

------------------------------------------------------------------------
-- ★ THE PREDICATE.
------------------------------------------------------------------------

dvdT₀ : {Γ : Cx} → RTm Γ → RTm Γ → RTy Γ
dvdT₀ d n = Σ' Nat (IdN (w n) (mulTm (var vz) (w d)))

⊢dvdT₀ : {Γ : Ctx} {d n : RTm ⌊ Γ ⌋} →
        Γ ⊢ d ∷ Nat → Γ ⊢ n ∷ Nat → Γ ⊢ty dvdT₀ d n
⊢dvdT₀ dd dn =
  ty-Σ ty-Nat (⊢tyIdN (⊢wk dn) (⊢mul (⊢var here) (⊢wk dd)))

------------------------------------------------------------------------
-- ★★ INTRO AND ELIM.  One peel each, and it is the same peel: the Σ's
--   body instantiated at the witness.
------------------------------------------------------------------------

dvd-at : {Γ : Cx} (d n k : RTm Γ) →
         subTy (single k) (IdN (w n) (mulTm (var vz) (w d)))
       ≡ IdN n (mulTm k d)
dvd-at d n k =
  cong₂ IdN (wk-single {v = k} n)
            (trans (mulTm-sub {σ = single k} (var vz) (w d))
                   (cong (mulTm k) (wk-single {v = k} d)))

dvd-intro₀ : {Γ : Ctx} {d n k p : RTm ⌊ Γ ⌋} →
            Γ ⊢ d ∷ Nat → Γ ⊢ n ∷ Nat → Γ ⊢ k ∷ Nat →
            Γ ⊢ p ∷ IdN n (mulTm k d) →
            Γ ⊢ pair k p ∷ dvdT₀ d n
dvd-intro₀ {d = d} {n = n} {k = k} dd dn dk dp =
  ⊢pair (⊢tyIdN (⊢wk dn) (⊢mul (⊢var here) (⊢wk dd)))
        dk
        (⊢-cast (sym (dvd-at d n k)) dp)

-- the witness, and the equation it witnesses
dvd-wit₀ : {Γ : Ctx} {d n h : RTm ⌊ Γ ⌋} → Γ ⊢ h ∷ dvdT₀ d n → Γ ⊢ fst h ∷ Nat
dvd-wit₀ dh = ⊢fst dh

dvd-eq₀ : {Γ : Ctx} {d n h : RTm ⌊ Γ ⌋} → Γ ⊢ h ∷ dvdT₀ d n →
         Γ ⊢ snd h ∷ IdN n (mulTm (fst h) d)
dvd-eq₀ {d = d} {n = n} {h = h} dh = ⊢-cast (dvd-at d n (fst h)) (⊢snd dh)

------------------------------------------------------------------------
-- ★★★★★ …AND THE PREDICATE IS CODE-EXPRESSIBLE.  THIS IS THE GATE ON
--   GAP B's LAYER 2, AND IT IS OPEN.
--
-- ⚠ WHY IT WAS IN DOUBT.  `⊢jsub` transports a CODE FAMILY, so any
--   induction principle over `amrec` must take a motive in `U`, not an
--   arbitrary `RTy`.  That constraint is what stopped `amrec-unfold-Id`
--   from being a plain unfold and forced certificate irrelevance instead
--   (recorded in `…LibAmrec`'s header).  A general `amrec-ind` inherits
--   it — so a predicate that CANNOT be written as a code is unreachable
--   by that route no matter how the combinator is shaped.
--
-- ★ `dvdT` can: `Σ'` and `Id` both have codes (`⌜Σ⌝`, `⌜Id⌝`) with typing
--   AND decoding rules, and `Nat` has `⌜Nat⌝`.  So the divisibility
--   specification is expressible in `U`, and gap B's layer 2 is not
--   blocked at the STATEMENT — only at the missing combinator.
------------------------------------------------------------------------

dvdCode₀ : {Γ : Cx} → RTm Γ → RTm Γ → RTm Γ
dvdCode₀ d n = ⌜Σ⌝ ⌜Nat⌝ (⌜Id⌝ ⌜Nat⌝ (w n) (mulTm (var vz) (w d)))

⊢dvdCode₀ : {Γ : Ctx} {d n : RTm ⌊ Γ ⌋} →
           Γ ⊢ d ∷ Nat → Γ ⊢ n ∷ Nat → Γ ⊢ dvdCode₀ d n ∷ U
⊢dvdCode₀ dd dn =
  ⊢⌜Σ⌝ ⊢⌜Nat⌝
    (⊢⌜Id⌝ ⊢⌜Nat⌝
       (natAsEl (⊢wk dn))
       (natAsEl (⊢mul (elAsNat (⊢var here)) (⊢wk dd))))

------------------------------------------------------------------------
-- ★★★★★★ THE LAWS — naturality, reduction, decode.  Gathered here
--   2026-12-02 from `Lib/Max` (`dvdT-sub`/`-ren`) and `Lib/DvdArith`
--   (`dvdCode-sub`/`-ren`/`-red`/`-redN`, `El-dvd`): they are the only
--   lemmas that open the body, so they live with it.  `mulTm` commutes with
--   neither `subTm` nor `renTm` definitionally, so none of them is free.
------------------------------------------------------------------------

dvdT₀-sub : {Γ Γ' : Cx} {σ : Sub Γ Γ'} (d n : RTm Γ) →
            subTy σ (dvdT₀ d n) ≡ dvdT₀ (subTm σ d) (subTm σ n)
dvdT₀-sub {σ = σ} d n =
  cong₂ (λ u v → Σ' Nat (IdN u v))
        (sub-w {σ = σ} n)
        (trans (mulTm-sub {σ = extS σ} (var vz) (w d))
               (cong (mulTm (var vz)) (sub-w {σ = σ} d)))

dvdT₀-ren : {Γ Γ' : Cx} {ρ : Ren Γ Γ'} (d n : RTm Γ) →
            renTy ρ (dvdT₀ d n) ≡ dvdT₀ (renTm ρ d) (renTm ρ n)
dvdT₀-ren {ρ = ρ} d n =
  cong₂ (λ u v → Σ' Nat (IdN u v))
        (ren-w {ρ = ρ} n)
        (trans (mulTm-ren {ρ = extR ρ} (var vz) (w d))
               (cong (mulTm (var vz)) (ren-w {ρ = ρ} d)))

dvdCode₀-sub : {Γ Γ' : Cx} {σ : Sub Γ Γ'} (d n : RTm Γ) →
               subTm σ (dvdCode₀ d n) ≡ dvdCode₀ (subTm σ d) (subTm σ n)
dvdCode₀-sub {σ = σ} d n =
  cong₂ (λ u v → ⌜Σ⌝ ⌜Nat⌝ (⌜Id⌝ ⌜Nat⌝ u v))
        (sub-w {σ = σ} n)
        (trans (mulTm-sub {σ = extS σ} (var vz) (w d))
               (cong (mulTm (var vz)) (sub-w {σ = σ} d)))

dvdCode₀-ren : {Γ Γ' : Cx} {ρ : Ren Γ Γ'} (d n : RTm Γ) →
               renTm ρ (dvdCode₀ d n) ≡ dvdCode₀ (renTm ρ d) (renTm ρ n)
dvdCode₀-ren {ρ = ρ} d n =
  cong₂ (λ u v → ⌜Σ⌝ ⌜Nat⌝ (⌜Id⌝ ⌜Nat⌝ u v))
        (ren-w {ρ = ρ} n)
        (trans (mulTm-ren {ρ = extR ρ} (var vz) (w d))
               (cong (mulTm (var vz)) (ren-w {ρ = ρ} d)))

dvdCode₀-red : {Γ : Cx} {d d' : RTm Γ} (n : RTm Γ) →
               d ⟶* d' → dvdCode₀ d n ⟶* dvdCode₀ d' n
dvdCode₀-red n r = ⟶*-⌜Σ⌝ʳ (⟶*-⌜Id⌝ʳ (mulTm-red (var vz) (⟶*-ren vs r)))

dvdCode₀-redN : {Γ : Cx} {n n' : RTm Γ} (d : RTm Γ) →
                n ⟶* n' → dvdCode₀ d n ⟶* dvdCode₀ d n'
dvdCode₀-redN d r = ⟶*-⌜Σ⌝ʳ (⟶*-⌜Id⌝ˡ (⟶*-ren vs r))

El-dvd₀ : {Γ : Cx} (d n : RTm Γ) → El (dvdCode₀ d n) ⟶ᵀ* dvdT₀ d n
El-dvd₀ d n =
  stepᵀ (El-⌜Σ⌝ _ _)
    (stepᵀ (ξ-Σˡ El-⌜Nat⌝)
      (stepᵀ (ξ-Σʳ (El-⌜Id⌝ _ _ _)) doneᵀ))

------------------------------------------------------------------------
-- ★★★★★★★ THE SEALED INTERFACE — what other modules import.
--
-- ⚠ `dvdT`/`dvdCode` are OPAQUE aliases of the definitions `dvdT₀`/
--   `dvdCode₀` (2026-12-02; the pattern and its measurement: `Lib/Max`,
--   MASTER-DT-ABSTRACTIONS §4a).  A transparent `dvdT` made `Gcd/MaxSpec`
--   solve `?v` in `dvdT e ?v = dvdT e (app gcd x)` by reducing both sides,
--   picking `?v` up unfolded (the whole gcd term): 45 s vs 8.8 s pinned.
--   Opaque, it is a rigid head and `?v := app gcd x` directly.
------------------------------------------------------------------------

opaque
  dvdT : {Γ : Cx} → RTm Γ → RTm Γ → RTy Γ
  dvdT = dvdT₀

  dvdCode : {Γ : Cx} → RTm Γ → RTm Γ → RTm Γ
  dvdCode = dvdCode₀

  ⊢dvdT : {Γ : Ctx} {d n : RTm ⌊ Γ ⌋} →
          Γ ⊢ d ∷ Nat → Γ ⊢ n ∷ Nat → Γ ⊢ty dvdT d n
  ⊢dvdT = ⊢dvdT₀

  dvd-intro : {Γ : Ctx} {d n k p : RTm ⌊ Γ ⌋} →
              Γ ⊢ d ∷ Nat → Γ ⊢ n ∷ Nat → Γ ⊢ k ∷ Nat →
              Γ ⊢ p ∷ IdN n (mulTm k d) →
              Γ ⊢ pair k p ∷ dvdT d n
  dvd-intro = dvd-intro₀

  dvd-wit : {Γ : Ctx} {d n h : RTm ⌊ Γ ⌋} → Γ ⊢ h ∷ dvdT d n → Γ ⊢ fst h ∷ Nat
  dvd-wit = dvd-wit₀

  dvd-eq : {Γ : Ctx} {d n h : RTm ⌊ Γ ⌋} → Γ ⊢ h ∷ dvdT d n →
           Γ ⊢ snd h ∷ IdN n (mulTm (fst h) d)
  dvd-eq = dvd-eq₀

  ⊢dvdCode : {Γ : Ctx} {d n : RTm ⌊ Γ ⌋} →
             Γ ⊢ d ∷ Nat → Γ ⊢ n ∷ Nat → Γ ⊢ dvdCode d n ∷ U
  ⊢dvdCode = ⊢dvdCode₀

  dvdT-sub : {Γ Γ' : Cx} {σ : Sub Γ Γ'} (d n : RTm Γ) →
              subTy σ (dvdT d n) ≡ dvdT (subTm σ d) (subTm σ n)
  dvdT-sub = dvdT₀-sub

  dvdT-ren : {Γ Γ' : Cx} {ρ : Ren Γ Γ'} (d n : RTm Γ) →
              renTy ρ (dvdT d n) ≡ dvdT (renTm ρ d) (renTm ρ n)
  dvdT-ren = dvdT₀-ren

  dvdCode-sub : {Γ Γ' : Cx} {σ : Sub Γ Γ'} (d n : RTm Γ) →
                 subTm σ (dvdCode d n) ≡ dvdCode (subTm σ d) (subTm σ n)
  dvdCode-sub = dvdCode₀-sub

  dvdCode-ren : {Γ Γ' : Cx} {ρ : Ren Γ Γ'} (d n : RTm Γ) →
                 renTm ρ (dvdCode d n) ≡ dvdCode (renTm ρ d) (renTm ρ n)
  dvdCode-ren = dvdCode₀-ren

  dvdCode-red : {Γ : Cx} {d d' : RTm Γ} (n : RTm Γ) →
                 d ⟶* d' → dvdCode d n ⟶* dvdCode d' n
  dvdCode-red = dvdCode₀-red

  dvdCode-redN : {Γ : Cx} {n n' : RTm Γ} (d : RTm Γ) →
                  n ⟶* n' → dvdCode d n ⟶* dvdCode d n'
  dvdCode-redN = dvdCode₀-redN

  El-dvd : {Γ : Cx} (d n : RTm Γ) → El (dvdCode d n) ⟶ᵀ* dvdT d n
  El-dvd = El-dvd₀
