-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — GAP B LAYER 2: gcd MEETS THE DIVISIBILITY SPEC.
--
-- ⚠⚠ THE MOTIVE IS A CONJUNCTION, AND THAT IS FORCED, NOT A CHOICE.
--   gcd's `a > b` branch recurses at `(a ∸ b , b)`, so the IH gives
--   `d ∣ (a ∸ b)`; reaching `d ∣ a` needs `a ≡ (a ∸ b) + b` (`monusPlus`)
--   AND the second conjunct `d ∣ b`.  Symmetrically for `d ∣ b` in the
--   `a ≤ b` branch.  ⇒ **neither `gcd ∣ a` nor `gcd ∣ b` is provable
--   alone by this recursion**; they are ONE pass with two projections.
--
-- ★ AND IT IS A CODE.  `amrec-ind`'s motive lives in `U`, because `⊢jsub`
--   transports code families — the same constraint that forced certificate
--   irrelevance in `amrec-unfold-Id`.  `⊢dvdCode` was built to clear it.
--
-- ⇒ this file is step 5 of `GAP-B-LAYER2-PLAN.md`; `IndStep` is step 7.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; single; there; wk-single; ⌊_⌋ )
module DirectedHoTT.Examples.Gcd.Dvd where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Spec.Syntax using ( ∅ᴷ )
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂ )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; Nat; U; El; Σ'; var; fst; snd; ⌜Nat⌝; nzero; nsuc; Π; app; Hom; natrec; subTy; subTm; renTm; renTy; Ren; extR; extS )
open Lib0.Spec-Typing
  using ( _⊢_∷_; _⊢ty_; ⊢var; ⊢fst; ⊢snd; ⊢nzero; ⊢nsuc; ⊢lam; ⊢app; ty-Hom
        ; ty-Nat; ty-Π; ty-El; ⊢⌜Nat⌝; ⊢conv; _≅ᵀ_; csymᵀ; natrec-zero; _⟶*_
        ; step; done; β; ξ-appˡ )
open Lib0.Metatheory-RedCong using ( ⟶*-trans; ⟶*-appˡ; ⟶*-ren )
open Lib0.Metatheory-RedCong using ( red→≅ᵀ; ⟶ᵀ*-Πʳ; ⟶ᵀ*-El )
open Lib0.Lib-Wk using ( w; sub-w; ren-w; sub-w-single )
open Lib0.Lib-Pair using ( PairT; asN; asP )
open Lib0.Lib-DvdArith
  using ( QCode; ⊢QCode; QCode-sub; QCode-ren; QCode-red; QCode-conv
        ; ⊢Q-intro; ⊢Q-fst; ⊢Q-snd
        ; ⊢dvd-zero; ⊢dvd-refl; ⊢dvd-plus; ⊢dvd-cong; ⊢congPL )
open Lib0.Lib-Dvd using ( dvdT )
open Lib0.Lib-Monus using ( monusTm; ⊢monus )
open Lib0.Lib-ArithComm using ( IdN; ⊢symN; ⊢transN )
open Lib0.Lib-MonusPlus using ( monusPlus )
open Lib0.Lib-MonusLe using ( monusLe )
open Lib0.Lib-Amrec using ( Prv; prv; prvOk; wR; renren )
open Lib0.Lib-AmrecInd using ( PAtR; IndPW )
open Lib0.Lib-Natrec using ( Ren⊢-id )
open Lib0.Metatheory-TySub using ( ⊢wk; ⊢-cast; Ren⊢ )
open import DirectedHoTT.Examples.Gcd.Step
  using ( msr; ⊢msr; gcdIH; ⊢gcdIH; gcdG; ⊢gcdG
        ; G1z; gcdInn1; G2z; gcdInn2; G3z; G3s; gcdBody; gcdStp )
open import DirectedHoTT.Examples.Gcd.StepExt
  using ( appGcdIH; gcdIH-w; gcdIH-w²; gcdAt; red-β
        ; μ₁; f₁; μ₂; f₂; μ₃; f₃; Θ₂; Θ₃; probe₁-s; probe₂-s )
open Lib0.Lib-Nat using ( plusTm; ⊢plus )
open Lib0.Lib-Pair using ( ⊢PairT )


------------------------------------------------------------------------
-- ★★★ THE MOTIVE.  Slot [1] is the ARGUMENT (the pair), slot [0] the
--   RESULT (gcd of it) — the order `amrec-ind` fixes.
--
--     P (x , v)  :=  v ∣ fst x  ∧  v ∣ snd x
------------------------------------------------------------------------

gcdP : {Γ : Cx} → RTm ((Γ ∙) ∙)
gcdP = QCode (fst (var (vs vz))) (snd (var (vs vz))) (var vz)

⊢gcdP : {Δ : Ctx} → ((Δ ▹ PairT) ▹ El ⌜Nat⌝) ⊢ gcdP ∷ U
⊢gcdP = ⊢QCode (⊢fst dx) (⊢snd dx) (asN (⊢var here))
  where
    -- ⚠ `PairT = Σ' Nat Nat` is CLOSED, so `renTy vs (renTy vs PairT)`
    --   computes back to `PairT` and this needs no cast.
    dx = ⊢var (there here)

------------------------------------------------------------------------
-- ★★ …AND `PAtR` AT IT.  `amrec-ind` states every premise through `PAtR`;
--   this is the one peel that turns those statements into readable
--   divisibility goals.
--
-- ⚠ THREE REWRITES, NOT ZERO: the ambient renaming, then the argument
--   slot, then the result slot — and each needs `QCode`'s naturality
--   because `dvdCode` contains a `mulTm`, which commutes with neither
--   `subTm` nor `renTm` definitionally.
------------------------------------------------------------------------

-- ⚠ STATED AT `Cx`, NOT `Ctx`.  `PAtR` is `Cx`-indexed, and `⌊_⌋` is not
--   injective — at `Ctx` the target context never solves and every call
--   site leaves an unsolved meta.  (Cost of getting it wrong: one round.)
PAtR-gcd : {Γ Γ' : Cx} (ρ : Ren Γ Γ') (y val : RTm Γ') →
           PAtR ρ gcdP y val ≡ QCode (fst y) (snd y) val
PAtR-gcd ρ y val =
  trans (cong (λ t → subTm (single val) (subTm (extS (single y)) t))
              (QCode-ren {ρ = extR (extR ρ)}
                         (fst (var (vs vz))) (snd (var (vs vz))) (var vz)))
    (trans (cong (subTm (single val))
                 (QCode-sub {σ = extS (single y)}
                            (fst (var (vs vz))) (snd (var (vs vz))) (var vz)))
      (trans (QCode-sub {σ = single val} (fst (w y)) (snd (w y)) (var vz))
             (cong (λ u → QCode (fst u) (snd u) val)
                   (wk-single {v = val} y))))

------------------------------------------------------------------------
-- ★★★★★ THE FOUR LEAVES OF `IndStep`, AS TOP-LEVEL `Def`-BACKED LEMMAS.
--
-- ★ THIS IS THE MATHEMATICAL CONTENT of gap B layer 2; everything left
--   after it is `natrec` plumbing.  Each leaf is stated at an ARBITRARY
--   context with the components as explicit terms — the `⊢strong-base'`
--   pattern, applied before the plumbing rather than after an OOM.
--
-- ⚠ NOTE WHERE THE IH IS AND IS NOT USED.  The two BASE leaves discharge
--   the spec outright; only the two RECURSIVE leaves consume the induction
--   hypothesis — and each consumes BOTH conjuncts.  That is the concrete
--   form of "the motive must be a conjunction".
------------------------------------------------------------------------

-- ★ 1.  b = 0 :  gcd (a , 0) = a.   Need `a ∣ a` and `a ∣ 0`.
gcdLeaf-b0 : {Γ : Ctx} {u : RTm ⌊ Γ ⌋} → Γ ⊢ u ∷ Nat →
             Prv Γ (El (QCode u nzero u))
gcdLeaf-b0 du = prv _ (⊢Q-intro ⊢nzero du (⊢dvd-refl du) (⊢dvd-zero du))

-- ★ 2.  a = 0, b = suc b' :  gcd (0 , b) = b.   `b ∣ 0` and `b ∣ b`.
gcdLeaf-a0 : {Γ : Ctx} {b' : RTm ⌊ Γ ⌋} → Γ ⊢ b' ∷ Nat →
             Prv Γ (El (QCode nzero (nsuc b') (nsuc b')))
gcdLeaf-a0 db =
  prv _ (⊢Q-intro (⊢nsuc db) (⊢nsuc db)
                  (⊢dvd-zero (⊢nsuc db)) (⊢dvd-refl (⊢nsuc db)))

-- ★★ 3.  a ≤ b  (`a ∸ b ≡ 0`) :  recurse at `(a , b ∸ a)`.
--    The IH gives `v ∣ a` and `v ∣ (b ∸ a)`; the first conjunct is
--    immediate, the second is `⊢dvd-plus` then `monusLe`.
gcdLeaf-le : {Γ : Ctx} {a b v h₁ h₂ e : RTm ⌊ Γ ⌋} →
             Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat → Γ ⊢ v ∷ Nat →
             Γ ⊢ e ∷ IdN (monusTm a b) nzero →
             Γ ⊢ h₁ ∷ dvdT v a → Γ ⊢ h₂ ∷ dvdT v (monusTm b a) →
             Prv Γ (El (QCode a b v))
gcdLeaf-le {b = b} {v = v} da db dv de dh1 dh2 =
  prv _ (⊢Q-intro db dv dh1 dvb)
  where
    dsum = ⊢plus (⊢monus db da) da
    dvb  = ⊢dvd-cong dv dsum db
             (⊢symN db dsum (monusLe da db de))
             (⊢dvd-plus dv (⊢monus db da) da dh2 dh1)

-- ★★ 4.  a > b  (`a ∸ b ≡ suc p`) :  recurse at `(a ∸ b , b)`.
--    The IH gives `v ∣ (a ∸ b)` and `v ∣ b`; the SECOND conjunct is
--    immediate, the first is `⊢dvd-plus` then `monusPlus`.
gcdLeaf-gt : {Γ : Ctx} {a b v p h₁ h₂ e : RTm ⌊ Γ ⌋} →
             Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat → Γ ⊢ v ∷ Nat → Γ ⊢ p ∷ Nat →
             Γ ⊢ e ∷ IdN (monusTm a b) (nsuc p) →
             Γ ⊢ h₁ ∷ dvdT v (monusTm a b) → Γ ⊢ h₂ ∷ dvdT v b →
             Prv Γ (El (QCode a b v))
gcdLeaf-gt {a = a} {v = v} da db dv dp de dh1 dh2 =
  prv _ (⊢Q-intro db dv dva dh2)
  where
    dsum  = ⊢plus (⊢monus da db) db
    dsum' = ⊢plus (⊢nsuc dp) db
    deq   = ⊢transN dsum dsum' da
              (⊢congPL db (⊢monus da db) (⊢nsuc dp) de)
              (⊢symN da dsum' (monusPlus da db dp de))
    dva   = ⊢dvd-cong dv dsum da deq
              (⊢dvd-plus dv (⊢monus da db) db dh1 dh2)

-- ⚠ 2026-12-02: the CONCRETE induction plumbing that followed here (`indPWT`,
--   `indG`, the split motives `MI₁₋₃`, their leaves; continued in `Gcd/DvdL`
--   and `Gcd/DvdLs`) is DELETED, with `Comparison/GcdIndStepConcrete`.  It was
--   the original gap-B-layer-2 proof (2026-08-21), superseded by the generic
--   `Gcd/IndG` (`Gcd/Motives`' `dvdMotive` is the live path to `Gcd/Spec`), and
--   kept only as the concrete-vs-generic benchmark.  That benchmark ended when
--   `dvdCode` was SEALED (`Lib/Dvd`): its boundaries were `refl` only because
--   `subTm` computed through `dvdCode`.  In git history before this date.
