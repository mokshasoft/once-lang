-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · LIB — PROOF BY CASES over `caseNat` (PLAN-CASE §3.4).
--
--     caseNat-cong :  z₁ = z₂ (branchwise)  ∧  s₁ = s₂ (branchwise)
--                     ⟹  Id A (caseNat m z₁ s₁) (caseNat m z₂ s₂)
--
-- at a STUCK scrutinee and WITHOUT evidence: the case split the program
-- does, done once in the proof.  This is what `StepExt` for a `caseNat`
-- program needs (two IHs that agree pointwise give equal results), and it
-- replaces the hand-built split motives of `Gcd/Splits`.
--
-- ★ THE PROOF: a `natrec` on a FRESH scrutinee `x`, with motive
--   `Π (q : IdN m x). Id A (app (Fat₁ x) q) (app (Fat₂ x) q)` and a step that
--   IGNORES its IH — a case split, not an induction.  In each case both
--   sides compute (`Fat0`/`FatS`) to the branches, and the hypothesis
--   closes it.  Applied at `x := m`, `q := reflN m`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_; _<ˢ?_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; nrs; single; wk-single; ⌊_⌋ )
module DirectedHoTT.Lib.CaseInd (𝒮 : Defs) (n : ℕ) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; Nat; Π; Id; El; U; var; lam; app; natrec; nzero; nsuc
        ; renTy; renTm; subTy; subTm; extR; extS; Sub; Ren; subTm-subTm; subTm-renTm; renTm-subTm; subTm-cong
        ; renTm-renTm; renTm-cong )
open import DirectedHoTT.Spec.Typing 𝒮 n
  using ( _⊢_∷_; _⊢ty_; ⊢var; ⊢lam; ⊢app; ⊢natrec; ⊢nzero; ⊢nsuc; ty-El; ty-Π; ty-Id; ⊢conv; csymᵀ; _≅ᵀ_
        ; _⟶*_; step; done; β; natrec-zero; natrec-suc; ξ-appˡ )
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( red→≅ᵀ; doneᵀ; ⟶ᵀ*-Idˡ; ⟶ᵀ*-Idʳ; ⟶ᵀ*-trans; ⟶ᵀ*-El; subTm-monoˢ; single-mono )
open import DirectedHoTT.Metatheory.TySub 𝒮 n using ( ⊢wk; ⊢-cast; ren-lemma; Ren⊢-ext; conv-ctx; ⊢[] )
open import DirectedHoTT.Lib.Wk 𝒮 n
  using ( w; wᶠ; cong₃; cong₄; sub-w; sub-w-single; ren-w; ren-w²; ren-wᶠ; ren-sub; nrs-w
        ; wᶠ-single; wᶠ¹-single; w²-single )
open import DirectedHoTT.Lib.Amrec 𝒮 n using ( Prv; prv )
open import DirectedHoTT.Lib.ArithComm 𝒮 n using ( IdN; ⊢tyIdN; reflN; ⊢reflN )
open import DirectedHoTT.Lib.Case 𝒮 n using ( Fat; ⊢Fat; Fat-sub; caseNat; caseNat-def; caseNat-sub; dropIH )

-- a propositional equality of types, as a conversion
eq→≅ᵀ : {Γ : Cx} {T T' : RTy Γ} → T ≡ T' → T ≅ᵀ T'
eq→≅ᵀ refl = red→≅ᵀ doneᵀ

------------------------------------------------------------------------
-- ★ RENAMING moves into the sealed `caseNat` (from `caseNat-sub`: a
--   renaming IS a substitution, pointwise).
------------------------------------------------------------------------

caseNat-ren : {Γ Δ : Cx} (ρ : Ren Γ Δ) (m : RTm Γ) (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) →
              renTm ρ (caseNat m z s)
            ≡ caseNat (renTm ρ m) (renTm (extR ρ) z) (renTm (extR (extR ρ)) s)
caseNat-ren ρ m z s =
  trans (ren-sub (caseNat m z s))
    (trans (caseNat-sub m z s)
      (cong₃ caseNat (sym (ren-sub m))
                     (trans (subTm-cong pt₁ z) (sym (ren-sub z)))
                     (trans (subTm-cong pt₂ s) (sym (ren-sub s)))))
  where
    pt₁ : ∀ x → _ ≡ _
    pt₁ vz     = refl
    pt₁ (vs x) = refl
    pt₂ : ∀ x → _ ≡ _
    pt₂ vz          = refl
    pt₂ (vs vz)     = refl
    pt₂ (vs (vs x)) = refl

------------------------------------------------------------------------
-- ★ THE RECURSOR, applied to ANY evidence `q`: it computes at constructors.
------------------------------------------------------------------------

Fat0 : {Γ : Cx} (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) (q : RTm Γ) →
       app (Fat z s nzero) q ⟶* subTm (single q) z
Fat0 z s q = step (ξ-appˡ (natrec-zero _ _)) (step (β _ q) done)

FatS : {Γ : Cx} (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) (p q : RTm Γ) →
       app (Fat z s (nsuc p)) q ⟶* subTm (single q) (subTm (extS (single p)) s)
FatS z s p q =
  subst (λ t → app (Fat z s (nsuc p)) q ⟶* subTm (single q) t) (dropIH (Fat z s p) p s)
        (step (ξ-appˡ (natrec-suc _ _ _)) (step (β _ q) done))

-- the recursor weakened is the recursor of the weakened branches
Fat-w : {Γ : Cx} (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) (x : RTm Γ) →
        w (Fat z s x) ≡ Fat (wᶠ z) (renTm (extR (extR vs)) s) (w x)
Fat-w z s x = cong (λ u → natrec (lam (wᶠ z)) (lam u) (w x)) (ren-wᶠ {ρ = extR vs} s)

------------------------------------------------------------------------
-- ★★ caseNat-cong.
------------------------------------------------------------------------

------------------------------------------------------------------------
-- ★ THE FRESH SCRUTINEE, shared by both rules: the recursor at a variable
--   `x : Nat`, its typing, its application to the fresh evidence, its
--   peel back to a point, and its reductions at `0` and `suc`.
------------------------------------------------------------------------

module Fresh {Γ : Ctx} {a m : RTm ⌊ Γ ⌋} (da : Γ ⊢ a ∷ U) (dm : Γ ⊢ m ∷ Nat) where

  -- the two recursors at a FRESH scrutinee `x : Nat`
  Fv : RTm (⌊ Γ ⌋ ∙) → RTm ((⌊ Γ ⌋ ∙) ∙) → RTm (⌊ Γ ⌋ ∙)
  Fv z s = Fat (wᶠ z) (renTm (extR (extR vs)) s) (var vz)

  dFv : {z : RTm (⌊ Γ ⌋ ∙)} {s : RTm ((⌊ Γ ⌋ ∙) ∙)} →
        (Γ ▹ IdN m nzero) ⊢ z ∷ El (w a) →
        ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s ∷ El (w (w a)) →
        (Γ ▹ Nat) ⊢ Fv z s ∷ Π (IdN (w m) (var vz)) (El (w (w a)))
  dFv dz ds =
    ⊢Fat (ty-El (⊢wk da)) (⊢wk dm)
         (⊢-cast (cong El (ren-w {ρ = vs} a)) (ren-lemma dz (Ren⊢-ext there)))
         (conv-ctx (eq→≅ᵀ (cong (λ t → IdN t (nsuc (var vz))) (ren-w {ρ = vs} m)))
            (⊢-cast (cong El (ren-w² {ρ = vs} a))
                    (ren-lemma ds (Ren⊢-ext (Ren⊢-ext there)))))
         (⊢var here)


  dApp : {F : RTm (⌊ Γ ⌋ ∙)} → (Γ ▹ Nat) ⊢ F ∷ Π (IdN (w m) (var vz)) (El (w (w a))) →
         ((Γ ▹ Nat) ▹ IdN (w m) (var vz)) ⊢ app (w F) (var vz) ∷ El (w (w a))
  dApp dF = ⊢-cast (cong El (trans (cong (subTm (single (var vz))) (ren-w {ρ = vs} (w a)))
                                   (wk-single {v = var vz} (w (w a)))))
              (⊢app (⊢wk dF) (⊢var here))

  -- at zero, applied to the fresh evidence
  red0 : (z : RTm (⌊ Γ ⌋ ∙)) (s : RTm ((⌊ Γ ⌋ ∙) ∙)) →
         app (w (Fat z s nzero)) (var vz) ⟶* subTm (single (var vz)) (wᶠ z)
  red0 z s = step (ξ-appˡ (natrec-zero _ _)) (step (β _ _) done)

  peelF : (z : RTm (⌊ Γ ⌋ ∙)) (s : RTm ((⌊ Γ ⌋ ∙) ∙)) (x : RTm ⌊ Γ ⌋) →
          subTm (single x) (Fv z s) ≡ Fat z s x
  peelF z s x = trans (Fat-sub {σ = single x} (wᶠ z) (renTm (extR (extR vs)) s) (var vz))
                      (cong₃ (λ z' s' x' → Fat z' s' x') (wᶠ-single {v = x} z) (w²-single {x = x} s) refl)

  -- ★ the successor slot: both sides compute to the successor branches,
  --   at the predecessor and the fresh evidence (the IH is skipped)
  redS : (z : RTm (⌊ Γ ⌋ ∙)) (s : RTm ((⌊ Γ ⌋ ∙) ∙)) →
         app (w (subTm nrs (Fv z s))) (var vz) ⟶* wᶠ s
  redS z s =
    subst (λ u → app u (var vz) ⟶* wᶠ s)
          (sym (trans (cong w (Fat-sub {σ = nrs} (wᶠ z) (renTm (extR (extR vs)) s) (var vz)))
                      (Fat-w (subTm (extS nrs) (wᶠ z))
                             (subTm (extS (extS nrs)) (renTm (extR (extR vs)) s))
                             (nsuc (var (vs vz))))))
          (subst (λ t → app (Fat (wᶠ (subTm (extS nrs) (wᶠ z)))
                                 (renTm (extR (extR vs)) (subTm (extS (extS nrs)) (renTm (extR (extR vs)) s)))
                                 (nsuc (var (vs (vs vz))))) (var vz) ⟶* t)
                 eqFin
                 (FatS _ _ (var (vs (vs vz))) (var vz)))
    where
      eqFin : subTm (single (var vz))
                (subTm (extS (single (var (vs (vs vz)))))
                  (renTm (extR (extR vs)) (subTm (extS (extS nrs)) (renTm (extR (extR vs)) s))))
            ≡ wᶠ s
      eqFin =
        trans (cong (λ t → subTm (single (var vz)) (subTm (extS (single (var (vs (vs vz))))) t))
                    (trans (renTm-subTm (renTm (extR (extR vs)) s)) (subTm-renTm s)))
          (trans (cong (subTm (single (var vz))) (subTm-subTm s))
            (trans (subTm-subTm s)
              (trans (subTm-cong pt s) (sym (ren-sub s)))))
        where
          pt : ∀ x → _ ≡ _
          pt vz          = refl
          pt (vs vz)     = refl
          pt (vs (vs x)) = refl


module Cong {Γ : Ctx} {a m : RTm ⌊ Γ ⌋}
            {z₁ z₂ : RTm (⌊ Γ ⌋ ∙)} {s₁ s₂ : RTm ((⌊ Γ ⌋ ∙) ∙)}
            {hz : RTm (⌊ Γ ⌋ ∙)} {hs : RTm ((⌊ Γ ⌋ ∙) ∙)}
            (da : Γ ⊢ a ∷ U) (dm : Γ ⊢ m ∷ Nat)
            (dz₁ : (Γ ▹ IdN m nzero) ⊢ z₁ ∷ El (w a))
            (dz₂ : (Γ ▹ IdN m nzero) ⊢ z₂ ∷ El (w a))
            (ds₁ : ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s₁ ∷ El (w (w a)))
            (ds₂ : ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s₂ ∷ El (w (w a)))
            -- the branches agree, at every evidence
            (dhz : (Γ ▹ IdN m nzero) ⊢ hz ∷ Id (El (w a)) z₁ z₂)
            (dhs : ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ hs ∷ Id (El (w (w a))) s₁ s₂)
            where

  open Fresh da dm

  F₁ F₂ : RTm (⌊ Γ ⌋ ∙)
  F₁ = Fv z₁ s₁
  F₂ = Fv z₂ s₂

  -- the motive
  N : RTy (⌊ Γ ⌋ ∙)
  N = Π (IdN (w m) (var vz)) (Id (El (w (w a))) (app (w F₁) (var vz)) (app (w F₂) (var vz)))

  dN : (Γ ▹ Nat) ⊢ty N
  dN = ty-Π (⊢tyIdN (⊢wk dm) (⊢var here))
            (ty-Id (ty-El (⊢wk (⊢wk da))) (dApp (dFv dz₁ ds₁)) (dApp (dFv dz₂ ds₂)))

  -- the motive at any point, peeled
  NAt : RTm ⌊ Γ ⌋ → RTy ⌊ Γ ⌋
  NAt x = Π (IdN m x) (Id (El (w a)) (app (w (Fat z₁ s₁ x)) (var vz)) (app (w (Fat z₂ s₂ x)) (var vz)))

  peelN : (x : RTm ⌊ Γ ⌋) → subTy (single x) N ≡ NAt x
  peelN x =
    cong₄ (λ m' a' F₁' F₂' → Π (IdN m' x) (Id (El a') (app F₁' (var vz)) (app F₂' (var vz))))
          (wk-single {v = x} m)
          (sub-w-single {v = x} a)
          (trans (sub-w {σ = single x} F₁) (cong w (peelF z₁ s₁ x)))
          (trans (sub-w {σ = single x} F₂) (cong w (peelF z₂ s₂ x)))

  -- ★ the zero slot: both sides compute to the zero branches
  dZero : Γ ⊢ lam hz ∷ subTy (single nzero) N
  dZero = ⊢-cast (sym (peelN nzero))
            (⊢lam (⊢tyIdN dm ⊢nzero)
                  (⊢conv (⊢-cast (cong₃ (λ A t u → Id A t u) refl
                                        (sym (wᶠ¹-single z₁)) (sym (wᶠ¹-single z₂))) dhz)
                         (csymᵀ (red→≅ᵀ (⟶ᵀ*-trans
                                   (⟶ᵀ*-Idˡ (red0 z₁ s₁))
                                   (⟶ᵀ*-Idʳ (red0 z₂ s₂)))))))

  dSuc : ((Γ ▹ Nat) ▹ N) ⊢ lam (renTm (extR vs) hs) ∷ subTy nrs N
  dSuc = ⊢-cast (sym nrsN)
           (⊢lam (⊢tyIdN (⊢wk (⊢wk dm)) (⊢nsuc (⊢var (there here))))
                 (⊢conv (⊢-cast (cong (λ A → Id A (wᶠ s₁) (wᶠ s₂)) (cong El (ren-w {ρ = vs} (w a))))
                                (ren-lemma dhs (Ren⊢-ext there)))
                        (csymᵀ (red→≅ᵀ (⟶ᵀ*-trans (⟶ᵀ*-Idˡ (redS z₁ s₁))
                                                   (⟶ᵀ*-Idʳ (redS z₂ s₂)))))))
    where
      nrsN : subTy nrs N
           ≡ Π (IdN (w (w m)) (nsuc (var (vs vz))))
               (Id (El (w (w (w a)))) (app (w (subTm nrs F₁)) (var vz)) (app (w (subTm nrs F₂)) (var vz)))
      nrsN = cong₄ (λ m' a' F₁' F₂' → Π (IdN m' (nsuc (var (vs vz))))
                                          (Id (El a') (app F₁' (var vz)) (app F₂' (var vz))))
                   (nrs-w m)
                   (trans (sub-w {σ = nrs} (w a)) (cong w (nrs-w a)))
                   (sub-w {σ = nrs} F₁)
                   (sub-w {σ = nrs} F₂)

  -- ★★ THE RULE: the case split at `x := m`, applied to `reflN m`.
  cong-rule : Prv Γ (Id (El a) (caseNat m z₁ s₁) (caseNat m z₂ s₂))
  cong-rule =
    prv _ (⊢-cast fin (⊢app (⊢-cast (peelN m) (⊢natrec dN dZero dSuc dm)) (⊢reflN dm)))
    where
      fin : subTy (single (reflN m))
              (Id (El (w a)) (app (w (Fat z₁ s₁ m)) (var vz)) (app (w (Fat z₂ s₂ m)) (var vz)))
          ≡ Id (El a) (caseNat m z₁ s₁) (caseNat m z₂ s₂)
      fin = cong₃ (λ a' t u → Id (El a') t u)
                  (wk-single {v = reflN m} a)
                  (trans (cong (λ f → app f (reflN m)) (wk-single {v = reflN m} (Fat z₁ s₁ m)))
                         (sym (caseNat-def m z₁ s₁)))
                  (trans (cong (λ f → app f (reflN m)) (wk-single {v = reflN m} (Fat z₂ s₂ m)))
                         (sym (caseNat-def m z₂ s₂)))

------------------------------------------------------------------------
-- ★★ caseNat-ind — a property of the RESULT, by cases.
--
--     El (C[z[q]])  for every `q`,   El (C[s[p, q]])  for every `p`, `q`
--     ⟹  El (C[caseNat m z s])
--
-- `C` is a CODE over the result (the shape `IndStep` has: `El (PC u₁ u₂ v)`
-- in `v`), so all the plumbing is term-level.  The same case split as
-- `cong`; each case converts `C[app (Fat x) q]` to `C[branch]` by reducing
-- inside the substitution (`subTm-monoˢ`).
------------------------------------------------------------------------

-- substitution commutes with `single`
sub-single : {Γ Δ : Cx} (σ : Sub Γ Δ) (t : RTm Γ) (c : RTm (Γ ∙)) →
             subTm σ (subTm (single t) c) ≡ subTm (single (subTm σ t)) (subTm (extS σ) c)
sub-single σ t c = trans (subTm-subTm c) (trans (subTm-cong pt c) (sym (subTm-subTm c)))
  where
    pt : ∀ x → _ ≡ _
    pt vz     = refl
    pt (vs x) = sym (wk-single {v = subTm σ t} (σ x))

-- a code under the result binder, weakened past two binders and the
-- first of them substituted away, is the code weakened once
wᶠ²-sub : {Γ : Cx} (x : RTm Γ) (c : RTm (Γ ∙)) →
          subTm (extS (extS (single x))) (wᶠ (wᶠ c)) ≡ wᶠ c
wᶠ²-sub x c =
  trans (cong (subTm (extS (extS (single x)))) (renTm-renTm c))
    (trans (subTm-renTm c) (trans (subTm-cong pt c) (sym (ren-sub c))))
  where
    pt : ∀ y → _ ≡ _
    pt vz     = refl
    pt (vs y) = refl

-- the successor slot's `nrs` on a twice-weakened code: three binders
wᶠ²-nrs : {Γ : Cx} (c : RTm (Γ ∙)) →
          subTm (extS (extS nrs)) (wᶠ (wᶠ c)) ≡ wᶠ (wᶠ (wᶠ c))
wᶠ²-nrs c =
  trans (cong (subTm (extS (extS nrs))) (renTm-renTm c))
    (trans (subTm-renTm c)
      (trans (subTm-cong pt c)
        (sym (trans (cong wᶠ (renTm-renTm c)) (trans (renTm-renTm c) (ren-sub c))))))
  where
    pt : ∀ y → _ ≡ _
    pt vz     = refl
    pt (vs y) = refl

-- the IH-skipping rename of a twice-weakened code: three binders
ren-wᶠ² : {Γ : Cx} (c : RTm (Γ ∙)) →
          renTm (extR (extR vs)) (wᶠ (wᶠ c)) ≡ wᶠ (wᶠ (wᶠ c))
ren-wᶠ² c =
  trans (renTm-renTm (wᶠ c)) (trans (renTm-renTm c)
    (sym (trans (cong wᶠ (renTm-renTm c)) (trans (renTm-renTm c) (renTm-cong pt c)))))
  where
    pt : ∀ y → _ ≡ _
    pt vz     = refl
    pt (vs y) = refl

-- renaming commutes with `single`
ren-single : {Γ Δ : Cx} (ρ : Ren Γ Δ) (t : RTm Γ) (c : RTm (Γ ∙)) →
             renTm ρ (subTm (single t) c) ≡ subTm (single (renTm ρ t)) (renTm (extR ρ) c)
ren-single ρ t c = trans (renTm-subTm c) (trans (subTm-cong pt c) (sym (subTm-renTm c)))
  where
    pt : ∀ x → _ ≡ _
    pt vz     = refl
    pt (vs x) = refl

module Ind {Γ : Ctx} {a m : RTm ⌊ Γ ⌋}
           {z : RTm (⌊ Γ ⌋ ∙)} {s : RTm ((⌊ Γ ⌋ ∙) ∙)} {C : RTm (⌊ Γ ⌋ ∙)}
           {hz : RTm (⌊ Γ ⌋ ∙)} {hs : RTm ((⌊ Γ ⌋ ∙) ∙)}
           (da : Γ ⊢ a ∷ U) (dm : Γ ⊢ m ∷ Nat)
           (dz : (Γ ▹ IdN m nzero) ⊢ z ∷ El (w a))
           (ds : ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s ∷ El (w (w a)))
           (dC : (Γ ▹ El a) ⊢ C ∷ U)
           -- the property holds of each branch, at every evidence
           (dhz : (Γ ▹ IdN m nzero) ⊢ hz ∷ El (subTm (single z) (wᶠ C)))
           (dhs : ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ hs ∷ El (subTm (single s) (wᶠ (wᶠ C))))
           where

  open Fresh da dm

  F : RTm (⌊ Γ ⌋ ∙)
  F = Fv z s

  -- the motive
  N : RTy (⌊ Γ ⌋ ∙)
  N = Π (IdN (w m) (var vz)) (El (subTm (single (app (w F) (var vz))) (wᶠ (wᶠ C))))

  dN : (Γ ▹ Nat) ⊢ty N
  dN = ty-Π (⊢tyIdN (⊢wk dm) (⊢var here))
            (ty-El (⊢[] (ren-lemma (ren-lemma dC (Ren⊢-ext there)) (Ren⊢-ext there))
                        (dApp (dFv dz ds))))

  NAt : RTm ⌊ Γ ⌋ → RTy ⌊ Γ ⌋
  NAt x = Π (IdN m x) (El (subTm (single (app (w (Fat z s x)) (var vz))) (wᶠ C)))

  peelN : (x : RTm ⌊ Γ ⌋) → subTy (single x) N ≡ NAt x
  peelN x =
    cong₂ (λ m' T → Π (IdN m' x) (El T))
          (wk-single {v = x} m)
          (trans (sub-single (extS (single x)) (app (w F) (var vz)) (wᶠ (wᶠ C)))
                 (cong₂ (λ t c → subTm (single t) c)
                        (cong (λ f → app f (var vz)) (trans (sub-w {σ = single x} F) (cong w (peelF z s x))))
                        (wᶠ²-sub x C)))

  dZero : Γ ⊢ lam hz ∷ subTy (single nzero) N
  dZero = ⊢-cast (sym (peelN nzero))
            (⊢lam (⊢tyIdN dm ⊢nzero)
                  (⊢conv (⊢-cast (cong (λ t → El (subTm (single t) (wᶠ C))) (sym (wᶠ¹-single z))) dhz)
                         (csymᵀ (red→≅ᵀ (⟶ᵀ*-El (subTm-monoˢ (single-mono (red0 z s)) (wᶠ C)))))))

  dSuc : ((Γ ▹ Nat) ▹ N) ⊢ lam (renTm (extR vs) hs) ∷ subTy nrs N
  dSuc = ⊢-cast (sym nrsN)
           (⊢lam (⊢tyIdN (⊢wk (⊢wk dm)) (⊢nsuc (⊢var (there here))))
                 (⊢conv (⊢-cast (cong El (trans (ren-single (extR vs) s (wᶠ (wᶠ C)))
                                                (cong (subTm (single (wᶠ s))) (ren-wᶠ² C))))
                                (ren-lemma dhs (Ren⊢-ext there)))
                        (csymᵀ (red→≅ᵀ (⟶ᵀ*-El (subTm-monoˢ (single-mono (redS z s))
                                                             (wᶠ (wᶠ (wᶠ C)))))))))
    where
      nrsN : subTy nrs N
           ≡ Π (IdN (w (w m)) (nsuc (var (vs vz))))
               (El (subTm (single (app (w (subTm nrs F)) (var vz))) (wᶠ (wᶠ (wᶠ C)))))
      nrsN = cong₂ (λ m' T → Π (IdN m' (nsuc (var (vs vz)))) (El T))
                   (nrs-w m)
                   (trans (sub-single (extS nrs) (app (w F) (var vz)) (wᶠ (wᶠ C)))
                          (cong₂ (λ t c → subTm (single t) c)
                                 (cong (λ f → app f (var vz)) (sub-w {σ = nrs} F))
                                 (wᶠ²-nrs C)))

  -- ★★ THE RULE.
  ind-rule : Prv Γ (El (subTm (single (caseNat m z s)) C))
  ind-rule =
    prv _ (⊢-cast fin (⊢app (⊢-cast (peelN m) (⊢natrec dN dZero dSuc dm)) (⊢reflN dm)))
    where
      fin : subTy (single (reflN m)) (El (subTm (single (app (w (Fat z s m)) (var vz))) (wᶠ C)))
          ≡ El (subTm (single (caseNat m z s)) C)
      fin = cong El
              (trans (sub-single (single (reflN m)) (app (w (Fat z s m)) (var vz)) (wᶠ C))
                     (cong₂ (λ t c → subTm (single t) c)
                            (trans (cong (λ f → app f (reflN m)) (wk-single {v = reflN m} (Fat z s m)))
                                   (sym (caseNat-def m z s)))
                            (wᶠ-single {v = reflN m} C)))
