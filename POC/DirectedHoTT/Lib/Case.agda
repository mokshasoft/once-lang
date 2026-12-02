-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · LIB — `caseNat`, CASE ANALYSIS WITH EVIDENCE (PLAN-CASE C1).
--
--     caseNat m z s   :  A
--       z  under  e : IdN m 0
--       s  under  p : Nat,  e : IdN m (suc p)
--
-- ★ WHY.  gcd uses `natrec` as a CASE and so forgets which case it is in
--   (LESSONS: "`natrec` branches carry no scrutinee evidence"); every gcd
--   proof then replays the encoding (PLAN-CASE §1–2: `Gcd/LeMid` is 85 s,
--   90 % of it a hand-written reduction chain and typings of intermediate
--   states).  Here the branches RECEIVE the evidence, so programs need no
--   motive tricks and proofs use this module's rules instead of replaying
--   the evaluator.
--
-- ★ DERIVED, not a kernel former: the CONVOY.  `natrec` at the motive
--   `Π (IdN (w m) x) A`, applied to `reflN m` — the trick `Gcd/IndG`'s
--   split 3 does by hand (its `Π (IdN μAB v)` premise and `split3app`'s
--   `reflN`), made a combinator.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_; _<ˢ?_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; nrs; single; wk-single; ⌊_⌋ )
module DirectedHoTT.Lib.Case (𝒮 : Defs) (n : ℕ) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; Nat; Π; var; lam; app; natrec; nzero; nsuc
        ; renTy; renTm; subTy; subTm; extR; extS; Sub; subTm-subTm; subTm-renTm; subTm-cong )
open import DirectedHoTT.Spec.Typing 𝒮 n
  using ( _⊢_∷_; _⊢ty_; ⊢var; ⊢lam; ⊢app; ⊢natrec; ⊢nzero; ⊢nsuc; ty-Π; ty-Nat
        ; _⟶*_; step; done; β; natrec-zero; natrec-suc; ξ-appˡ )
open import DirectedHoTT.Metatheory.TySub 𝒮 n using ( ⊢wk; ⊢-cast; ren-ty; ren-lemma; Ren⊢-ext )
open import DirectedHoTT.Lib.Wk 𝒮 n using ( w; wk-singleTy; nrs-w; nrs-wTy; sub-wTy; ren-wTy; wᶠ-sub; sub-w-single )
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( ⟶*-trans; ⟶*-appˡ; ⟶*-appʳ; ⟶*-natrecⁿ; ⟶*-idreflᵃ )
open import DirectedHoTT.Lib.ArithComm 𝒮 n using ( IdN; ⊢tyIdN; reflN; ⊢reflN )

-- type-level weakening
wT : {Γ : Cx} → RTy Γ → RTy (Γ ∙)
wT = renTy vs

------------------------------------------------------------------------
-- ★ THE COMBINATOR.
------------------------------------------------------------------------

-- the convoy motive: at scrutinee `x`, a function from `m = x` to `A`
caseM : {Γ : Cx} (m : RTm Γ) (A : RTy Γ) → RTy (Γ ∙)
caseM m A = Π (IdN (w m) (var vz)) (wT (wT A))

-- the recursor, at ANY scrutinee `x`: a function from `m = x` to `A`
Fat : {Γ : Cx} (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) (x : RTm Γ) → RTm Γ
Fat z s x = natrec (lam z) (lam (renTm (extR vs) s)) x

-- ⚠ SEALED (2026-12-02).  Transparent, `⊢caseNat`'s implicit branches were
--   solved from `caseNat ?m ?z ?s = caseNat m z s` by unfolding to
--   `… lam (renTm (extR vs) ?s) …` and inverting `renTm` through the whole
--   nested body: `GcdCase/Step` (three nested `caseNat`s) OOM-killed at
--   4.9 GB + 2 GB swap.  Opaque, `caseNat` is a RIGID head; the body is
--   available as `caseNat-def` (MASTER-DT-ABSTRACTIONS §4a).
opaque
  caseNat : {Γ : Cx} (m : RTm Γ) (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) → RTm Γ
  caseNat m z s = app (Fat z s m) (reflN m)

  caseNat-def : {Γ : Cx} (m : RTm Γ) (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) →
                caseNat m z s ≡ app (Fat z s m) (reflN m)
  caseNat-def m z s = refl

------------------------------------------------------------------------
-- ★ ITS TYPING.  Each branch is typed at a SHALLOW context: the evidence
--   is one binder, and `A` is the caller's own type, weakened.  The
--   recursor is typed at ANY scrutinee (`CaseRules` needs it at a fresh
--   variable); `caseNat` is its instance at `m`, applied to `reflN m`.
------------------------------------------------------------------------

⊢Fat : {Γ : Ctx} {A : RTy ⌊ Γ ⌋} {m x : RTm ⌊ Γ ⌋}
       {z : RTm (⌊ Γ ⌋ ∙)} {s : RTm ((⌊ Γ ⌋ ∙) ∙)} →
       Γ ⊢ty A → Γ ⊢ m ∷ Nat →
       (Γ ▹ IdN m nzero) ⊢ z ∷ wT A →
       ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s ∷ wT (wT A) →
       Γ ⊢ x ∷ Nat →
       Γ ⊢ Fat z s x ∷ Π (IdN m x) (wT A)
⊢Fat {Γ} {A} {m} {x} {z} {s} dA dm dz ds dx =
  ⊢-cast atX (⊢natrec dM dZ dS dx)
  where
    dM : (Γ ▹ Nat) ⊢ty caseM m A
    dM = ty-Π (⊢tyIdN (⊢wk dm) (⊢var here))
              (ren-ty (ren-ty dA there) there)

    -- the zero slot: `lam z`, at `Π (IdN m 0) (wT A)`
    zEq : Π (IdN m nzero) (wT A) ≡ subTy (single nzero) (caseM m A)
    zEq = cong₂ Π (cong (λ t → IdN t nzero) (sym (wk-single {v = nzero} m)))
                  (sym (trans (sub-wTy {σ = single nzero} (wT A))
                              (cong wT (wk-singleTy A))))
    dZ : Γ ⊢ lam z ∷ subTy (single nzero) (caseM m A)
    dZ = ⊢-cast zEq (⊢lam (⊢tyIdN dm ⊢nzero) dz)

    -- the successor slot: `s` renamed past the IH binder `natrec` inserts
    sEq : Π (IdN (w (w m)) (nsuc (var (vs vz)))) (wT (wT (wT A)))
        ≡ subTy nrs (caseM m A)
    sEq = cong₂ Π (cong (λ t → IdN t (nsuc (var (vs vz)))) (sym (nrs-w m)))
                  (sym (trans (sub-wTy {σ = nrs} (wT A))
                              (cong wT (nrs-wTy A))))
    dS : ((Γ ▹ Nat) ▹ caseM m A) ⊢ lam (renTm (extR vs) s) ∷ subTy nrs (caseM m A)
    dS = ⊢-cast sEq
           (⊢lam (⊢tyIdN (⊢wk (⊢wk dm)) (⊢nsuc (⊢var (there here))))
                 (⊢-cast (ren-wTy {ρ = vs} (wT A))
                         (ren-lemma ds (Ren⊢-ext there))))

    -- the natrec's type at `x`, peeled
    atX : subTy (single x) (caseM m A) ≡ Π (IdN m x) (wT A)
    atX = cong₂ Π (cong (λ t → IdN t x) (wk-single {v = x} m))
                  (trans (sub-wTy {σ = single x} (wT A))
                         (cong wT (wk-singleTy A)))

⊢caseNat : {Γ : Ctx} {A : RTy ⌊ Γ ⌋} {m : RTm ⌊ Γ ⌋}
           {z : RTm (⌊ Γ ⌋ ∙)} {s : RTm ((⌊ Γ ⌋ ∙) ∙)} →
           Γ ⊢ty A → Γ ⊢ m ∷ Nat →
           (Γ ▹ IdN m nzero) ⊢ z ∷ wT A →
           ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s ∷ wT (wT A) →
           Γ ⊢ caseNat m z s ∷ A
⊢caseNat {Γ} {A} {m} {z} {s} dA dm dz ds =
  subst (λ t → Γ ⊢ t ∷ A) (sym (caseNat-def m z s))
        (⊢-cast (wk-singleTy A) (⊢app (⊢Fat dA dm dz ds dm) (⊢reflN dm)))

------------------------------------------------------------------------
-- ★ β AT CONSTRUCTORS — the scrutinee is a constructor, so it COMPUTES,
--   and the branch receives `reflN`.
------------------------------------------------------------------------

caseNat-zero : {Γ : Cx} (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) →
               caseNat nzero z s ⟶* subTm (single (reflN nzero)) z
caseNat-zero z s =
  subst (λ t → t ⟶* subTm (single (reflN nzero)) z) (sym (caseNat-def nzero z s))
        (step (ξ-appˡ (natrec-zero _ _)) (step (β _ _) done))

caseNat-suc : {Γ : Cx} (p : RTm Γ) (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) →
              caseNat (nsuc p) z s
            ⟶* subTm (single (reflN (nsuc p)))
                 (subTm (extS (single (natrec (lam z) (lam (renTm (extR vs) s)) p)))
                   (subTm (extS (extS (single p))) (renTm (extR vs) s)))
caseNat-suc p z s =
  subst (λ t → t ⟶* subTm (single (reflN (nsuc p)))
                       (subTm (extS (single (natrec (lam z) (lam (renTm (extR vs) s)) p)))
                         (subTm (extS (extS (single p))) (renTm (extR vs) s))))
        (sym (caseNat-def (nsuc p) z s))
        (step (ξ-appˡ (natrec-suc _ _ _)) (step (β _ _) done))

------------------------------------------------------------------------
-- ★ THE SEALED `caseNat`'s LAWS — what proofs use instead of unfolding it.
------------------------------------------------------------------------

-- the recursor's substitution law (moved here from `CaseRules`)
Fat-sub : {Γ Δ : Cx} {σ : Sub Γ Δ} (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) (x : RTm Γ) →
          subTm σ (Fat z s x)
        ≡ Fat (subTm (extS σ) z) (subTm (extS (extS σ)) s) (subTm σ x)
Fat-sub {σ = σ} z s x =
  cong (λ t → natrec (lam (subTm (extS σ) z)) (lam t) (subTm σ x))
       (wᶠ-sub {σ = extS σ} s)

-- substitution moves into the scrutinee and under the branches' binders
caseNat-sub : {Γ Δ : Cx} {σ : Sub Γ Δ} (m : RTm Γ) (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) →
              subTm σ (caseNat m z s)
            ≡ caseNat (subTm σ m) (subTm (extS σ) z) (subTm (extS (extS σ)) s)
caseNat-sub {σ = σ} m z s =
  trans (cong (subTm σ) (caseNat-def m z s))
    (trans (cong (λ f → app f (reflN (subTm σ m))) (Fat-sub {σ = σ} z s m))
           (sym (caseNat-def (subTm σ m) (subTm (extS σ) z) (subTm (extS (extS σ)) s))))

-- reduction in the scrutinee (it occurs twice: the recursor's and `reflN`'s)
caseNat-redM : {Γ : Cx} {m m' : RTm Γ} (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) →
               m ⟶* m' → caseNat m z s ⟶* caseNat m' z s
caseNat-redM {m = m} {m' = m'} z s r =
  subst (λ t → t ⟶* caseNat m' z s) (sym (caseNat-def m z s))
    (subst (λ t → app (Fat z s m) (reflN m) ⟶* t) (sym (caseNat-def m' z s))
      (⟶*-trans (⟶*-appˡ (⟶*-natrecⁿ r)) (⟶*-appʳ (⟶*-idreflᵃ r))))

-- ★ β at `suc`, CLEAN: the branch at `p` and `reflN (suc p)`; the IH slot
--   `natrec` inserts drops out (pointwise `refl` except the `p` position).
dropIH : {Γ : Cx} (X p : RTm Γ) (s : RTm ((Γ ∙) ∙)) →
         subTm (extS (single X)) (subTm (extS (extS (single p))) (renTm (extR vs) s))
       ≡ subTm (extS (single p)) s
dropIH X p s =
  trans (subTm-subTm (renTm (extR vs) s))
    (trans (subTm-renTm s)
           (subTm-cong pt s))
  where
    pt : ∀ x → _ ≡ _
    pt vz           = refl
    pt (vs vz)      = sub-w-single {v = X} p
    pt (vs (vs x))  = refl

caseNat-suc' : {Γ : Cx} (p : RTm Γ) (z : RTm (Γ ∙)) (s : RTm ((Γ ∙) ∙)) →
               caseNat (nsuc p) z s
             ⟶* subTm (single (reflN (nsuc p))) (subTm (extS (single p)) s)
caseNat-suc' p z s =
  subst (λ t → caseNat (nsuc p) z s ⟶* subTm (single (reflN (nsuc p))) t)
        (dropIH (natrec (lam z) (lam (renTm (extR vs) s)) p) p s)
        (caseNat-suc p z s)
