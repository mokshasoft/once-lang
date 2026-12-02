-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · LIB — `caseNat`'s PROPOSITIONAL RULES (PLAN-CASE C2).
--
--     e : IdN m 0   ⟹   Id A (caseNat m z s) (z[e])
--
-- At a STUCK scrutinee (a variable `m`) `caseNat` cannot compute, but given
-- evidence it equals the branch.  This is the rule gcd's defining equations
-- at variables need, proved ONCE, over abstract branches.
--
-- ★ THE PROOF: ONE TRANSPORT, BACKWARDS.  `jsub` is transport (its motive
--   ranges over the endpoint, not the path), so transport along
--   `symN e : IdN 0 m` with the motive
--
--       D x  =  Π (q : IdN m x). Id A (app (Fat z s x) q) (z[e])
--
--   At `x = 0` the recursor COMPUTES (`natrec-zero`, `β`), so `D 0` needs
--   only `Id (z[q]) (z[e])` — the branch's own irrelevance, which the
--   caller supplies.  Transported to `D m` and applied to `reflN m`, it is
--   exactly the rule, because `caseNat m z s` IS `app (Fat z s m) (reflN m)`.
--   No case split, no UIP, no transitivity.
--
-- ⚠ AN EARLIER ROUTE, abandoned the same day: prove `Fat` evidence-
--   irrelevant at every `x` (a case split on `x` needing BOTH branches'
--   irrelevance) and transport FORWARDS.  Correct, but the suc case is a
--   de Bruijn swamp; the backward motive puts the fixed `e` on the right
--   and needs only the branch the rule is about.
--
-- ⚠ THE MOTIVE MUST BE A CODE (`jsub` transports code families), so `A`
--   is `El a` with `a : U`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_; _<ˢ?_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; single; wk-single; ⌊_⌋ )
module DirectedHoTT.Lib.CaseRules (𝒮 : Defs) (n : ℕ) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; Nat; Π; Id; El; U; var; lam; app; natrec; nzero; nsuc; jsub
        ; ⌜Π⌝; ⌜Id⌝; ⌜Nat⌝; renTy; renTm; subTy; subTm; extR; extS; Sub; subTm-subTm; subTm-renTm; subTm-cong )
open import DirectedHoTT.Spec.Typing 𝒮 n
  using ( _⊢_∷_; _⊢ty_; ⊢var; ⊢lam; ⊢app; ⊢nzero; ty-El; ⊢conv; csymᵀ; _≅ᵀ_
        ; ⊢⌜Π⌝; ⊢⌜Id⌝; ⊢⌜Nat⌝; ⊢jsub
        ; ⊢nsuc; _⟶*_; step; done; β; natrec-zero; natrec-suc; ξ-appˡ; El-⌜Π⌝; El-⌜Id⌝; ξ-Πˡ; ξ-Πʳ )
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( red→≅ᵀ; stepᵀ; doneᵀ; ⟶ᵀ*-Idˡ )
open import DirectedHoTT.Metatheory.TySub 𝒮 n
  using ( ⊢wk; ⊢-cast; ren-lemma; Ren⊢-ext; ⊢[]; conv-ctx; sub-lemma; Sub⊢-ext; ⊢single )
open import DirectedHoTT.Lib.Wk 𝒮 n
  using ( w; wᶠ; cong₃; cong₄; sub-w; sub-w-single; ren-wᶠ; wᶠ-sub; wᶠ-single; wᶠ¹-single; w²-single; ren-w; ren-w² )
open import DirectedHoTT.Lib.Strong 𝒮 n using ( natAsEl )
open import DirectedHoTT.Lib.Pair 𝒮 n using ( asN )
open import DirectedHoTT.Lib.Amrec 𝒮 n using ( Prv; prv )
open import DirectedHoTT.Lib.ArithComm 𝒮 n using ( IdN; ⊢tyIdN; reflN; ⊢reflN; symN; ⊢symN; elIdN )
open import DirectedHoTT.Lib.Case 𝒮 n using ( Fat; ⊢Fat; Fat-sub; caseNat; caseNat-def; dropIH )

-- a propositional equality of types, as a conversion
eq→≅ᵀ : {Γ : Cx} {T T' : RTy Γ} → T ≡ T' → T ≅ᵀ T'
eq→≅ᵀ refl = red→≅ᵀ doneᵀ

------------------------------------------------------------------------
-- ★ THE CORE, shared by both rules: the recursor at a FRESH scrutinee,
--   the motive `D x = Π (q : IdN m x). Id A (app (Fat x) q) t` as a CODE,
--   and the closing step: from `D x₀` and evidence `m = x₀`, transport to
--   `D m` and apply it to `reflN m`.  Each rule supplies `t`, `x₀` and the
--   element of `D x₀`, where the recursor COMPUTES.
------------------------------------------------------------------------

module Core {Γ : Ctx} {a m : RTm ⌊ Γ ⌋}
            {z : RTm (⌊ Γ ⌋ ∙)} {s : RTm ((⌊ Γ ⌋ ∙) ∙)}
            (da : Γ ⊢ a ∷ U) (dm : Γ ⊢ m ∷ Nat)
            (dz : (Γ ▹ IdN m nzero) ⊢ z ∷ El (w a))
            (ds : ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s ∷ El (w (w a)))
            {t : RTm ⌊ Γ ⌋} (dt : Γ ⊢ t ∷ El a)
            where

  -- ★ the recursor at a FRESH scrutinee `x` (the motive's variable)
  Fv : RTm (⌊ Γ ⌋ ∙)
  Fv = Fat (wᶠ z) (renTm (extR (extR vs)) s) (var vz)

  dFv : (Γ ▹ El ⌜Nat⌝) ⊢ Fv ∷ Π (IdN (w m) (var vz)) (El (w (w a)))
  dFv = ⊢Fat (ty-El (⊢wk da)) (⊢wk dm) dz' ds' (asN (⊢var here))
    where
      dz' : ((Γ ▹ El ⌜Nat⌝) ▹ IdN (w m) nzero) ⊢ wᶠ z ∷ El (w (w a))
      dz' = ⊢-cast (cong El (ren-w {ρ = vs} a)) (ren-lemma dz (Ren⊢-ext there))
      ds' : (((Γ ▹ El ⌜Nat⌝) ▹ Nat) ▹ IdN (w (w m)) (nsuc (var vz)))
              ⊢ renTm (extR (extR vs)) s ∷ El (w (w (w a)))
      ds' = conv-ctx (eq→≅ᵀ (cong (λ t → IdN t (nsuc (var vz))) (ren-w {ρ = vs} m)))
              (⊢-cast (cong El (ren-w² {ρ = vs} a))
                      (ren-lemma ds (Ren⊢-ext (Ren⊢-ext there))))

  -- ★ the motive, as a CODE
  d : RTm (⌊ Γ ⌋ ∙)
  d = ⌜Π⌝ (⌜Id⌝ ⌜Nat⌝ (w m) (var vz))
          (⌜Id⌝ (w (w a)) (app (w Fv) (var vz)) (w (w t)))

  dd : (Γ ▹ El ⌜Nat⌝) ⊢ d ∷ U
  dd = ⊢⌜Π⌝ (⊢⌜Id⌝ ⊢⌜Nat⌝ (natAsEl (⊢wk dm)) (⊢var here))
            (⊢⌜Id⌝ (⊢wk (⊢wk da)) dApp (⊢wk (⊢wk dt)))
    where
      dApp : ((Γ ▹ El ⌜Nat⌝) ▹ El (⌜Id⌝ ⌜Nat⌝ (w m) (var vz)))
               ⊢ app (w Fv) (var vz) ∷ El (w (w a))
      dApp = ⊢-cast (cong El (trans (cong (subTm (single (var vz))) (ren-w {ρ = vs} (w a)))
                                    (wk-single {v = var vz} (w (w a)))))
               (⊢app (⊢wk dFv) (⊢conv (⊢var here) (elIdN _ _)))

  -- ★ the motive at any point, peeled
  dAt : RTm ⌊ Γ ⌋ → RTm ⌊ Γ ⌋
  dAt x = ⌜Π⌝ (⌜Id⌝ ⌜Nat⌝ m x) (⌜Id⌝ (w a) (app (w (Fat z s x)) (var vz)) (w t))

  peelF : (x : RTm ⌊ Γ ⌋) → subTm (single x) Fv ≡ Fat z s x
  peelF x = trans (Fat-sub {σ = single x} (wᶠ z) (renTm (extR (extR vs)) s) (var vz))
                  (cong₂ (λ z' s' → Fat z' s' x) (wᶠ-single {v = x} z) (w²-single {x = x} s))

  peel : (x : RTm ⌊ Γ ⌋) → subTm (single x) d ≡ dAt x
  peel x =
    cong₄ (λ m' a' F' z' → ⌜Π⌝ (⌜Id⌝ ⌜Nat⌝ m' x) (⌜Id⌝ a' (app F' (var vz)) z'))
          (wk-single {v = x} m)
          (sub-w-single {v = x} a)
          (trans (sub-w {σ = single x} Fv) (cong w (peelF x)))
          (sub-w-single {v = x} t)

  -- `El (dAt x)` decodes to `Π (IdN m x) (Id (El (w a)) (app (w (Fat z s x)) q) (w t))`
  decode : (x : RTm ⌊ Γ ⌋) →
           El (dAt x) ≅ᵀ Π (IdN m x) (Id (El (w a)) (app (w (Fat z s x)) (var vz)) (w t))
  decode x = red→≅ᵀ (stepᵀ (El-⌜Π⌝ _ _) (stepᵀ (ξ-Πˡ (El-⌜Id⌝ _ _ _))
                     (stepᵀ (ξ-Πʳ (El-⌜Id⌝ _ _ _)) doneᵀ)))

  -- ★★ CLOSE: transport `D x₀` along `symN ev : IdN x₀ m`, apply to `reflN m`.
  close : {x₀ ev h : RTm ⌊ Γ ⌋} → Γ ⊢ x₀ ∷ Nat → Γ ⊢ ev ∷ IdN m x₀ →
          Γ ⊢ h ∷ El (subTm (single x₀) d) →
          Prv Γ (Id (El a) (caseNat m z s) t)
  close {x₀} {ev} dx₀ dev dh =
    prv _ (⊢-cast fin (⊢app (⊢conv (⊢-cast (cong El (peel m))
                                           (⊢jsub dd (natAsEl dx₀) (natAsEl dm) (⊢symN dm dx₀ dev) dh))
                                   (decode m))
                            (⊢reflN dm)))
    where
      fin : subTy (single (reflN m)) (Id (El (w a)) (app (w (Fat z s m)) (var vz)) (w t))
          ≡ Id (El a) (caseNat m z s) t
      fin = cong₃ (λ a' f z' → Id (El a') f z')
                  (wk-single {v = reflN m} a)
                  (trans (cong (λ f → app f (reflN m)) (wk-single {v = reflN m} (Fat z s m)))
                         (sym (caseNat-def m z s)))
                  (wk-single {v = reflN m} t)

------------------------------------------------------------------------
-- ★ THE ZERO RULE.  `D 0`: `app (Fat 0) q ⟶* z[q]`, and the branch's
--   irrelevance (POINTED at `e`) is the body.
------------------------------------------------------------------------

module ZeroRule {Γ : Ctx} {a m e : RTm ⌊ Γ ⌋}
                {z : RTm (⌊ Γ ⌋ ∙)} {s : RTm ((⌊ Γ ⌋ ∙) ∙)} {hz : RTm (⌊ Γ ⌋ ∙)}
                (da : Γ ⊢ a ∷ U) (dm : Γ ⊢ m ∷ Nat) (de : Γ ⊢ e ∷ IdN m nzero)
                (dz : (Γ ▹ IdN m nzero) ⊢ z ∷ El (w a))
                (ds : ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s ∷ El (w (w a)))
                (dhz : (Γ ▹ IdN m nzero) ⊢ hz ∷ Id (El (w a)) z (w (subTm (single e) z)))
                where

  ze : RTm ⌊ Γ ⌋
  ze = subTm (single e) z

  dze : Γ ⊢ ze ∷ El a
  dze = ⊢-cast (cong El (wk-single {v = e} a)) (⊢[] dz de)

  open Core da dm dz ds dze

  red0 : app (w (Fat z s nzero)) (var vz) ⟶* subTm (single (var vz)) (wᶠ z)
  red0 = step (ξ-appˡ (natrec-zero _ _)) (step (β _ _) done)

  d0 : Γ ⊢ lam hz ∷ El (subTm (single nzero) d)
  d0 = ⊢-cast (sym (cong El (peel nzero)))
         (⊢conv (⊢lam (⊢tyIdN dm ⊢nzero)
                      (⊢conv (⊢-cast (cong (λ t → Id (El (w a)) t (w ze)) (sym (wᶠ¹-single z))) dhz)
                             (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ red0)))))
                (csymᵀ (decode nzero)))

  rule : Prv Γ (Id (El a) (caseNat m z s) ze)
  rule = close ⊢nzero de d0

------------------------------------------------------------------------
-- ★ THE SUC RULE.  `D (suc p)`: `app (Fat (suc p)) q ⟶* s[p, q]` (natrec-suc,
--   β, and the IH slot drops), and the branch's irrelevance is the body.
------------------------------------------------------------------------

module SucRule {Γ : Ctx} {a m p e : RTm ⌊ Γ ⌋}
               {z : RTm (⌊ Γ ⌋ ∙)} {s : RTm ((⌊ Γ ⌋ ∙) ∙)} {hs : RTm (⌊ Γ ⌋ ∙)}
               (da : Γ ⊢ a ∷ U) (dm : Γ ⊢ m ∷ Nat) (dp : Γ ⊢ p ∷ Nat)
               (de : Γ ⊢ e ∷ IdN m (nsuc p))
               (dz : (Γ ▹ IdN m nzero) ⊢ z ∷ El (w a))
               (ds : ((Γ ▹ Nat) ▹ IdN (w m) (nsuc (var vz))) ⊢ s ∷ El (w (w a)))
               -- the branch at `p`, as a function of its evidence `q`
               (dhs : (Γ ▹ IdN m (nsuc p)) ⊢ hs
                        ∷ Id (El (w a)) (subTm (extS (single p)) s)
                                        (w (subTm (single e) (subTm (extS (single p)) s))))
               where

  se : RTm ⌊ Γ ⌋
  se = subTm (single e) (subTm (extS (single p)) s)

  -- the branch at `p`, typed at the evidence binder
  dsp : (Γ ▹ IdN m (nsuc p)) ⊢ subTm (extS (single p)) s ∷ El (w a)
  dsp = conv-ctx (eq→≅ᵀ (cong (λ t → IdN t (nsuc p)) (wk-single {v = p} m)))
          (⊢-cast (cong El (sub-w-single {v = p} a)) (sub-lemma ds (Sub⊢-ext (⊢single dp))))

  dse : Γ ⊢ se ∷ El a
  dse = ⊢-cast (cong El (wk-single {v = e} a)) (⊢[] dsp de)

  open Core da dm dz ds dse

  -- the recursor weakened is the recursor of the weakened branches
  Fat-w : (x : RTm ⌊ Γ ⌋) → w (Fat z s x) ≡ Fat (wᶠ z) (renTm (extR (extR vs)) s) (w x)
  Fat-w x = cong (λ u → natrec (lam (wᶠ z)) (lam u) (w x)) (ren-wᶠ {ρ = extR vs} s)

  -- at `suc p`, applied to the fresh evidence: β twice, the IH slot drops
  redS : app (w (Fat z s (nsuc p))) (var vz) ⟶* subTm (extS (single p)) s
  redS = subst (λ u → app u (var vz) ⟶* subTm (extS (single p)) s) (sym (Fat-w (nsuc p)))
           (subst (λ u → app (Fat (wᶠ z) (renTm (extR (extR vs)) s) (nsuc (w p))) (var vz) ⟶* u)
                  eqS
                  (step (ξ-appˡ (natrec-suc _ _ _)) (step (β _ _) done)))
    where
      eqS : subTm (single (var vz))
              (subTm (extS (single (Fat (wᶠ z) (renTm (extR (extR vs)) s) (w p))))
                (subTm (extS (extS (single (w p)))) (renTm (extR vs) (renTm (extR (extR vs)) s))))
          ≡ subTm (extS (single p)) s
      eqS = trans (cong (subTm (single (var vz)))
                        (dropIH (Fat (wᶠ z) (renTm (extR (extR vs)) s) (w p)) (w p)
                                (renTm (extR (extR vs)) s)))
                  (trans (subTm-subTm (renTm (extR (extR vs)) s))
                         (trans (subTm-renTm s) (subTm-cong pt s)))
        where
          pt : ∀ x → _ ≡ _
          pt vz          = refl
          pt (vs vz)     = wk-single {v = var vz} (w p)
          pt (vs (vs x)) = refl

  dS : Γ ⊢ lam hs ∷ El (subTm (single (nsuc p)) d)
  dS = ⊢-cast (sym (cong El (peel (nsuc p))))
         (⊢conv (⊢lam (⊢tyIdN dm (⊢nsuc dp))
                      (⊢conv dhs (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ redS)))))
                (csymᵀ (decode (nsuc p))))

  rule : Prv Γ (Id (El a) (caseNat m z s) se)
  rule = close (⊢nsuc dp) de dS
