-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — the contraction table IS the kernel's `_⊳_`
-- (SPIKE-GENERIC-SYNTAX §7.5, E0).
--
-- `_⊳ᶜ_` reads `Spec/Contractions` as a relation: one constructor over
-- the table, every index a variable (Ford form: a computed index sticks
-- inversion, S9c), δ primitive. It is the kernel's `_⊳_` in both
-- directions, rule for rule. Every contraction reads to the letter but
-- two, each a substitution the kernel writes otherwise:
--   · `natrec-suc`'s step is ONE simultaneous substitution in the table
--     (`s[n, natrec z s n]`, as `iinst` since S10), two in the kernel;
--   · `tr-pw` applies its metavariables at other binders (`a 𝑣₁`,
--     `B 𝑣₁ 𝑣₁`), substitutions by variables, where the kernel renames
--     (`renTm vs`, `renTm pwShift`): `sub-ren`.
--
-- ★ Not (yet) the kernel's relation: with `_⊳_` itself defined this way,
--   determinism over every pair of `tr`/`ordtr`/`hrefl`'s contractions
--   checked 3.3× slower (SPIKE §7.5.2), so the hand-written relation stays
--   and the table is read through this bridge.
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
module DirectedHoTT.Spec.ContractionsR (𝒮 : Defs) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; subst; cong₂; _,_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.Unit using ( tt )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; Var; vz; vs )
import DirectedHoTT.Spec.Bind as G
open import DirectedHoTT.Spec.Syntax
  using ( KBSig; Srt; KCon; RTm; natrec; nsuc; subTm; extS; subTm-subTm; subTm-cong; ref; εwkTm; _<ˢ_
        ; Ren; Sub; renTm; var; lam; app; tr; ⌜Hom⌝ )
open import DirectedHoTT.Spec.Variance using ( pwBody; pwShift; ren-as-sub )
open import DirectedHoTT.Spec.Rules using ( Asg; _∷ᵃ_; []; ⟪_⟫; ⟪_⟫ᶠ )
open import DirectedHoTT.Spec.Base using ( single; single2; wk-single )
open import DirectedHoTT.Spec.Contractions
  using ( CIx; contraction; metas; lhs; rhs; sides; SidesOK
        ; c-β; c-βfst; c-βsnd; c-ordtr-z; c-ordtr-szz; c-ordtr-ssz; c-ordtr-szs; c-ordtr-sss
        ; c-tr-J-base; c-tr-J-Σ; c-tr-J-Unit; c-tr-J-Id; c-tr-J-IMu; c-tr-J-Fin; c-tr-taut; c-tr-J-Hom; c-tr-pw
        ; c-hrefl-pw; c-hrefl-Nat-z; c-hrefl-Nat-s; c-ap-J; c-jsub-refl; c-natrec-zero; c-natrec-suc; c-ι
        ; c-dpay-ι; c-dpay-σ; c-dpay-ρ; c-dih-ι; c-dih-σ; c-dih-ρ; c-fcase-z; c-fcase-s; c-psplit-β
        ; c-El-⌜base⌝; c-El-⌜Π⌝; c-El-⌜Σ⌝; c-El-⌜Hom⌝; c-El-⌜Id⌝; c-El-⌜Nat⌝; c-El-⌜IMu⌝; c-El-⌜Fin⌝; c-El-⌜Unit⌝
        ; c-DIh-ι; c-DIh-σ; c-DIh-ρ; c-Hom-Nat-z; c-Hom-Nat-sz; c-Hom-Nat-ss; c-Hom-U; c-Hom-Π )
open import DirectedHoTT.Spec.Reduction 𝒮 using ( _⊳_ ) renaming ( module _⊳_ to K )
open K

------------------------------------------------------------------------
-- The table's relation
------------------------------------------------------------------------

infix 3 _⊳ᶜ_
data _⊳ᶜ_ : ∀ {s : Srt} {Γ : Cx} → G.Tm KBSig s Γ → G.Tm KBSig s Γ → Set where
  ctr  : ∀ {s Γ} {t u : G.Tm KBSig s Γ} {c : KCon s} (r : CIx c)
         (θ : Asg Γ (metas (contraction r))) → SidesOK (sides (contraction r)) θ →
         t ≡ G.node c (⟪ lhs (contraction r) ⟫ᶠ θ) → u ≡ ⟪ rhs (contraction r) ⟫ θ → t ⊳ᶜ u
  δref : {Δ : Cx} (d : ℕ) → d <ˢ Defs.size 𝒮 → ref {Δ} d ⊳ᶜ εwkTm {Δ} (Defs.body 𝒮 d)

-- natrec's step: one simultaneous substitution is the kernel's two
natrec-suc-one : ∀ {Γ} (z : RTm Γ) (s : RTm ((Γ ∙) ∙)) (n : RTm Γ) →
                 subTm (single (natrec z s n)) (subTm (extS (single n)) s) ≡ subTm (single2 n (natrec z s n)) s
natrec-suc-one {Γ} z s n = trans (subTm-subTm s) (subTm-cong pw s)
  where
  pw : (x : Var ((Γ ∙) ∙)) → subTm (single (natrec z s n)) (extS (single n) x) ≡ single2 n (natrec z s n) x
  pw vz          = refl
  pw (vs vz)     = wk-single n
  pw (vs (vs x)) = refl

-- a substitution by variables is the renaming
sub-ren : ∀ {Δ Θ} (ρ : Ren Δ Θ) {σ : Sub Δ Θ} → (∀ x → σ x ≡ var (ρ x)) → (t : RTm Δ) → subTm σ t ≡ renTm ρ t
sub-ren ρ h t = trans (subTm-cong h t) (sym (ren-as-sub ρ t))

-- tr-pw's right side: the kernel's renamings are the table's applications
tr-pw-one : ∀ {Γ} (c a f : RTm (Γ ∙)) (e : RTm Γ) →
            lam (tr (⌜Hom⌝ (renTm pwShift (pwBody c)) (app (renTm vs a) (var (vs vz))) (var vz)) f (app (renTm vs e) (var vz)))
            ≡ ⟪ rhs (contraction c-tr-pw) ⟫ (c ∷ᵃ a ∷ᵃ f ∷ᵃ e ∷ᵃ pwBody c ∷ᵃ [])
tr-pw-one c a f e =
  cong₂ (λ X Y → lam (tr (⌜Hom⌝ X (app Y (var (vs vz))) (var vz)) f (app (renTm vs e) (var vz))))
        (sym (sub-ren pwShift (λ { vz → refl ; (vs vz) → refl ; (vs (vs x)) → refl }) (pwBody c)))
        (sym (sub-ren vs (λ { vz → refl ; (vs x) → refl }) a))

------------------------------------------------------------------------
-- Sound: every row of the table is a kernel contraction
------------------------------------------------------------------------

⊳ᶜ→⊳ : ∀ {s Γ} {t u : G.Tm KBSig s Γ} → t ⊳ᶜ u → t ⊳ u
⊳ᶜ→⊳ (ctr c-β (t ∷ᵃ u ∷ᵃ []) _ refl refl) = βʳ t u
⊳ᶜ→⊳ (ctr c-βfst (a ∷ᵃ b ∷ᵃ []) _ refl refl) = βfstʳ a b
⊳ᶜ→⊳ (ctr c-βsnd (a ∷ᵃ b ∷ᵃ []) _ refl refl) = βsndʳ a b
⊳ᶜ→⊳ (ctr c-ordtr-z (t ∷ᵃ u ∷ᵃ p ∷ᵃ q ∷ᵃ []) _ refl refl) = ordtr-zʳ t u p q
⊳ᶜ→⊳ (ctr c-ordtr-szz (a ∷ᵃ p ∷ᵃ q ∷ᵃ []) _ refl refl) = ordtr-szzʳ a p q
⊳ᶜ→⊳ (ctr c-ordtr-ssz (a ∷ᵃ t ∷ᵃ p ∷ᵃ q ∷ᵃ []) _ refl refl) = ordtr-sszʳ a t p q
⊳ᶜ→⊳ (ctr c-ordtr-szs (a ∷ᵃ u ∷ᵃ p ∷ᵃ q ∷ᵃ []) _ refl refl) = ordtr-szsʳ a u p q
⊳ᶜ→⊳ (ctr c-ordtr-sss (a ∷ᵃ t ∷ᵃ u ∷ᵃ p ∷ᵃ q ∷ᵃ []) _ refl refl) = ordtr-sssʳ a t u p q
⊳ᶜ→⊳ (ctr c-tr-J-base (c ∷ᵃ a ∷ᵃ m ∷ᵃ s ∷ᵃ e ∷ᵃ []) _ refl refl) = tr-J-baseʳ c a m s e
⊳ᶜ→⊳ (ctr c-tr-J-Σ (c ∷ᵃ a ∷ᵃ m ∷ᵃ c₁ ∷ᵃ c₂ ∷ᵃ s ∷ᵃ e ∷ᵃ []) _ refl refl) = tr-J-Σʳ c a m c₁ c₂ s e
⊳ᶜ→⊳ (ctr c-tr-J-Unit (c ∷ᵃ a ∷ᵃ m ∷ᵃ s ∷ᵃ e ∷ᵃ []) _ refl refl) = tr-J-Unitʳ c a m s e
⊳ᶜ→⊳ (ctr c-tr-J-Id (c ∷ᵃ a ∷ᵃ m ∷ᵃ c₁ ∷ᵃ a₁ ∷ᵃ b₁ ∷ᵃ s ∷ᵃ e ∷ᵃ []) _ refl refl) = tr-J-Idʳ c a m c₁ a₁ b₁ s e
⊳ᶜ→⊳ (ctr c-tr-J-IMu (I ∷ᵃ D ∷ᵃ i ∷ᵃ c ∷ᵃ a ∷ᵃ m ∷ᵃ s ∷ᵃ e ∷ᵃ []) _ refl refl) = tr-J-IMuʳ {I = I} {D = D} {iˣ = i} c a m s e
⊳ᶜ→⊳ (ctr c-tr-J-Fin (n ∷ᵃ c ∷ᵃ a ∷ᵃ m ∷ᵃ s ∷ᵃ e ∷ᵃ []) _ refl refl) = tr-J-Finʳ {n = n} c a m s e
⊳ᶜ→⊳ (ctr c-tr-taut (f ∷ᵃ e ∷ᵃ []) _ refl refl) = tr-tautʳ f e
⊳ᶜ→⊳ (ctr c-tr-J-Hom (c ∷ᵃ a ∷ᵃ m ∷ᵃ c₁ ∷ᵃ a₁ ∷ᵃ b₁ ∷ᵃ s ∷ᵃ e ∷ᵃ []) (h , tt) refl refl) = tr-J-Homʳ c a m c₁ a₁ b₁ s e h
⊳ᶜ→⊳ (ctr c-tr-pw (c ∷ᵃ a ∷ᵃ f ∷ᵃ e ∷ᵃ _ ∷ᵃ []) ((h , refl) , tt) refl refl) =
  subst (tr (⌜Hom⌝ c a (var vz)) (lam f) e ⊳_) (tr-pw-one c a f e) (tr-pwʳ c a f e h)
⊳ᶜ→⊳ (ctr c-hrefl-pw (C ∷ᵃ s ∷ᵃ _ ∷ᵃ []) ((h , refl) , tt) refl refl) = hrefl-pwʳ C s h
⊳ᶜ→⊳ (ctr c-hrefl-Nat-z ([]) _ refl refl) = hrefl-Nat-zʳ
⊳ᶜ→⊳ (ctr c-hrefl-Nat-s (m ∷ᵃ []) _ refl refl) = hrefl-Nat-sʳ m
⊳ᶜ→⊳ (ctr c-ap-J (cB ∷ᵃ b ∷ᵃ c₁ ∷ᵃ s ∷ᵃ []) (h , tt) refl refl) = ap-Jʳ cB b c₁ s h
⊳ᶜ→⊳ (ctr c-jsub-refl (d ∷ᵃ c ∷ᵃ s ∷ᵃ e ∷ᵃ []) _ refl refl) = jsub-reflʳ d c s e
⊳ᶜ→⊳ (ctr c-natrec-zero (z ∷ᵃ s ∷ᵃ []) _ refl refl) = natrec-zeroʳ z s
⊳ᶜ→⊳ (ctr c-natrec-suc (z ∷ᵃ s ∷ᵃ n ∷ᵃ []) _ refl refl) =
  subst (natrec z s (nsuc n) ⊳_) (natrec-suc-one z s n) (natrec-sucʳ z s n)
⊳ᶜ→⊳ (ctr c-ι (D ∷ᵃ i ∷ᵃ e ∷ᵃ p ∷ᵃ []) _ refl refl) = ιʳ D i e p
⊳ᶜ→⊳ (ctr c-dpay-ι (I ∷ᵃ D ∷ᵃ []) _ refl refl) = dpay-ιʳ I D
⊳ᶜ→⊳ (ctr c-dpay-σ (I ∷ᵃ D ∷ᵃ S ∷ᵃ f ∷ᵃ []) _ refl refl) = dpay-σʳ I D S f
⊳ᶜ→⊳ (ctr c-dpay-ρ (I ∷ᵃ D ∷ᵃ j ∷ᵃ C ∷ᵃ []) _ refl refl) = dpay-ρʳ I D j C
⊳ᶜ→⊳ (ctr c-dih-ι (D ∷ᵃ e ∷ᵃ p ∷ᵃ []) _ refl refl) = dih-ιʳ D e p
⊳ᶜ→⊳ (ctr c-dih-σ (D ∷ᵃ e ∷ᵃ S ∷ᵃ f ∷ᵃ p ∷ᵃ []) _ refl refl) = dih-σʳ D e S f p
⊳ᶜ→⊳ (ctr c-dih-ρ (D ∷ᵃ e ∷ᵃ j ∷ᵃ C ∷ᵃ p ∷ᵃ []) _ refl refl) = dih-ρʳ D e j C p
⊳ᶜ→⊳ (ctr c-fcase-z (a ∷ᵃ b ∷ᵃ []) _ refl refl) = fcase-zʳ a b
⊳ᶜ→⊳ (ctr c-fcase-s (t ∷ᵃ a ∷ᵃ b ∷ᵃ []) _ refl refl) = fcase-sʳ t a b
⊳ᶜ→⊳ (ctr c-psplit-β (b ∷ᵃ x ∷ᵃ y ∷ᵃ []) _ refl refl) = psplit-βʳ b x y
⊳ᶜ→⊳ (ctr c-El-⌜base⌝ ([]) _ refl refl) = El-⌜base⌝ʳ
⊳ᶜ→⊳ (ctr c-El-⌜Π⌝ (c ∷ᵃ d ∷ᵃ []) _ refl refl) = El-⌜Π⌝ʳ c d
⊳ᶜ→⊳ (ctr c-El-⌜Σ⌝ (c ∷ᵃ d ∷ᵃ []) _ refl refl) = El-⌜Σ⌝ʳ c d
⊳ᶜ→⊳ (ctr c-El-⌜Hom⌝ (c ∷ᵃ a ∷ᵃ b ∷ᵃ []) _ refl refl) = El-⌜Hom⌝ʳ c a b
⊳ᶜ→⊳ (ctr c-El-⌜Id⌝ (c ∷ᵃ a ∷ᵃ b ∷ᵃ []) _ refl refl) = El-⌜Id⌝ʳ c a b
⊳ᶜ→⊳ (ctr c-El-⌜Nat⌝ ([]) _ refl refl) = El-⌜Nat⌝ʳ
⊳ᶜ→⊳ (ctr c-El-⌜IMu⌝ (I ∷ᵃ D ∷ᵃ i ∷ᵃ []) _ refl refl) = El-⌜IMu⌝ʳ {I = I} {D = D} {i = i}
⊳ᶜ→⊳ (ctr c-El-⌜Fin⌝ (n ∷ᵃ []) _ refl refl) = El-⌜Fin⌝ʳ {n = n}
⊳ᶜ→⊳ (ctr c-El-⌜Unit⌝ ([]) _ refl refl) = El-⌜Unit⌝ʳ
⊳ᶜ→⊳ (ctr c-DIh-ι (D ∷ᵃ M ∷ᵃ p ∷ᵃ []) _ refl refl) = DIh-ιʳ D M p
⊳ᶜ→⊳ (ctr c-DIh-σ (D ∷ᵃ M ∷ᵃ S ∷ᵃ f ∷ᵃ p ∷ᵃ []) _ refl refl) = DIh-σʳ D M S f p
⊳ᶜ→⊳ (ctr c-DIh-ρ (D ∷ᵃ M ∷ᵃ j ∷ᵃ C ∷ᵃ p ∷ᵃ []) _ refl refl) = DIh-ρʳ D M j C p
⊳ᶜ→⊳ (ctr c-Hom-Nat-z (n ∷ᵃ []) _ refl refl) = Hom-Nat-zʳ n
⊳ᶜ→⊳ (ctr c-Hom-Nat-sz (m ∷ᵃ []) _ refl refl) = Hom-Nat-szʳ m
⊳ᶜ→⊳ (ctr c-Hom-Nat-ss (m ∷ᵃ n ∷ᵃ []) _ refl refl) = Hom-Nat-ssʳ m n
⊳ᶜ→⊳ (ctr c-Hom-U (c ∷ᵃ d ∷ᵃ []) _ refl refl) = Hom-Uʳ c d
⊳ᶜ→⊳ (ctr c-Hom-Π (A ∷ᵃ B ∷ᵃ f ∷ᵃ g ∷ᵃ []) _ refl refl) = Hom-Πʳ A B f g
⊳ᶜ→⊳ (δref d h) = δrefʳ d h

------------------------------------------------------------------------
-- Complete: every kernel contraction is a row of the table
------------------------------------------------------------------------

⊳→⊳ᶜ : ∀ {s Γ} {t u : G.Tm KBSig s Γ} → t ⊳ u → t ⊳ᶜ u
⊳→⊳ᶜ (βʳ t u) = ctr c-β (t ∷ᵃ u ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (βfstʳ a b) = ctr c-βfst (a ∷ᵃ b ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (βsndʳ a b) = ctr c-βsnd (a ∷ᵃ b ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (ordtr-zʳ t u p q) = ctr c-ordtr-z (t ∷ᵃ u ∷ᵃ p ∷ᵃ q ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (ordtr-szzʳ a p q) = ctr c-ordtr-szz (a ∷ᵃ p ∷ᵃ q ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (ordtr-sszʳ a t p q) = ctr c-ordtr-ssz (a ∷ᵃ t ∷ᵃ p ∷ᵃ q ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (ordtr-szsʳ a u p q) = ctr c-ordtr-szs (a ∷ᵃ u ∷ᵃ p ∷ᵃ q ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (ordtr-sssʳ a t u p q) = ctr c-ordtr-sss (a ∷ᵃ t ∷ᵃ u ∷ᵃ p ∷ᵃ q ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (tr-J-baseʳ c a m s e) = ctr c-tr-J-base (c ∷ᵃ a ∷ᵃ m ∷ᵃ s ∷ᵃ e ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (tr-J-Σʳ c a m c₁ c₂ s e) = ctr c-tr-J-Σ (c ∷ᵃ a ∷ᵃ m ∷ᵃ c₁ ∷ᵃ c₂ ∷ᵃ s ∷ᵃ e ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (tr-J-Unitʳ c a m s e) = ctr c-tr-J-Unit (c ∷ᵃ a ∷ᵃ m ∷ᵃ s ∷ᵃ e ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (tr-J-Idʳ c a m c₁ a₁ b₁ s e) = ctr c-tr-J-Id (c ∷ᵃ a ∷ᵃ m ∷ᵃ c₁ ∷ᵃ a₁ ∷ᵃ b₁ ∷ᵃ s ∷ᵃ e ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (tr-J-IMuʳ {I = I} {D = D} {iˣ = i} c a m s e) = ctr c-tr-J-IMu (I ∷ᵃ D ∷ᵃ i ∷ᵃ c ∷ᵃ a ∷ᵃ m ∷ᵃ s ∷ᵃ e ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (tr-J-Finʳ {n = n} c a m s e) = ctr c-tr-J-Fin (n ∷ᵃ c ∷ᵃ a ∷ᵃ m ∷ᵃ s ∷ᵃ e ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (tr-tautʳ f e) = ctr c-tr-taut (f ∷ᵃ e ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (tr-J-Homʳ c a m c₁ a₁ b₁ s e h) = ctr c-tr-J-Hom (c ∷ᵃ a ∷ᵃ m ∷ᵃ c₁ ∷ᵃ a₁ ∷ᵃ b₁ ∷ᵃ s ∷ᵃ e ∷ᵃ []) (h , tt) refl refl
⊳→⊳ᶜ (tr-pwʳ c a f e h) = ctr c-tr-pw (c ∷ᵃ a ∷ᵃ f ∷ᵃ e ∷ᵃ pwBody c ∷ᵃ []) ((h , refl) , tt) refl (tr-pw-one c a f e)
⊳→⊳ᶜ (hrefl-pwʳ C s h) = ctr c-hrefl-pw (C ∷ᵃ s ∷ᵃ pwBody C ∷ᵃ []) ((h , refl) , tt) refl refl
⊳→⊳ᶜ hrefl-Nat-zʳ = ctr c-hrefl-Nat-z ([]) tt refl refl
⊳→⊳ᶜ (hrefl-Nat-sʳ m) = ctr c-hrefl-Nat-s (m ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (ap-Jʳ cB b c₁ s h) = ctr c-ap-J (cB ∷ᵃ b ∷ᵃ c₁ ∷ᵃ s ∷ᵃ []) (h , tt) refl refl
⊳→⊳ᶜ (jsub-reflʳ d c s e) = ctr c-jsub-refl (d ∷ᵃ c ∷ᵃ s ∷ᵃ e ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (natrec-zeroʳ z s) = ctr c-natrec-zero (z ∷ᵃ s ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (natrec-sucʳ z s n) = ctr c-natrec-suc (z ∷ᵃ s ∷ᵃ n ∷ᵃ []) tt refl (natrec-suc-one z s n)
⊳→⊳ᶜ (ιʳ D i e p) = ctr c-ι (D ∷ᵃ i ∷ᵃ e ∷ᵃ p ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (dpay-ιʳ I D) = ctr c-dpay-ι (I ∷ᵃ D ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (dpay-σʳ I D S f) = ctr c-dpay-σ (I ∷ᵃ D ∷ᵃ S ∷ᵃ f ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (dpay-ρʳ I D j C) = ctr c-dpay-ρ (I ∷ᵃ D ∷ᵃ j ∷ᵃ C ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (dih-ιʳ D e p) = ctr c-dih-ι (D ∷ᵃ e ∷ᵃ p ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (dih-σʳ D e S f p) = ctr c-dih-σ (D ∷ᵃ e ∷ᵃ S ∷ᵃ f ∷ᵃ p ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (dih-ρʳ D e j C p) = ctr c-dih-ρ (D ∷ᵃ e ∷ᵃ j ∷ᵃ C ∷ᵃ p ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (fcase-zʳ a b) = ctr c-fcase-z (a ∷ᵃ b ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (fcase-sʳ t a b) = ctr c-fcase-s (t ∷ᵃ a ∷ᵃ b ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (psplit-βʳ b x y) = ctr c-psplit-β (b ∷ᵃ x ∷ᵃ y ∷ᵃ []) tt refl refl
⊳→⊳ᶜ El-⌜base⌝ʳ = ctr c-El-⌜base⌝ ([]) tt refl refl
⊳→⊳ᶜ (El-⌜Π⌝ʳ c d) = ctr c-El-⌜Π⌝ (c ∷ᵃ d ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (El-⌜Σ⌝ʳ c d) = ctr c-El-⌜Σ⌝ (c ∷ᵃ d ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (El-⌜Hom⌝ʳ c a b) = ctr c-El-⌜Hom⌝ (c ∷ᵃ a ∷ᵃ b ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (El-⌜Id⌝ʳ c a b) = ctr c-El-⌜Id⌝ (c ∷ᵃ a ∷ᵃ b ∷ᵃ []) tt refl refl
⊳→⊳ᶜ El-⌜Nat⌝ʳ = ctr c-El-⌜Nat⌝ ([]) tt refl refl
⊳→⊳ᶜ (El-⌜IMu⌝ʳ {I = I} {D = D} {i = i}) = ctr c-El-⌜IMu⌝ (I ∷ᵃ D ∷ᵃ i ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (El-⌜Fin⌝ʳ {n = n}) = ctr c-El-⌜Fin⌝ (n ∷ᵃ []) tt refl refl
⊳→⊳ᶜ El-⌜Unit⌝ʳ = ctr c-El-⌜Unit⌝ ([]) tt refl refl
⊳→⊳ᶜ (DIh-ιʳ D M p) = ctr c-DIh-ι (D ∷ᵃ M ∷ᵃ p ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (DIh-σʳ D M S f p) = ctr c-DIh-σ (D ∷ᵃ M ∷ᵃ S ∷ᵃ f ∷ᵃ p ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (DIh-ρʳ D M j C p) = ctr c-DIh-ρ (D ∷ᵃ M ∷ᵃ j ∷ᵃ C ∷ᵃ p ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (Hom-Nat-zʳ n) = ctr c-Hom-Nat-z (n ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (Hom-Nat-szʳ m) = ctr c-Hom-Nat-sz (m ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (Hom-Nat-ssʳ m n) = ctr c-Hom-Nat-ss (m ∷ᵃ n ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (Hom-Uʳ c d) = ctr c-Hom-U (c ∷ᵃ d ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (Hom-Πʳ A B f g) = ctr c-Hom-Π (A ∷ᵃ B ∷ᵃ f ∷ᵃ g ∷ᵃ []) tt refl refl
⊳→⊳ᶜ (δrefʳ d h) = δref d h
