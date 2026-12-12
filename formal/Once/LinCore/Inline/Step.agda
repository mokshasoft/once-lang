-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Inline.Step — plan 0.159, D753 (amended): THE INLINING
-- STEP, over the elaborator.
--
-- `Inline.Defs.inl bs e` replaces a reference `closure f` by the body kept for
-- `f` (`closed e_f`), at the reference's type, and leaves everything else as
-- it is. Its elaboration is therefore the original's with some leaves
-- `refIR T f ∘ terminal` replaced by `elaborate e_f ∘ terminal`; every other
-- former is the elaborator's own, clause for clause (`sim-inl`). So, over two
-- related call environments, the inlined term is `Sim` the original
-- (`Inline.Sim`) as soon as each kept body is `Sim` the reference it
-- replaces (`BodiesOK`), whatever the two allocation modes: the elaborator
-- reads its mode nowhere (`restrict-am`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.Denotation.DenotTrace using (CallEnv)
open import Once.Denotation.EvalRel using (RelEnv)

module Once.LinCore.Inline.Step (fmt : TargetNum) (ρ₁ ρ₂ : CallEnv) (re : RelEnv fmt ρ₁ ρ₂) where

open import Data.Nat using (zero; suc)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.String using (String)
import Data.String as Str
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe.Relation.Unary.All as MAll
open import Data.Bool using (if_then_else_)
open import Relation.Nullary using (Dec; yes; no; isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Once.Spec.Sub using (_<:_)

open import Once.Spec.Grade using (Zero; One; Many)
open import Once.Spec.Type using (Ty; Type)
open import Once.Spec.Name using (bare)
open import Once.Spec.Context using (Ctx; Usage; []; _⊑ᵘ_; _⊑∷_; _▸_; ∅; zeroUsage; _*ᵘ_)
open import Once.Context using (⟦_⟧ᶜ; _↾_; z≤z; z≤o; z≤m; o≤o; o≤m; m≤m; ⊑ᵘ-*Many; ⊑ᵘ-*One; ⊑ᵘ-+ˡ; ⊑ᵘ-+ʳ; ⊑ᵘ-trans; ⊑ᵘ-⊔ˡ; ⊑ᵘ-⊔ʳ; _⊔ᵘ_)
open import Once.Type.DecEq using (_≟T_)
open import Once.IR using (IR; AllocMode; _∘_; ⟨_,_⟩; fst; snd; terminal; initial; apply; curry)
open import Once.IRTy using (⌊_⌋)
open import Once.IR.Ref using (refIR)
open import Once.Surface.Syntax using (Expr)
open Once.Surface.Syntax.Expr
open import Once.Surface.Properties using (erase-arg-usage)
open import Once.Surface.CoerceIR using (runCoe-dec; voidFree?; VoidFree; coeIR; erase-eq)
open import Once.Surface.Elaborate using (elaborate; restrictEnv; bindEnv)
open import Once.LinCore.Inline.Defs using (Bodies; inl; atType; pick; find; orClosure)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Inline.Sim fmt ρ₁ ρ₂ (proj₂ re) using (Sim; s-sem; s-∘; s-pair; s-case; s-curry; sim-refl; sim-subst)

------------------------------------------------------------------------
-- 1. The elaborator reads its allocation mode nowhere.
------------------------------------------------------------------------

restrict-am : ∀ {mₜ n} {Γ : Ctx mₜ n} {Ψ Ψ′ : Usage n} (am₁ am₂ : AllocMode) (ule : Ψ′ ⊑ᵘ Ψ)
            → restrictEnv {Γ = Γ} am₁ ule ≡ restrictEnv {Γ = Γ} am₂ ule
restrict-am {Γ = ∅}     am₁ am₂ []           = refl
restrict-am {Γ = Γ ▸ A} am₁ am₂ (z≤z ⊑∷ ule) = restrict-am {Γ = Γ} am₁ am₂ ule
restrict-am {Γ = Γ ▸ A} am₁ am₂ (z≤o ⊑∷ ule) = cong (_∘ fst) (restrict-am {Γ = Γ} am₁ am₂ ule)
restrict-am {Γ = Γ ▸ A} am₁ am₂ (z≤m ⊑∷ ule) = cong (_∘ fst) (restrict-am {Γ = Γ} am₁ am₂ ule)
restrict-am {Γ = Γ ▸ A} am₁ am₂ (o≤o ⊑∷ ule) = cong (λ t → ⟨ t ∘ fst , snd ⟩) (restrict-am {Γ = Γ} am₁ am₂ ule)
restrict-am {Γ = Γ ▸ A} am₁ am₂ (o≤m ⊑∷ ule) = cong (λ t → ⟨ t ∘ fst , snd ⟩) (restrict-am {Γ = Γ} am₁ am₂ ule)
restrict-am {Γ = Γ ▸ A} am₁ am₂ (m≤m ⊑∷ ule) = cong (λ t → ⟨ t ∘ fst , snd ⟩) (restrict-am {Γ = Γ} am₁ am₂ ule)

------------------------------------------------------------------------
-- 2. ★ THE BODIES KEPT: each `Sim` the reference it replaces, at every mode.
------------------------------------------------------------------------

-- a body kept for `f` at `T`, against the reference it replaces
BodyOK : String → (Σ Type (λ T → Expr {0} ∅ [] T)) → Set
BodyOK f (T , b) = ∀ (am : AllocMode) → Sim (elaborate am b) (refIR T (bare f))

BodiesOK : Bodies → Set
BodiesOK = All (λ b → BodyOK (proj₁ b) (proj₂ b))

module _ (am₁ am₂ : AllocMode) (bs : Bodies) (hb : BodiesOK bs) where

  -- the body found for `x`, if any, is OK at `x`
  find-ok : ∀ (x : String) (cs : Bodies) → BodiesOK cs → MAll.All (BodyOK x) (find x cs)
  find-at : ∀ (x g : String) (tb : Σ Type (λ T → Expr {0} ∅ [] T)) (cs : Bodies) (d : Dec (x ≡ g))
          → BodyOK g tb → BodiesOK cs → MAll.All (BodyOK x) (if isYes d then just tb else find x cs)
  find-ok x []              []       = MAll.nothing
  find-ok x ((g , tb) ∷ cs) (h ∷ hs) = find-at x g tb cs (x Str.≟ g) h hs
  find-at x g tb cs (yes refl) h hs = MAll.just h
  find-at x g tb cs (no _)     h hs = find-ok x cs hs

  -- …and, at the reference's type, so is the body `pick` returns
  at-ok : ∀ (x : String) {T A : Type} (d : Dec (T ≡ A)) (b : Expr {0} ∅ [] T) → BodyOK x (T , b)
        → MAll.All (λ b′ → ∀ am → Sim (elaborate am b′) (refIR A (bare x))) (atType d b)
  at-ok x (yes refl) b h = MAll.just h
  at-ok x (no _)     b h = MAll.nothing

  pick-ok : ∀ (x : String) {m} (A : Ty m) (mb : Maybe (Σ Type (λ T → Expr {0} ∅ [] T))) → MAll.All (BodyOK x) mb
          → MAll.All (λ b′ → ∀ am → Sim (elaborate am b′) (refIR A (bare x))) (pick A mb)
  pick-ok x {zero}  A (just (T , b)) (MAll.just h) = at-ok x (T ≟T A) b h
  pick-ok x {zero}  A nothing        _             = MAll.nothing
  pick-ok x {suc _} A _              _             = MAll.nothing

  -- ★ THE STEP at a reference: it stays a call, or becomes the body it names
  or-sim : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (x : String) (mb : Maybe (Expr {m} ∅ [] A))
         → MAll.All (λ b′ → ∀ am → Sim (elaborate am b′) (refIR A (bare x))) mb
         → Sim (elaborate am₁ (orClosure {Γ = Γ} x mb)) (elaborate am₂ (closure {Γ = Γ} {A = A} x))
  or-sim x (just b) (MAll.just h) = s-∘ (h am₁) (sim-refl re terminal)
  or-sim x nothing  _             = sim-refl re _

  -- the environment plumbing at the two modes
  rE : ∀ {mₜ n} {Γ : Ctx mₜ n} {Ψ Ψ′ : Usage n} (ule : Ψ′ ⊑ᵘ Ψ) → Sim (restrictEnv {Γ = Γ} am₁ ule) (restrictEnv {Γ = Γ} am₂ ule)
  rE {Γ = Γ} ule = subst (Sim (restrictEnv {Γ = Γ} am₁ ule)) (restrict-am {Γ = Γ} am₁ am₂ ule) (sim-refl re (restrictEnv {Γ = Γ} am₁ ule))

  bE : ∀ {mₜ n} {Γ : Ctx mₜ n} {Ψ′ : Usage n} {A : Ty mₜ} (q : _) → Sim (bindEnv {Γ = Γ} {Ψ' = Ψ′} {A = A} am₁ q) (bindEnv {Γ = Γ} {Ψ' = Ψ′} {A = A} am₂ q)
  bE Zero = sim-refl re _
  bE One  = sim-refl re _
  bE Many = sim-refl re _

  -- a conversion, at a related operand
  rc-sim : ∀ {m} {A B : Ty m} {Z} (p : A <: B) (d : Dec (VoidFree p)) {f f′ : IR Z ⌊ A ⌋}
         → Sim f f′ → Sim (runCoe-dec p d f) (runCoe-dec p d f′)
  rc-sim {Z = Z} p (yes vf) s = sim-subst (λ _ → Z) (λ o → o) (erase-eq p vf) s
  rc-sim         p (no _)   s = s-∘ (sim-refl re (coeIR p)) s

  ----------------------------------------------------------------------
  -- 3. ★★ THE INLINED TERM IS `Sim` THE ORIGINAL, clause for clause.
  ----------------------------------------------------------------------

  sim-inl : ∀ {p : SrcPath} {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Sim (elaborate am₁ (inl bs p e)) (elaborate am₂ e)
  sim-inl {Γ = Γ} (var i) = sim-refl re _
  sim-inl (lam {q' = Zero} Zero _ e) = s-curry (s-∘ (sim-inl e) (sim-refl re fst))
  sim-inl (lam {q' = Zero} One  _ e) = s-curry (s-∘ (sim-inl e) (sim-refl re fst))
  sim-inl (lam {q' = Zero} Many _ e) = s-curry (s-∘ (sim-inl e) (sim-refl re fst))
  sim-inl (lam {q' = One}  One  _ e) = s-curry (sim-inl e)
  sim-inl (lam {q' = One}  Many _ e) = s-curry (sim-inl e)
  sim-inl (lam {q' = Many} Many _ e) = s-curry (sim-inl e)
  sim-inl {Γ = Γ} (comp' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} f g) =
    s-∘ (sim-refl re _) (s-pair (s-∘ (sim-inl f) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (Many *ᵘ Ψ₂))))
                                (s-∘ (sim-inl g) (rE {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (Many *ᵘ Ψ₂))))))
  sim-inl {Γ = Γ} (copair' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} f g) =
    s-∘ (sim-refl re _) (s-pair (s-∘ (sim-inl f) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ Ψ₂))) (s-∘ (sim-inl g) (rE {Γ = Γ} (⊑ᵘ-+ʳ Ψ₁ Ψ₂))))
  sim-inl {Γ = Γ} (fork' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} f g) =
    s-∘ (sim-refl re _) (s-pair (s-∘ (sim-inl f) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ Ψ₂))) (s-∘ (sim-inl g) (rE {Γ = Γ} (⊑ᵘ-+ʳ Ψ₁ Ψ₂))))
  sim-inl (curry' f) = s-∘ (sim-refl re _) (sim-inl f)
  sim-inl {Γ = Γ} (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {B = B} {q = Zero} f x) =
    sim-subst (λ Φ → ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋) (λ _ → ⌊ B ⌋) (sym (erase-arg-usage Ψ₁ Ψ₂))
              (s-∘ (sim-refl re apply) (s-pair (sim-inl f) (sim-refl re terminal)))
  sim-inl {Γ = Γ} (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = One} f x) =
    s-∘ (sim-refl re apply) (s-pair (s-∘ (sim-inl f) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (One *ᵘ Ψ₂))))
                                    (s-∘ (sim-inl x) (rE {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*One Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (One *ᵘ Ψ₂))))))
  sim-inl {Γ = Γ} (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = Many} f x) =
    s-∘ (sim-refl re apply) (s-pair (s-∘ (sim-inl f) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (Many *ᵘ Ψ₂))))
                                    (s-∘ (sim-inl x) (rE {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (Many *ᵘ Ψ₂))))))
  sim-inl {Γ = Γ} (effApp {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {B = B} {q = Zero} f x) =
    sim-subst (λ Φ → ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋) (λ _ → _) (sym (erase-arg-usage Ψ₁ Ψ₂))
              (s-curry (s-∘ (s-∘ (sim-refl re apply) (s-pair (sim-inl f) (sim-refl re terminal))) (sim-refl re fst)))
  sim-inl {Γ = Γ} (effApp {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = One} f x) =
    s-curry (s-∘ (s-∘ (sim-refl re apply)
                      (s-pair (s-∘ (sim-inl f) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (One *ᵘ Ψ₂))))
                              (s-∘ (sim-inl x) (rE {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*One Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (One *ᵘ Ψ₂)))))))
                 (sim-refl re fst))
  sim-inl {Γ = Γ} (effApp {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = Many} f x) =
    s-curry (s-∘ (s-∘ (sim-refl re apply)
                      (s-pair (s-∘ (sim-inl f) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (Many *ᵘ Ψ₂))))
                              (s-∘ (sim-inl x) (rE {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (Many *ᵘ Ψ₂)))))))
                 (sim-refl re fst))
  sim-inl {Γ = Γ} (pair {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} a b) =
    s-pair (s-∘ (sim-inl a) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ Ψ₂))) (s-∘ (sim-inl b) (rE {Γ = Γ} (⊑ᵘ-+ʳ Ψ₁ Ψ₂)))
  sim-inl (coerce p f) = rc-sim p (voidFree? p) (sim-inl f)
  sim-inl (fst' p) = s-∘ (sim-refl re fst) (sim-inl p)
  sim-inl (snd' p) = s-∘ (sim-refl re snd) (sim-inl p)
  sim-inl (inl' a) = s-∘ (sim-refl re _) (sim-inl a)
  sim-inl (inr' b) = s-∘ (sim-refl re _) (sim-inl b)
  sim-inl {Γ = Γ} (case' {Ψs = Ψs} {Ψₗ = Ψₗ} {Ψᵣ = Ψᵣ} {qℓ = qℓ} {qr = qr} {A = A} {B = B} s l r) =
    s-∘ (s-case (s-∘ (sim-inl l) (s-∘ (bE {Γ = Γ} {A = A} qℓ) (s-pair (s-∘ (rE {Γ = Γ} (⊑ᵘ-⊔ˡ Ψₗ Ψᵣ)) (sim-refl re fst)) (sim-refl re snd))))
                (s-∘ (sim-inl r) (s-∘ (bE {Γ = Γ} {A = B} qr) (s-pair (s-∘ (rE {Γ = Γ} (⊑ᵘ-⊔ʳ Ψₗ Ψᵣ)) (sim-refl re fst)) (sim-refl re snd)))))
        (s-∘ (sim-refl re _)
             (s-pair (rE {Γ = Γ} (⊑ᵘ-+ʳ Ψs (Ψₗ ⊔ᵘ Ψᵣ))) (s-∘ (sim-inl s) (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψs (Ψₗ ⊔ᵘ Ψᵣ))))))
  sim-inl unit = sim-refl re terminal
  sim-inl (absurd v) = s-∘ (sim-refl re initial) (sim-inl v)
  sim-inl {Γ = Γ} (let' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = Zero} {B = B} e1 e2) =
    sim-subst (λ Φ → ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋) (λ _ → ⌊ B ⌋) (sym (erase-arg-usage Ψ₂ Ψ₁)) (sim-inl e2)
  sim-inl {Γ = Γ} (let' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = One} {A = A} e1 e2) =
    s-∘ (sim-inl e2) (s-∘ (bE {Γ = Γ} {Ψ′ = Ψ₂} {A = A} One)
                          (s-pair (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₂ (One *ᵘ Ψ₁)))
                                  (s-∘ (sim-inl e1) (rE {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*One Ψ₁) (⊑ᵘ-+ʳ Ψ₂ (One *ᵘ Ψ₁)))))))
  sim-inl {Γ = Γ} (let' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = Many} {A = A} e1 e2) =
    s-∘ (sim-inl e2) (s-∘ (bE {Γ = Γ} {Ψ′ = Ψ₂} {A = A} Many)
                          (s-pair (rE {Γ = Γ} (⊑ᵘ-+ˡ Ψ₂ (Many *ᵘ Ψ₁)))
                                  (s-∘ (sim-inl e1) (rE {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₁) (⊑ᵘ-+ʳ Ψ₂ (Many *ᵘ Ψ₁)))))))
  sim-inl (int z)   = sim-refl re _
  sim-inl (float d) = sim-refl re _
  sim-inl (num h o e) = s-∘ (sim-refl re _) (sim-inl e)
  sim-inl (sigOp s c) = sim-refl re _
  sim-inl {Γ = Γ} (closure {A = A} x) = or-sim {Γ = Γ} x (pick A (find x bs)) (pick-ok x A (find x bs) (find-ok x bs hb))
  sim-inl (poly x T) = sim-refl re _
  sim-inl (closed e) = s-∘ (sim-inl e) (sim-refl re terminal)
  sim-inl (lift-morphism mp) = sim-refl re _
  sim-inl {Γ = Γ} (morph-app {Ψ = Ψ} mp x) =
    s-∘ (sim-refl re _) (s-∘ (sim-inl x) (rE {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*Many Ψ) (⊑ᵘ-+ʳ zeroUsage (Many *ᵘ Ψ)))))
  sim-inl (cata {Γ = Γ} {Ψ = Ψ} wfF alg) = s-∘ (sim-refl re _) (s-∘ (sim-inl alg) (rE {Γ = Γ} (⊑ᵘ-*Many Ψ)))
  sim-inl (ana {Γ = Γ} {Ψ = Ψ} wfF coalg) = s-∘ (sim-refl re _) (s-∘ (sim-inl coalg) (rE {Γ = Γ} (⊑ᵘ-*Many Ψ)))
  sim-inl (loop {Γ = Γ} {Ψ = Ψ} round) = s-∘ (sim-refl re _) (s-∘ (sim-inl round) (rE {Γ = Γ} (⊑ᵘ-*Many Ψ)))
