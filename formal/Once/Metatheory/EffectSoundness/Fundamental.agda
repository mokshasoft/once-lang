-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Metatheory.EffectSoundness.Fundamental — EFFECT SOUNDNESS, the
-- fundamental lemma over the elaborator (D753 amended, the user 2026-12-09).
--
--   fundamental : Refs QSig QRef QRef e → Q ⟦ Γ ↾ Ψ ⟧ᶜ γ
--               → QNow A (evalᴰ fmt ρ (elaborate am e) γ)
--
-- Evaluating an elaborated expression at a silent environment returns a
-- silent value AT ONCE: no event, no halt, no step. That is what the grades
-- promise (`TypeCheck.Table`): `app` takes only pure arrows; `effApp`, an
-- effectful `apply`, an acting `out`, `loop` and `ana` build suspensions;
-- the only steps are inside `Iter`, whose arrow is `eff`.
--
-- Its premises are the program's, at the references: each definition a
-- reference names returns silently at the reference's type (`QRef`, what a
-- linked table whose bodies are silent gives), and each FFI operation
-- returns silently at its declared type (`QSig`, what a world honouring the
-- declared contracts gives). Structural induction on the expression.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.Denotation.DenotTrace using (CallEnv)

module Once.Metatheory.EffectSoundness.Fundamental (fmt : TargetNum) (ρ : CallEnv) where

open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.String using (String)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong; cong₂)

open import Once.Spec.Grade using (mk-kind; Zero; One; Many; fin; pureᶠ; actᶠ; eff; Purity; Finite; EffGrade; eg-act; eg-eff; _⊑π_; ⊑-pure; ⊑-pa; ⊑-pe; ⊑-act; ⊑-ae; ⊑-eff; Quantity)
import Once.Spec.Type as T
open import Once.Spec.Type using (Ty; Type; Fun; KCtx; WFFun; Unit; Void; Int; Float; _*_; _+_; _⇒[_]_; μ; ν; b-Int; b-Float; b-Unit; b-+)
open import Once.Spec.Context using (Ctx; Usage; []; _∷_; _⊑ᵘ_; _⊑∷_; _▸_; ∅; lookup; singleUse; zeroUsage; _+ᵘ_; _*ᵘ_)
open import Once.Context using (⟦_⟧ᶜ; _↾_; z≤z; z≤o; z≤m; o≤o; o≤m; m≤m; ⊑ᵘ-*Many; ⊑ᵘ-*One; ⊑ᵘ-+ˡ; ⊑ᵘ-+ʳ; ⊑ᵘ-trans; ⊑ᵘ-⊔ˡ; ⊑ᵘ-⊔ʳ; _⊔ᵘ_)
open import Once.Spec.Name using (CanonicalName; bare)
open import Once.Spec.Sub using (_<:_; sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
open import Once.Spec.Theory using (Has; Sym; unary; binary; compare; symDom; symCod)
import Once.Spec.Theory as Th
open import Once.Type.Core using (wk₀)
open import Once.Type.Concrete using (IsConcrete)
open import Once.IRTy using (IRTy; ⌊_⌋; ⌈_⌉F; ⌊wk₀⌋; ⌊⟧T-commute; ⌈⟧TI-commute; eraseF; _⇛[_]_)
import Once.IRTy as I
open import Once.IRTy.WF using (wf-⌈⌉; wf-⌊⌋)
open import Once.IR using (IR; AllocMode; _∘_; ⟨_,_⟩; fst; snd; apply; curry; Cata; Ana; Out; In; terminal; case)
open import Once.IR.Ref using (refIR)
open import Once.Denotation.DenotTrace using (evalᴰ; cata-ev-algᴰ)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰ; ⟦_⟧ᴰᴵ)
open import Once.Denotation.ValueRel using (FRel; sem-cata-rel)
open import Once.Denotation.SurfaceRefs using (Refs)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞)
open import Once.IR.Semantics.Trace using (ret)
open import Once.IR.Semantics.StreamInf using (anaᴵ)
open import Once.Surface.Syntax using (Expr)
open Once.Surface.Syntax.Expr
open import Once.Surface.Map using (Map; mp-id; mp-fst; mp-snd; mp-terminal; mp-inl; mp-inr; mp-initial; mp-apply; mp-In; mp-Out; mp-toFloat)
open import Once.Surface.CoerceIR using (coeIR; wrapArr₀; wrapArr; VoidFree; vf-void; vf-unit; vf-int; vf-float; vf-var; vf-arr; vf-prod; vf-sum; vf-μ; vf-ν; erase-eq; runCoe-dec; voidFree?)
open import Once.Surface.Properties using (erase-arg-usage)
open import Once.Surface.Elaborate
  using (elaborate; projUsed; restrictEnv; bindEnv; distribute; distribIR; compIR; copairIR; forkIR; curryIR; cataM; anaM; loopM; sigOpIR; numIR)
open import Once.TypeCheck.Table using (mapIR)
open import Once.Metatheory.EffectSoundness.Predicate
open import Once.Metatheory.EffectSoundness.Layers using (q-in; seqF-quiet; q-out; q-ana; qs-ana)

private
  E : ∀ {A B : IRTy} → IR A B → ⟦ A ⟧ᴰᴵ → T∞ ⟦ B ⟧ᴰᴵ
  E = evalᴰ fmt ρ

------------------------------------------------------------------------
-- 1. ★ THE PREMISES, at the references.
------------------------------------------------------------------------

-- a definition's reference returns a silent value at once, at the reference's type
QRef : ∀ {m} → String → Ty m → Set
QRef x A = QNow A (evalᴰ fmt ρ (refIR A (bare x)) tt)

-- an FFI operation's elaboration returns a silent value at once, at its declared type
QSig : CanonicalName → Type → Set
QSig c A = ∀ (k : IsConcrete A) {m} {X : IRTy} (x : ⟦ X ⟧ᴰᴵ)
         → QNow {m} (wk₀ A) (evalᴰ fmt ρ (subst (IR X) (sym (⌊wk₀⌋ A)) (sigOpIR A c k)) x)

------------------------------------------------------------------------
-- 2. Casts of an IR term along its types.
------------------------------------------------------------------------

q-subst-usage : ∀ {m n} {Γ : Ctx m n} {Φ Φ′ : Usage n} {B : IRTy} {P : ⟦ B ⟧ᴰᴵ → Set} (eq : Φ ≡ Φ′) (ir : IR ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋ B)
              → (∀ γ → Q ⟦ Γ ↾ Φ ⟧ᶜ γ → Quiet P (E ir γ))
              → ∀ γ → Q ⟦ Γ ↾ Φ′ ⟧ᶜ γ → Quiet P (E (subst (λ Ψ → IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B) eq ir) γ)
q-subst-usage refl ir h = h

q-subst-cod : ∀ {X Y Y′ : IRTy} {P : ⟦ Y′ ⟧ᴰᴵ → Set} (eq : Y ≡ Y′) (ir : IR X Y) {x}
            → Quiet (λ v → P (subst ⟦_⟧ᴰᴵ eq v)) (E ir x) → Quiet P (E (subst (IR X) eq ir) x)
q-subst-cod refl ir q = q

q-subst-dom : ∀ {X X′ Y : IRTy} {P : ⟦ Y ⟧ᴰᴵ → Set} (eq : X ≡ X′) (ir : IR X Y) {x}
            → Quiet P (E ir (subst ⟦_⟧ᴰᴵ (sym eq) x)) → Quiet P (E (subst (λ o → IR o Y) eq ir) x)
q-subst-dom refl ir q = q

q-subst-dom₂ : ∀ {Z O O′ Y : IRTy} {P : ⟦ Y ⟧ᴰᴵ → Set} (eq : O ≡ O′) (ir : IR (Z I.* O) Y) {z l}
             → Quiet P (E ir (z , subst ⟦_⟧ᴰᴵ (sym eq) l)) → Quiet P (E (subst (λ o → IR (Z I.* o) Y) eq ir) (z , l))
q-subst-dom₂ refl ir q = q

-- a run cast along its value type
quiet-tr : ∀ {Y Y′ : IRTy} {P : ⟦ Y′ ⟧ᴰᴵ → Set} (eq : Y ≡ Y′) {r : T∞ ⟦ Y ⟧ᴰᴵ}
         → Quiet (λ v → P (subst ⟦_⟧ᴰᴵ eq v)) r → Quiet P (subst (λ Z → T∞ ⟦ Z ⟧ᴰᴵ) eq r)
quiet-tr refl q = q

------------------------------------------------------------------------
-- 3. The environment plumbing returns at once.
------------------------------------------------------------------------

q-proj : ∀ {m n} {Γ : Ctx m n} (i : Fin n) γ → Q ⟦ Γ ↾ singleUse i One ⟧ᶜ γ → QNow (lookup Γ i) (E (projUsed {Γ = Γ} i) γ)
q-proj {Γ = Γ ▸ A} zero    (γ , a) (_ , qa) = quiet _ refl qa
q-proj {Γ = Γ ▸ A} (suc i) γ       q        = q-proj {Γ = Γ} i γ q

q-restrict : ∀ {m n} {Γ : Ctx m n} {Ψ Ψ′ : Usage n} (am : AllocMode) (ule : Ψ′ ⊑ᵘ Ψ) γ
           → Q ⟦ Γ ↾ Ψ ⟧ᶜ γ → QNow ⟦ Γ ↾ Ψ′ ⟧ᶜ (E (restrictEnv {Γ = Γ} am ule) γ)
q-restrict {Γ = ∅}     am []           γ       q        = quiet _ refl q
q-restrict {Γ = Γ ▸ A} am (z≤z ⊑∷ ule) γ       q        = q-restrict {Γ = Γ} am ule γ q
q-restrict {Γ = Γ ▸ A} am (z≤o ⊑∷ ule) (γ , a) (q , _)  = quiet-≡ refl (q-restrict {Γ = Γ} am ule γ q)
q-restrict {Γ = Γ ▸ A} am (z≤m ⊑∷ ule) (γ , a) (q , _)  = quiet-≡ refl (q-restrict {Γ = Γ} am ule γ q)
q-restrict {Γ = Γ ▸ A} am (o≤o ⊑∷ ule) (γ , a) (q , qa) =
  quiet-bind (quiet-≡ refl (q-restrict {Γ = Γ} am ule γ q)) (λ δ qδ → quiet (δ , a) refl (qδ , qa))
q-restrict {Γ = Γ ▸ A} am (o≤m ⊑∷ ule) (γ , a) (q , qa) =
  quiet-bind (quiet-≡ refl (q-restrict {Γ = Γ} am ule γ q)) (λ δ qδ → quiet (δ , a) refl (qδ , qa))
q-restrict {Γ = Γ ▸ A} am (m≤m ⊑∷ ule) (γ , a) (q , qa) =
  quiet-bind (quiet-≡ refl (q-restrict {Γ = Γ} am ule γ q)) (λ δ qδ → quiet (δ , a) refl (qδ , qa))

-- a term run behind a narrowing of its environment
q-via : ∀ {m n} {Γ : Ctx m n} {Ψ Ψ′ : Usage n} {Y : IRTy} {P : ⟦ Y ⟧ᴰᴵ → Set} (am : AllocMode) (ule : Ψ′ ⊑ᵘ Ψ) (ir : IR ⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋ Y)
      → (∀ δ → Q ⟦ Γ ↾ Ψ′ ⟧ᶜ δ → Quiet P (E ir δ))
      → ∀ γ → Q ⟦ Γ ↾ Ψ ⟧ᶜ γ → Quiet P (E (ir ∘ restrictEnv {Γ = Γ} am ule) γ)
q-via {Γ = Γ} am ule ir h γ q = quiet-bind (q-restrict {Γ = Γ} am ule γ q) h

q-bindEnv : ∀ {m n} {Γ : Ctx m n} {Ψ′ : Usage n} {A : Ty m} (am : AllocMode) (qn : Quantity) v
          → Q (⟦ Γ ↾ Ψ′ ⟧ᶜ * A) v → QNow ⟦ (Γ ▸ A) ↾ (qn ∷ Ψ′) ⟧ᶜ (E (bindEnv {Γ = Γ} {A = A} am qn) v)
q-bindEnv am Zero v q = quiet _ refl (proj₁ q)
q-bindEnv am One  v q = quiet _ refl q
q-bindEnv am Many v q = quiet _ refl q

------------------------------------------------------------------------
-- 4. Closures: what a built closure promises, by its arrow's grade.
------------------------------------------------------------------------

q-lam₀ : ∀ {m} (π : Purity) {A B : Ty m} {f : ⊤ → T∞ ⟦ ⌊ B ⌋ ⟧ᴰᴵ} → QNow B (f tt) → Q (A ⇒[ mk-kind Zero π ] B) f
q-lam₀ (fin pureᶠ) q = q
q-lam₀ (fin actᶠ)  q = tt
q-lam₀ eff         q = tt

q-lam₁ : ∀ {m} (π : Purity) {A B : Ty m} {f : ⟦ ⌊ A ⌋ ⟧ᴰᴵ → T∞ ⟦ ⌊ B ⌋ ⟧ᴰᴵ} → (∀ a → Q A a → QNow B (f a)) → Q (A ⇒[ mk-kind One π ] B) f
q-lam₁ (fin pureᶠ) h = h
q-lam₁ (fin actᶠ)  h = tt
q-lam₁ eff         h = tt

q-lamω : ∀ {m} (π : Purity) {A B : Ty m} {f : ⟦ ⌊ A ⌋ ⟧ᴰᴵ → T∞ ⟦ ⌊ B ⌋ ⟧ᴰᴵ} → (∀ a → Q A a → QNow B (f a)) → Q (A ⇒[ mk-kind Many π ] B) f
q-lamω (fin pureᶠ) h = h
q-lamω (fin actᶠ)  h = tt
q-lamω eff         h = tt

-- an effectful arrow promises nothing
q-eff : ∀ {m} {π : Purity} (g : EffGrade π) {A B : Ty m} (f : ⟦ ⌊ A ⇒[ mk-kind Many π ] B ⌋ ⟧ᴰᴵ) → Q (A ⇒[ mk-kind Many π ] B) f
q-eff eg-act f = tt
q-eff eg-eff f = tt

-- a pure application of a silent closure to a silent argument
q-ap₀ : ∀ {m} {X : IRTy} {A B : Ty m} (f : IR X ⌊ A ⇒[ mk-kind Zero (fin pureᶠ) ] B ⌋) {γ}
      → QNow (A ⇒[ mk-kind Zero (fin pureᶠ) ] B) (E f γ) → QNow B (E (apply ∘ ⟨ f , terminal ⟩) γ)
q-ap₀ {A = A} {B} f qf =
  quiet-bind {P = λ v → Q (A ⇒[ mk-kind Zero (fin pureᶠ) ] B) (proj₁ v)}
    (quiet-bind qf (λ F qF → quiet (F , tt) refl qF)) (λ v qv → qv)

q-ap₁ : ∀ {m} {X : IRTy} {A B : Ty m} (f : IR X ⌊ A ⇒[ mk-kind One (fin pureᶠ) ] B ⌋) (x : IR X ⌊ A ⌋) {γ}
      → QNow (A ⇒[ mk-kind One (fin pureᶠ) ] B) (E f γ) → QNow A (E x γ) → QNow B (E (apply ∘ ⟨ f , x ⟩) γ)
q-ap₁ {A = A} {B} f x qf qx =
  quiet-bind {P = Q ((A ⇒[ mk-kind One (fin pureᶠ) ] B) * A)}
    (quiet-bind qf (λ F qF → quiet-bind qx (λ a qa → quiet _ refl (qF , qa)))) (λ v qv → proj₁ qv (proj₂ v) (proj₂ qv))

q-apω : ∀ {m} {X : IRTy} {A B : Ty m} (f : IR X ⌊ A ⇒[ mk-kind Many (fin pureᶠ) ] B ⌋) (x : IR X ⌊ A ⌋) {γ}
      → QNow (A ⇒[ mk-kind Many (fin pureᶠ) ] B) (E f γ) → QNow A (E x γ) → QNow B (E (apply ∘ ⟨ f , x ⟩) γ)
q-apω {A = A} {B} f x qf qx =
  quiet-bind {P = Q ((A ⇒[ mk-kind Many (fin pureᶠ) ] B) * A)}
    (quiet-bind qf (λ F qF → quiet-bind qx (λ a qa → quiet _ refl (qF , qa)))) (λ v qv → proj₁ qv (proj₂ v) (proj₂ qv))

-- a pair of silent runs
q-pair : ∀ {X : IRTy} {m} {A B : Ty m} (f : IR X ⌊ A ⌋) (g : IR X ⌊ B ⌋) {γ}
       → QNow A (E f γ) → QNow B (E g γ) → QNow (A * B) (E ⟨ f , g ⟩ γ)
q-pair f g qf qg = quiet-bind qf (λ b qb → quiet-bind qg (λ c qc → quiet _ refl (qb , qc)))

------------------------------------------------------------------------
-- 5. The closed combinators (D127): silent closures make silent closures.
------------------------------------------------------------------------

q-comp : ∀ {m} (am : AllocMode) (π : Purity) {A B C : Ty m} (F : ⟦ ⌊ B ⇒[ mk-kind Many π ] C ⌋ ⟧ᴰᴵ) (G : ⟦ ⌊ A ⇒[ mk-kind Many π ] B ⌋ ⟧ᴰᴵ)
       → Q (B ⇒[ mk-kind Many π ] C) F → Q (A ⇒[ mk-kind Many π ] B) G
       → QNow (A ⇒[ mk-kind Many π ] C) (E (compIR {π₁ = π} {π₂ = π} {π₃ = π} {A = ⌊ A ⌋} {B = ⌊ B ⌋} {C = ⌊ C ⌋} am) (F , G))
q-comp am (fin pureᶠ) {A} {B} {C} F G qF qG =
  quiet _ refl λ a qa →
    quiet-bind {P = Q ((B ⇒[ mk-kind Many (fin pureᶠ) ] C) * B)}
      (quiet-bind (quiet _ refl qF) (λ F′ qF′ → quiet-bind (quiet-≡ refl (qG a qa)) (λ b qb → quiet _ refl (qF′ , qb))))
      (λ v qv → proj₁ qv (proj₂ v) (proj₂ qv))
q-comp am (fin actᶠ)  F G qF qG = quiet _ refl tt
q-comp am eff         F G qF qG = quiet _ refl tt

q-copair : ∀ {m} (am : AllocMode) (π : Purity) {A B C : Ty m} (F : ⟦ ⌊ A ⇒[ mk-kind Many π ] C ⌋ ⟧ᴰᴵ) (G : ⟦ ⌊ B ⇒[ mk-kind Many π ] C ⌋ ⟧ᴰᴵ)
         → Q (A ⇒[ mk-kind Many π ] C) F → Q (B ⇒[ mk-kind Many π ] C) G
         → QNow ((A + B) ⇒[ mk-kind Many π ] C) (E (copairIR {π₁ = π} {π₂ = π} {π₃ = π} {A = ⌊ A ⌋} {B = ⌊ B ⌋} {C = ⌊ C ⌋} am) (F , G))
q-copair am (fin pureᶠ) F G qF qG =
  quiet _ refl λ { (inj₁ a) qa → quiet-≡ refl (qF a qa) ; (inj₂ b) qb → quiet-≡ refl (qG b qb) }
q-copair am (fin actᶠ)  F G qF qG = quiet _ refl tt
q-copair am eff         F G qF qG = quiet _ refl tt

q-fork : ∀ {m} (am : AllocMode) (π : Purity) {A B C : Ty m} (F : ⟦ ⌊ A ⇒[ mk-kind Many π ] B ⌋ ⟧ᴰᴵ) (G : ⟦ ⌊ A ⇒[ mk-kind Many π ] C ⌋ ⟧ᴰᴵ)
       → Q (A ⇒[ mk-kind Many π ] B) F → Q (A ⇒[ mk-kind Many π ] C) G
       → QNow (A ⇒[ mk-kind Many π ] (B * C)) (E (forkIR {π₁ = π} {π₂ = π} {π₃ = π} {A = ⌊ A ⌋} {B = ⌊ B ⌋} {C = ⌊ C ⌋} am) (F , G))
q-fork am (fin pureᶠ) F G qF qG =
  quiet _ refl λ a qa → quiet-bind (quiet-≡ refl (qF a qa)) (λ b qb → quiet-bind (quiet-≡ refl (qG a qa)) (λ c qc → quiet _ refl (qb , qc)))
q-fork am (fin actᶠ)  F G qF qG = quiet _ refl tt
q-fork am eff         F G qF qG = quiet _ refl tt

q-curry : ∀ {m} (am : AllocMode) (π₀ π : Purity) {A B C : Ty m} (F : ⟦ ⌊ (A * B) ⇒[ mk-kind Many π ] C ⌋ ⟧ᴰᴵ)
        → Q ((A * B) ⇒[ mk-kind Many π ] C) F
        → QNow (A ⇒[ mk-kind Many π₀ ] (B ⇒[ mk-kind Many π ] C)) (E (curryIR {π₁ = π} {π₂ = π₀} {π₃ = π} {A = ⌊ A ⌋} {B = ⌊ B ⌋} {C = ⌊ C ⌋} am) F)
q-curry am (fin pureᶠ) (fin pureᶠ) F qF = quiet _ refl λ a qa → quiet _ refl λ b qb → quiet-≡ refl (qF (a , b) (qa , qb))
q-curry am (fin pureᶠ) (fin actᶠ)  F qF = quiet _ refl λ a qa → quiet _ refl tt
q-curry am (fin pureᶠ) eff         F qF = quiet _ refl λ a qa → quiet _ refl tt
q-curry am (fin actᶠ)  π           F qF = quiet _ refl tt
q-curry am eff         π           F qF = quiet _ refl tt

------------------------------------------------------------------------
-- 6. Runs through a map of a value.
------------------------------------------------------------------------

quiet-fmap : ∀ {X Y : Set} {P : Y → Set} {f : X → Y} {m : T∞ X} → Quiet (λ x → P (f x)) m → Quiet P (fmap∞ f m)
quiet-fmap q = quiet-bind q (λ x p → quiet _ refl p)

------------------------------------------------------------------------
-- 7. The structure maps (`TypeCheck.Table.mapIR`).
------------------------------------------------------------------------

q-map : ∀ {m} {A B : Ty m} (mp : Map A B) a → Q A a → QNow B (E (mapIR mp) a)
q-map mp-id                a       q        = quiet _ refl q
q-map mp-fst               (a , b) (qa , _) = quiet _ refl qa
q-map mp-snd               (a , b) (_ , qb) = quiet _ refl qb
q-map mp-terminal          a       q        = quiet _ refl tt
q-map mp-inl               a       q        = quiet _ refl q
q-map mp-inr               b       q        = quiet _ refl q
q-map mp-initial           ()      q
q-map (mp-apply A B (fin pureᶠ)) (f , a) (qf , qa) = qf a qa
q-map (mp-apply A B (fin actᶠ))  (f , a) q         = quiet _ refl tt
q-map (mp-apply A B eff)         (f , a) q         = quiet _ refl tt
q-map (mp-In F w)          a       q        = q-subst-dom (sym (⌊⟧T-commute F (μ F))) (In (wf-⌊⌋ w)) (quiet _ refl tt)
q-map (mp-Out F pureᶠ w)   s       q        =
  q-subst-cod (sym (⌊⟧T-commute F (ν F pureᶠ))) (Out (wf-⌊⌋ w))
    (quiet-bind (QS.qs q) (λ l ql → quiet _ refl (q-out F w l ql)))
q-map (mp-Out F actᶠ w)    s       q        = quiet _ refl tt
q-map mp-toFloat           a       q        = quiet _ refl tt

------------------------------------------------------------------------
-- 8. Numerics: a primitive returns at once.
------------------------------------------------------------------------

q-bool : ∀ {m} v → Q {m} (Unit + Unit) v
q-bool (inj₁ _) = tt
q-bool (inj₂ _) = tt

q-bool-now : ∀ {m} {r : T∞ ⟦ ⌊ Unit {m} + Unit ⌋ ⟧ᴰᴵ} v → T∞.force r ≡ ret (inj₁ v) → QNow {m} (Unit + Unit) r
q-bool-now {m} v e = quiet v e (q-bool {m} v)

q-num : ∀ {m A U k} (h : Has A U) (o : Sym U k) x → QNow (symCod {m} A k) (E (numIR {m} h o) x)
q-num {A = Th.int}   {k = unary}   h o x = quiet _ refl tt
q-num {A = Th.int}   {k = binary}  h o x = quiet _ refl tt
q-num {m} {A = Th.int}   {k = compare} h o x = q-bool-now {m} _ refl
q-num {A = Th.float} {k = unary}   h o x = quiet _ refl tt
q-num {A = Th.float} {k = binary}  h o x = quiet _ refl tt
q-num {m} {A = Th.float} {k = compare} h o x = q-bool-now {m} _ refl

------------------------------------------------------------------------
-- 9. Subsumption: a coercion takes silent values to silent values.
------------------------------------------------------------------------

q-ν-up : ∀ {m} {F : Fun m} {f f′} → fin f ⊑π fin f′ → ∀ s → Q (ν F f) s → Q (ν F f′) s
q-ν-up ⊑-pure s q = q
q-ν-up ⊑-pa   s q = tt
q-ν-up ⊑-act  s q = tt

-- the coercion's arrow wrappers (`CoerceIR.wrapArr₀`, `wrapArr`)
q-wrap₀ : ∀ {m} {A A′ B B′ : Ty m} {π π′} (g : π ⊑π π′) (cb : IR ⌊ B ⌋ ⌊ B′ ⌋) (hb : ∀ y → Q B y → QNow B′ (E cb y)) (f : ⟦ ⌊ A ⇒[ mk-kind Zero π ] B ⌋ ⟧ᴰᴵ)
        → Q (A ⇒[ mk-kind Zero π ] B) f → QNow (A′ ⇒[ mk-kind Zero π′ ] B′) (E (wrapArr₀ {π = π} {π′ = π′} cb) f)
q-wrap₀ {B = B} {B′} ⊑-pure cb hb f qf = quiet _ refl (quiet-bind {P = Q B} {R = Q B′} qf hb)
q-wrap₀ ⊑-pa   cb hb f qf = quiet _ refl tt
q-wrap₀ ⊑-pe   cb hb f qf = quiet _ refl tt
q-wrap₀ ⊑-act  cb hb f qf = quiet _ refl tt
q-wrap₀ ⊑-ae   cb hb f qf = quiet _ refl tt
q-wrap₀ ⊑-eff  cb hb f qf = quiet _ refl tt

q-wrap-core : ∀ {m} {A A′ B B′ : Ty m} {π} (ca : IR ⌊ A′ ⌋ ⌊ A ⌋) (cb : IR ⌊ B ⌋ ⌊ B′ ⌋)
            → (∀ x → Q A′ x → QNow A (E ca x)) → (∀ y → Q B y → QNow B′ (E cb y))
            → ∀ (f : ⟦ ⌊ A ⌋ ⇛[ π ] ⌊ B ⌋ ⟧ᴰᴵ) → (∀ a → Q A a → QNow B (f a))
            → ∀ a′ → Q A′ a′ → QNow B′ (E (cb ∘ (apply {π = π} ∘ ⟨ fst , ca ∘ snd ⟩)) (f , a′))
q-wrap-core {A = A} {B = B} ca cb ha hb f qf a′ qa′ =
  quiet-bind
    (quiet-bind {P = λ v → (∀ a → Q A a → QNow B (proj₁ v a)) × Q A (proj₂ v)}
      (quiet-bind (quiet _ refl qf) (λ F qF → quiet-bind (quiet-bind (quiet _ refl qa′) ha) (λ c qc → quiet _ refl (qF , qc))))
      (λ v qv → proj₁ qv (proj₂ v) (proj₂ qv)))
    hb

q-wrap₁ : ∀ {m} {A A′ B B′ : Ty m} {π π′} (g : π ⊑π π′) (ca : IR ⌊ A′ ⌋ ⌊ A ⌋) (cb : IR ⌊ B ⌋ ⌊ B′ ⌋)
        → (∀ x → Q A′ x → QNow A (E ca x)) → (∀ y → Q B y → QNow B′ (E cb y)) → ∀ (f : ⟦ ⌊ A ⇒[ mk-kind One π ] B ⌋ ⟧ᴰᴵ)
        → Q (A ⇒[ mk-kind One π ] B) f → QNow (A′ ⇒[ mk-kind One π′ ] B′) (E (wrapArr {π = π} {π′ = π′} ca cb) f)
q-wrap₁ {A = A} {A′} {B} {B′} ⊑-pure ca cb ha hb f qf = quiet _ refl (q-wrap-core {A = A} {A′} {B} {B′} {π = fin pureᶠ} ca cb ha hb f qf)
q-wrap₁ ⊑-pa   ca cb ha hb f qf = quiet _ refl tt
q-wrap₁ ⊑-pe   ca cb ha hb f qf = quiet _ refl tt
q-wrap₁ ⊑-act  ca cb ha hb f qf = quiet _ refl tt
q-wrap₁ ⊑-ae   ca cb ha hb f qf = quiet _ refl tt
q-wrap₁ ⊑-eff  ca cb ha hb f qf = quiet _ refl tt

q-wrapω : ∀ {m} {A A′ B B′ : Ty m} {π π′} (g : π ⊑π π′) (ca : IR ⌊ A′ ⌋ ⌊ A ⌋) (cb : IR ⌊ B ⌋ ⌊ B′ ⌋)
        → (∀ x → Q A′ x → QNow A (E ca x)) → (∀ y → Q B y → QNow B′ (E cb y)) → ∀ (f : ⟦ ⌊ A ⇒[ mk-kind Many π ] B ⌋ ⟧ᴰᴵ)
        → Q (A ⇒[ mk-kind Many π ] B) f → QNow (A′ ⇒[ mk-kind Many π′ ] B′) (E (wrapArr {π = π} {π′ = π′} ca cb) f)
q-wrapω {A = A} {A′} {B} {B′} ⊑-pure ca cb ha hb f qf = quiet _ refl (q-wrap-core {A = A} {A′} {B} {B′} {π = fin pureᶠ} ca cb ha hb f qf)
q-wrapω ⊑-pa   ca cb ha hb f qf = quiet _ refl tt
q-wrapω ⊑-pe   ca cb ha hb f qf = quiet _ refl tt
q-wrapω ⊑-act  ca cb ha hb f qf = quiet _ refl tt
q-wrapω ⊑-ae   ca cb ha hb f qf = quiet _ refl tt
q-wrapω ⊑-eff  ca cb ha hb f qf = quiet _ refl tt

-- the coercion run as code (`runCoe`'s `no` branch)
q-coeIR : ∀ {m} {A B : Ty m} (p : A <: B) v → Q A v → QNow B (E (coeIR p) v)
q-coeIR sub-void ()
q-coeIR sub-var   v q = quiet _ refl q
q-coeIR sub-unit  v q = quiet _ refl q
q-coeIR sub-int   v q = quiet _ refl q
q-coeIR sub-float v q = quiet _ refl q
q-coeIR (sub-arr {A = A} {A′} {B} {B′} {q = Zero} a b g) f qf = q-wrap₀ {A = A} {A′} {B} {B′} g (coeIR b) (q-coeIR b) f qf
q-coeIR (sub-arr {A = A} {A′} {B} {B′} {q = One}  a b g) f qf = q-wrap₁ {A = A} {A′} {B} {B′} g (coeIR a) (coeIR b) (q-coeIR a) (q-coeIR b) f qf
q-coeIR (sub-arr {A = A} {A′} {B} {B′} {q = Many} a b g) f qf = q-wrapω {A = A} {A′} {B} {B′} g (coeIR a) (coeIR b) (q-coeIR a) (q-coeIR b) f qf
q-coeIR (sub-* a b) (x , y) (qx , qy) =
  quiet-bind (quiet-bind (quiet _ refl qx) (q-coeIR a))
    (λ u qu → quiet-bind (quiet-bind (quiet _ refl qy) (q-coeIR b)) (λ w qw → quiet _ refl (qu , qw)))
q-coeIR (sub-+ a b) (inj₁ x) q = quiet-bind (q-coeIR a x q) (λ u qu → quiet _ refl qu)
q-coeIR (sub-+ a b) (inj₂ y) q = quiet-bind (q-coeIR b y q) (λ u qu → quiet _ refl qu)
q-coeIR sub-μ     v q = quiet _ refl q
q-coeIR (sub-ν g) v q = quiet _ refl (q-ν-up g v q)

-- the coercion as a cast (`runCoe`'s `yes` branch): value transports along `erase-eq`
private
  cast-arr₀ : ∀ {π} {Y Y′ : IRTy} (e : Y ≡ Y′) (f : ⟦ I.Unit ⇛[ π ] Y ⟧ᴰᴵ) {P : ⟦ Y′ ⟧ᴰᴵ → Set}
            → Quiet (λ y → P (subst ⟦_⟧ᴰᴵ e y)) (f tt) → Quiet P (subst ⟦_⟧ᴰᴵ (cong (I.Unit ⇛[ π ]_) e) f tt)
  cast-arr₀ refl f q = q

  cast-arr : ∀ {π} {X X′ Y Y′ : IRTy} (d : X′ ≡ X) (e : Y ≡ Y′) (f : ⟦ X ⇛[ π ] Y ⟧ᴰᴵ) {P : ⟦ Y′ ⟧ᴰᴵ → Set} x′
           → Quiet (λ y → P (subst ⟦_⟧ᴰᴵ e y)) (f (subst ⟦_⟧ᴰᴵ d x′))
           → Quiet P (subst ⟦_⟧ᴰᴵ (cong₂ (λ x y → x ⇛[ π ] y) (sym d) e) f x′)
  cast-arr refl refl f x′ q = q

  cast× : ∀ {X X′ Y Y′ : IRTy} (d : X ≡ X′) (e : Y ≡ Y′) x y
        → subst ⟦_⟧ᴰᴵ (cong₂ I._*_ d e) (x , y) ≡ (subst ⟦_⟧ᴰᴵ d x , subst ⟦_⟧ᴰᴵ e y)
  cast× refl refl x y = refl

  cast⊎₁ : ∀ {X X′ Y Y′ : IRTy} (d : X ≡ X′) (e : Y ≡ Y′) x
         → subst ⟦_⟧ᴰᴵ (cong₂ I._+_ d e) (inj₁ x) ≡ inj₁ (subst ⟦_⟧ᴰᴵ d x)
  cast⊎₁ refl refl x = refl

  cast⊎₂ : ∀ {X X′ Y Y′ : IRTy} (d : X ≡ X′) (e : Y ≡ Y′) y
         → subst ⟦_⟧ᴰᴵ (cong₂ I._+_ d e) (inj₂ y) ≡ inj₂ (subst ⟦_⟧ᴰᴵ e y)
  cast⊎₂ refl refl y = refl

q-erase : ∀ {m} {A B : Ty m} (p : A <: B) (vf : VoidFree p) v → Q A v → Q B (subst ⟦_⟧ᴰᴵ (erase-eq p vf) v)
q-erase _ vf-void  v q = q
q-erase _ vf-unit  v q = q
q-erase _ vf-int   v q = q
q-erase _ vf-float v q = q
q-erase _ vf-var   v q = q
q-erase (sub-arr {q = Zero} {π = fin pureᶠ} a b g) (vf-arr va vb) f qf =
  cast-arr₀ (erase-eq b vb) f (quiet-map (λ {y} → q-erase b vb y) qf)
q-erase (sub-arr {q = One}  {π = fin pureᶠ} a b g) (vf-arr va vb) f qf = λ x′ qx′ →
  cast-arr (erase-eq a va) (erase-eq b vb) f x′ (quiet-map (λ {y} → q-erase b vb y) (qf _ (q-erase a va x′ qx′)))
q-erase (sub-arr {q = Many} {π = fin pureᶠ} a b g) (vf-arr va vb) f qf = λ x′ qx′ →
  cast-arr (erase-eq a va) (erase-eq b vb) f x′ (quiet-map (λ {y} → q-erase b vb y) (qf _ (q-erase a va x′ qx′)))
q-erase (sub-arr {q = Zero} {π = fin actᶠ} a b g) (vf-arr va vb) f qf = tt
q-erase (sub-arr {q = One}  {π = fin actᶠ} a b g) (vf-arr va vb) f qf = tt
q-erase (sub-arr {q = Many} {π = fin actᶠ} a b g) (vf-arr va vb) f qf = tt
q-erase (sub-arr {q = Zero} {π = eff} a b g) (vf-arr va vb) f qf = tt
q-erase (sub-arr {q = One}  {π = eff} a b g) (vf-arr va vb) f qf = tt
q-erase (sub-arr {q = Many} {π = eff} a b g) (vf-arr va vb) f qf = tt
q-erase {A = A₁ * A₂} {B = B₁ * B₂} (sub-* a b) (vf-prod va vb) (x , y) (qx , qy) =
  subst (Q (B₁ * B₂)) (sym (cast× (erase-eq a va) (erase-eq b vb) x y)) (q-erase a va x qx , q-erase b vb y qy)
q-erase {A = A₁ + A₂} {B = B₁ + B₂} (sub-+ a b) (vf-sum va vb) (inj₁ x) q =
  subst (Q (B₁ + B₂)) (sym (cast⊎₁ (erase-eq a va) (erase-eq b vb) x)) (q-erase a va x q)
q-erase {A = A₁ + A₂} {B = B₁ + B₂} (sub-+ a b) (vf-sum va vb) (inj₂ y) q =
  subst (Q (B₁ + B₂)) (sym (cast⊎₂ (erase-eq a va) (erase-eq b vb) y)) (q-erase b vb y q)
q-erase _ vf-μ v q = q
q-erase (sub-ν g) vf-ν v q = q-ν-up g v q

q-runCoe : ∀ {m} {A B : Ty m} {Z : IRTy} (p : A <: B) (d : Dec (VoidFree p)) (ir : IR Z ⌊ A ⌋) {γ}
         → QNow A (E ir γ) → QNow B (E (runCoe-dec p d ir) γ)
q-runCoe p (yes vf) ir q = q-subst-cod (erase-eq p vf) ir (quiet-map (λ {v} → q-erase p vf v) q)
q-runCoe p (no _)   ir q = quiet-bind q (q-coeIR p)

------------------------------------------------------------------------
-- 10. The recursion schemes' closures.
------------------------------------------------------------------------

-- a fold of a pure algebra over a value runs silently (`Cata`, by `sem-cata-rel`)
q-cata : ∀ {m} {Δ : KCtx m} {F : Fun m} {A : Ty m} (π : Purity) (wfF : WFFun Δ F) (am : AllocMode)
         (alg : ⟦ ⌊ T.⟦ F ⟧F A ⇒[ mk-kind Many π ] A ⌋ ⟧ᴰᴵ) → Q (T.⟦ F ⟧F A ⇒[ mk-kind Many π ] A) alg
       → QNow (μ F ⇒[ mk-kind Many π ] A) (E (cataM {π₁ = π} {π₂ = π} {F = F} {A = A} wfF am) alg)
q-cata {F = F} {A} (fin pureᶠ) wfF am alg qa =
  quiet _ refl λ x _ →
    sem-cata-rel (wf-⌈⌉ (wf-⌊⌋ wfF)) {R = λ a _ → QNow A a} {alg₁ = step} {alg₂ = step}
      (λ fr → quiet-bind (seqF-quiet ⌈ eraseF F ⌉F fr)
                (λ layer ql → q-subst-dom₂ {Z = ⌊ T.⟦ F ⟧F A ⌋ ⇛[ fin pureᶠ ] ⌊ A ⌋} {Y = ⌊ A ⌋} (⌊⟧T-commute F A) (apply {π = fin pureᶠ} ∘ ⟨ fst , snd ⟩)
                                (quiet-≡ refl (qa _ (q-in wfF A layer ql)))))
      x
  where
    alg′ : IR ((⌊ T.⟦ F ⟧F A ⌋ ⇛[ fin pureᶠ ] ⌊ A ⌋) I.* I.⟦ eraseF F ⟧TI ⌊ A ⌋) ⌊ A ⌋
    alg′ = subst (λ o → IR ((⌊ T.⟦ F ⟧F A ⌋ ⇛[ fin pureᶠ ] ⌊ A ⌋) I.* o) ⌊ A ⌋) (⌊⟧T-commute F A) (apply {π = fin pureᶠ} ∘ ⟨ fst , snd ⟩)
    step = cata-ev-algᴰ fmt ρ {F = eraseF F} {E = ⌊ T.⟦ F ⟧F A ⌋ ⇛[ fin pureᶠ ] ⌊ A ⌋} {C = ⌊ A ⌋} (wf-⌊⌋ wfF) alg′ alg
q-cata (fin actᶠ) wfF am alg qa = quiet _ refl tt
q-cata eff        wfF am alg qa = quiet _ refl tt

-- an unfold of a pure coalgebra is a pure stream (`Ana`, by `qs-ana`)
q-unfold : ∀ {m} {Δ : KCtx m} {F : Fun m} {A : Ty m} (π₀ : Purity) (φ : Finite) (wfF : WFFun Δ F) (am : AllocMode)
           (co : ⟦ ⌊ A ⇒[ mk-kind Many (fin φ) ] T.⟦ F ⟧F A ⌋ ⟧ᴰᴵ) → Q (A ⇒[ mk-kind Many (fin φ) ] T.⟦ F ⟧F A) co
         → QNow (A ⇒[ mk-kind Many π₀ ] ν F φ) (E (anaM {π₁ = fin φ} {π₂ = π₀} {F = F} {A = A} {φ = φ} wfF am) co)
q-unfold {F = F} {A} (fin pureᶠ) pureᶠ wfF am co qc =
  quiet _ refl λ a qa → quiet _ refl (qs-ana hc a qa)
  where
    hc = λ x qx → quiet-fmap (quiet-fmap
           (q-subst-cod {X = (⌊ A ⌋ ⇛[ fin pureᶠ ] ⌊ T.⟦ F ⟧F A ⌋) I.* ⌊ A ⌋} (⌊⟧T-commute F A) (apply {π = fin pureᶠ} ∘ ⟨ fst , snd ⟩)
             (quiet-map (λ {v} → q-ana wfF A v) (quiet-≡ refl (qc x qx)))))
q-unfold (fin pureᶠ) actᶠ wfF am co qc = quiet _ refl λ a qa → quiet _ refl tt
q-unfold (fin actᶠ)  φ    wfF am co qc = quiet _ refl tt
q-unfold eff         φ    wfF am co qc = quiet _ refl tt

------------------------------------------------------------------------
-- 11. A case's arms, behind the distributivity map.
------------------------------------------------------------------------

q-dist : ∀ {m} {G A B : Ty m} (am : AllocMode) v → Q (G * (A + B)) v → QNow ((G * A) + (G * B)) (E (distribute {⌊ G ⌋} {⌊ A ⌋} {⌊ B ⌋} am) v)
q-dist {G = G} {A} {B} am (δ , inj₁ a) q = quiet _ refl q
q-dist {G = G} {A} {B} am (δ , inj₂ b) q = quiet _ refl q

q-case : ∀ {m} {X : IRTy} {G A B C : Ty m} (am : AllocMode) (fl : IR ⌊ G * A ⌋ ⌊ C ⌋) (fr : IR ⌊ G * B ⌋ ⌊ C ⌋) (p : IR X ⌊ G * (A + B) ⌋) {γ}
       → (∀ v → Q (G * A) v → QNow C (E fl v)) → (∀ v → Q (G * B) v → QNow C (E fr v))
       → QNow (G * (A + B)) (E p γ) → QNow C (E (case fl fr ∘ (distribute am ∘ p)) γ)
q-case {G = G} {A} {B} am fl fr p hl hr qp =
  quiet-bind (quiet-bind qp (q-dist {G = G} {A} {B} am)) (λ { (inj₁ w) qw → hl w qw ; (inj₂ w) qw → hr w qw })

q-void : ∀ {X : IRTy} {P : ⟦ X ⟧ᴰᴵ → Set} (v : ⟦ I.Void ⟧ᴰᴵ) → Quiet P (E (Once.IR.initial {X}) v)
q-void ()

------------------------------------------------------------------------
-- 12. ★ THE FUNDAMENTAL LEMMA.
------------------------------------------------------------------------

fundamental : ∀ (am : AllocMode) {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A)
            → Refs QSig QRef QRef e → ∀ γ → Q ⟦ Γ ↾ Ψ ⟧ᶜ γ → QNow A (E (elaborate am e) γ)
fundamental am {Γ = Γ} (var i) _ γ qγ = q-proj {Γ = Γ} i γ qγ
fundamental am (lam {q' = Zero} {π = π} Zero _ e) r γ qγ = quiet _ refl (q-lam₀ π (quiet-≡ refl (fundamental am e r γ qγ)))
fundamental am (lam {q' = Zero} {π = π} One  _ e) r γ qγ = quiet _ refl (q-lam₁ π (λ a qa → quiet-≡ refl (fundamental am e r γ qγ)))
fundamental am (lam {q' = Zero} {π = π} Many _ e) r γ qγ = quiet _ refl (q-lamω π (λ a qa → quiet-≡ refl (fundamental am e r γ qγ)))
fundamental am (lam {q' = One}  {π = π} One  _ e) r γ qγ = quiet _ refl (q-lam₁ π (λ a qa → fundamental am e r (γ , a) (qγ , qa)))
fundamental am (lam {q' = One}  {π = π} Many _ e) r γ qγ = quiet _ refl (q-lamω π (λ a qa → fundamental am e r (γ , a) (qγ , qa)))
fundamental am (lam {q' = Many} {π = π} Many _ e) r γ qγ = quiet _ refl (q-lamω π (λ a qa → fundamental am e r (γ , a) (qγ , qa)))
fundamental am {Γ = Γ} (comp' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B} {C} {π} f g) (rf , rg) γ qγ =
  quiet-bind
    (q-pair {A = B ⇒[ mk-kind Many π ] C} {B = A ⇒[ mk-kind Many π ] B} (elaborate am f ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (Many *ᵘ Ψ₂))) (elaborate am g ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (Many *ᵘ Ψ₂))))
      (q-via {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (Many *ᵘ Ψ₂)) (elaborate am f) (fundamental am f rf) γ qγ)
      (q-via {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (Many *ᵘ Ψ₂))) (elaborate am g) (fundamental am g rg) γ qγ))
    (λ v qv → q-comp am π {A} {B} {C} (proj₁ v) (proj₂ v) (proj₁ qv) (proj₂ qv))
fundamental am {Γ = Γ} (copair' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B} {C} {π} f g) (rf , rg) γ qγ =
  quiet-bind
    (q-pair {A = A ⇒[ mk-kind Many π ] C} {B = B ⇒[ mk-kind Many π ] C} (elaborate am f ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ Ψ₂)) (elaborate am g ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ʳ Ψ₁ Ψ₂))
      (q-via {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ Ψ₂) (elaborate am f) (fundamental am f rf) γ qγ)
      (q-via {Γ = Γ} am (⊑ᵘ-+ʳ Ψ₁ Ψ₂) (elaborate am g) (fundamental am g rg) γ qγ))
    (λ v qv → q-copair am π {A} {B} {C} (proj₁ v) (proj₂ v) (proj₁ qv) (proj₂ qv))
fundamental am {Γ = Γ} (fork' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B} {C} {π} f g) (rf , rg) γ qγ =
  quiet-bind
    (q-pair {A = A ⇒[ mk-kind Many π ] B} {B = A ⇒[ mk-kind Many π ] C} (elaborate am f ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ Ψ₂)) (elaborate am g ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ʳ Ψ₁ Ψ₂))
      (q-via {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ Ψ₂) (elaborate am f) (fundamental am f rf) γ qγ)
      (q-via {Γ = Γ} am (⊑ᵘ-+ʳ Ψ₁ Ψ₂) (elaborate am g) (fundamental am g rg) γ qγ))
    (λ v qv → q-fork am π {A} {B} {C} (proj₁ v) (proj₂ v) (proj₁ qv) (proj₂ qv))
fundamental am (curry' {A = A} {B} {C} {π₀} {π} f) rf γ qγ =
  quiet-bind (fundamental am f rf γ qγ) (λ F qF → q-curry am π₀ π {A} {B} {C} F qF)
fundamental am {Γ = Γ} (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B} {q = Zero} f x) (rf , rx) γ qγ =
  q-subst-usage {Γ = Γ} (sym (erase-arg-usage Ψ₁ Ψ₂)) (apply ∘ ⟨ elaborate am f , terminal ⟩)
    (λ δ qδ → q-ap₀ {A = A} {B} (elaborate am f) (fundamental am f rf δ qδ)) γ qγ
fundamental am {Γ = Γ} (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B} {q = One} f x) (rf , rx) γ qγ =
  q-ap₁ {A = A} {B} (elaborate am f ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (One *ᵘ Ψ₂))) (elaborate am x ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*One Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (One *ᵘ Ψ₂))))
    (q-via {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (One *ᵘ Ψ₂)) (elaborate am f) (fundamental am f rf) γ qγ)
    (q-via {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*One Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (One *ᵘ Ψ₂))) (elaborate am x) (fundamental am x rx) γ qγ)
fundamental am {Γ = Γ} (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B} {q = Many} f x) (rf , rx) γ qγ =
  q-apω {A = A} {B} (elaborate am f ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (Many *ᵘ Ψ₂))) (elaborate am x ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (Many *ᵘ Ψ₂))))
    (q-via {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (Many *ᵘ Ψ₂)) (elaborate am f) (fundamental am f rf) γ qγ)
    (q-via {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (Many *ᵘ Ψ₂))) (elaborate am x) (fundamental am x rx) γ qγ)
fundamental am {Γ = Γ} (effApp {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B} {q = Zero} {π} {g} f x) _ γ qγ =
  q-subst-usage {Γ = Γ} (sym (erase-arg-usage Ψ₁ Ψ₂)) (curry ((apply ∘ ⟨ elaborate am f , terminal ⟩) ∘ fst))
    (λ δ qδ → quiet _ refl (q-eff g {A = Unit} {B = B} _)) γ qγ
fundamental am (effApp {B = B} {q = One}  {π} {g} f x) _ γ qγ = quiet _ refl (q-eff g {A = Unit} {B = B} _)
fundamental am (effApp {B = B} {q = Many} {π} {g} f x) _ γ qγ = quiet _ refl (q-eff g {A = Unit} {B = B} _)
fundamental am {Γ = Γ} (pair {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B} a b) (ra , rb) γ qγ =
  q-pair {A = A} {B = B} (elaborate am a ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ Ψ₂)) (elaborate am b ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ʳ Ψ₁ Ψ₂))
    (q-via {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ Ψ₂) (elaborate am a) (fundamental am a ra) γ qγ)
    (q-via {Γ = Γ} am (⊑ᵘ-+ʳ Ψ₁ Ψ₂) (elaborate am b) (fundamental am b rb) γ qγ)
fundamental am (coerce p e) r γ qγ = q-runCoe p (voidFree? p) (elaborate am e) (fundamental am e r γ qγ)
fundamental am (fst' p) r γ qγ = quiet-bind (fundamental am p r γ qγ) (λ v qv → quiet _ refl (proj₁ qv))
fundamental am (snd' p) r γ qγ = quiet-bind (fundamental am p r γ qγ) (λ v qv → quiet _ refl (proj₂ qv))
fundamental am (inl' a) r γ qγ = quiet-bind (fundamental am a r γ qγ) (λ v qv → quiet _ refl qv)
fundamental am (inr' b) r γ qγ = quiet-bind (fundamental am b r γ qγ) (λ v qv → quiet _ refl qv)
fundamental am {Γ = Γ} (case' {Ψs = Ψs} {Ψₗ = Ψₗ} {Ψᵣ = Ψᵣ} {qℓ = qℓ} {qr = qr} {A = A} {B = B} {C = C} s l r) (rs , rl , rr) γ qγ =
  q-case {G = ⟦ Γ ↾ (Ψₗ ⊔ᵘ Ψᵣ) ⟧ᶜ} {A = A} {B = B} {C = C} am
    (elaborate am l ∘ bindEnv {Γ = Γ} {A = A} am qℓ ∘ ⟨ restrictEnv {Γ = Γ} am (⊑ᵘ-⊔ˡ Ψₗ Ψᵣ) ∘ fst , snd ⟩)
    (elaborate am r ∘ bindEnv {Γ = Γ} {A = B} am qr ∘ ⟨ restrictEnv {Γ = Γ} am (⊑ᵘ-⊔ʳ Ψₗ Ψᵣ) ∘ fst , snd ⟩)
    ⟨ restrictEnv {Γ = Γ} am (⊑ᵘ-+ʳ Ψs (Ψₗ ⊔ᵘ Ψᵣ)) , elaborate am s ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψs (Ψₗ ⊔ᵘ Ψᵣ)) ⟩
    (λ { (δ , a) (qδ , qa) →
      quiet-bind
        (quiet-bind
          (q-pair {A = ⟦ Γ ↾ Ψₗ ⟧ᶜ} {B = A} (restrictEnv {Γ = Γ} am (⊑ᵘ-⊔ˡ Ψₗ Ψᵣ) ∘ fst) snd (quiet-≡ refl (q-restrict {Γ = Γ} am (⊑ᵘ-⊔ˡ Ψₗ Ψᵣ) δ qδ)) (quiet _ refl qa))
          (q-bindEnv {Γ = Γ} {Ψ′ = Ψₗ} {A = A} am qℓ))
        (fundamental am l rl) })
    (λ { (δ , b) (qδ , qb) →
      quiet-bind
        (quiet-bind
          (q-pair {A = ⟦ Γ ↾ Ψᵣ ⟧ᶜ} {B = B} (restrictEnv {Γ = Γ} am (⊑ᵘ-⊔ʳ Ψₗ Ψᵣ) ∘ fst) snd (quiet-≡ refl (q-restrict {Γ = Γ} am (⊑ᵘ-⊔ʳ Ψₗ Ψᵣ) δ qδ)) (quiet _ refl qb))
          (q-bindEnv {Γ = Γ} {Ψ′ = Ψᵣ} {A = B} am qr))
        (fundamental am r rr) })
    (q-pair {A = ⟦ Γ ↾ (Ψₗ ⊔ᵘ Ψᵣ) ⟧ᶜ} {B = A + B} (restrictEnv {Γ = Γ} am (⊑ᵘ-+ʳ Ψs (Ψₗ ⊔ᵘ Ψᵣ))) (elaborate am s ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψs (Ψₗ ⊔ᵘ Ψᵣ)))
      (q-restrict {Γ = Γ} am (⊑ᵘ-+ʳ Ψs (Ψₗ ⊔ᵘ Ψᵣ)) γ qγ)
      (q-via {Γ = Γ} am (⊑ᵘ-+ˡ Ψs (Ψₗ ⊔ᵘ Ψᵣ)) (elaborate am s) (fundamental am s rs) γ qγ))
fundamental am unit _ γ qγ = quiet _ refl tt
fundamental am (absurd {A = A} v) r γ qγ = quiet-bind (fundamental am v r γ qγ) (λ u _ → q-void {X = ⌊ A ⌋} u)
fundamental am {Γ = Γ} (let' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = Zero} e1 e2) (_ , r2) γ qγ =
  q-subst-usage {Γ = Γ} (sym (erase-arg-usage Ψ₂ Ψ₁)) (elaborate am e2) (fundamental am e2 r2) γ qγ
fundamental am {Γ = Γ} (let' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = One} {A = A} e1 e2) (r1 , r2) γ qγ =
  quiet-bind
    (quiet-bind
      (q-pair {A = ⟦ Γ ↾ Ψ₂ ⟧ᶜ} {B = A} (restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₂ (One *ᵘ Ψ₁))) (elaborate am e1 ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*One Ψ₁) (⊑ᵘ-+ʳ Ψ₂ (One *ᵘ Ψ₁))))
        (q-restrict {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₂ (One *ᵘ Ψ₁)) γ qγ)
        (q-via {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*One Ψ₁) (⊑ᵘ-+ʳ Ψ₂ (One *ᵘ Ψ₁))) (elaborate am e1) (fundamental am e1 r1) γ qγ))
      (q-bindEnv {Γ = Γ} {Ψ′ = Ψ₂} {A = A} am One))
    (fundamental am e2 r2)
fundamental am {Γ = Γ} (let' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = Many} {A = A} e1 e2) (r1 , r2) γ qγ =
  quiet-bind
    (quiet-bind
      (q-pair {A = ⟦ Γ ↾ Ψ₂ ⟧ᶜ} {B = A} (restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₂ (Many *ᵘ Ψ₁))) (elaborate am e1 ∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₁) (⊑ᵘ-+ʳ Ψ₂ (Many *ᵘ Ψ₁))))
        (q-restrict {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₂ (Many *ᵘ Ψ₁)) γ qγ)
        (q-via {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₁) (⊑ᵘ-+ʳ Ψ₂ (Many *ᵘ Ψ₁))) (elaborate am e1) (fundamental am e1 r1) γ qγ))
      (q-bindEnv {Γ = Γ} {Ψ′ = Ψ₂} {A = A} am Many))
    (fundamental am e2 r2)
fundamental am (int n)   _ γ qγ = quiet _ refl tt
fundamental am (float d) _ γ qγ = quiet _ refl tt
fundamental am (num h o e) r γ qγ = quiet-bind (fundamental am e r γ qγ) (λ v _ → q-num h o v)
fundamental am (sigOp name c) qs γ qγ = qs c γ
fundamental am (closure x) qr γ qγ = quiet-≡ refl qr
fundamental am (poly x T) qr γ qγ = quiet-≡ refl qr
fundamental am (closed e) r γ qγ = quiet-≡ refl (fundamental am e r tt tt)
fundamental am (lift-morphism {π = fin pureᶠ} mp) _ γ qγ = quiet _ refl (λ a qa → quiet-≡ refl (q-map mp a qa))
fundamental am (lift-morphism {π = fin actᶠ}  mp) _ γ qγ = quiet _ refl tt
fundamental am (lift-morphism {π = eff}       mp) _ γ qγ = quiet _ refl tt
fundamental am {Γ = Γ} (morph-app {Ψ = Ψ} mp x) (_ , rx) γ qγ =
  quiet-bind (q-via {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ) (⊑ᵘ-+ʳ zeroUsage (Many *ᵘ Ψ))) (elaborate am x) (fundamental am x rx) γ qγ)
    (q-map mp)
fundamental am (cata {Γ = Γ} {Ψ = Ψ} {π = π} wfF alg) r γ qγ =
  quiet-bind (q-via {Γ = Γ} am (⊑ᵘ-*Many Ψ) (elaborate am alg) (fundamental am alg r) γ qγ) (q-cata π wfF am)
fundamental am (ana {Γ = Γ} {Ψ = Ψ} {π₀ = π₀} {φ = φ} wfF coalg) r γ qγ =
  quiet-bind (q-via {Γ = Γ} am (⊑ᵘ-*Many Ψ) (elaborate am coalg) (fundamental am coalg r) γ qγ) (q-unfold π₀ φ wfF am)
fundamental am (loop {Γ = Γ} {Ψ = Ψ} round) r γ qγ =
  quiet-bind (q-via {Γ = Γ} am (⊑ᵘ-*Many Ψ) (elaborate am round) (fundamental am round r) γ qγ) (λ _ _ → quiet _ refl tt)
