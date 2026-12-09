-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Metatheory.EffectSoundness.Predicate — EFFECT SOUNDNESS, the
-- predicate (D753 amended, the user 2026-12-09).
--
-- Once's grades promise that evaluating an expression is SILENT: effects
-- live on arrows, so an expression returns a value at once, with no event,
-- halt or step; only running an effectful arrow (or forcing an effectful
-- stream) acts. A unary logical predicate over the SOURCE types says what
-- "silent" means of a value, on the IR's value domain (`⟦ ⌊ A ⌋ ⟧ᴰᴵ`):
--
--   * a PURE arrow maps silent arguments to runs that return a silent value
--     at once (`Quiet`); an `act`/`eff` arrow suspends, and promises nothing;
--   * a PURE stream's forced layers return at once, their recursive
--     positions pure streams again (coinductively, `QS`); an `act` stream
--     acts when forced, and promises nothing;
--   * products and sums componentwise; first-order data always.
--
-- It is indexed by the source type because the IR erases a stream's grade
-- (`⌊ ν F φ ⌋ = ν-type _`). Its fundamental lemma over the elaborator is
-- `EffectSoundness.Fundamental`.
------------------------------------------------------------------------

module Once.Metatheory.EffectSoundness.Predicate where

open import Data.Unit using (⊤; tt)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

open import Once.Spec.Grade using (mk-kind; Zero; One; Many; fin; pureᶠ; actᶠ; eff)
open import Once.Spec.Type using (Ty; Type; KCtx; Base; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
open import Once.Spec.Type using (Unit; Void; _*_; _+_; _⇒[_]_; μ; ν; Int; Float; var)
open import Once.Type.Core using (wk₀)
open import Once.IRTy using (⌊_⌋; ⌈_⌉F; eraseF)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.IR.Semantics.Trace using (ret)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; bindBlock)
open import Once.IR.Semantics.StreamInf using (νᴵ; module νᴵ)
open import Once.Spec.Polynomial using (SFunctor; SId; SK; _S⊕_; _S⊗_; ⟦_⟧SF)
open import Once.IR.Semantics.FunctorMeaning using (translateF)
open import Once.Spec.Word using (Carrier)

open T∞ using (force)
open νᴵ using (forceᴵ)

------------------------------------------------------------------------
-- 1. A RUN THAT IS SILENT: it returns at once a value with the property.
------------------------------------------------------------------------

record Quiet {X : Set} (P : X → Set) (m : T∞ X) : Set where
  constructor quiet
  field
    value : X
    is    : force m ≡ ret (inj₁ value)
    ok    : P value
open Quiet

quiet-ret : ∀ {X} {P : X → Set} {x : X} → P x → Quiet P (return∞ x)
quiet-ret {x = x} p = quiet x refl p

-- a bind of a silent run, each silent value continued silently
quiet-bind : ∀ {X Y} {P : X → Set} {R : Y → Set} {m : T∞ X} {k : X → T∞ Y}
           → Quiet P m → (∀ x → P x → Quiet R (k x)) → Quiet R (m >>=∞ k)
quiet-bind {k = k} (quiet v e p) h = quiet (value q) (trans (cong (λ b → bindBlock b k) e) (is q)) (ok q)
  where q = h v p

-- two runs that force alike
quiet-≡ : ∀ {X} {P : X → Set} {m m′ : T∞ X} → force m ≡ force m′ → Quiet P m′ → Quiet P m
quiet-≡ e (quiet v i p) = quiet v (trans e i) p

quiet-map : ∀ {X} {P R : X → Set} {m : T∞ X} → (∀ {x} → P x → R x) → Quiet P m → Quiet R m
quiet-map h (quiet v i p) = quiet v i (h p)

------------------------------------------------------------------------
-- 2. PURE STREAMS: every forced layer silent, its recursive positions again.
------------------------------------------------------------------------

record QS (H : SFunctor) (s : νᴵ H) : Set
QLay : ∀ (H G : SFunctor) → ⟦ G ⟧SF (νᴵ H) → Set

record QS H s where
  coinductive
  field qs : Quiet (QLay H H) (forceᴵ s)
open QS

QLay H (SK B)     x        = ⊤
QLay H SId        x        = QS H x
QLay H (G₁ S⊕ G₂) (inj₁ x) = QLay H G₁ x
QLay H (G₁ S⊕ G₂) (inj₂ y) = QLay H G₂ y
QLay H (G₁ S⊗ G₂) (x , y)  = QLay H G₁ x × QLay H G₂ y

------------------------------------------------------------------------
-- 3. ★ THE PREDICATE, over the source types.
------------------------------------------------------------------------

Q : ∀ {m} (A : Ty m) → ⟦ ⌊ A ⌋ ⟧ᴰᴵ → Set
Q Unit                          _        = ⊤
Q Void                          _        = ⊤
Q (A * B)                       (a , b)  = Q A a × Q B b
Q (A + B)                       (inj₁ a) = Q A a
Q (A + B)                       (inj₂ b) = Q B b
Q (A ⇒[ mk-kind Zero (fin pureᶠ) ] B) f  = Quiet (Q B) (f tt)
Q (A ⇒[ mk-kind One  (fin pureᶠ) ] B) f  = ∀ a → Q A a → Quiet (Q B) (f a)
Q (A ⇒[ mk-kind Many (fin pureᶠ) ] B) f  = ∀ a → Q A a → Quiet (Q B) (f a)
Q (A ⇒[ mk-kind Zero (fin actᶠ) ] B)  _  = ⊤
Q (A ⇒[ mk-kind One  (fin actᶠ) ] B)  _  = ⊤
Q (A ⇒[ mk-kind Many (fin actᶠ) ] B)  _  = ⊤
Q (A ⇒[ mk-kind Zero eff ] B)         _  = ⊤
Q (A ⇒[ mk-kind One  eff ] B)         _  = ⊤
Q (A ⇒[ mk-kind Many eff ] B)         _  = ⊤
Q (μ F)                         _        = ⊤
Q (ν F pureᶠ)                   s        = QS (translateF Carrier Carrier ⌈ eraseF F ⌉F) s
Q (ν F actᶠ)                    _        = ⊤
Q Int                           _        = ⊤
Q Float                         _        = ⊤
Q (var _)                       _        = ⊤

-- a run that returns a silent value at once
QNow : ∀ {m} (A : Ty m) → T∞ ⟦ ⌊ A ⌋ ⟧ᴰᴵ → Set
QNow A = Quiet (Q A)

------------------------------------------------------------------------
-- 4. First-order data is always silent.
------------------------------------------------------------------------

q-base : ∀ {m} {Δ : KCtx m} {A : Ty m} → Base Δ A → ∀ v → Q A v
q-base (b-var _)  v        = tt
q-base b-Unit     v        = tt
q-base b-Void     v        = tt
q-base b-Int      v        = tt
q-base b-Float    v        = tt
q-base (b-* a b)  (x , y)  = q-base a x , q-base b y
q-base (b-+ a b)  (inj₁ x) = q-base a x
q-base (b-+ a b)  (inj₂ y) = q-base b y

-- …and so is a ground first-order type read at any index
q-base-wk : ∀ {Δ : KCtx 0} {A : Type} → Base Δ A → ∀ {m} v → Q {m} (wk₀ A) v
q-base-wk (b-var {i = ()} _)
q-base-wk b-Unit     v        = tt
q-base-wk b-Void     v        = tt
q-base-wk b-Int      v        = tt
q-base-wk b-Float    v        = tt
q-base-wk (b-* a b)  (x , y)  = q-base-wk a x , q-base-wk b y
q-base-wk (b-+ a b)  (inj₁ x) = q-base-wk a x
q-base-wk (b-+ a b)  (inj₂ y) = q-base-wk b y
