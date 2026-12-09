-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Metatheory.EffectSoundness.World — the FFI premise of effect
-- soundness, discharged (D753 amended, the user 2026-12-09).
--
-- A pure FFI operation (a constant, or an arrow at `pure`) is a value of the
-- world: a world honouring the declared contracts answers every declared
-- value key at once (`AnswersOK`; `pureHalf` of an interpretation over the
-- signatures does, `pureHalf-ok`). Then each FFI reference declared at its
-- type is silent (`q-sig`): a constant returns at once, a pure arrow returns
-- a closure whose calls return at once, an effectful arrow returns a
-- suspension (its calls are not claimed).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.Denotation.DenotTrace using (CallEnv)

module Once.Metatheory.EffectSoundness.World (fmt : TargetNum) (ρ : CallEnv) where

open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Product using (∃-syntax; _,_; proj₂)
open import Data.Sum using (inj₁)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong₂)

open import Once.Spec.Grade using (mk-kind; Zero; One; Many; fin; pureᶠ; actᶠ; eff)
open import Once.Spec.Type using (Type; _⇒[_]_; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
open import Once.ContractLaws using (value-∈)
open import Once.Spec.Name using (CanonicalName)
open import Once.Name using (showCanonical)
open import Once.Contract using (ISig; key; valueKeys; _∈K?_)
open import Once.Res using (Res; returns; mapRes)
open import Once.Type.Core using (wk₀)
open import Once.Type.Concrete using (IsConcrete; con-base; con-fun)
open import Once.IRTy using (IRTy; ⌊_⌋; ⌊wk₀⌋; eraseArrow)
open import Once.IR using (IR)
open import Once.IR.Semantics.Trace using (T; ret; resT; fmapT; Interp; pureHalf; pures; FFIAnswers)
import Once.IR.Semantics.Trace as Tr
open import Once.IR.Semantics.Iterative using (T∞; embedBlock)
open import Once.Spec.Word using (Carrier)
import Once.IR.Semantics.Value Carrier Carrier as M
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.Denotation.DenotTrace using (evalᴰ)
open CallEnv
open import Once.Surface.Elaborate using (sigOpIR)
open import Once.Metatheory.EffectSoundness.Predicate
open import Once.Metatheory.EffectSoundness.Fundamental fmt ρ using (QSig; q-subst-cod)

------------------------------------------------------------------------
-- 1. The world's premise.
------------------------------------------------------------------------

-- every declared value key is answered at once
AnswersOK : ISig → FFIAnswers → Set
AnswersOK σ ans = ∀ c A B (x : M.⟦ A ⟧) → key (showCanonical c) A B ∈ valueKeys σ → ∃[ v ] (ans c A B x ≡ returns v)

-- an interpretation's pure half answers its own signatures' value keys
pureHalf-ok : (ι : Interp) → AnswersOK (Interp.sig ι) (pureHalf ι)
pureHalf-ok ι c A B x k∈ = at (key (showCanonical c) A B ∈K? pures ι)
  where
    at : (d : Dec (key (showCanonical c) A B ∈ pures ι)) → ∃[ v ] (Tr.pureHalf-at ι (key (showCanonical c) A B) d x ≡ returns v)
    at (yes p) = _ , refl
    at (no ¬p) = ⊥-elim (¬p k∈)

------------------------------------------------------------------------
-- 2. A declared FFI reference is silent.
------------------------------------------------------------------------

private
  quiet-all : ∀ {X : Set} {P : X → Set} {r : T∞ X} → (∀ v → P v) → ∀ v → T∞.force r ≡ ret (inj₁ v) → Quiet P r
  quiet-all h v e = quiet v e (h v)

  res-now : ∀ {X Y Z W : Set} (g : Y → Z) (h : X → Y) {r : Res X} {v : X} → r ≡ returns v
          → embedBlock {Y = W} (fmapT g (resT (mapRes h r))) ≡ ret (inj₁ (g (h v)))
  res-now g h refl = refl

  -- a pure FFI closure, read through the cast `⌊wk₀⌋` makes
  cast-fn₀ : ∀ {π} {X X′ Y Y′ : IRTy} (e₁ : X′ ≡ X) (e₂ : Y′ ≡ Y) (f : ⟦ eraseArrow Zero π X Y ⟧ᴰᴵ) {P : ⟦ Y′ ⟧ᴰᴵ → Set}
           → Quiet (λ y → P (subst ⟦_⟧ᴰᴵ (sym e₂) y)) (f tt)
           → Quiet P (subst ⟦_⟧ᴰᴵ (sym (cong₂ (eraseArrow Zero π) e₁ e₂)) f tt)
  cast-fn₀ refl refl f q = q

  cast-fn₁ : ∀ {π} {X X′ Y Y′ : IRTy} (e₁ : X′ ≡ X) (e₂ : Y′ ≡ Y) (f : ⟦ eraseArrow One π X Y ⟧ᴰᴵ) {P : ⟦ Y′ ⟧ᴰᴵ → Set} a′
           → Quiet (λ y → P (subst ⟦_⟧ᴰᴵ (sym e₂) y)) (f (subst ⟦_⟧ᴰᴵ e₁ a′))
           → Quiet P (subst ⟦_⟧ᴰᴵ (sym (cong₂ (eraseArrow One π) e₁ e₂)) f a′)
  cast-fn₁ refl refl f a′ q = q

  cast-fnω : ∀ {π} {X X′ Y Y′ : IRTy} (e₁ : X′ ≡ X) (e₂ : Y′ ≡ Y) (f : ⟦ eraseArrow Many π X Y ⟧ᴰᴵ) {P : ⟦ Y′ ⟧ᴰᴵ → Set} a′
           → Quiet (λ y → P (subst ⟦_⟧ᴰᴵ (sym e₂) y)) (f (subst ⟦_⟧ᴰᴵ e₁ a′))
           → Quiet P (subst ⟦_⟧ᴰᴵ (sym (cong₂ (eraseArrow Many π) e₁ e₂)) f a′)
  cast-fnω refl refl f a′ q = q

module _ {σ : ISig} (ok : AnswersOK σ (ffiE ρ)) where

  q-sig-at : ∀ {A : Type} (name : CanonicalName) (k : IsConcrete A) → (showCanonical name , A) ∈ σ
           → ∀ {m} {X : IRTy} (x : ⟦ X ⟧ᴰᴵ) → QNow {m} (wk₀ A) (evalᴰ fmt ρ (subst (IR X) (sym (⌊wk₀⌋ A)) (sigOpIR A name k)) x)
  q-sig-at {A} name (con-base b@b-Unit) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} A)) (sigOpIR A name (con-base b)) {x} (quiet-all (λ v → q-base-wk b {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} A)) v)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl)))))
  q-sig-at {A} name (con-base b@b-Void) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} A)) (sigOpIR A name (con-base b)) {x} (quiet-all (λ v → q-base-wk b {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} A)) v)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl)))))
  q-sig-at {A} name (con-base b@b-Int) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} A)) (sigOpIR A name (con-base b)) {x} (quiet-all (λ v → q-base-wk b {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} A)) v)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl)))))
  q-sig-at {A} name (con-base b@b-Float) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} A)) (sigOpIR A name (con-base b)) {x} (quiet-all (λ v → q-base-wk b {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} A)) v)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl)))))
  q-sig-at {A} name (con-base b@(b-* _ _)) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} A)) (sigOpIR A name (con-base b)) {x} (quiet-all (λ v → q-base-wk b {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} A)) v)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl)))))
  q-sig-at {A} name (con-base b@(b-+ _ _)) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} A)) (sigOpIR A name (con-base b)) {x} (quiet-all (λ v → q-base-wk b {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} A)) v)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl)))))
  q-sig-at {Dom ⇒[ mk-kind Zero (fin pureᶠ) ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind Zero (fin pureᶠ) ] Cod))) (sigOpIR _ name k) {x}
      (quiet _ refl (cast-fn₀ (⌊wk₀⌋ {m} Dom) (⌊wk₀⌋ {m} Cod) _
        (quiet-all (λ y → q-base-wk cCod {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} Cod)) y)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl)))))))
  q-sig-at {Dom ⇒[ mk-kind One (fin pureᶠ) ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind One (fin pureᶠ) ] Cod))) (sigOpIR _ name k) {x}
      (quiet _ refl λ a′ _ → cast-fn₁ (⌊wk₀⌋ {m} Dom) (⌊wk₀⌋ {m} Cod) _ a′
        (quiet-all (λ y → q-base-wk cCod {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} Cod)) y)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl))))))
  q-sig-at {Dom ⇒[ mk-kind Many (fin pureᶠ) ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind Many (fin pureᶠ) ] Cod))) (sigOpIR _ name k) {x}
      (quiet _ refl λ a′ _ → cast-fnω (⌊wk₀⌋ {m} Dom) (⌊wk₀⌋ {m} Cod) _ a′
        (quiet-all (λ y → q-base-wk cCod {m} (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ {m} Cod)) y)) _ (res-now _ _ (proj₂ (ok name _ _ _ (value-∈ d refl))))))
  q-sig-at {Dom ⇒[ mk-kind Zero (fin actᶠ) ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind Zero (fin actᶠ) ] Cod))) (sigOpIR _ name k) {x} (quiet _ refl tt)
  q-sig-at {Dom ⇒[ mk-kind One (fin actᶠ) ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind One (fin actᶠ) ] Cod))) (sigOpIR _ name k) {x} (quiet _ refl tt)
  q-sig-at {Dom ⇒[ mk-kind Many (fin actᶠ) ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind Many (fin actᶠ) ] Cod))) (sigOpIR _ name k) {x} (quiet _ refl tt)
  q-sig-at {Dom ⇒[ mk-kind Zero eff ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind Zero eff ] Cod))) (sigOpIR _ name k) {x} (quiet _ refl tt)
  q-sig-at {Dom ⇒[ mk-kind One eff ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind One eff ] Cod))) (sigOpIR _ name k) {x} (quiet _ refl tt)
  q-sig-at {Dom ⇒[ mk-kind Many eff ] Cod} name k@(con-fun bDom cCod) d {m} {X} x =
    q-subst-cod {X = X} (sym (⌊wk₀⌋ {m} (Dom ⇒[ mk-kind Many eff ] Cod))) (sigOpIR _ name k) {x} (quiet _ refl tt)

  -- ★ the FFI premise of `fundamental`, at every reference declared at its type
  q-sig : ∀ (name : CanonicalName) (A : Type) → (showCanonical name , A) ∈ σ → QSig name A
  q-sig name A d k x = q-sig-at name k d x
