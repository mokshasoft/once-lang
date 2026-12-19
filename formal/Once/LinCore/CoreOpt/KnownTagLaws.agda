-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.KnownTagLaws — plan 0.159 T4d G4: ★ THE LAWS OF `CoreOpt.KnownTag`, at one
-- meaning of the labels `ρ`, up to plain bisimilarity:
--
--   * `sd-sound`: a producer that `sd?` reads as a known tag computes what the term it stands
--     for (`sdTm`) computes: an injection after the rest, or a case of two such over the rest;
--   * `fold-sound`: a case after that term computes what the taken arm (`foldTm`) computes
--     (the coproduct's β law, and case-of-case into a split);
--   * `liftCase-sound`: a lifted case is the case of its lifted arms;
--   * `ktC-sound`, `kt-sound`: the rules at a composite's head, and over a whole term.
--
-- Each is the monad's laws (`ret-bind`, `bind-assoc`) and the meaning's own clauses.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.KnownTagLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; ret-bind; bind-assoc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.LinCore.CoreOpt.Rewrite fmt using (blk?; WalkV; wv-L; wv-N; wv-no; walkV; evL; evN; keepL; keepN)
open import Once.LinCore.CoreOpt.WalkLaws fmt ans using (NoRound; blkNo; loopNo; iter∞-cong; walkL-≈; walkN-≈)
open import Once.LinCore.CoreOpt.Laws fmt ans using (cata-cong)
open import Once.LinCore.CoreOpt.KnownTag fmt
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Ev; lv-id; at-call)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM)
open import Once.LinCore.CoreOpt.KnownClosureLaws fmt ans using (ev-sound; module Found)
open import Once.LinCore.CoreOpt.AccLoop fmt using (accLeaf; accAt)
open import Once.LinCore.CoreOpt.AccLoopLaws fmt ans using (accLeaf-s)
open import Once.LinCore.CoreOpt.KnownSelect fmt using (selV)
open import Once.LinCore.CoreOpt.KnownSelectLaws fmt ans using (selC-sound)

module _ {Γ : Cx} (ρ : Env Γ) where

  ----------------------------------------------------------------------
  -- 1. composites re-associated
  ----------------------------------------------------------------------

  -- `h ∘ (k ∘ g)` is `(h ∘ k) ∘ g`
  assoc-∘ : ∀ {E S S′ T Y} (h : Tm Γ E T Y) (k : Tm Γ E S′ T) (g : Tm Γ E S S′) e x
          → Lᶜ ρ (h ∘l (k ∘l g)) e x ≈ Lᶜ ρ ((h ∘l k) ∘l g) e x
  assoc-∘ h k g e x = bind-assoc (Lᶜ ρ g e x) (Lᶜ ρ k e) (Lᶜ ρ h e)

  -- a known side after a term is the side's term after it
  arm-after : ∀ {E S T A B} (a : Arm {Γ} {E} T A B) (g : Tm Γ E S T) e x
            → Lᶜ ρ (armTm (afterA a g)) e x ≈ Lᶜ ρ (armTm a ∘l g) e x
  arm-after {A = A} {B} (al k) g e x = assoc-∘ (linl {A = A} {B}) k g e x
  arm-after {A = A} {B} (ar k) g e x = assoc-∘ (linr {A = A} {B}) k g e x

  sd-after : ∀ {E S T Y} (s : Sd {Γ} {E} T Y) (g : Tm Γ E S T) e x
           → Lᶜ ρ (sdTm (afterSd s g)) e x ≈ Lᶜ ρ (sdTm s ∘l g) e x
  sd-after (sk a) g e x       = arm-after a g e x
  sd-after (ss a₁ a₂ r) g e x = assoc-∘ (lcase (armTm a₁) (armTm a₂)) r g e x

  ----------------------------------------------------------------------
  -- 2. ★ A PRODUCER READ AS A KNOWN TAG
  ----------------------------------------------------------------------

  SdS : ∀ {E S Y} → Tm Γ E S Y → Maybe (Sd {Γ} {E} S Y) → Set
  SdS {E} {S} q (just s) = ∀ (e : ⟦ E ⟧) (x : ⟦ S ⟧) → Lᶜ ρ q e x ≈ Lᶜ ρ (sdTm s) e x
  SdS q nothing          = ⊤

  -- a pair read as a known side: `dist` after it is that side
  PdS : ∀ {E S Y} → Tm Γ E S Y → Maybe (Pd {Γ} {E} S Y) → Set
  PdS {E} {S} p (just (pd a)) = ∀ (e : ⟦ E ⟧) (x : ⟦ S ⟧) → Lᶜ ρ (ldist ∘l p) e x ≈ Lᶜ ρ (armTm a) e x
  PdS p nothing               = ⊤

  private
    afterS-s : ∀ {E S T Y} (f : Tm Γ E T Y) (g : Tm Γ E S T) (s : Sd {Γ} {E} T Y) → SdS f (just s) → SdS (f ∘l g) (just (afterSd s g))
    afterS-s f g s h = λ e x → ≈-trans (>>=-cong (≈-refl {m = Lᶜ ρ g e x}) (λ y → h e y)) (≈-sym (sd-after s g e x))

    afterP-s : ∀ {E S T Y} (p : Tm Γ E T Y) (r : Tm Γ E S T) m → PdS p m → PdS (p ∘l r) (afterP m r)
    afterP-s {E} p r (just (pd {X = X} {A} {B} a)) h = λ e x →
      ≈-trans (bind-assoc (Lᶜ ρ r e x) (Lᶜ ρ p e) (Lᶜ ρ (ldist {X = X} {A} {B} {E}) e))
        (≈-trans (>>=-cong (≈-refl {m = Lᶜ ρ r e x}) (λ y → h e y)) (≈-sym (arm-after a r e x)))
    afterP-s p r nothing h = tt

    -- a lifted side is the side at the unit
    lift-arm : ∀ {E S A B} (a : Arm {Γ} {One} S A B) (e : ⟦ E ⟧) x → Lᶜ ρ (armTm (liftA {E = E} a)) e x ≈ Lᶜ ρ (armTm a) tt x
    lift-arm (al k) e x = ≈-refl
    lift-arm (ar k) e x = ≈-refl

    liftS-s : ∀ {E S Y} (t : Tm Γ One S Y) m → SdS t m → SdS (blift {E = E} t) (liftS m)
    liftS-s t (just (sk a)) h = λ e x → ≈-trans (h tt x) (≈-sym (lift-arm a e x))
    liftS-s {E} t (just (ss a₁ a₂ r)) h = λ e x → ≈-trans (h tt x) (>>=-cong (≈-refl {m = Lᶜ ρ r tt x}) (arms {E} a₁ a₂ e))
      where
        arms : ∀ {E S₁ S₂ A B} (a₁ : Arm {Γ} {One} S₁ A B) (a₂ : Arm {Γ} {One} S₂ A B) (e : ⟦ E ⟧) y
             → Lᶜ ρ (lcase (armTm a₁) (armTm a₂)) tt y ≈ Lᶜ ρ (lcase (armTm (liftA {E = E} a₁)) (armTm (liftA {E = E} a₂))) e y
        arms a₁ a₂ e (inj₁ y) = ≈-sym (lift-arm a₁ e y)
        arms a₁ a₂ e (inj₂ y) = ≈-sym (lift-arm a₂ e y)
    liftS-s t nothing h = tt

    -- a case of two known sides
    combA-s : ∀ {E S₁ S₂ A B} (p₁ : Tm Γ E S₁ (A ⊕t B)) (p₂ : Tm Γ E S₂ (A ⊕t B)) (a₁ : Arm {Γ} {E} S₁ A B) (a₂ : Arm {Γ} {E} S₂ A B)
            → (∀ e x → Lᶜ ρ p₁ e x ≈ Lᶜ ρ (armTm a₁) e x) → (∀ e x → Lᶜ ρ p₂ e x ≈ Lᶜ ρ (armTm a₂) e x)
            → ∀ e x → Lᶜ ρ (lcase p₁ p₂) e x ≈ Lᶜ ρ (sdTm (combA a₁ a₂)) e x
    combA-s p₁ p₂ (al k₁) (al k₂) h₁ h₂ e (inj₁ x) = h₁ e x
    combA-s p₁ p₂ (al k₁) (al k₂) h₁ h₂ e (inj₂ x) = h₂ e x
    combA-s p₁ p₂ (ar k₁) (ar k₂) h₁ h₂ e (inj₁ x) = h₁ e x
    combA-s p₁ p₂ (ar k₁) (ar k₂) h₁ h₂ e (inj₂ x) = h₂ e x
    combA-s p₁ p₂ (al k₁) (ar k₂) h₁ h₂ e (inj₁ x) = ≈-trans (h₁ e x) (≈-sym ret-bind)
    combA-s p₁ p₂ (al k₁) (ar k₂) h₁ h₂ e (inj₂ x) = ≈-trans (h₂ e x) (≈-sym ret-bind)
    combA-s p₁ p₂ (ar k₁) (al k₂) h₁ h₂ e (inj₁ x) = ≈-trans (h₁ e x) (≈-sym ret-bind)
    combA-s p₁ p₂ (ar k₁) (al k₂) h₁ h₂ e (inj₂ x) = ≈-trans (h₂ e x) (≈-sym ret-bind)

    combS-s : ∀ {E S₁ S₂ Y} (p₁ : Tm Γ E S₁ Y) (p₂ : Tm Γ E S₂ Y) m n → SdS p₁ m → SdS p₂ n → SdS (lcase p₁ p₂) (combS m n)
    combS-s p₁ p₂ (just (sk a₁)) (just (sk a₂)) h₁ h₂     = combA-s p₁ p₂ a₁ a₂ h₁ h₂
    combS-s p₁ p₂ (just (sk a₁)) (just (ss _ _ _)) h₁ h₂  = tt
    combS-s p₁ p₂ (just (sk a₁)) nothing h₁ h₂            = tt
    combS-s p₁ p₂ (just (ss _ _ _)) n h₁ h₂               = tt
    combS-s p₁ p₂ nothing n h₁ h₂                         = tt

    -- `fmap` after `dist`: the pair's right half injected, then distributed, is the pair injected
    dist-l : ∀ {E S₁ X A B} (h : Tm Γ E S₁ X) {S₂} (q : Tm Γ E S₂ (A ⊕t B)) (k : Tm Γ E S₂ A) (hq : ∀ e x → Lᶜ ρ q e x ≈ Lᶜ ρ (linl {A = A} {B = B} ∘l k) e x) e a b
           → Lᶜ ρ (ldist ∘l (h ⊗l q)) e (a , b) ≈ Lᶜ ρ (linl {B = X ⊗t B} ∘l (h ⊗l k)) e (a , b)
    dist-l {E} {X = X} {A} {B} h q k hq e a b =
      ≈-trans (bind-assoc (Lᶜ ρ h e a) (λ a′ → fmap∞ (a′ ,_) (Lᶜ ρ q e b)) (Lᶜ ρ (ldist {X = X} {A} {B} {E}) e))
        (≈-trans (>>=-cong (≈-refl {m = Lᶜ ρ h e a}) (λ a′ →
           ≈-trans (bind-assoc (Lᶜ ρ q e b) (λ y → return∞ (a′ , y)) (Lᶜ ρ (ldist {X = X} {A} {B} {E}) e))
             (≈-trans (>>=-cong (hq e b) (λ y → ret-bind))
               (≈-trans (bind-assoc (Lᶜ ρ k e b) (λ v → return∞ (inj₁ v)) (λ y → Lᶜ ρ (ldist {X = X} {A} {B} {E}) e (a′ , y)))
                 (≈-trans (>>=-cong (≈-refl {m = Lᶜ ρ k e b}) (λ v → ≈-trans ret-bind (≈-sym ret-bind)))
                   (≈-sym (bind-assoc (Lᶜ ρ k e b) (λ v → return∞ (a′ , v)) (Lᶜ ρ (linl {A = X ⊗t A} {B = X ⊗t B} {E}) e))))))))
          (≈-sym (bind-assoc (Lᶜ ρ h e a) (λ a′ → fmap∞ (a′ ,_) (Lᶜ ρ k e b)) (Lᶜ ρ (linl {A = X ⊗t A} {B = X ⊗t B} {E}) e))))

    dist-r : ∀ {E S₁ X A B} (h : Tm Γ E S₁ X) {S₂} (q : Tm Γ E S₂ (A ⊕t B)) (k : Tm Γ E S₂ B) (hq : ∀ e x → Lᶜ ρ q e x ≈ Lᶜ ρ (linr {A = A} {B = B} ∘l k) e x) e a b
           → Lᶜ ρ (ldist ∘l (h ⊗l q)) e (a , b) ≈ Lᶜ ρ (linr {A = X ⊗t A} ∘l (h ⊗l k)) e (a , b)
    dist-r {E} {X = X} {A} {B} h q k hq e a b =
      ≈-trans (bind-assoc (Lᶜ ρ h e a) (λ a′ → fmap∞ (a′ ,_) (Lᶜ ρ q e b)) (Lᶜ ρ (ldist {X = X} {A} {B} {E}) e))
        (≈-trans (>>=-cong (≈-refl {m = Lᶜ ρ h e a}) (λ a′ →
           ≈-trans (bind-assoc (Lᶜ ρ q e b) (λ y → return∞ (a′ , y)) (Lᶜ ρ (ldist {X = X} {A} {B} {E}) e))
             (≈-trans (>>=-cong (hq e b) (λ y → ret-bind))
               (≈-trans (bind-assoc (Lᶜ ρ k e b) (λ v → return∞ (inj₂ v)) (λ y → Lᶜ ρ (ldist {X = X} {A} {B} {E}) e (a′ , y)))
                 (≈-trans (>>=-cong (≈-refl {m = Lᶜ ρ k e b}) (λ v → ≈-trans ret-bind (≈-sym ret-bind)))
                   (≈-sym (bind-assoc (Lᶜ ρ k e b) (λ v → return∞ (a′ , v)) (Lᶜ ρ (linr {A = X ⊗t A} {B = X ⊗t B} {E}) e))))))))
          (≈-sym (bind-assoc (Lᶜ ρ h e a) (λ a′ → fmap∞ (a′ ,_) (Lᶜ ρ k e b)) (Lᶜ ρ (linr {A = X ⊗t A} {B = X ⊗t B} {E}) e))))

    distA-s : ∀ {E S₁ S₂ X Y} (h : Tm Γ E S₁ X) (q : Tm Γ E S₂ Y) m → SdS q m → PdS (h ⊗l q) (distA h m)
    distA-s h q (just (sk (al k))) hq = λ e x → dist-l h q k hq e (Data.Product.Base.proj₁ x) (Data.Product.Base.proj₂ x)
    distA-s h q (just (sk (ar k))) hq = λ e x → dist-r h q k hq e (Data.Product.Base.proj₁ x) (Data.Product.Base.proj₂ x)
    distA-s h q (just (ss _ _ _)) hq  = tt
    distA-s h q nothing hq            = tt

    fromP-s : ∀ {E S X A B} (g : Tm Γ E S (X ⊗t (A ⊕t B))) m → PdS g m → SdS (ldist ∘l g) (fromP m)
    fromP-s g (just (pd a)) h = h
    fromP-s g nothing h       = tt

  mutual
    sd-sound : ∀ {E S Y} (q : Tm Γ E S Y) → SdS q (sd? q)
    sd-sound linl          = λ e x → ≈-sym ret-bind
    sd-sound linr          = λ e x → ≈-sym ret-bind
    sd-sound (f ∘l g)      = sdComp-s f g (sd? f) (distV f) (sd-sound f)
    sd-sound (lcase p₁ p₂) = combS-s p₁ p₂ (sd? p₁) (sd? p₂) (sd-sound p₁) (sd-sound p₂)
    sd-sound (blift t)     = liftS-s t (sd? t) (sd-sound t)
    sd-sound lid           = tt
    sd-sound (f ⊗l g)      = tt
    sd-sound ρl            = tt
    sd-sound ρl⁻           = tt
    sd-sound lul           = tt
    sd-sound lul⁻          = tt
    sd-sound lassoc        = tt
    sd-sound lassoc⁻       = tt
    sd-sound lswap         = tt
    sd-sound dup           = tt
    sd-sound drop          = tt
    sd-sound lzero         = tt
    sd-sound ldist         = tt
    sd-sound lIn           = tt
    sd-sound lOutμ         = tt
    sd-sound (lcata F w alg) = tt
    sd-sound (lclo F p)    = tt
    sd-sound (lapp p)      = tt
    sd-sound (lend b)      = tt
    sd-sound (bfst f)      = tt
    sd-sound (bsnd f)      = tt
    sd-sound (bcaseE f g)  = tt
    sd-sound (bout f)      = tt
    sd-sound bcopy         = tt
    sd-sound (bapp p)      = tt
    sd-sound (llam b γ)    = tt
    sd-sound (llamω b γ)   = tt
    sd-sound lev           = tt
    sd-sound bev           = tt
    sd-sound (llamωᶜ b γ)  = tt
    sd-sound levω          = tt
    sd-sound lunf          = tt
    sd-sound lout          = tt
    sd-sound (lconst v)    = tt
    sd-sound (lop s)       = tt
    sd-sound (liter f β)   = tt

    pd-sound : ∀ {E S Y} (p : Tm Γ E S Y) → PdS p (pd? p)
    pd-sound (h ⊗l q)      = distA-s h q (sd? q) (sd-sound q)
    pd-sound (p ∘l r)      = afterP-s p r (pd? p) (pd-sound p)
    pd-sound lid           = tt
    pd-sound ρl            = tt
    pd-sound ρl⁻           = tt
    pd-sound lul           = tt
    pd-sound lul⁻          = tt
    pd-sound lassoc        = tt
    pd-sound lassoc⁻       = tt
    pd-sound lswap         = tt
    pd-sound dup           = tt
    pd-sound drop          = tt
    pd-sound linl          = tt
    pd-sound linr          = tt
    pd-sound (lcase f g)   = tt
    pd-sound lzero         = tt
    pd-sound ldist         = tt
    pd-sound lIn           = tt
    pd-sound lOutμ         = tt
    pd-sound (lcata F w alg) = tt
    pd-sound (lclo F p)    = tt
    pd-sound (lapp p)      = tt
    pd-sound (lend b)      = tt
    pd-sound (blift f)     = tt
    pd-sound (bfst f)      = tt
    pd-sound (bsnd f)      = tt
    pd-sound (bcaseE f g)  = tt
    pd-sound (bout f)      = tt
    pd-sound bcopy         = tt
    pd-sound (bapp p)      = tt
    pd-sound (llam b γ)    = tt
    pd-sound (llamω b γ)   = tt
    pd-sound lev           = tt
    pd-sound bev           = tt
    pd-sound (llamωᶜ b γ)  = tt
    pd-sound levω          = tt
    pd-sound lunf          = tt
    pd-sound lout          = tt
    pd-sound (lconst v)    = tt
    pd-sound (lop s)       = tt
    pd-sound (liter f β)   = tt

    sdComp-s : ∀ {E S T Y} (f : Tm Γ E T Y) (g : Tm Γ E S T) m (v : DistV f) → SdS f m → SdS (f ∘l g) (sdComp f g m v)
    sdComp-s f g (just s) v h  = afterS-s f g s h
    sdComp-s _ g nothing dv h  = fromP-s g (pd? g) (pd-sound g)
    sdComp-s f g nothing nv h  = tt

  ----------------------------------------------------------------------
  -- 3. ★ THE CASE AFTER IT, TAKEN
  ----------------------------------------------------------------------

  -- `[f , g]` after a known side is the side's arm after its rest
  pick-sound : ∀ {E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (a : Arm {Γ} {E} S A B) e x
             → Lᶜ ρ (lcase f g ∘l armTm a) e x ≈ Lᶜ ρ (pick f g a) e x
  pick-sound f g (al k) e x = ≈-trans (bind-assoc (Lᶜ ρ k e x) _ (Lᶜ ρ (lcase f g) e)) (>>=-cong (≈-refl {m = Lᶜ ρ k e x}) (λ v → ret-bind))
  pick-sound f g (ar k) e x = ≈-trans (bind-assoc (Lᶜ ρ k e x) _ (Lᶜ ρ (lcase f g) e)) (>>=-cong (≈-refl {m = Lᶜ ρ k e x}) (λ v → ret-bind))

  fold-sound : ∀ {E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (s : Sd {Γ} {E} S (A ⊕t B)) e x
             → Lᶜ ρ (lcase f g ∘l sdTm s) e x ≈ Lᶜ ρ (foldTm f g s) e x
  fold-sound f g (sk a) e x       = pick-sound f g a e x
  fold-sound f g (ss a₁ a₂ r) e x =
    ≈-trans (bind-assoc (Lᶜ ρ r e x) (Lᶜ ρ (lcase (armTm a₁) (armTm a₂)) e) (Lᶜ ρ (lcase f g) e))
      (>>=-cong (≈-refl {m = Lᶜ ρ r e x}) arm)
    where
      arm : ∀ y → (Lᶜ ρ (lcase (armTm a₁) (armTm a₂)) e y >>=∞ Lᶜ ρ (lcase f g) e) ≈ Lᶜ ρ (lcase (pick f g a₁) (pick f g a₂)) e y
      arm (inj₁ y) = pick-sound f g a₁ e y
      arm (inj₂ y) = pick-sound f g a₂ e y

  -- a lifted case is the case of its lifted arms
  liftCase-sound : ∀ {E S A B C} (f : Tm Γ One A C) (g : Tm Γ One B C) (q : Tm Γ E S (A ⊕t B)) e x
                 → Lᶜ ρ (blift (lcase f g) ∘l q) e x ≈ Lᶜ ρ (lcase (blift f) (blift g) ∘l q) e x
  liftCase-sound {E} f g q e x = >>=-cong (≈-refl {m = Lᶜ ρ q e x}) arm
    where
      arm : ∀ y → Lᶜ ρ (blift {E = E} (lcase f g)) e y ≈ Lᶜ ρ (lcase (blift {E = E} f) (blift g)) e y
      arm (inj₁ y) = ≈-refl
      arm (inj₂ y) = ≈-refl

  ----------------------------------------------------------------------
  -- 4. ★ THE RULES AT A COMPOSITE'S HEAD, AND OVER A WHOLE TERM
  ----------------------------------------------------------------------

  private
    caseK-s : ∀ {E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (q : Tm Γ E S (A ⊕t B)) m → SdS q m
            → ∀ e x → Lᶜ ρ (lcase f g ∘l q) e x ≈ Lᶜ ρ (caseK f g q m) e x
    caseK-s f g q (just s) h e x = ≈-trans (>>=-cong (h e x) (λ _ → ≈-refl)) (fold-sound f g s e x)
    caseK-s f g q nothing  h e x = selC-sound ρ f g q (selV q) e x

    liftCaseK-s : ∀ {E S A B C} (f : Tm Γ One A C) (g : Tm Γ One B C) (q : Tm Γ E S (A ⊕t B)) m → SdS q m
                → ∀ e x → Lᶜ ρ (blift (lcase f g) ∘l q) e x ≈ Lᶜ ρ (liftCaseK f g q m) e x
    liftCaseK-s f g q (just s) h e x =
      ≈-trans (liftCase-sound f g q e x) (≈-trans (>>=-cong (h e x) (λ _ → ≈-refl)) (fold-sound (blift f) (blift g) s e x))
    liftCaseK-s f g q nothing  h e x = ≈-refl

    liftK-s : ∀ {E S A C} (t : Tm Γ One A C) (q : Tm Γ E S A) (v : CaseV t) → ∀ e x → Lᶜ ρ (blift t ∘l q) e x ≈ Lᶜ ρ (liftK t q v) e x
    liftK-s _ q (cv f g) = liftCaseK-s f g q (sd? q) (sd-sound q)
    liftK-s t q ncv      = λ e x → ≈-refl

  ktT-sound : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f) → ∀ e x → Lᶜ ρ (f ∘l q) e x ≈ Lᶜ ρ (ktT f q v) e x
  ktT-sound _ q (cv-case f g)  = caseK-s f g q (sd? q) (sd-sound q)
  ktT-sound _ q (cv-lift t)    = liftK-s t q (caseV t)
  ktT-sound f q (cv-lamω t γ)  = λ e x → ≈-refl
  ktT-sound f q cv-other       = λ e x → ≈-refl

  ktE-sound : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f) (m : Maybe (Ev lv-id f q)) → OkM (Found.EOk ρ) m
            → ∀ e x → Lᶜ ρ (f ∘l q) e x ≈ Lᶜ ρ (ktE f q v m) e x
  ktE-sound f q v (just w) h = ev-sound ρ w h
  ktE-sound f q v nothing  h = ktT-sound f q v

  ktC-sound : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f) → ∀ e x → Lᶜ ρ (f ∘l q) e x ≈ Lᶜ ρ (ktC f q v) e x
  ktC-sound f q v = ktE-sound f q v (accAt at-call lv-id f q) (Found.evW-ok ρ (accLeaf at-call) (accLeaf-s ρ at-call) lv-id f q)

  private
    eq-≈ : ∀ {X : Set} {m m′ : T∞ X} → m ≡ m′ → m ≈ m′
    eq-≈ refl = ≈-refl

    -- any other loop, over its rewritten round (its evidence decided again: never a walk's, `blkNo`)
    ktIter-s : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (n : Tm Γ E A (B ⊕t A)) m → walkV β ≡ wv-no → OkM NoRound m
             → (∀ e x → Lᶜ ρ f e x ≈ Lᶜ ρ n e x) → ∀ e a → Lᶜ ρ (liter f β) e a ≈ Lᶜ ρ (ktIter f β n m) e a
    ktIter-s f β n (just β′) w w′ h e a = ≈-trans (eq-≈ (loopNo ρ {β = β} w e a)) (≈-trans (iter∞-cong (h e) a) (≈-sym (eq-≈ (loopNo ρ {β = β′} w′ e a))))
    ktIter-s f β n nothing   w w′ h e a = ≈-refl

    -- a list walk, over its rewritten parts
    keepL-s : ∀ {E b A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} (βn : Blk nc) (βs : Blk st) mn ms
            → (∀ e x → Lᶜ ρ nc e x ≈ Lᶜ ρ nc′ e x) → (∀ e x → Lᶜ ρ st e x ≈ Lᶜ ρ st′ e x)
            → ∀ e x → Lᶜ ρ (liter _ (k-roundL βn βs)) e x ≈ Lᶜ ρ (keepL βn βs (evL {nc = nc′} {st′} mn ms)) e x
    keepL-s βn βs (just βn′) (just βs′) hn hs e x = walkL-≈ ρ βn βs βn′ βs′ (hn e) (hs e) x
    keepL-s βn βs (just βn′) nothing    hn hs e x = ≈-refl
    keepL-s βn βs nothing    ms         hn hs e x = ≈-refl

    keepN-s : ∀ {E A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E (One ⊗t A) A} (βn : Blk nc) (βs : Blk st) mn ms
            → (∀ e x → Lᶜ ρ nc e x ≈ Lᶜ ρ nc′ e x) → (∀ e x → Lᶜ ρ st e x ≈ Lᶜ ρ st′ e x)
            → ∀ e x → Lᶜ ρ (liter _ (k-roundN βn βs)) e x ≈ Lᶜ ρ (keepN βn βs (evN {nc = nc′} {st′} mn ms)) e x
    keepN-s βn βs (just βn′) (just βs′) hn hs e x = walkN-≈ ρ βn βs βn′ βs′ (hn e) (hs e) x
    keepN-s βn βs (just βn′) nothing    hn hs e x = ≈-refl
    keepN-s βn βs nothing    ms         hn hs e x = ≈-refl

  kt-sound : ∀ {E A B} (t : Tm Γ E A B) → ∀ e x → Lᶜ ρ t e x ≈ Lᶜ ρ (kt t) e x
  ktIt-sound : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (v : WalkV β) → walkV β ≡ v → ∀ e x → Lᶜ ρ (liter f β) e x ≈ Lᶜ ρ (ktIt f β v) e x
  ktIt-sound _ _ (wv-L {nc = nc} {st = st} βn βs) w = keepL-s βn βs (blk? (kt nc)) (blk? (kt st)) (kt-sound nc) (kt-sound st)
  ktIt-sound _ _ (wv-N {nc = nc} {st = st} βn βs) w = keepN-s βn βs (blk? (kt nc)) (blk? (kt st)) (kt-sound nc) (kt-sound st)
  ktIt-sound f β wv-no w = ktIter-s f β (kt f) (blk? (kt f)) w (blkNo (kt f)) (kt-sound f)
  kt-sound (f ∘l g) e x = ≈-trans (>>=-cong (kt-sound g e x) (λ y → kt-sound f e y)) (ktC-sound (kt f) (kt g) (compV (kt f)) e x)
  kt-sound (f ⊗l g) e (a , b) = >>=-cong (kt-sound f e a) (λ a′ → >>=-cong (kt-sound g e b) (λ _ → ≈-refl))
  kt-sound (lcase f g) e (inj₁ a) = kt-sound f e a
  kt-sound (lcase f g) e (inj₂ b) = kt-sound g e b
  kt-sound (lcata F owns alg) e x = cata-cong ρ F (λ y → kt-sound alg e (coh⁻¹ F _ y)) x
  kt-sound (lend b) e (x , a) = >>=-cong (kt-sound b (e , x) a) (λ _ → ≈-refl)
  kt-sound (blift f) e a = kt-sound f tt a
  kt-sound (bfst f) (e₁ , e₂) a = kt-sound f e₁ a
  kt-sound (bsnd f) (e₁ , e₂) a = kt-sound f e₂ a
  kt-sound (bcaseE f g) (inj₁ e) a = kt-sound f e a
  kt-sound (bcaseE f g) (inj₂ e) a = kt-sound g e a
  kt-sound (bout {F} f) e a = kt-sound f (coh⁻¹ F (μt F) (outμ e)) a
  kt-sound (liter f β) = ktIt-sound f β (walkV β) refl
  kt-sound (lcata F (borrows p) alg) e x = ≈-refl
  kt-sound lid e x          = ≈-refl
  kt-sound ρl e x           = ≈-refl
  kt-sound ρl⁻ e x          = ≈-refl
  kt-sound lul e x          = ≈-refl
  kt-sound lul⁻ e x         = ≈-refl
  kt-sound lassoc e x       = ≈-refl
  kt-sound lassoc⁻ e x      = ≈-refl
  kt-sound lswap e x        = ≈-refl
  kt-sound dup e x          = ≈-refl
  kt-sound drop e x         = ≈-refl
  kt-sound linl e x         = ≈-refl
  kt-sound linr e x         = ≈-refl
  kt-sound lzero e x        = ≈-refl
  kt-sound ldist e x        = ≈-refl
  kt-sound lIn e x          = ≈-refl
  kt-sound lOutμ e x        = ≈-refl
  kt-sound (lclo F p) e x   = ≈-refl
  kt-sound (lapp p) e x     = ≈-refl
  kt-sound bcopy e x        = ≈-refl
  kt-sound (bapp p) e x     = ≈-refl
  kt-sound (llam b γ) e x   = ≈-refl
  kt-sound (llamω b γ) e x  = ≈-refl
  kt-sound lev e x          = ≈-refl
  kt-sound bev e x          = ≈-refl
  kt-sound (llamωᶜ b γ) e x = ≈-refl
  kt-sound levω e x         = ≈-refl
  kt-sound lunf e x         = ≈-refl
  kt-sound lout e x         = ≈-refl
  kt-sound (lconst v) e x   = ≈-refl
  kt-sound (lop s) e x      = ≈-refl
