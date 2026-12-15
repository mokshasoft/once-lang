-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Core.GradeMeaning (was `Grade`, T4b) — THE GRADE MEANS WHAT THE SPEC SAYS (plan 0.146 §3).
--
-- The Spec means a derivation of grade `π` in `M π` (`Spec.Core.Meaning`,
-- D317: `M act = T`, finite blocks; `M eff = T∞`), and its loop takes a round
-- of grade `act`: `loop : (A → T (B ⊎ A)) → A → T∞ B` (`Spec.Effect`). The
-- core means a block both ways: `Lᶜ`, in `T∞`, and `Lᴮ`, by induction on the
-- grade judgment, in `T` (as an arrow of grade `act` means, `⟦ Fn k act A B ⟧`).
-- This module shows the two agree:
--
--   * ★ every block's computation IS its block, embedded (`blk-coh`:
--     `Lᶜ t ≈ emb (Lᴮ φ)`), at every table, lent value and input;
--   * so a block means a finite computation (`blk-finite`);
--   * ★ and the loop means the Spec's `loop` of its round's block
--     (`liter-loop`): every round of a server is computed in finite time
--     (GOAL.md).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (sym; cong; cong₂; subst)
open import Agda.Builtin.Sigma using (fst; snd)
open import Agda.Builtin.Sigma using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Core.GradeMeaning
  (fmt : TargetNum) (ans : FFIAnswers)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.IR.Semantics.Trace using (T; ret; call; halt)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; bindBlock; fmap∞; iter∞)
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; cataC; travC; Lᴮ; cataB; travB; bcataC; travS; bcataB; travSB)
open import Once.LinCore.Events.Bisimilarity fmt ans
  using (_≈_; module _≈_; Bl; ≈ret; ≈call; ≈halt; ≈-refl; ≈-trans; ≈-blk; Bl-refl; >>=-cong; iter-cong; ret-bind; bind-assoc; bind-return)
open import Data.Bool.Base using (true; false)
open _≈_ using (block≈)

------------------------------------------------------------------------
-- 1. The embedding `T → T∞` is a monad morphism, up to bisimilarity.
------------------------------------------------------------------------

-- two computations with the same first block
same : ∀ {X} {m m′ : T∞ X} → block m ≡ block m′ → m ≈ m′
same e = ≈-blk e ≈-refl

ret≈ : ∀ {X} {x : X} → return∞ x ≈ emb (ret x)
ret≈ = same refl

emb-bindB : ∀ {X Y} (m : T X) (k : X → T Y)
          → Bl (bindBlock (embB m) (λ x → emb (k x))) (embB (bindT m k))
emb-bindB (ret x)      k = Bl-refl (embB (k x))
emb-bindB (call s a c) k = ≈call (λ y → emb-bindB (c y) k)
emb-bindB (halt s a)   k = ≈halt

emb-bind : ∀ {X Y} (m : T X) (k : X → T Y) → (emb m >>=∞ λ x → emb (k x)) ≈ emb (bindT m k)
block≈ (emb-bind m k) = emb-bindB m k

bind≈ : ∀ {X Y} {m : T∞ X} {a : T X} {k : X → T∞ Y} {c : X → T Y}
      → m ≈ emb a → (∀ x → k x ≈ emb (c x)) → (m >>=∞ k) ≈ emb (bindT a c)
bind≈ {a = a} {c = c} p q = ≈-trans (>>=-cong p q) (emb-bind a c)

fmap≈ : ∀ {X Y} {m : T∞ X} {a : T X} (f : X → Y) → m ≈ emb a → fmap∞ f m ≈ emb (fmapT f a)
fmap≈ f p = bind≈ p (λ _ → ret≈)

-- a mapped run, then a continuation: the run, then the continuation at the image
fmap-then : ∀ {X Y Z} (f : X → Y) (m : T∞ X) (k : Y → T∞ Z) → (fmap∞ f m >>=∞ k) ≈ (m >>=∞ λ x → k (f x))
fmap-then f m k = ≈-trans (bind-assoc m (λ x → return∞ (f x)) k) (>>=-cong ≈-refl (λ _ → ret-bind))

------------------------------------------------------------------------
-- 2. ★ A BLOCK'S COMPUTATION IS ITS BLOCK.
------------------------------------------------------------------------

module _ {Γ : Cx} (ρ : Env Γ) where
  mutual
    blk-coh : ∀ {E A B} {t : Tm Γ E A B} (φ : Blk t) e x → Lᶜ ρ t e x ≈ emb (Lᴮ ρ φ e x)
    blk-coh k-id            e x             = ret≈
    blk-coh (k-∘ φ ψ)       e x             = bind≈ (blk-coh ψ e x) (blk-coh φ e)
    blk-coh (k-⊗ φ ψ)       e (a , b)       = bind≈ (blk-coh φ e a) (λ a′ → fmap≈ (a′ ,_) (blk-coh ψ e b))
    blk-coh k-ρ             e (a , tt)      = ret≈
    blk-coh k-ρ⁻            e x             = ret≈
    blk-coh k-lul           e (tt , a)      = ret≈
    blk-coh k-lul⁻          e x             = ret≈
    blk-coh k-assoc         e ((a , b) , c) = ret≈
    blk-coh k-assoc⁻        e (a , (b , c)) = ret≈
    blk-coh k-swap          e (a , b)       = ret≈
    blk-coh k-dup           e x             = ret≈
    blk-coh k-drop          e x             = ret≈
    blk-coh k-inl           e x             = ret≈
    blk-coh k-inr           e x             = ret≈
    blk-coh (k-case φ ψ)    e (inj₁ a)      = blk-coh φ e a
    blk-coh (k-case φ ψ)    e (inj₂ b)      = blk-coh ψ e b
    blk-coh k-zero          e ()
    blk-coh k-dist          e (x , inj₁ a)  = ret≈
    blk-coh k-dist          e (x , inj₂ b)  = ret≈
    blk-coh k-in            e x             = ret≈
    blk-coh k-out           e x             = ret≈
    blk-coh (k-cata {F} {w = owns} φ) e x  = cata-coh F (λ y → blk-coh φ e (coh⁻¹ F _ y)) x
    blk-coh (k-cata {F} {w = borrows p} φ) (x , e) _ = bcata-coh F (λ w y → blk-coh φ (coh⁻¹ F _ w , e) (coh⁻¹ (shapeF F) _ y)) x
    blk-coh k-clo           e x             = ret≈
    blk-coh k-app           e (x , a)       = ≈-refl
    blk-coh (k-lend φ)      e (x , a)       = fmap≈ (x ,_) (blk-coh φ (e , x) a)
    blk-coh (k-lift φ)      e a             = blk-coh φ tt a
    blk-coh (k-fst φ)       (e₁ , e₂) a     = blk-coh φ e₁ a
    blk-coh (k-snd φ)       (e₁ , e₂) a     = blk-coh φ e₂ a
    blk-coh (k-caseE φ ψ)   (inj₁ e) a      = blk-coh φ e a
    blk-coh (k-caseE φ ψ)   (inj₂ e) a      = blk-coh ψ e a
    blk-coh (k-bout {F} φ)  e a             = blk-coh φ (coh⁻¹ F (μt F) (outμ e)) a
    blk-coh k-copy          e a             = ret≈
    blk-coh k-bapp          x a             = ≈-refl
    blk-coh k-lam           e x             = ret≈
    blk-coh k-lamω          e x             = ret≈
    blk-coh k-ev            e (f , a)       = ≈-refl
    blk-coh k-bev           f a             = ≈-refl
    blk-coh k-lamωᶜ         e x             = ret≈
    blk-coh k-evω           e (f , a)       = ≈-refl
    blk-coh k-const         e x             = ret≈
    blk-coh k-unf           e x             = ret≈
    blk-coh k-nout          e v             = ≈-refl
    blk-coh k-op            e x             = same refl
    -- (prototype, AccLoop) a list walk's round: the next layer read, nil's call or the stepped accumulator
    blk-coh (k-roundL βn βs) e (inμ (inj₁ u) , a)       = ≈-trans (same refl) (fmap≈ inj₁ (blk-coh βn e (u , a)))
    blk-coh (k-roundL βn βs) e (inμ (inj₂ (h , t)) , a) = ≈-trans (same refl) (fmap≈ inj₂ (fmap≈ (t ,_) (blk-coh βs e ((h , tt) , a))))
    blk-coh (k-roundN βn βs) e (inμ (inj₁ u) , a)       = ≈-trans (same refl) (fmap≈ inj₁ (blk-coh βn e (u , a)))
    blk-coh (k-roundN βn βs) e (inμ (inj₂ t) , a)       = ≈-trans (same refl) (fmap≈ inj₂ (fmap≈ (t ,_) (blk-coh βs e (tt , a))))
    -- ★ (decision (a)) the walk: its rounds by the list's induction (`Meaning.walkIterL`), each its parts' block
    blk-coh (k-walkL {βn = βn} {βs}) e (l , a) = walk-cohL βn βs e l a
    blk-coh (k-walkN {βn = βn} {βs}) e (l , a) = walk-cohN βn βs e l a

    walk-cohL : ∀ {b A B E} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} (βn : Blk nc) (βs : Blk st) e l a
              → Lᶜ ρ (liter _ (k-roundL βn βs)) e (l , a) ≈ emb (walkL (Lᴮ ρ βn e) (Lᴮ ρ βs e) l a)
    walk-cohL {nc = nc} βn βs e (inμ (inj₁ u)) a =
      ≈-trans (>>=-cong {m′ = fmap∞ inj₁ (Lᶜ ρ nc e (u , a))} (same refl) (λ _ → ≈-refl))
        (≈-trans (fmap-then inj₁ (Lᶜ ρ nc e (u , a)) _) (≈-trans bind-return (blk-coh βn e (u , a))))
    walk-cohL {st = st} βn βs e (inμ (inj₂ (h , t))) a =
      ≈-trans (>>=-cong {m′ = fmap∞ inj₂ (fmap∞ (t ,_) (Lᶜ ρ st e ((h , tt) , a)))} (same refl) (λ _ → ≈-refl))
        (≈-trans (fmap-then inj₂ (fmap∞ (t ,_) (Lᶜ ρ st e ((h , tt) , a))) _)
          (≈-trans (fmap-then (t ,_) (Lᶜ ρ st e ((h , tt) , a)) _)
            (bind≈ (blk-coh βs e ((h , tt) , a)) (λ a′ → walk-cohL βn βs e t a′))))

    walk-cohN : ∀ {A B E} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E (One ⊗t A) A} (βn : Blk nc) (βs : Blk st) e l a
              → Lᶜ ρ (liter _ (k-roundN βn βs)) e (l , a) ≈ emb (walkN (Lᴮ ρ βn e) (Lᴮ ρ βs e) l a)
    walk-cohN {nc = nc} βn βs e (inμ (inj₁ u)) a =
      ≈-trans (>>=-cong {m′ = fmap∞ inj₁ (Lᶜ ρ nc e (u , a))} (same refl) (λ _ → ≈-refl))
        (≈-trans (fmap-then inj₁ (Lᶜ ρ nc e (u , a)) _) (≈-trans bind-return (blk-coh βn e (u , a))))
    walk-cohN {st = st} βn βs e (inμ (inj₂ t)) a =
      ≈-trans (>>=-cong {m′ = fmap∞ inj₂ (fmap∞ (t ,_) (Lᶜ ρ st e (tt , a)))} (same refl) (λ _ → ≈-refl))
        (≈-trans (fmap-then inj₂ (fmap∞ (t ,_) (Lᶜ ρ st e (tt , a))) _)
          (≈-trans (fmap-then (t ,_) (Lᶜ ρ st e (tt , a)) _)
            (bind≈ (blk-coh βs e (tt , a)) (λ a′ → walk-cohN βn βs e t a′))))

    -- the fold of a block algebra is the block fold
    cata-coh : ∀ F {X : Set} {alg : FS F X → T∞ X} {algB : FS F X → T X}
             → (∀ y → alg y ≈ emb (algB y)) → ∀ x → cataC ρ F alg x ≈ emb (cataB ρ F algB x)
    cata-coh F fa (inμ w) = bind≈ (trav-coh F F fa w) fa

    trav-coh : ∀ F G {X : Set} {alg : FS F X → T∞ X} {algB : FS F X → T X}
             → (∀ y → alg y ≈ emb (algB y)) → ∀ y → travC ρ F G alg y ≈ emb (travB ρ F G algB y)
    trav-coh F Idf      fa y        = cata-coh F fa y
    trav-coh F Kone     fa y        = ret≈
    trav-coh F Kzero    fa ()
    trav-coh F (Kb _)   fa y        = ret≈
    trav-coh F (Kμ _)   fa y        = ret≈
    trav-coh F (G ⊕f H) fa (inj₁ y) = fmap≈ inj₁ (trav-coh F G fa y)
    trav-coh F (G ⊕f H) fa (inj₂ z) = fmap≈ inj₂ (trav-coh F H fa z)
    trav-coh F (G ⊗f H) fa (y , z)  = bind≈ (trav-coh F G fa y) (λ u → fmap≈ (u ,_) (trav-coh F H fa z))

    -- ★ D520: the same for the lent fold
    bcata-coh : ∀ F {X : Set} {alg : FS F (Mu F) → FS (shapeF F) X → T∞ X} {algB : FS F (Mu F) → FS (shapeF F) X → T X}
              → (∀ w y → alg w y ≈ emb (algB w y)) → ∀ x → bcataC ρ F alg x ≈ emb (bcataB ρ F algB x)
    bcata-coh F fa (inμ w) = bind≈ (travS-coh F F fa w) (fa w)

    travS-coh : ∀ F G {X : Set} {alg : FS F (Mu F) → FS (shapeF F) X → T∞ X} {algB : FS F (Mu F) → FS (shapeF F) X → T X}
              → (∀ w y → alg w y ≈ emb (algB w y)) → ∀ y → travS ρ F G alg y ≈ emb (travSB ρ F G algB y)
    travS-coh F Idf      fa y        = bcata-coh F fa y
    travS-coh F Kone     fa y        = ret≈
    travS-coh F Kzero    fa ()
    travS-coh F (Kb _)   fa y        = ret≈
    travS-coh F (Kμ _)   fa y        = ret≈
    travS-coh F (G ⊕f H) fa (inj₁ y) = fmap≈ inj₁ (travS-coh F G fa y)
    travS-coh F (G ⊕f H) fa (inj₂ z) = fmap≈ inj₂ (travS-coh F H fa z)
    travS-coh F (G ⊗f H) fa (y , z)  = bind≈ (travS-coh F G fa y) (λ u → fmap≈ (u ,_) (travS-coh F H fa z))

------------------------------------------------------------------------
-- 3. So a block means a FINITE computation: the first block, with no silent
-- step in it.
------------------------------------------------------------------------

data Fin {X : Set} : T (X ⊎ T∞ X) → Set where
  f-ret  : ∀ {x} → Fin (ret (inj₁ x))
  f-call : ∀ {s a k} → (∀ y → Fin (k y)) → Fin (call s a k)
  f-halt : ∀ {s a} → Fin (halt s a)

record Finite {X : Set} (m : T∞ X) : Set where
  constructor fin
  field unfin : Fin (block m)
open Finite

------------------------------------------------------------------------
-- 4. ★ THE LOOP IS THE SPEC'S: the unfold of a round in `T`.
------------------------------------------------------------------------

-- `Spec.Effect.loop`, over the core's `T∞`: each round runs the block `c a`;
-- where it ends with a `B` the loop returns it, with the next state it goes on
loop : ∀ {A B : Set} → (A → T (B ⊎ A)) → A → T∞ B
loop c = iter∞ (λ a → emb (c a))

-- ★ a loop of the core means the Spec's loop of its round's block

------------------------------------------------------------------------
-- 5. ★ OBSERVING A ν IS RUNNING `obsT` on its coalgebra and seed: the
-- core's own generators mean the Spec's observation (`outν` of an `anaA`).
------------------------------------------------------------------------

mk≈ : ∀ {X} {m m′ : T∞ X} → Bl (block m) (block m′) → m ≈ m′
block≈ (mk≈ b) = b

module _ {Γ : Cx} (ρ : Env Γ) (F : LF) (S : LTy) where
  private
    C = Coalg F S

  -- what `strL` and `mapNu` do to a layer's values
  strM : ∀ G → ⟦ C ⟧ → ⟦ LF∙ G S ⟧ → ⟦ LF∙ G (C ⊗t S) ⟧
  strM Idf      c s        = (c , s)
  strM Kone     c x        = x
  strM Kzero    c ()
  strM (Kb b)   c x        = x
  strM (Kμ G)   c x        = x
  strM (G ⊕f H) c (inj₁ x) = inj₁ (strM G c x)
  strM (G ⊕f H) c (inj₂ y) = inj₂ (strM H c y)
  strM (G ⊗f H) c (x , y)  = (strM G c x , strM H c y)

  mapM : ∀ G → ⟦ LF∙ G (C ⊗t S) ⟧ → ⟦ LF∙ G (Nu F) ⟧
  mapM Idf      cs       = anaN F (cohc F S (fst cs)) (snd cs)
  mapM Kone     x        = x
  mapM Kzero    ()
  mapM (Kb b)   x        = x
  mapM (Kμ G)   x        = x
  mapM (G ⊕f H) (inj₁ x) = inj₁ (mapM G x)
  mapM (G ⊕f H) (inj₂ y) = inj₂ (mapM H y)
  mapM (G ⊗f H) (x , y)  = (mapM G x , mapM H y)

  str-coh : ∀ G (c : ⟦ C ⟧) w → Lᶜ ρ (strL F G S) (tt , c) w ≈ emb (ret (strM G c w))
  str-coh Idf      c s        = same refl
  str-coh Kone     c x        = ret≈
  str-coh Kzero    c ()
  str-coh (Kb b)   c x        = ret≈
  str-coh (Kμ G)   c x        = ret≈
  str-coh (G ⊕f H) c (inj₁ x) = bind≈ (str-coh G c x) (λ _ → ret≈)
  str-coh (G ⊕f H) c (inj₂ y) = bind≈ (str-coh H c y) (λ _ → ret≈)
  str-coh (G ⊗f H) c (x , y)  = bind≈ (str-coh G c x) (λ a′ → fmap≈ (a′ ,_) (str-coh H c y))

  map-coh : ∀ G w → Lᶜ ρ (mapNu F G S) tt w ≈ emb (ret (mapM G w))
  map-coh Idf      cs       = ret≈
  map-coh Kone     x        = ret≈
  map-coh Kzero    ()
  map-coh (Kb b)   x        = ret≈
  map-coh (Kμ G)   x        = ret≈
  map-coh (G ⊕f H) (inj₁ x) = bind≈ (map-coh G x) (λ _ → ret≈)
  map-coh (G ⊕f H) (inj₂ y) = bind≈ (map-coh H y) (λ _ → ret≈)
  map-coh (G ⊗f H) (x , y)  = bind≈ (map-coh G x) (λ a′ → fmap≈ (a′ ,_) (map-coh H y))

  -- ★ D496: the owned form means the same layer
  strO-coh : ∀ G (c : ⟦ C ⟧) w → Lᶜ ρ (strO F G S) tt (c , w) ≈ emb (ret (strM G c w))
  strP-coh : ∀ G H b (c : ⟦ C ⟧) g h → Lᶜ ρ (strP F G H S b) tt (c , (g , h)) ≈ emb (ret (strM G c g , strM H c h))
  strO-coh Idf      c s        = ret≈
  strO-coh Kone     c x        = bind≈ (bind≈ ret≈ (λ a′ → fmap≈ (a′ ,_) ret≈)) (λ _ → ret≈)
  strO-coh Kzero    c ()
  strO-coh (Kb b)   c x        = bind≈ (bind≈ ret≈ (λ a′ → fmap≈ (a′ ,_) ret≈)) (λ _ → ret≈)
  strO-coh (Kμ G)   c x        = bind≈ (bind≈ ret≈ (λ a′ → fmap≈ (a′ ,_) ret≈)) (λ _ → ret≈)
  strO-coh (G ⊕f H) c (inj₁ x) = ≈-trans (same refl) (bind≈ (strO-coh G c x) (λ _ → ret≈))
  strO-coh (G ⊕f H) c (inj₂ y) = ≈-trans (same refl) (bind≈ (strO-coh H c y) (λ _ → ret≈))
  strO-coh (G ⊗f H) c (g , h)  = strP-coh G H (hasId H) c g h
  strP-coh G H true c g h =
    bind≈ (bind≈ (bind≈ (bind≈ (fmap≈ (c ,_) (bind≈ (str-coh G c g) (λ g′ → fmap≈ (g′ ,_) ret≈)))
                               (λ _ → ret≈))
                        (λ _ → bind≈ ret≈ (λ a′ → fmap≈ (a′ ,_) ret≈)))
                 (λ _ → ret≈))
          (λ x → bind≈ ret≈ (λ a′ → fmap≈ (a′ ,_) (strO-coh H (fst (snd x)) (snd (snd x)))))
  strP-coh G H false c g h =
    bind≈ (bind≈ (fmap≈ (c ,_) (bind≈ ret≈ (λ a′ → fmap≈ (a′ ,_) (str-coh H c h))))
                 (λ _ → ret≈))
          (λ x → bind≈ (strO-coh G (fst (fst x)) (snd (fst x))) (λ a′ → fmap≈ (a′ ,_) ret≈))

  -- at each value, the core's layer is the Spec's
  pointwise : ∀ G (c : ⟦ C ⟧) w
            → mapM G (strM G c w) ≡ coh⁻¹ G (Nu F) (mapN F G (cohc F S c) (coh G S w))
  pointwise Idf      c s        = refl
  pointwise Kone     c x        = refl
  pointwise Kzero    c ()
  pointwise (Kb b)   c x        = refl
  pointwise (Kμ G)   c x        = refl
  pointwise (G ⊕f H) c (inj₁ x) = cong inj₁ (pointwise G c x)
  pointwise (G ⊕f H) c (inj₂ y) = cong inj₂ (pointwise H c y)
  pointwise (G ⊗f H) c (x , y)  = cong₂ _,_ (pointwise G c x) (pointwise H c y)

  -- the coalgebra's block, followed by the layer's pieces, is the Spec's
  -- observation of the unfold, block for block
  chain : ∀ (c : ⟦ C ⟧) (m : T ⟦ LF∙ F S ⟧)
        → Bl (embB (bindT (bindT (fmapT (c ,_) m) (λ p → ret (strM F (fst p) (snd p))))
                            (λ w → ret (mapM F w))))
             (embB (fmapT (coh⁻¹ F (Nu F)) (treeN F (cohc F S c) (fmapT (coh F S) m))))
  chain c (ret w)      = subst (λ z → Bl (ret (inj₁ z)) (ret (inj₁ _))) (sym (pointwise F c w)) ≈ret
  chain c (call s a k) = ≈call (λ y → chain c (k y))
  chain c (halt s a)   = ≈halt

  obs-coh : ∀ (c : ⟦ C ⟧) (s : ⟦ S ⟧) {E} (e : ⟦ E ⟧)
          → Lᶜ ρ (obsT F S) tt (c , s) ≈ Lᶜ ρ (lout {F = F} {E = E}) e (anaN F (cohc F S c) s)
  obs-coh c s e =
    ≈-trans (bind≈ (bind≈ (fmap≈ (c ,_) ≈-refl) (λ p → strO-coh F (fst p) (snd p)))
                   (map-coh F))
            (mk≈ (chain c (c s)))
