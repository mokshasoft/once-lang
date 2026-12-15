-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.WalkLaws — plan 0.159 M-Acc (decision 1, `reround`, 2026-12-15): what every pass's
-- loop clause needs of a loop's meaning (`Core.Meaning.loopM`).
--
--   * a list walk respects bisimilar rounds, by the list (`walkL-cong`); its round is fixed structure over
--     its parts (`Syntax.k-roundL`'s index), so two walks whose parts are bisimilar are (`walkL-≈`): a pass
--     that rebuilds a walk over its rewritten parts (`Rewrite.reroundL`) keeps its meaning;
--   * the evidence `Rewrite.blk?` decides is never a round's (`blkNo`), so a loop rebuilt over `blk?` stays
--     an `iter∞` (`loopNo`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.WalkLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Product.Base using (_×_; _,_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Sum.Relation.Binary.Pointwise using (Pointwise)
import Data.Sum.Relation.Binary.Pointwise as PW
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Once.IR.Semantics.Iterative using (T∞; iter∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; >>=-cong; iter-cong; _≈[_]_; ret≈R; >>=-congR; iter-congR)
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; m2; blk?; walkB; WalkV; wv-L; wv-N; wv-no; walkV)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM)

------------------------------------------------------------------------
-- The loops respect bisimilar rounds
------------------------------------------------------------------------

next-cong : ∀ {X B : Set} {k k′ : X → T∞ B} → (∀ x → k x ≈ k′ x) → ∀ y → next k y ≈ next k′ y
next-cong kk (inj₁ b) = ≈-refl
next-cong kk (inj₂ x) = kk x

iter∞-cong : ∀ {A B : Set} {r r′ : A → T∞ (B ⊎ A)} → (∀ x → r x ≈ r′ x) → ∀ x → iter∞ r x ≈ iter∞ r′ x
iter∞-cong rr x = iter-cong rr (rr x)

walkL-cong : ∀ {b} {S B : Set} (l : Mu (Kone ⊕f (Kb b ⊗f Idf)))
             {r r′ : Mu (Kone ⊕f (Kb b ⊗f Idf)) × S → T∞ (B ⊎ (Mu (Kone ⊕f (Kb b ⊗f Idf)) × S))}
           → (∀ x → r x ≈ r′ x) → ∀ s → walkIterL l r s ≈ walkIterL l r′ s
walkL-cong (inμ (inj₁ u))       rr s = >>=-cong (rr s) (next-cong (iter∞-cong rr))
walkL-cong (inμ (inj₂ (h , t))) rr s = >>=-cong (rr s) (next-cong (walkL-cong t rr))

walkN-cong : ∀ {S B : Set} (l : Mu (Kone ⊕f Idf)) {r r′ : Mu (Kone ⊕f Idf) × S → T∞ (B ⊎ (Mu (Kone ⊕f Idf) × S))}
           → (∀ x → r x ≈ r′ x) → ∀ s → walkIterN l r s ≈ walkIterN l r′ s
walkN-cong (inμ (inj₁ u)) rr s = >>=-cong (rr s) (next-cong (iter∞-cong rr))
walkN-cong (inμ (inj₂ t)) rr s = >>=-cong (rr s) (next-cong (walkN-cong t rr))

------------------------------------------------------------------------
-- … and related rounds (`_≈[_]_`, states related by `RS`, results by `RB`)
------------------------------------------------------------------------

next-congR : ∀ {X X′ B B′ : Set} {RS : X → X′ → Set} {RB : B → B′ → Set} {k : X → T∞ B} {k′ : X′ → T∞ B′}
           → (∀ {x x′} → RS x x′ → k x ≈[ RB ] k′ x′) → ∀ {y y′} → Pointwise RB RS y y′ → next k y ≈[ RB ] next k′ y′
next-congR kk (PW.inj₁ r) = ret≈R r
next-congR kk (PW.inj₂ r) = kk r

walkL-congR : ∀ {b} {S S′ B B′ : Set} {RS : Mu (Kone ⊕f (Kb b ⊗f Idf)) × S → Mu (Kone ⊕f (Kb b ⊗f Idf)) × S′ → Set}
              {RB : B → B′ → Set} (l : Mu (Kone ⊕f (Kb b ⊗f Idf)))
              {r : Mu (Kone ⊕f (Kb b ⊗f Idf)) × S → T∞ (B ⊎ (Mu (Kone ⊕f (Kb b ⊗f Idf)) × S))}
              {r′ : Mu (Kone ⊕f (Kb b ⊗f Idf)) × S′ → T∞ (B′ ⊎ (Mu (Kone ⊕f (Kb b ⊗f Idf)) × S′))}
            → (∀ {s s′} → RS s s′ → r s ≈[ Pointwise RB RS ] r′ s′) → ∀ {s s′} → RS s s′ → walkIterL l r s ≈[ RB ] walkIterL l r′ s′
walkL-congR (inμ (inj₁ u))       rr rs = >>=-congR (rr rs) (next-congR (λ r → iter-congR rr (rr r)))
walkL-congR (inμ (inj₂ (h , t))) rr rs = >>=-congR (rr rs) (next-congR (walkL-congR t rr))

walkN-congR : ∀ {S S′ B B′ : Set} {RS : Mu (Kone ⊕f Idf) × S → Mu (Kone ⊕f Idf) × S′ → Set} {RB : B → B′ → Set}
              (l : Mu (Kone ⊕f Idf)) {r : Mu (Kone ⊕f Idf) × S → T∞ (B ⊎ (Mu (Kone ⊕f Idf) × S))}
              {r′ : Mu (Kone ⊕f Idf) × S′ → T∞ (B′ ⊎ (Mu (Kone ⊕f Idf) × S′))}
            → (∀ {s s′} → RS s s′ → r s ≈[ Pointwise RB RS ] r′ s′) → ∀ {s s′} → RS s s′ → walkIterN l r s ≈[ RB ] walkIterN l r′ s′
walkN-congR (inμ (inj₁ u)) rr rs = >>=-congR (rr rs) (next-congR (λ r → iter-congR rr (rr r)))
walkN-congR (inμ (inj₂ t)) rr rs = >>=-congR (rr rs) (next-congR (walkN-congR t rr))

-- two loops read the same way: both walks of one kind, or neither
data Same {Γ E} : ∀ {A C} {f f′ : Tm Γ E A C} {β : Blk f} {β′ : Blk f′} → WalkV β → WalkV β′ → Set where
  s-L  : ∀ {b A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E ((Bt b ⊗t One) ⊗t A) A}
         {βn : Blk nc} {βs : Blk st} {βn′ : Blk nc′} {βs′ : Blk st′} → Same (wv-L βn βs) (wv-L βn′ βs′)
  s-N  : ∀ {A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E (One ⊗t A) A}
         {βn : Blk nc} {βs : Blk st} {βn′ : Blk nc′} {βs′ : Blk st′} → Same (wv-N βn βs) (wv-N βn′ βs′)
  s-no : ∀ {A C} {f f′ : Tm Γ E A C} {β : Blk f} {β′ : Blk f′} → Same (wv-no {β = β}) (wv-no {β = β′})

same-refl : ∀ {Γ E A C} {f : Tm Γ E A C} {β : Blk f} (v : WalkV β) → Same v v
same-refl (wv-L βn βs) = s-L
same-refl (wv-N βn βs) = s-N
same-refl wv-no        = s-no

------------------------------------------------------------------------
-- A walk over bisimilar parts (its round's skeleton reads no environment)
------------------------------------------------------------------------

-- (the term a piece of evidence is about)
idx : ∀ {Γ E A B} {t : Tm Γ E A B} → Blk t → Tm Γ E A B
idx {t = t} _ = t

module _ {Γ : Cx} (ρ : Env Γ) where
  private
    dist-≈ : ∀ {E E′ X A B} (y : ⟦ E ⟧) (z : ⟦ E′ ⟧) (w : ⟦ X ⟧ × (⟦ A ⟧ ⊎ ⟦ B ⟧))
           → Lᶜ ρ (ldist {X = X} {A = A} {B = B} {E = E}) y w ≈ Lᶜ ρ (ldist {X = X} {A = A} {B = B} {E = E′}) z w
    dist-≈ y z (x , inj₁ a) = ≈-refl
    dist-≈ y z (x , inj₂ b) = ≈-refl

    caseC : ∀ {E E′ A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} {f′ : Tm Γ E′ A C} {g′ : Tm Γ E′ B C} {y : ⟦ E ⟧} {z : ⟦ E′ ⟧}
          → (∀ a → Lᶜ ρ f y a ≈ Lᶜ ρ f′ z a) → (∀ b → Lᶜ ρ g y b ≈ Lᶜ ρ g′ z b) → ∀ w → Lᶜ ρ (lcase f g) y w ≈ Lᶜ ρ (lcase f′ g′) z w
    caseC hf hg (inj₁ a) = hf a
    caseC hf hg (inj₂ b) = hg b

  roundL-≈ : ∀ {E E′ b A B} {nc : Tm Γ E (One ⊗t A) B} {nc′ : Tm Γ E′ (One ⊗t A) B} {st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} {st′ : Tm Γ E′ ((Bt b ⊗t One) ⊗t A) A}
             (βn : Blk nc) (βs : Blk st) (βn′ : Blk nc′) (βs′ : Blk st′) {y : ⟦ E ⟧} {z : ⟦ E′ ⟧}
           → (∀ x → Lᶜ ρ nc y x ≈ Lᶜ ρ nc′ z x) → (∀ x → Lᶜ ρ st y x ≈ Lᶜ ρ st′ z x)
           → ∀ x → Lᶜ ρ (idx (k-roundL βn βs)) y x ≈ Lᶜ ρ (idx (k-roundL βn′ βs′)) z x
  roundL-≈ {E = E} {E′} {b = b} {A = A} βn βs βn′ βs′ {y} {z} hn hs x =
    >>=-cong (>>=-cong ≈-refl (dist-≈ {E = E} {E′ = E′} {X = A} {A = One} {B = LF∙ (Kb b ⊗f Idf) (μt (Kone ⊕f (Kb b ⊗f Idf)))} y z))
      (caseC (λ u → >>=-cong (>>=-cong ≈-refl hn) (λ _ → ≈-refl))
      (λ v → >>=-cong (>>=-cong ≈-refl (λ p → >>=-cong ≈-refl (λ a′ → >>=-cong (>>=-cong ≈-refl hs) (λ _ → ≈-refl)))) (λ _ → ≈-refl)))

  roundN-≈ : ∀ {E E′ A B} {nc : Tm Γ E (One ⊗t A) B} {nc′ : Tm Γ E′ (One ⊗t A) B} {st : Tm Γ E (One ⊗t A) A} {st′ : Tm Γ E′ (One ⊗t A) A}
             (βn : Blk nc) (βs : Blk st) (βn′ : Blk nc′) (βs′ : Blk st′) {y : ⟦ E ⟧} {z : ⟦ E′ ⟧}
           → (∀ x → Lᶜ ρ nc y x ≈ Lᶜ ρ nc′ z x) → (∀ x → Lᶜ ρ st y x ≈ Lᶜ ρ st′ z x)
           → ∀ x → Lᶜ ρ (idx (k-roundN βn βs)) y x ≈ Lᶜ ρ (idx (k-roundN βn′ βs′)) z x
  roundN-≈ {E = E} {E′} {A = A} βn βs βn′ βs′ {y} {z} hn hs x =
    >>=-cong (>>=-cong ≈-refl (dist-≈ {E = E} {E′ = E′} {X = A} {A = One} {B = LF∙ Idf (μt (Kone ⊕f Idf))} y z))
      (caseC (λ u → >>=-cong (>>=-cong ≈-refl hn) (λ _ → ≈-refl))
      (λ v → >>=-cong (>>=-cong ≈-refl (λ p → >>=-cong ≈-refl (λ a′ → >>=-cong (>>=-cong ≈-refl hs) (λ _ → ≈-refl)))) (λ _ → ≈-refl)))

  -- ★ two walks over bisimilar parts are bisimilar
  walkL-≈ : ∀ {E E′ b A B} {nc : Tm Γ E (One ⊗t A) B} {nc′ : Tm Γ E′ (One ⊗t A) B} {st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} {st′ : Tm Γ E′ ((Bt b ⊗t One) ⊗t A) A}
            (βn : Blk nc) (βs : Blk st) (βn′ : Blk nc′) (βs′ : Blk st′) {y : ⟦ E ⟧} {z : ⟦ E′ ⟧}
          → (∀ x → Lᶜ ρ nc y x ≈ Lᶜ ρ nc′ z x) → (∀ x → Lᶜ ρ st y x ≈ Lᶜ ρ st′ z x)
          → ∀ x → Lᶜ ρ (liter _ (k-roundL βn βs)) y x ≈ Lᶜ ρ (liter _ (k-roundL βn′ βs′)) z x
  walkL-≈ βn βs βn′ βs′ hn hs (l , a) = walkL-cong l (roundL-≈ βn βs βn′ βs′ hn hs) (l , a)

  walkN-≈ : ∀ {E E′ A B} {nc : Tm Γ E (One ⊗t A) B} {nc′ : Tm Γ E′ (One ⊗t A) B} {st : Tm Γ E (One ⊗t A) A} {st′ : Tm Γ E′ (One ⊗t A) A}
            (βn : Blk nc) (βs : Blk st) (βn′ : Blk nc′) (βs′ : Blk st′) {y : ⟦ E ⟧} {z : ⟦ E′ ⟧}
          → (∀ x → Lᶜ ρ nc y x ≈ Lᶜ ρ nc′ z x) → (∀ x → Lᶜ ρ st y x ≈ Lᶜ ρ st′ z x)
          → ∀ x → Lᶜ ρ (liter _ (k-roundN βn βs)) y x ≈ Lᶜ ρ (liter _ (k-roundN βn′ βs′)) z x
  walkN-≈ βn βs βn′ βs′ hn hs (l , a) = walkN-cong l (roundN-≈ βn βs βn′ βs′ hn hs) (l , a)

  -- any other loop is `iter∞`
  loopNo : ∀ {E A B} {f : Tm Γ E A (B ⊕t A)} {β : Blk f} → walkV β ≡ wv-no → ∀ e a
         → Lᶜ ρ (liter f β) e a ≡ iter∞ (Lᶜ ρ f e) a
  loopNo {f = f} w e a = cong (λ v → loopM v (Lᶜ ρ f e) a) w

------------------------------------------------------------------------
-- `blk?` decides no round's evidence
------------------------------------------------------------------------

NoRound : ∀ {Γ E A B} {t : Tm Γ E A B} → Blk t → Set
NoRound β = walkV β ≡ wv-no

private
  m1-no : ∀ {Γ E A B Γ′ E′ A′ B′} {s : Tm Γ′ E′ A′ B′} {t : Tm Γ E A B} (h : Blk s → Blk t) → (∀ x → NoRound (h x))
        → ∀ m → OkM NoRound (m1 h m)
  m1-no h hn (just x) = hn x
  m1-no h hn nothing  = _

  m2-no : ∀ {Γ E A B Γ₁ E₁ A₁ B₁ Γ₂ E₂ A₂ B₂} {s₁ : Tm Γ₁ E₁ A₁ B₁} {s₂ : Tm Γ₂ E₂ A₂ B₂} {t : Tm Γ E A B}
          (h : Blk s₁ → Blk s₂ → Blk t) → (∀ x y → NoRound (h x y)) → ∀ m n → OkM NoRound (m2 h m n)
  m2-no h hn (just x) (just y) = hn x y
  m2-no h hn (just x) nothing  = _
  m2-no h hn nothing  n        = _

  walkB-no : ∀ {Γ E A B} {f : Tm Γ E A (B ⊕t A)} {β : Blk f} (v : WalkV β) → OkM NoRound (walkB v)
  walkB-no (wv-L βn βs) = refl
  walkB-no (wv-N βn βs) = refl
  walkB-no wv-no        = _

blkNo : ∀ {Γ E A B} (t : Tm Γ E A B) → OkM NoRound (blk? t)
blkNo lid              = refl
blkNo (f ∘l g)         = m2-no k-∘ (λ _ _ → refl) (blk? f) (blk? g)
blkNo (f ⊗l g)         = m2-no k-⊗ (λ _ _ → refl) (blk? f) (blk? g)
blkNo ρl               = refl
blkNo ρl⁻              = refl
blkNo lul              = refl
blkNo lul⁻             = refl
blkNo lassoc           = refl
blkNo lassoc⁻          = refl
blkNo lswap            = refl
blkNo dup              = refl
blkNo drop             = refl
blkNo linl             = refl
blkNo linr             = refl
blkNo (lcase f g)      = m2-no k-case (λ _ _ → refl) (blk? f) (blk? g)
blkNo lzero            = refl
blkNo ldist            = refl
blkNo lIn              = refl
blkNo lOutμ            = refl
blkNo (lcata F {at = a} w alg) = m1-no (k-cata {at = a} {w = w}) (λ _ → refl) (blk? alg)
blkNo (lclo F p)       = refl
blkNo (lapp {g = act} p) = refl
blkNo (lapp {g = eff} p) = _
blkNo (lend b)         = m1-no k-lend (λ _ → refl) (blk? b)
blkNo (blift f)        = m1-no k-lift (λ _ → refl) (blk? f)
blkNo (bfst f)         = m1-no k-fst (λ _ → refl) (blk? f)
blkNo (bsnd f)         = m1-no k-snd (λ _ → refl) (blk? f)
blkNo (bcaseE f g)     = m2-no k-caseE (λ _ _ → refl) (blk? f) (blk? g)
blkNo (bout f)         = m1-no k-bout (λ _ → refl) (blk? f)
blkNo bcopy            = refl
blkNo (bapp {g = act} p) = refl
blkNo (bapp {g = eff} p) = _
blkNo (llam b γ)       = refl
blkNo (llamω b γ)      = refl
blkNo (lev {g = act})  = refl
blkNo (lev {g = eff})  = _
blkNo (bev {g = act})  = refl
blkNo (bev {g = eff})  = _
blkNo (llamωᶜ b₀ γ)    = refl
blkNo (levω {g = act}) = refl
blkNo (levω {g = eff}) = _
blkNo lunf             = refl
blkNo lout             = refl
blkNo (lconst v)       = refl
blkNo (lop s)          = refl
blkNo (liter f β)      = walkB-no (walkV β)
