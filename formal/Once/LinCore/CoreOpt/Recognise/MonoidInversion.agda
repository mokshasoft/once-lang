-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion — plan 0.159 T3b S5 (D768; docs/design/t3b/design.md
-- §4.4): ★ WHAT A FOLD THE MONOID RECOGNISER READS IS. `monoidFold? ds F alg ≡ just (mfold c g s hf)`
-- says `F` is a list of words, the result an `Int`, and the algebra's normal forms the literal `c`
-- on nil and the table op `s` of the generated operand and the tail on cons (`MonoidAlg`). Every
-- arm proof is over this, never over the recogniser's clauses.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.MonoidInversion (fmt : TargetNum) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Integer.Base using (ℤ)
open import Data.Maybe.Base using (Maybe; just; nothing; _<∣>_; _>>=_)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Once.LinCore.Core.FlatTypes using (Base; int; float)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; m2)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-head; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt

------------------------------------------------------------------------
-- 1. A read fold
------------------------------------------------------------------------

-- the layer of a list of words
LIST : Base → LF
LIST b = Kone ⊕f (Kb b ⊗f Idf)

-- an operand a list of `b`s has: an `Int`'s head, or a literal
data GenAt : Gen → Base → Set where
  at-head : GenAt g-head int
  at-lit  : ∀ {k b} → GenAt (g-lit k) b

-- the operand beside the tail, symbolically
genSV : Gen → SV
genSV g-head    = sv-var 0
genSV (g-lit k) = sv-lit {int} k

-- the op's operand: the generated one first, or the folded tail
opArg : Gen → Bool → SV
opArg g true  = sv-pair (genSV g) (sv-var 1)
opArg g false = sv-pair (sv-var 1) (genSV g)

-- ★ what the recogniser read off the algebra
record MonoidAlg {Γ E} (ds : Defs Γ) {b} (alg : Tm Γ E (LF∙ (LIST b) (Bt int)) (Bt int)) (c : ℤ) (g : Gen) (s : Sig) (hf : Bool) : Set where
  field
    nilS  : nilNF ds (LIST b) alg ≡ just (sv-lit {int} c)
    consS : consNF ds (LIST b) alg ≡ just (sv-op s (opArg g hf))
    addS  : isAdd s ≡ true
    genS  : GenAt g b

data MonoidInv {Γ E} (ds : Defs Γ) : ∀ F {A} → Tm Γ E (LF∙ F A) A → MonoidFold → Set where
  monoid-inv : ∀ {b alg c g s hf} → MonoidAlg ds {b} alg c g s hf → MonoidInv ds (LIST b) {Bt int} alg (mfold c g s hf)

------------------------------------------------------------------------
-- 2. The recogniser's pieces, inverted
------------------------------------------------------------------------

private
  whenB-inv : ∀ {X : Set} b {m : Maybe X} {x} → whenB b m ≡ just x → b ≡ true × m ≡ just x
  whenB-inv true q = refl , q
  whenB-inv false ()

  ∧-inv : ∀ a {b} → (a ∧ b) ≡ true → a ≡ true × b ≡ true
  ∧-inv true q = refl , q
  ∧-inv false ()

  m2-inv : ∀ {X Y Z : Set} {h : X → Y → Z} (a : Maybe X) (b : Maybe Y) {z}
         → m2 h a b ≡ just z → Σ X λ x → Σ Y λ y → a ≡ just x × b ≡ just y × h x y ≡ z
  m2-inv (just x) (just y) refl = x , y , refl , refl , refl
  m2-inv (just x) nothing ()
  m2-inv nothing b ()

  bind-inv : ∀ {X Y : Set} (m : Maybe X) {k : X → Maybe Y} {y} → (m >>= k) ≡ just y → Σ X λ x → m ≡ just x × k x ≡ just y
  bind-inv (just x) q = x , refl , q
  bind-inv nothing ()

  headBase-inv : ∀ F {b} → headBase F ≡ just b → F ≡ LIST b
  headBase-inv (Kone ⊕f (Kb b ⊗f Idf)) refl = refl
  headBase-inv Idf ()
  headBase-inv Kone ()
  headBase-inv Kzero ()
  headBase-inv (Kb b) ()
  headBase-inv (Kμ F) ()
  headBase-inv (F ⊗f G) ()
  headBase-inv (Idf ⊕f G) ()
  headBase-inv (Kzero ⊕f G) ()
  headBase-inv (Kb b ⊕f G) ()
  headBase-inv (Kμ F ⊕f G) ()
  headBase-inv ((F ⊕f H) ⊕f G) ()
  headBase-inv ((F ⊗f H) ⊕f G) ()
  headBase-inv (Kone ⊕f Idf) ()
  headBase-inv (Kone ⊕f Kone) ()
  headBase-inv (Kone ⊕f Kzero) ()
  headBase-inv (Kone ⊕f Kb b) ()
  headBase-inv (Kone ⊕f Kμ G) ()
  headBase-inv (Kone ⊕f (G ⊕f H)) ()
  headBase-inv (Kone ⊕f (Idf ⊗f H)) ()
  headBase-inv (Kone ⊕f (Kone ⊗f H)) ()
  headBase-inv (Kone ⊕f (Kzero ⊗f H)) ()
  headBase-inv (Kone ⊕f (Kμ G ⊗f H)) ()
  headBase-inv (Kone ⊕f ((G ⊕f K) ⊗f H)) ()
  headBase-inv (Kone ⊕f ((G ⊗f K) ⊗f H)) ()
  headBase-inv (Kone ⊕f (Kb b ⊗f Kone)) ()
  headBase-inv (Kone ⊕f (Kb b ⊗f Kzero)) ()
  headBase-inv (Kone ⊕f (Kb b ⊗f Kb b′)) ()
  headBase-inv (Kone ⊕f (Kb b ⊗f Kμ G)) ()
  headBase-inv (Kone ⊕f (Kb b ⊗f (G ⊕f H))) ()
  headBase-inv (Kone ⊕f (Kb b ⊗f (G ⊗f H))) ()

  isInt-true : ∀ A → isInt A ≡ true → A ≡ Bt int
  isInt-true (Bt int) q = refl
  isInt-true (Bt float) ()
  isInt-true One ()
  isInt-true Zero ()
  isInt-true (A ⊗t B) ()
  isInt-true (A ⊕t B) ()
  isInt-true (Ct l X) ()
  isInt-true (Fn k g A B) ()
  isInt-true (Nu F) ()
  isInt-true (μt F) ()

  headOK-inv : ∀ b g → headOK b g ≡ true → GenAt g b
  headOK-inv int   g-head    q = at-head
  headOK-inv float g-head    ()
  headOK-inv int   (g-lit k) q = at-lit
  headOK-inv float (g-lit k) q = at-lit

  constOf-inv : ∀ m {c} → constOf m ≡ just c → m ≡ just (sv-lit {int} c)
  constOf-inv (just (sv-lit {int} z)) refl = refl
  constOf-inv (just (sv-lit {float} z)) ()
  constOf-inv nothing ()
  constOf-inv (just sv-unit) ()
  constOf-inv (just (sv-pair a b)) ()
  constOf-inv (just (sv-inl a)) ()
  constOf-inv (just (sv-inr b)) ()
  constOf-inv (just (sv-var k)) ()
  constOf-inv (just (sv-op s x)) ()
  constOf-inv (just (sv-lam1 _ _ _)) ()
  constOf-inv (just (sv-lamω _ _ _)) ()
  constOf-inv (just (sv-lamωᶜ _ _ _)) ()
  constOf-inv (just (sv-ct _)) ()

  genOf-inv : ∀ a {g} → genOf a ≡ just g → a ≡ genSV g
  genOf-inv (sv-var zero) refl = refl
  genOf-inv (sv-lit {int} k) refl = refl
  genOf-inv (sv-var (suc k)) ()
  genOf-inv (sv-lit {float} k) ()
  genOf-inv sv-unit ()
  genOf-inv (sv-pair a b) ()
  genOf-inv (sv-inl a) ()
  genOf-inv (sv-inr b) ()
  genOf-inv (sv-op s x) ()
  genOf-inv (sv-lam1 _ _ _) ()
  genOf-inv (sv-lamω _ _ _) ()
  genOf-inv (sv-lamωᶜ _ _ _) ()
  genOf-inv (sv-ct _) ()

  isTail-inv : ∀ a → isTail a ≡ true → a ≡ sv-var 1
  isTail-inv (sv-var (suc zero)) q = refl
  isTail-inv (sv-var zero) ()
  isTail-inv (sv-var (suc (suc k))) ()
  isTail-inv (sv-lit k) ()
  isTail-inv sv-unit ()
  isTail-inv (sv-pair a b) ()
  isTail-inv (sv-inl a) ()
  isTail-inv (sv-inr b) ()
  isTail-inv (sv-op s x) ()
  isTail-inv (sv-lam1 _ _ _) ()
  isTail-inv (sv-lamω _ _ _) ()
  isTail-inv (sv-lamωᶜ _ _ _) ()
  isTail-inv (sv-ct _) ()

  sideOf-inv : ∀ s h m t {r} → sideOf s h m t ≡ just r → Σ Gen λ g → m ≡ just g × t ≡ true × r ≡ (s , g , h)
  sideOf-inv s h (just g) true  refl = g , refl , refl , refl
  sideOf-inv s h (just g) false ()
  sideOf-inv s h nothing  t     ()

  -- one side read: the two operands, in its order
  first : ∀ s a b {r} → sideOf s true (genOf a) (isTail b) ≡ just r
        → sv-op s (sv-pair a b) ≡ sv-op (proj₁ r) (opArg (proj₁ (proj₂ r)) (proj₂ (proj₂ r)))
  first s a b q =
    case sideOf-inv s true (genOf a) (isTail b) q of λ where
      (g , ga , tb , refl) → cong (sv-op s) (cong₂ sv-pair (genOf-inv a ga) (isTail-inv b tb))

  second : ∀ s a b {r} → sideOf s false (genOf b) (isTail a) ≡ just r
         → sv-op s (sv-pair a b) ≡ sv-op (proj₁ r) (opArg (proj₁ (proj₂ r)) (proj₂ (proj₂ r)))
  second s a b q =
    case sideOf-inv s false (genOf b) (isTail a) q of λ where
      (g , gb , ta , refl) → cong (sv-op s) (cong₂ sv-pair (isTail-inv a ta) (genOf-inv b gb))

  orElse-inv : ∀ {X : Set} (m m′ : Maybe X) {x} → (m <∣> m′) ≡ just x → (m ≡ just x) ⊎ (m′ ≡ just x)
  orElse-inv (just _) m′ q = inj₁ q
  orElse-inv nothing  m′ q = inj₂ q

  -- either side read: the pair is the op's operand
  side-inv : ∀ s a b {s′ g hf} → (sideOf s true (genOf a) (isTail b) <∣> sideOf s false (genOf b) (isTail a)) ≡ just (s′ , g , hf)
           → sv-op s (sv-pair a b) ≡ sv-op s′ (opArg g hf)
  side-inv s a b q =
    case orElse-inv (sideOf s true (genOf a) (isTail b)) (sideOf s false (genOf b) (isTail a)) q of λ where
      (inj₁ q₁) → first s a b q₁
      (inj₂ q₂) → second s a b q₂

  consOf-inv : ∀ m {s g hf} → consOf m ≡ just (s , g , hf) → m ≡ just (sv-op s (opArg g hf))
  consOf-inv (just (sv-op s (sv-pair a b))) q = cong just (side-inv s a b q)
  consOf-inv nothing ()
  consOf-inv (just sv-unit) ()
  consOf-inv (just (sv-pair a b)) ()
  consOf-inv (just (sv-inl a)) ()
  consOf-inv (just (sv-inr b)) ()
  consOf-inv (just (sv-var k)) ()
  consOf-inv (just (sv-lit z)) ()
  consOf-inv (just (sv-lam1 _ _ _)) ()
  consOf-inv (just (sv-lamω _ _ _)) ()
  consOf-inv (just (sv-lamωᶜ _ _ _)) ()
  consOf-inv (just (sv-ct _)) ()
  consOf-inv (just (sv-op s sv-unit)) ()
  consOf-inv (just (sv-op s (sv-inl a))) ()
  consOf-inv (just (sv-op s (sv-inr b))) ()
  consOf-inv (just (sv-op s (sv-var k))) ()
  consOf-inv (just (sv-op s (sv-lit z))) ()
  consOf-inv (just (sv-op s (sv-lam1 _ _ _))) ()
  consOf-inv (just (sv-op s (sv-lamω _ _ _))) ()
  consOf-inv (just (sv-op s (sv-lamωᶜ _ _ _))) ()
  consOf-inv (just (sv-op s (sv-ct _))) ()
  consOf-inv (just (sv-op s (sv-op s′ x))) ()

  inTable-inv : ∀ b s g h {r} → inTable b (s , g , h) ≡ just r → r ≡ (s , g , h) × isAdd s ≡ true × GenAt g b
  inTable-inv b s g h q =
    case whenB-inv (isAdd s ∧ headOK b g) q of λ where
      (e , refl) → refl , proj₁ (∧-inv (isAdd s) e) , headOK-inv b g (proj₂ (∧-inv (isAdd s) e))

  -- the pieces put together, over the two normal forms as variables
  read-inv : ∀ {Γ E A} {ds : Defs Γ} F (alg : Tm Γ E (LF∙ F A) A) b {m} → F ≡ LIST b → A ≡ Bt int
           → m2 mk (constOf (nilNF ds F alg)) (consOf (consNF ds F alg) >>= inTable b) ≡ just m → MonoidInv ds F alg m
  read-inv {ds = ds} F alg b refl refl q =
    case m2-inv (constOf (nilNF ds F alg)) (consOf (consNF ds F alg) >>= inTable b) q of λ where
      (c , r , qc , qr , refl) →
        case bind-inv (consOf (consNF ds F alg)) qr of λ where
          ((s , g , h) , qo , qt) →
            case inTable-inv b s g h qt of λ where
              (refl , qa , qg) → monoid-inv (record { nilS = constOf-inv _ qc ; consS = consOf-inv _ qo ; addS = qa ; genS = qg })

-- ★ what `monoidFold?` accepts: a list of words folded into an `Int`, by a recognised algebra
monoidFold-inv : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) {m} → monoidFold? ds F alg ≡ just m → MonoidInv ds F alg m
monoidFold-inv {A = A} ds F alg q = go (headBase F) refl q
  where
    go : ∀ mb {m} → headBase F ≡ mb → readAt mb (isInt A) (nilNF ds F alg) (consNF ds F alg) ≡ just m → MonoidInv ds F alg m
    go (just b) e q′ =
      let (i , q″) = whenB-inv (isInt A) q′
      in read-inv F alg b (headBase-inv F e) (isInt-true A i) q″
    go nothing e ()
