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

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Integer.Base using (ℤ)
open import Data.Maybe.Base using (Maybe; just; nothing; _<∣>_; _>>=_)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)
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

-- the layer of a list of `Unit + Unit`, and the type
BLIST : LF
BLIST = Kone ⊕f ((Kone ⊕f Kone) ⊗f Idf)

BOOL : LTy
BOOL = One ⊕t One

-- ★ what the case reader read off the algebra
record CaseAlg {Γ E} (ds : Defs Γ) (alg : Tm Γ E (LF∙ BLIST BOOL) BOOL) (c z : Bool) : Set where
  field
    nilS  : nilNF ds BLIST alg ≡ just (tagSV c)
    zeroS : consAt ds BLIST alg z ≡ just (tagSV z)
    unitS : consAt ds BLIST alg (not z) ≡ just (sv-var 1)

-- (D798) the counter's layer
NAT : LF
NAT = Kone ⊕f Idf

-- ★ what the counter's reader read off the algebra: nil the literal `c`, the cons the table op `s` of the
-- literal `k` and the folded tail
record NatAlg {Γ E} (ds : Defs Γ) (alg : Tm Γ E (LF∙ NAT (Bt int)) (Bt int)) (c k : ℤ) (s : Sig) (hf : Bool) : Set where
  field
    nilS  : nilNF ds NAT alg ≡ just (sv-lit {int} c)
    consS : natNF ds NAT alg ≡ just (sv-op s (opArg (g-lit k) hf))
    addS  : isAdd s ≡ true

-- ★ what a reading says: the op form's algebra over a list of words, or the case form's over a list of
-- `Unit + Unit`
data MonoidInv {Γ E} (ds : Defs Γ) : ∀ F {A} → Tm Γ E (LF∙ F A) A → MonoidFold → Set where
  monoid-inv : ∀ {b alg c g s hf} → MonoidAlg ds {b} alg c g s hf → MonoidInv ds (LIST b) {Bt int} alg (mfold c g s hf)
  monoid-case : ∀ {alg c z} → CaseAlg ds alg c z → MonoidInv ds BLIST {BOOL} alg (mcase c z)
  -- (D798) a counter's op form
  monoid-nat : ∀ {alg c k s hf} → NatAlg ds alg c k s hf → MonoidInv ds NAT {Bt int} alg (mfold c (g-lit k) s hf)

-- ★ (D798) what the counter's reading says: the op form's algebra over a counter
data NatInv {Γ E} (ds : Defs Γ) : ∀ F {A} → Tm Γ E (LF∙ F A) A → MonoidFold → Set where
  nat-inv : ∀ {alg c k s hf} → NatAlg ds alg c k s hf → NatInv ds NAT {Bt int} alg (mfold c (g-lit k) s hf)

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

-- what `opFold?` accepts: a list of words folded into an `Int`, by a recognised algebra
opFold-inv : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) {m} → opFold? ds F alg ≡ just m → MonoidInv ds F alg m
opFold-inv {A = A} ds F alg q = go (headBase F) refl q
  where
    go : ∀ mb {m} → headBase F ≡ mb → readAt mb (isInt A) (nilNF ds F alg) (consNF ds F alg) ≡ just m → MonoidInv ds F alg m
    go (just b) e q′ =
      let (i , q″) = whenB-inv (isInt A) q′
      in read-inv F alg b (headBase-inv F e) (isInt-true A i) q″
    go nothing e ()

------------------------------------------------------------------------
-- 3. ★ THE CASE FORM (S6a): `caseFold? ds F alg ≡ just (c , z)` says `F` is a list of `Unit + Unit`,
-- the result one, the nil's normal form the tag `c`, the zero's arm its own tag `z`, the other's the
-- folded tail (`CaseAlg`)
------------------------------------------------------------------------

data CaseInv {Γ E} (ds : Defs Γ) : ∀ F {A} → Tm Γ E (LF∙ F A) A → Bool → Bool → Set where
  case-inv : ∀ {alg c z} → CaseAlg ds alg c z → CaseInv ds BLIST {BOOL} alg c z

private
  isKone-inv : ∀ F → isKone F ≡ true → F ≡ Kone
  isKone-inv Kone q = refl
  isKone-inv Idf ()
  isKone-inv Kzero ()
  isKone-inv (Kb b) ()
  isKone-inv (Kμ F) ()
  isKone-inv (F ⊕f G) ()
  isKone-inv (F ⊗f G) ()

  isIdf-inv : ∀ F → isIdf F ≡ true → F ≡ Idf
  isIdf-inv Idf q = refl
  isIdf-inv Kone ()
  isIdf-inv Kzero ()
  isIdf-inv (Kb b) ()
  isIdf-inv (Kμ F) ()
  isIdf-inv (F ⊕f G) ()
  isIdf-inv (F ⊗f G) ()

  isBoolF-inv : ∀ F → isBoolF F ≡ true → F ≡ (Kone ⊕f Kone)
  isBoolF-inv (F ⊕f G) q = cong₂ _⊕f_ (isKone-inv F (proj₁ (∧-inv (isKone F) q))) (isKone-inv G (proj₂ (∧-inv (isKone F) q)))
  isBoolF-inv Idf ()
  isBoolF-inv Kone ()
  isBoolF-inv Kzero ()
  isBoolF-inv (Kb b) ()
  isBoolF-inv (Kμ F) ()
  isBoolF-inv (F ⊗f G) ()

  isBoolLayer-inv : ∀ F → isBoolLayer F ≡ true → F ≡ ((Kone ⊕f Kone) ⊗f Idf)
  isBoolLayer-inv (F ⊗f G) q = cong₂ _⊗f_ (isBoolF-inv F (proj₁ (∧-inv (isBoolF F) q))) (isIdf-inv G (proj₂ (∧-inv (isBoolF F) q)))
  isBoolLayer-inv Idf ()
  isBoolLayer-inv Kone ()
  isBoolLayer-inv Kzero ()
  isBoolLayer-inv (Kb b) ()
  isBoolLayer-inv (Kμ F) ()
  isBoolLayer-inv (F ⊕f G) ()

  isBoolList-inv : ∀ F → isBoolList F ≡ true → F ≡ BLIST
  isBoolList-inv (F ⊕f G) q = cong₂ _⊕f_ (isKone-inv F (proj₁ (∧-inv (isKone F) q))) (isBoolLayer-inv G (proj₂ (∧-inv (isKone F) q)))
  isBoolList-inv Idf ()
  isBoolList-inv Kone ()
  isBoolList-inv Kzero ()
  isBoolList-inv (Kb b) ()
  isBoolList-inv (Kμ F) ()
  isBoolList-inv (F ⊗f G) ()

  isOne-inv : ∀ A → isOne A ≡ true → A ≡ One
  isOne-inv One q = refl
  isOne-inv Zero ()
  isOne-inv (A ⊗t B) ()
  isOne-inv (A ⊕t B) ()
  isOne-inv (Ct l X) ()
  isOne-inv (Fn k g A B) ()
  isOne-inv (Nu F) ()
  isOne-inv (μt F) ()
  isOne-inv (Bt b) ()

  isBool-inv : ∀ A → isBool A ≡ true → A ≡ BOOL
  isBool-inv (A ⊕t B) q = cong₂ _⊕t_ (isOne-inv A (proj₁ (∧-inv (isOne A) q))) (isOne-inv B (proj₂ (∧-inv (isOne A) q)))
  isBool-inv One ()
  isBool-inv Zero ()
  isBool-inv (A ⊗t B) ()
  isBool-inv (Ct l X) ()
  isBool-inv (Fn k g A B) ()
  isBool-inv (Nu F) ()
  isBool-inv (μt F) ()
  isBool-inv (Bt b) ()

  isTag-inv : ∀ t v → isTag t v ≡ true → v ≡ tagSV t
  isTag-inv false (sv-inl sv-unit) q = refl
  isTag-inv true  (sv-inl sv-unit) ()
  isTag-inv true  (sv-inr sv-unit) q = refl
  isTag-inv false (sv-inr sv-unit) ()
  isTag-inv t (sv-inl (sv-pair _ _)) ()
  isTag-inv t (sv-inl (sv-inl _)) ()
  isTag-inv t (sv-inl (sv-inr _)) ()
  isTag-inv t (sv-inl (sv-var _)) ()
  isTag-inv t (sv-inl (sv-lit _)) ()
  isTag-inv t (sv-inl (sv-op _ _)) ()
  isTag-inv t (sv-inl (sv-lam1 _ _ _)) ()
  isTag-inv t (sv-inl (sv-lamω _ _ _)) ()
  isTag-inv t (sv-inl (sv-lamωᶜ _ _ _)) ()
  isTag-inv t (sv-inl (sv-ct _)) ()
  isTag-inv t (sv-inr (sv-pair _ _)) ()
  isTag-inv t (sv-inr (sv-inl _)) ()
  isTag-inv t (sv-inr (sv-inr _)) ()
  isTag-inv t (sv-inr (sv-var _)) ()
  isTag-inv t (sv-inr (sv-lit _)) ()
  isTag-inv t (sv-inr (sv-op _ _)) ()
  isTag-inv t (sv-inr (sv-lam1 _ _ _)) ()
  isTag-inv t (sv-inr (sv-lamω _ _ _)) ()
  isTag-inv t (sv-inr (sv-lamωᶜ _ _ _)) ()
  isTag-inv t (sv-inr (sv-ct _)) ()
  isTag-inv t sv-unit ()
  isTag-inv t (sv-pair _ _) ()
  isTag-inv t (sv-var _) ()
  isTag-inv t (sv-lit _) ()
  isTag-inv t (sv-op _ _) ()
  isTag-inv t (sv-lam1 _ _ _) ()
  isTag-inv t (sv-lamω _ _ _) ()
  isTag-inv t (sv-lamωᶜ _ _ _) ()
  isTag-inv t (sv-ct _) ()

  tagOf-inv : ∀ v {c} → tagOf v ≡ just c → v ≡ tagSV c
  tagOf-inv v q =
    case orElse-inv (whenB (isTag false v) (just false)) (whenB (isTag true v) (just true)) q of λ where
      (inj₁ q₁) → case whenB-inv (isTag false v) q₁ of λ where
        (e , refl) → isTag-inv false v e
      (inj₂ q₂) → case whenB-inv (isTag true v) q₂ of λ where
        (e , refl) → isTag-inv true v e

  -- the two arms read: the zero's its own tag, the other the tail
  zeroOf-inv : ∀ a b {z} → zeroOf a b ≡ just z → (if z then b else a) ≡ tagSV z × (if z then a else b) ≡ sv-var 1
  zeroOf-inv a b q =
    case orElse-inv (whenB (isTag false a ∧ isTail b) (just false)) (whenB (isTail a ∧ isTag true b) (just true)) q of λ where
      (inj₁ q₁) → case whenB-inv (isTag false a ∧ isTail b) q₁ of λ where
        (e , refl) → isTag-inv false a (proj₁ (∧-inv (isTag false a) e)) , isTail-inv b (proj₂ (∧-inv (isTag false a) e))
      (inj₂ q₂) → case whenB-inv (isTail a ∧ isTag true b) q₂ of λ where
        (e , refl) → isTag-inv true b (proj₂ (∧-inv (isTail a) e)) , isTail-inv a (proj₁ (∧-inv (isTail a) e))

  -- an arm's normal form, by the head's tag
  armAt : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) z → consAt ds F alg z ≡ (if z then consAt ds F alg true else consAt ds F alg false)
  armAt ds F alg false = refl
  armAt ds F alg true  = refl

  armNot : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) z → consAt ds F alg (not z) ≡ (if z then consAt ds F alg false else consAt ds F alg true)
  armNot ds F alg false = refl
  armNot ds F alg true  = refl

  -- the arms' reading, over the two normal forms as variables
  arms-inv : ∀ (m₀ m₁ : Maybe SV) {z} → (m₀ >>= λ a → m₁ >>= λ b → zeroOf a b) ≡ just z
           → (if z then m₁ else m₀) ≡ just (tagSV z) × (if z then m₀ else m₁) ≡ just (sv-var 1)
  arms-inv (just a) (just b) {false} q = cong just (proj₁ (zeroOf-inv a b q)) , cong just (proj₂ (zeroOf-inv a b q))
  arms-inv (just a) (just b) {true}  q = cong just (proj₁ (zeroOf-inv a b q)) , cong just (proj₂ (zeroOf-inv a b q))
  arms-inv (just a) nothing ()
  arms-inv nothing m₁ ()

  caseOf-inv : ∀ {Γ E} {ds : Defs Γ} (alg : Tm Γ E (LF∙ BLIST BOOL) BOOL) {c z}
             → caseOf (nilNF ds BLIST alg) (consAt ds BLIST alg false) (consAt ds BLIST alg true) ≡ just (c , z) → CaseAlg ds alg c z
  caseOf-inv {ds = ds} alg {c} {z} q =
    case m2-inv (nilNF ds BLIST alg >>= tagOf) (consAt ds BLIST alg false >>= λ a → consAt ds BLIST alg true >>= λ b → zeroOf a b) q of λ where
      (c′ , z′ , qn , qz , refl) →
        case bind-inv (nilNF ds BLIST alg) qn of λ where
          (n , en , tn) → record
            { nilS  = trans en (cong just (tagOf-inv n tn))
            ; zeroS = trans (armAt ds BLIST alg z) (proj₁ (arms-inv (consAt ds BLIST alg false) (consAt ds BLIST alg true) qz))
            ; unitS = trans (armNot ds BLIST alg z) (proj₂ (arms-inv (consAt ds BLIST alg false) (consAt ds BLIST alg true) qz)) }

-- ★ what `caseFold?` accepts: a list of `Unit + Unit` folded into one, by a case-form algebra
caseFold-inv : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) {c z} → caseFold? ds F alg ≡ just (c , z) → CaseInv ds F alg c z
caseFold-inv {A = A} ds F alg q =
  case whenB-inv (isBoolList F ∧ isBool A) q of λ where
    (e , q′) → go (isBoolList-inv F (proj₁ (∧-inv (isBoolList F) e))) (isBool-inv A (proj₂ (∧-inv (isBoolList F) e))) q′
  where
    go : ∀ {c z} → F ≡ BLIST → A ≡ BOOL → caseOf (nilNF ds F alg) (consAt ds F alg false) (consAt ds F alg true) ≡ just (c , z) → CaseInv ds F alg c z
    go refl refl q′ = case-inv (caseOf-inv alg q′)

------------------------------------------------------------------------
-- 3b. ★ THE COUNTER (D798): `natFold? ds F alg ≡ just m` says `F` is a counter's layer, the result an
-- `Int`, and the algebra's normal forms the literal `c` on nil and the table op of a literal and the tail
-- on cons (`NatAlg`)
------------------------------------------------------------------------

private
  isNat-inv : ∀ F → isNat F ≡ true → F ≡ NAT
  isNat-inv (Kone ⊕f Idf) q = refl
  isNat-inv Idf ()
  isNat-inv Kone ()
  isNat-inv Kzero ()
  isNat-inv (Kb b) ()
  isNat-inv (Kμ F) ()
  isNat-inv (F ⊗f G) ()
  isNat-inv (Idf ⊕f G) ()
  isNat-inv (Kzero ⊕f G) ()
  isNat-inv (Kb b ⊕f G) ()
  isNat-inv (Kμ F ⊕f G) ()
  isNat-inv ((F ⊕f H) ⊕f G) ()
  isNat-inv ((F ⊗f H) ⊕f G) ()
  isNat-inv (Kone ⊕f Kone) ()
  isNat-inv (Kone ⊕f Kzero) ()
  isNat-inv (Kone ⊕f Kb b) ()
  isNat-inv (Kone ⊕f Kμ G) ()
  isNat-inv (Kone ⊕f (G ⊕f H)) ()
  isNat-inv (Kone ⊕f (G ⊗f H)) ()

  litOnly-inv : ∀ s g h {r} → litOnly (s , g , h) ≡ just r → Σ ℤ λ k → g ≡ g-lit k × r ≡ (s , g , h) × isAdd s ≡ true
  litOnly-inv s g-head    h ()
  litOnly-inv s (g-lit k) h q = case whenB-inv (isAdd s) q of λ where
    (e , refl) → k , refl , refl , e

  natRead-inv : ∀ {Γ E} {ds : Defs Γ} (alg : Tm Γ E (LF∙ NAT (Bt int)) (Bt int)) {m}
              → m2 mk (constOf (nilNF ds NAT alg)) (consOf (natNF ds NAT alg) >>= litOnly) ≡ just m → NatInv ds NAT alg m
  natRead-inv {ds = ds} alg q =
    case m2-inv (constOf (nilNF ds NAT alg)) (consOf (natNF ds NAT alg) >>= litOnly) q of λ where
      (c , r , qc , qr , refl) →
        case bind-inv (consOf (natNF ds NAT alg)) qr of λ where
          ((s , g , h) , qo , qt) →
            case litOnly-inv s g h qt of λ where
              (k , refl , refl , qa) → nat-inv (record { nilS = constOf-inv _ qc ; consS = consOf-inv _ qo ; addS = qa })

-- ★ what `natFold?` accepts: a counter folded into an `Int`, by the op form over a literal
natFold-inv : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) {m} → natFold? ds F alg ≡ just m → NatInv ds F alg m
natFold-inv {A = A} ds F alg q =
  case whenB-inv (isNat F ∧ isInt A) q of λ where
    (e , q′) → go (isNat-inv F (proj₁ (∧-inv (isNat F) e))) (isInt-true A (proj₂ (∧-inv (isNat F) e))) q′
  where
    go : ∀ {m} → F ≡ NAT → A ≡ Bt int → m2 mk (constOf (nilNF ds F alg)) (consOf (natNF ds F alg) >>= litOnly) ≡ just m → NatInv ds F alg m
    go refl refl q′ = natRead-inv alg q′

------------------------------------------------------------------------
-- 4. ★ WHAT `monoidFold?` ACCEPTS: the op form's reading, or the case form's
------------------------------------------------------------------------

monoidFold-inv : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) {m} → monoidFold? ds F alg ≡ just m → MonoidInv ds F alg m
monoidFold-inv ds F alg q = go (opFold? ds F alg) refl q
  where
    goC : ∀ mc {m} → caseFold? ds F alg ≡ mc → caseM mc ≡ just m → MonoidInv ds F alg m
    goC (just (c , z)) e refl = case caseFold-inv ds F alg e of λ where
      (case-inv ca) → monoid-case ca
    goC nothing        e ()
    goN : ∀ mn {m} → natFold? ds F alg ≡ mn → (mn <∣> caseM (caseFold? ds F alg)) ≡ just m → MonoidInv ds F alg m
    goN (just m′) e refl = case natFold-inv ds F alg e of λ where
      (nat-inv na) → monoid-nat na
    goN nothing   e q′   = goC (caseFold? ds F alg) refl q′
    go : ∀ mo {m} → opFold? ds F alg ≡ mo → (mo <∣> (natFold? ds F alg <∣> caseM (caseFold? ds F alg))) ≡ just m → MonoidInv ds F alg m
    go (just m′) e refl = opFold-inv ds F alg e
    go nothing   e q′   = goN (natFold? ds F alg) refl q′
