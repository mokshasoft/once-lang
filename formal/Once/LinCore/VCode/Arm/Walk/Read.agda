-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.Read — plan 0.159 arm 3 (foldl) B: ★ WHAT THE READER SAW OF A LIST'S FOLD INTO A
-- FUNCTION (`CoreOpt.Recognise.Accumulate.accum?`), as the walk's proofs take it (`Arm.Walk.CoreRun.Induction`'s
-- parameters): the nil's closure and its calls (the identity), the cons's closure and its calls (the tail's, at a word
-- step `bx` of the head and the accumulator). `listRead?` decides it per algebra (each value computed, with its
-- equation); `accum-read`: the reader's answer is then the walk of that step — so the code's step (`Lowering.AccWalkCode`,
-- from `accum?`) and the proof's (`ListRead.bx`) are one.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Walk.Read (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; Bt; Fn; many)
open import Once.LinCore.CoreOpt.Normalise fmt
  using (normal; envOf; pureSig; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ;
         sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt
  using (Accum; accum; Step; word; Calls; none; calls; wordy; stepOf; callSV; callL; accum?; mapC; pairC; readNode)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (isVar)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)

-- ★ the reader's facts of an algebra
record ListRead {Γ E X g b} (ds : Defs Γ) (alg : Tm Γ E X (Fn many g (Bt b) (Bt b))) : Set where
  field
    fz zl fc cl bx : SV
    nilA  : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just fz
    nilL  : callL fz (sv-var 2) ≡ just zl
    nilO  : callSV fz (sv-var 2) ≡ just (sv-var 2)
    consA : normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just fc
    consL : callL fc (sv-var 2) ≡ just cl
    consO : callSV fc (sv-var 2) ≡ just (sv-app 1 bx)
    wy    : wordy (1 ∷ []) bx ≡ true

------------------------------------------------------------------------
-- deciding it: each value computed, with its equation
------------------------------------------------------------------------

private
  got : ∀ {A : Set} (m : Maybe A) → Maybe (Σ A λ x → m ≡ just x)
  got (just x) = just (x , refl)
  got nothing  = nothing

  isV2 : (m : Maybe SV) → Maybe (m ≡ just (sv-var 2))
  isV2 (just (sv-var 2)) = just refl
  {-# CATCHALL #-}
  isV2 m                 = nothing

  byW : ∀ a → (t : Bool) → wordy (1 ∷ []) a ≡ t → Maybe (Σ SV λ bx → just (sv-app 1 a) ≡ just (sv-app 1 bx) × wordy (1 ∷ []) bx ≡ true)
  byW a true  e = just (a , refl , e)
  byW a false e = nothing

  app1 : (m : Maybe SV) → Maybe (Σ SV λ bx → m ≡ just (sv-app 1 bx) × wordy (1 ∷ []) bx ≡ true)
  app1 (just (sv-app 1 a)) = byW a (wordy (1 ∷ []) a) refl
  {-# CATCHALL #-}
  app1 m                   = nothing

listRead? : ∀ {Γ E X g b} (ds : Defs Γ) (alg : Tm Γ E X (Fn many g (Bt b) (Bt b))) → Maybe (ListRead ds alg)
listRead? {E = E} ds alg =
  got (normal ds alg (envOf E) (sv-inl sv-unit)) >>= λ Z →
  got (callL (proj₁ Z) (sv-var 2)) >>= λ ZL →
  isV2 (callSV (proj₁ Z) (sv-var 2)) >>= λ ZO →
  got (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))) >>= λ C →
  got (callL (proj₁ C) (sv-var 2)) >>= λ CL →
  app1 (callSV (proj₁ C) (sv-var 2)) >>= λ CO →
  just (record { fz = proj₁ Z ; zl = proj₁ ZL ; fc = proj₁ C ; cl = proj₁ CL ; bx = proj₁ CO
               ; nilA = proj₂ Z ; nilL = proj₂ ZL ; nilO = ZO ; consA = proj₂ C ; consL = proj₂ CL
               ; consO = proj₁ (proj₂ CO) ; wy = proj₂ (proj₂ CO) })

------------------------------------------------------------------------
-- ★ the reader's answer, from its facts
------------------------------------------------------------------------

private
  ∧-l : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-l {true} e = refl

  ∧-r : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-r {true} e = e

  t≢f : ∀ {A : Set} → true ≡ false → A
  t≢f ()

-- a word expression calls nothing
wordy-calls : ∀ {ks} h a → wordy ks a ≡ true → calls h a ≡ just (none a)
wordy-calls h (sv-var i)    e = refl
wordy-calls h (sv-lit v)    e = refl
wordy-calls h (sv-op s a)   e = by (pureSig s) refl
  where
    by : ∀ t → pureSig s ≡ t → calls h (sv-op s a) ≡ just (none (sv-op s a))
    by true  q = trans (cong (λ t → if t then (calls h a >>= mapC (sv-op s)) else nothing) q)
                       (cong (_>>= mapC (sv-op s)) (wordy-calls h a (∧-r e)))
    by false q = t≢f (trans (sym (∧-l e)) q)
wordy-calls h (sv-pair a b) e =
  trans (cong (λ m → m >>= λ a′ → calls h b >>= λ b′ → pairC sv-pair a′ b′) (wordy-calls h a (∧-l e)))
        (cong (λ m → m >>= λ b′ → pairC sv-pair (none a) b′) (wordy-calls h b (∧-r e)))
wordy-calls h sv-unit         ()
wordy-calls h (sv-inl a)      ()
wordy-calls h (sv-inr a)      ()
wordy-calls h sv-hidden       ()
wordy-calls h (sv-lam1 _ _ _) ()
wordy-calls h (sv-lamω _ _ _) ()
wordy-calls h (sv-lamωᶜ _ _ _) ()
wordy-calls h (sv-ct a)       ()
wordy-calls h (sv-in a)       ()
wordy-calls h (sv-cond _ _ _) ()
wordy-calls h (sv-app _ _)    ()

-- a word expression is its own step
stepOf-wordy : ∀ {ks} A a → wordy ks a ≡ true → stepOf ks A a ≡ just (word a)
stepOf-wordy A (sv-var i)    e = cong (λ t → if t then just (word (sv-var i)) else nothing) e
stepOf-wordy A (sv-lit v)    e = refl
stepOf-wordy A (sv-op s a)   e = cong (λ t → if t then just (word (sv-op s a)) else nothing) e
stepOf-wordy A (sv-pair a b) e = cong (λ t → if t then just (word (sv-pair a b)) else nothing) e
stepOf-wordy A sv-unit         ()
stepOf-wordy A (sv-inl a)      ()
stepOf-wordy A (sv-inr a)      ()
stepOf-wordy A sv-hidden       ()
stepOf-wordy A (sv-lam1 _ _ _) ()
stepOf-wordy A (sv-lamω _ _ _) ()
stepOf-wordy A (sv-lamωᶜ _ _ _) ()
stepOf-wordy A (sv-ct a)       ()
stepOf-wordy A (sv-in a)       ()
stepOf-wordy A (sv-cond _ _ _) ()
stepOf-wordy A (sv-app _ _)    ()

bind-eq : ∀ {A B : Set} {m : Maybe A} {x} {k : A → Maybe B} → m ≡ just x → (m >>= k) ≡ k x
bind-eq refl = refl

-- the node's read, at a word step
rn-word : ∀ b bx → wordy (1 ∷ []) bx ≡ true → readNode (1 ∷ []) (Bt b) 2 (sv-app 1 bx) ≡ just (accum nothing 1 (word bx))
rn-word b bx wy = trans (bind-eq (wordy-calls 2 bx wy)) (bind-eq (stepOf-wordy (Bt b) bx wy))

-- ★ THE READER'S ANSWER: a list's walk, at the word step `bx`, the head first
accum-read : ∀ {Γ E X g b b₁} {ds : Defs Γ} {alg : Tm Γ E X (Fn many g (Bt b) (Bt b))} (R : ListRead ds alg)
           → accum? ds (LIST b₁) alg ≡ just (accum nothing 1 (word (ListRead.bx R)))
accum-read {E = E} {b = b} {ds = ds} {alg = alg} R =
  trans (cong (λ m → m >>= λ z → APC >>= λ c → if isVar 2 z then readNode (1 ∷ []) (Bt b) 2 c else nothing) APn)
        (trans (cong (λ m → m >>= λ c → if isVar 2 (sv-var 2) then readNode (1 ∷ []) (Bt b) 2 c else nothing) APc)
               (rn-word b bx wy))
  where
    open ListRead R
    APC = normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2)
    APn : (normal ds alg _ (sv-inl sv-unit) >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2)) ≡ just (sv-var 2)
    APn = trans (cong (λ m → m >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2)) nilA)
                (trans (cong (λ m → m >>= λ _ → callSV fz (sv-var 2)) nilL) nilO)
    APc : (normal ds alg _ (sv-inr (sv-pair (sv-var 0) (sv-var 1))) >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2))
          ≡ just (sv-app 1 bx)
    APc = trans (cong (λ m → m >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2)) consA)
                (trans (cong (λ m → m >>= λ _ → callSV fc (sv-var 2)) consL) consO)
