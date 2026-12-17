-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ZeroWalk — (plan 0.159) WHOSE ZERO TEST THE FLAGS HOLD past a chain's code, on a two-address
-- machine with flags (both x86). `walk` reads a list of instructions, each by what it does to that fact (`ZeroAct`):
-- `sub` sets it to its destination; a move from that register moves it along; nothing is known past any other. It
-- is a fold, so it composes over `++` (`walk-++`), as the machine's run does. ★ `chainCode-zero`: past the code of a
-- chain whose last operation subtracts (`LastZ`: a `−`, or a remainder by a literal ≥ 2, which ends `a − q·n`), the
-- flags hold the answer's zero test. `root-last`: such is the chain of a body `SMCore.zfRoot` accepts.
------------------------------------------------------------------------

module Once.Arith.Machine.ZeroWalk where

open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _^_; _≤ᵇ_; _<ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∨_; _∧_; not)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans; subst)
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.IR using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp)
open import Once.Arith.Machine.Shape using (flat-off)
open import Once.Arith.Machine.Chain
  using (Chain; chain; COp; cadd; csub; cmul; cdiv; crem; ccmp; Leaf; lword; limm; leafOf; leafIn; snoc; safeLf; safeL; chainOf; chainSemL)
open import Once.Arith.Machine.TwoAddr using (TwoAddrArch; module TwoAddr)
open import Once.Arith.Machine.TwoAddrRun using (TwoAddrSem; module Run)
open import Once.Arith.Machine.Reciprocal using (ReciprocalArch; module Divide; reciprocal)
open import Once.SigOp.Info using (SigOpSem; blockV)
open import Once.CCC.Machine.SMCore using (zfRoot; divisor; two≤)

------------------------------------------------------------------------
-- ★ the walk
------------------------------------------------------------------------

data ZeroAct (Reg : Set) : Set where
  sets   : Reg → ZeroAct Reg
  moves  : Reg → Maybe Reg → ZeroAct Reg
  clears : ZeroAct Reg

module Walk {Reg Ins : Set} (eqR : Reg → Reg → Bool) (act : Ins → ZeroAct Reg) where

  -- a move from register `s` to `d`, the fact held of `m`
  moved : Reg → Maybe Reg → Maybe Reg → Maybe Reg
  moved d (just s) (just r) = if eqR s r then just d else nothing
  moved d (just s) nothing  = nothing
  moved d nothing  m        = nothing

  after : Maybe Reg → ZeroAct Reg → Maybe Reg
  after m (sets r)    = just r
  after m (moves d s) = moved d s m
  after m clears      = nothing

  walk : Maybe Reg → List Ins → Maybe Reg
  walk m []       = m
  walk m (i ∷ is) = walk (after m (act i)) is

  walk-++ : ∀ m is js → walk m (is ++ js) ≡ walk (walk m is) js
  walk-++ m []       js = refl
  walk-++ m (i ∷ is) js = walk-++ (after m (act i)) is js

------------------------------------------------------------------------
-- ★ the remainder by a literal ≥ 2 (`Reciprocal.divide`): its last step subtracts
------------------------------------------------------------------------

module DivideZero (A : ReciprocalArch) (act : ReciprocalArch.Ins A → ZeroAct (ReciprocalArch.Reg A)) where
  open ReciprocalArch A
  open Divide A
  open Walk eqR act

  module Ends (eqR-refl : ∀ r → eqR r r ≡ true) (eqR-true : ∀ {a b} → eqR a b ≡ true → a ≡ b)
              (act-sub : ∀ d s → act (subR d s) ≡ sets d) (act-mov : ∀ d s → act (movR d s) ≡ moves d (just s)) where
    private
      sub-last : ∀ m is d s → walk m (is ++ subR d s ∷ []) ≡ just d
      sub-last m is d s = trans (walk-++ m is (subR d s ∷ [])) (cong (after (walk m is)) (act-sub d s))

      mv-zero : ∀ t a b → eqR t a ≡ b → walk (just a) (if b then [] else movR t a ∷ []) ≡ just t
      mv-zero t a true  e = cong just (sym (eqR-true e))
      mv-zero t a false e = trans (cong (after (just a)) (act-mov t a)) (cong (λ b → if b then just t else nothing) (eqR-refl a))

      sub-mv : ∀ m t a o → walk m (subR a o ∷ mvR t a) ≡ just t
      sub-mv m t a o = trans (cong (λ z → walk (after m z) (mvR t a)) (act-sub a o)) (mv-zero t a (eqR t a) refl)

      answer-zero : ∀ m t q o a n → walk m (answer t q o a n true) ≡ just t
      answer-zero m t q o a n = go (eqR t o) (after m (act (mulN o q n)))
        where
          go : ∀ b m → walk m (if b then subR a o ∷ mvR t a else mvR t a ++ subR t o ∷ []) ≡ just t
          go true  m = sub-mv m t a o
          go false m = sub-last m (mvR t a) t o

      tail-answer : ∀ m is t q o a n → walk m (is ++ answer t q o a n true) ≡ just t
      tail-answer m is t q o a n = trans (walk-++ m is (answer t q o a n true)) (answer-zero (walk m is) t q o a n)

      quotient-zero : ∀ m t a n Ms → walk m (quotient t a n true Ms) ≡ just t
      quotient-zero m t a n (M , s) = go (2 ^ (bits ∸ 1) ≤ᵇ M) _
        where
          go : ∀ b m → walk m (if b then addR lo hi a ∷ signed lo hi a s ++ answer t lo hi a n true
                                    else signed hi lo a s ++ answer t hi lo a n true) ≡ just t
          go true  m = tail-answer (after m (act (addR lo hi a))) (signed lo hi a s) t lo hi a n
          go false m = tail-answer m (signed hi lo a s) t hi lo a n

    divide-zero : ∀ m t a k → walk m (divide t a (suc (suc k)) true) ≡ just t
    divide-zero m t a k = go (eqR a lo ∨ eqR a hi ∨ eqR t lo ∨ eqR t hi)
      where
        Ms = reciprocal bits (suc k)
        go : ∀ b → walk m (if b then mvR tmp a ++ quotient t tmp (suc (suc k)) true Ms else quotient t a (suc (suc k)) true Ms) ≡ just t
        go true  = trans (walk-++ m (mvR tmp a) _) (quotient-zero (walk m (mvR tmp a)) t tmp (suc (suc k)) Ms)
        go false = quotient-zero m t a (suc (suc k)) Ms

------------------------------------------------------------------------
-- ★ the chain
------------------------------------------------------------------------

-- the last operation subtracts
data LastZ : List (COp × Leaf) → Set where
  lz-sub : ∀ {l} → LastZ ((csub , l) ∷ [])
  lz-rem : ∀ {k} → LastZ ((crem , limm (suc (suc k))) ∷ [])
  lz-∷   : ∀ {x os} → LastZ os → LastZ (x ∷ os)

last-++ : ∀ r {os} → LastZ os → LastZ (r ++ os)
last-++ []       l = l
last-++ (x ∷ r)  l = lz-∷ (last-++ r l)

module ChainZero {A : TwoAddrArch} (M : TwoAddrSem A) (act : TwoAddrArch.Ins A → ZeroAct (TwoAddrArch.Reg A)) where
  open TwoAddrArch A
  open TwoAddrSem M using (eqR-true)
  open TwoAddr A using (opnd; movIn; op; scale; stepOn; stepsOn; firstOn; chainInto; readLate; chainSwapped; swap; chainCode)
  open Run M using (Merge; m-[]; m-op; m-sc; m-sca; m-sum; merge)
  open Walk eqR act

  module Ends (eqR-refl : ∀ r → eqR r r ≡ true) (regOf-reg : ∀ r → regOf (regO r) ≡ just r)
              (act-sub : ∀ d o → act (subI (regO d) o) ≡ sets d) (act-mov : ∀ d s → act (movI (regO d) (regO s)) ≡ moves d (just s))
              (rem-zero : ∀ m t a k → walk m (divI t a (suc (suc k)) true) ≡ just t) where

    mutual
      from-zero : ∀ rs t a m {os st ss} → Merge os (st ∷ ss) → LastZ os → walk m (stepOn rs t a st ++ stepsOn rs t ss) ≡ just t
      from-zero rs t a m             (m-op mg)    l               = op-zero rs t a m l mg
      from-zero rs t a m {st = st} {ss} (m-sc _ mg)  (lz-∷ l)        = past rs t a m st ss mg l
      from-zero rs t a m {st = st} {ss} (m-sca _ mg) (lz-∷ (lz-∷ l)) = past rs t a m st ss mg l
      from-zero rs t a m {st = st} {ss} (m-sum mg)   (lz-∷ (lz-∷ l)) = past rs t a m st ss mg l

      op-zero : ∀ rs t a m {o x os ss} → LastZ ((o , x) ∷ os) → Merge os ss → walk m (stepOn rs t a (op o x) ++ stepsOn rs t ss) ≡ just t
      op-zero rs t a m (lz-sub {x}) m-[] =
        trans (walk-++ m (movIn t (regO a) ++ subI (regO t) (opnd rs x) ∷ []) [])
          (trans (walk-++ m (movIn t (regO a)) (subI (regO t) (opnd rs x) ∷ []))
                 (cong (after (walk m (movIn t (regO a)))) (act-sub t (opnd rs x))))
      op-zero rs t a m (lz-rem {k}) m-[] = trans (walk-++ m (divI t a (suc (suc k)) true) []) (rem-zero m t a k)
      op-zero rs t a m {o} {x} {ss = ss} (lz-∷ l) mg = past rs t a m (op o x) ss mg l

      past : ∀ rs t a m st ss {os} → Merge os ss → LastZ os → walk m (stepOn rs t a st ++ stepsOn rs t ss) ≡ just t
      past rs t a m st ss mg l = trans (walk-++ m (stepOn rs t a st) (stepsOn rs t ss)) (steps-zero rs t (walk m (stepOn rs t a st)) mg l)

      steps-zero : ∀ rs t m {os ss} → Merge os ss → LastZ os → walk m (stepsOn rs t ss) ≡ just t
      steps-zero rs t m {ss = []}     m-[] ()
      steps-zero rs t m {ss = st ∷ ss} mg  l = from-zero rs t t m mg l

    first-zero : ∀ rs t o mr m {os ss} → Merge os ss → LastZ os → walk m (firstOn rs t o mr ss) ≡ just t
    first-zero rs t o (just a) m {ss = []}      m-[] ()
    first-zero rs t o (just a) m {ss = st ∷ ss} mg   l = from-zero rs t a m mg l
    first-zero rs t o nothing  m {ss = ss}      mg   l =
      trans (walk-++ m (movIn t o) (stepsOn rs t ss)) (steps-zero rs t (walk m (movIn t o)) mg l)

    -- the answer moved to its register
    private
      into : ∀ d t mr → mr ≡ just t → walk (just t) (TwoAddr.movReg A d mr (regO t)) ≡ just d
      into d t .(just t) refl = go (eqR t d) refl
        where
          go : ∀ b → eqR t d ≡ b → walk (just t) (if b then [] else movI (regO d) (regO t) ∷ []) ≡ just d
          go true  e = cong just (eqR-true e)
          go false e = trans (cong (after (just t)) (act-mov d t)) (cong (λ b → if b then just d else nothing) (eqR-refl t))

    chainInto-zero : ∀ rs d t f os → LastZ os → walk nothing (chainInto rs d t (chain f os)) ≡ just d
    chainInto-zero rs d t f os l =
      trans (walk-++ nothing (firstOn rs t (opnd rs f) (regOf (opnd rs f)) (TwoAddr.steps A os)) (movIn d (regO t)))
        (trans (cong (λ m → walk m (movIn d (regO t))) (first-zero rs t (opnd rs f) (regOf (opnd rs f)) nothing (merge os) l))
               (into d t (regOf (regO t)) (regOf-reg t)))

    private
      -- the swap is of a lone `+` or `*`
      swap-last : ∀ rs d c → LastZ (Chain.rest c) → LastZ (Chain.rest (swap rs d c))
      swap-last rs d (chain f [])                    ()
      swap-last rs d (chain f ((cadd , l) ∷ []))     (lz-∷ ())
      swap-last rs d (chain f ((cadd , l) ∷ x ∷ xs)) h = h
      swap-last rs d (chain f ((csub , l) ∷ xs))     h = h
      swap-last rs d (chain f ((cmul , l) ∷ []))     (lz-∷ ())
      swap-last rs d (chain f ((cmul , l) ∷ x ∷ xs)) h = h
      swap-last rs d (chain f ((cdiv , l) ∷ xs))     h = h
      swap-last rs d (chain f ((crem , l) ∷ xs))     h = h
      swap-last rs d (chain f ((ccmp o , l) ∷ xs))   h = h

    chainCode-zero : ∀ rs d c → LastZ (Chain.rest c) → walk nothing (chainCode rs d c) ≡ just d
    chainCode-zero rs d c l =
      let c′ = swap rs d c
      in chainInto-zero rs d (if readLate rs d (Chain.first c′) (Chain.rest c′) then spare else d) (Chain.first c′) (Chain.rest c′) (swap-last rs d c l)

------------------------------------------------------------------------
-- ★ a body whose root writes the flags is such a chain
------------------------------------------------------------------------

private
  just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  safe-last : ∀ r o l → safeL (r ++ (o , l) ∷ []) ≡ true → safeL ((o , l) ∷ []) ≡ true
  safe-last []                r l h = h
  safe-last ((cadd , _) ∷ r)  o l h = safe-last r o l h
  safe-last ((csub , _) ∷ r)  o l h = safe-last r o l h
  safe-last ((cmul , _) ∷ r)  o l h = safe-last r o l h
  safe-last ((ccmp _ , _) ∷ r) o l h = safe-last r o l h
  safe-last ((cdiv , x) ∷ r)  o l h = safe-last r o l (right (safeLf x) h)
    where right : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
          right true h = h
          right false ()
  safe-last ((crem , x) ∷ r)  o l h = safe-last r o l (right (safeLf x) h)
    where right : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
          right true h = h
          right false ()

  sub-last : ∀ mc ml {c} → snoc csub mc ml ≡ just c → LastZ (Chain.rest c)
  sub-last (just (chain f r)) (just l) refl = last-++ r lz-sub
  sub-last (just (chain f r)) nothing  ()
  sub-last nothing            ml       ()

  -- a safe remainder's divisor, known to be ≥ 2 where it is a literal
  rem-last : ∀ mc ml {c} → snoc crem mc ml ≡ just c → safeL (Chain.rest c) ≡ true
           → (∀ k → ml ≡ just (limm k) → two≤ (just k) ≡ true) → LastZ (Chain.rest c)
  rem-last (just (chain f r)) (just (limm k))  refl sf h = two k (h k refl)
    where two : ∀ k → two≤ (just k) ≡ true → LastZ (r ++ (crem , limm k) ∷ [])
          two zero          ()
          two (suc zero)    ()
          two (suc (suc k)) _ = last-++ r lz-rem
  rem-last (just (chain f r)) (just (lword i)) refl sf h = bad (safe-last r crem (lword i) sf)
    where bad : ∀ {X : Set} → false ≡ true → X
          bad ()
  rem-last (just (chain f r)) nothing          ()
  rem-last nothing            ml               ()

  limm-inj : ∀ {n k} → just (limm n) ≡ just (limm k) → n ≡ k
  limm-inj refl = refl

  -- the divisor's literal is the leaf's
  leafIn-lit : ∀ lim i m k → leafIn lim i m ≡ just (limm k) → m ≡ just k
  leafIn-lit lim i (just n) k = go (n <ᵇ lim)
    where go : ∀ b → (if b then just (limm n) else just (lword i)) ≡ just (limm k) → just n ≡ just k
          go true  e = cong just (limm-inj e)
          go false ()
  leafIn-lit lim i nothing  k ()

  leaf-lit : ∀ {sh} lim ls (y : MArithIR sh NInt) → two≤ (divisor ls y) ≡ true → ∀ k → leafOf lim ls y ≡ just (limm k) → two≤ (just k) ≡ true
  leaf-lit lim ls (ainput p)   h k e = trans (cong two≤ (sym (leafIn-lit lim (flat-off p) (ls (flat-off p)) k e))) h
  leaf-lit lim ls (alit (+ n)) h k e = go (n <ᵇ lim) e
    where go : ∀ b → (if b then just (limm n) else nothing) ≡ just (limm k) → two≤ (just k) ≡ true
          go true  e = trans (cong (λ q → two≤ (just q)) (sym (limm-inj e))) h
          go false ()
  leaf-lit lim ls (alit -[1+ n ]) h k ()
  leaf-lit lim ls (aadd x y)   h k ()
  leaf-lit lim ls (asub x y)   h k ()
  leaf-lit lim ls (amul x y)   h k ()
  leaf-lit lim ls (adiv x y)   h k ()
  leaf-lit lim ls (amod x y)   h k ()
  leaf-lit lim ls (acmp o x y) h k ()
  leaf-lit lim ls (aneg x)     h k ()
  leaf-lit lim ls (afcmp o x y) h k ()

root-last : ∀ {A B} lim ls (sem : SigOpSem A B) {c} → zfRoot sem ls ≡ true → chainSemL lim ls sem ≡ just c → safeL (Chain.rest c) ≡ true
          → LastZ (Chain.rest c)
root-last lim ls (blockV {n = NInt} (asub x y) _ _) z e sf = sub-last (chainOf lim ls x) (leafOf lim ls y) e
root-last lim ls (blockV {n = NInt} (amod x y) _ _) z e sf = rem-last (chainOf lim ls x) (leafOf lim ls y) e sf (leaf-lit lim ls y z)
