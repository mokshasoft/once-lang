-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.KnownTag — plan 0.159 T4d G4: ★ A CASE OF A KNOWN TAG, TAKEN AT COMPILE
-- TIME. The coproduct's β law, `[f , g] ∘ inl = f` and `[f , g] ∘ inr = g`, read through what
-- a producer's tag is known from:
--
--   * an injection, after anything (`inl ∘ k`);
--   * the distributive law over a pair whose right half is a known injection
--     (`dist ∘ (h ⊗ (inl ∘ k)) = inl ∘ (h ⊗ k)`: the bridge's `destruct` of a built sum);
--   * a case whose arms are both known injections: on one side it is that injection after
--     the case of the arms' rests (`[inl ∘ k₁ , inl ∘ k₂] = inl ∘ [k₁ , k₂]`); on two sides
--     it is a SPLIT (`[inl ∘ k₁ , inr ∘ k₂]`), and the case after it is pushed into the
--     split's arms (`[f , g] ∘ [inl ∘ k₁ , inr ∘ k₂] = [f ∘ k₁ , g ∘ k₂]`, case-of-case: each
--     of `f`, `g` lands in one arm, so nothing is copied). This is the Iter round's own
--     re-test: the step's `case` builds `inl`/`inr`, and the loop's adapter case re-reads it;
--   * a lent lift of any of these (`blift`: the term does not read the lent value).
--
-- The case after the producer may itself be lifted (`blift [f , g]`, the loop's adapter),
-- whose arms are then `blift f`, `blift g` (pointwise the same).
--
-- Nothing is copied and nothing is added: an arm the tag never selects is dropped, so the
-- result has no more code than the term (`CoreOpt.OpsKept`: no op it did not have). The laws
-- are `CoreOpt.KnownTagLaws`. The pass (`CoreOpt.Lifted`) applies the rules at every composite
-- whose head is not a many-use closure (`ktC`, by the view `compV`), and over the whole body
-- (`kt`) of a known closure's call replaced by its body: that is where the Iter round's adapter
-- case first meets the step's sum (measured, x86_64 `--vcode`, bench/audit: the iter round
-- 45 -> 41 instructions; case-known and initial 3 -> 0 per use). What it does NOT remove: the
-- loop's dispatch on the round's tag (`VCode.Compile.Lower.dispK`), now on a constant tag the
-- lowering does not fold (2 instructions a round); that needs a known-tag fact in the VCode
-- simulation, not a core rewrite.
-- Spelled without `with`: each choice is a function of the `Maybe` or the view it decides on.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.KnownTag (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (blk?; WalkV; wv-L; wv-N; wv-no; walkV; reroundL; reroundN; keepL; keepN)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Ev; lv-id; betaE; at-call)
open import Once.LinCore.CoreOpt.AccLoop fmt using (accAt)
open import Once.LinCore.CoreOpt.KnownSelect fmt using (selC; selV)

------------------------------------------------------------------------
-- 1. A producer of a known tag
------------------------------------------------------------------------

-- one known side: the producer is `inl ∘ k` or `inr ∘ k`
data Arm {Γ : Cx} {E : LTy} (S A B : LTy) : Set where
  al : Tm Γ E S A → Arm S A B
  ar : Tm Γ E S B → Arm S A B

-- the producer's tag, at its sum type: one side (`sk`), or a split on another sum, each of
-- its arms a known side (`ss a₁ a₂ r`: `[a₁ , a₂] ∘ r`)
data Sd {Γ : Cx} {E : LTy} (S : LTy) : LTy → Set where
  sk : ∀ {A B} → Arm {Γ} {E} S A B → Sd S (A ⊕t B)
  ss : ∀ {A B S₁ S₂} → Arm {Γ} {E} S₁ A B → Arm {Γ} {E} S₂ A B → Tm Γ E S (S₁ ⊕t S₂) → Sd S (A ⊕t B)

-- a pair whose right half is a known side, at its pair type (for `dist`)
data Pd {Γ : Cx} {E : LTy} (S : LTy) : LTy → Set where
  pd : ∀ {X A B} → Arm {Γ} {E} S (X ⊗t A) (X ⊗t B) → Pd S (X ⊗t (A ⊕t B))

-- the terms they stand for
armTm : ∀ {Γ E S A B} → Arm {Γ} {E} S A B → Tm Γ E S (A ⊕t B)
armTm (al k) = linl ∘l k
armTm (ar k) = linr ∘l k

sdTm : ∀ {Γ E S Y} → Sd {Γ} {E} S Y → Tm Γ E S Y
sdTm (sk a)        = armTm a
sdTm (ss a₁ a₂ r)  = lcase (armTm a₁) (armTm a₂) ∘l r

-- a known side after a term
afterA : ∀ {Γ E S T A B} → Arm {Γ} {E} T A B → Tm Γ E S T → Arm {Γ} {E} S A B
afterA (al k) g = al (k ∘l g)
afterA (ar k) g = ar (k ∘l g)

afterSd : ∀ {Γ E S T Y} → Sd {Γ} {E} T Y → Tm Γ E S T → Sd {Γ} {E} S Y
afterSd (sk a)       g = sk (afterA a g)
afterSd (ss a₁ a₂ r) g = ss a₁ a₂ (r ∘l g)

afterP : ∀ {Γ E S T Y} → Maybe (Pd {Γ} {E} T Y) → Tm Γ E S T → Maybe (Pd {Γ} {E} S Y)
afterP (just (pd a)) g = just (pd (afterA a g))
afterP nothing       g = nothing

-- lifted over a lent value it does not read
liftA : ∀ {Γ E S A B} → Arm {Γ} {One} S A B → Arm {Γ} {E} S A B
liftA (al k) = al (blift k)
liftA (ar k) = ar (blift k)

liftS : ∀ {Γ E S Y} → Maybe (Sd {Γ} {One} S Y) → Maybe (Sd {Γ} {E} S Y)
liftS (just (sk a))       = just (sk (liftA a))
liftS (just (ss a₁ a₂ r)) = just (ss (liftA a₁) (liftA a₂) (blift r))
liftS nothing             = nothing

-- a case of two known sides: one side after the case of the rests, or a split
combA : ∀ {Γ E S₁ S₂ A B} → Arm {Γ} {E} S₁ A B → Arm {Γ} {E} S₂ A B → Sd {Γ} {E} (S₁ ⊕t S₂) (A ⊕t B)
combA (al k₁) (al k₂) = sk (al (lcase k₁ k₂))
combA (ar k₁) (ar k₂) = sk (ar (lcase k₁ k₂))
combA (al k₁) (ar k₂) = ss (al k₁) (ar k₂) lid
combA (ar k₁) (al k₂) = ss (ar k₁) (al k₂) lid

combS : ∀ {Γ E S₁ S₂ Y} → Maybe (Sd {Γ} {E} S₁ Y) → Maybe (Sd {Γ} {E} S₂ Y) → Maybe (Sd {Γ} {E} (S₁ ⊕t S₂) Y)
combS (just (sk a₁)) (just (sk a₂))     = just (combA a₁ a₂)
combS (just (sk a₁)) (just (ss _ _ _))  = nothing
combS (just (sk a₁)) nothing            = nothing
combS (just (ss _ _ _)) n               = nothing
combS nothing n                         = nothing

-- `h ⊗ q` with `q` a known side: that side of the pair
distA : ∀ {Γ E S₁ S₂ X Y} → Tm Γ E S₁ X → Maybe (Sd {Γ} {E} S₂ Y) → Maybe (Pd {Γ} {E} (S₁ ⊗t S₂) (X ⊗t Y))
distA h (just (sk (al k)))  = just (pd (al (h ⊗l k)))
distA h (just (sk (ar k)))  = just (pd (ar (h ⊗l k)))
distA h (just (ss _ _ _))   = nothing
distA h nothing             = nothing

-- `dist` after a known pair
fromP : ∀ {Γ E S X A B} → Maybe (Pd {Γ} {E} S (X ⊗t (A ⊕t B))) → Maybe (Sd {Γ} {E} S ((X ⊗t A) ⊕t (X ⊗t B)))
fromP (just (pd a)) = just (sk a)
fromP nothing       = nothing

-- whether a term is `dist` (a view, so a proof follows the choice)
data DistV {Γ : Cx} {E : LTy} : ∀ {T Y} → Tm Γ E T Y → Set where
  dv : ∀ {X A B} → DistV (ldist {X = X} {A} {B} {E})
  nv : ∀ {T Y} {t : Tm Γ E T Y} → DistV t

distV : ∀ {Γ E T Y} (t : Tm Γ E T Y) → DistV t
distV ldist = dv
{-# CATCHALL #-}
distV t     = nv

------------------------------------------------------------------------
-- 2. ★ Reading a producer (mutual: a composite's head is read, or a `dist` and its pair)
------------------------------------------------------------------------

sd? : ∀ {Γ E S Y} → Tm Γ E S Y → Maybe (Sd {Γ} {E} S Y)
pd? : ∀ {Γ E S Y} → Tm Γ E S Y → Maybe (Pd {Γ} {E} S Y)
sdComp : ∀ {Γ E S T Y} (f : Tm Γ E T Y) (g : Tm Γ E S T) → Maybe (Sd {Γ} {E} T Y) → DistV f → Maybe (Sd {Γ} {E} S Y)

sdComp f g (just s) v  = just (afterSd s g)
sdComp _ g nothing dv  = fromP (pd? g)
sdComp f g nothing nv  = nothing

sd? linl         = just (sk (al lid))
sd? linr         = just (sk (ar lid))
sd? (f ∘l g)     = sdComp f g (sd? f) (distV f)
sd? (lcase p₁ p₂) = combS (sd? p₁) (sd? p₂)
sd? (blift t)    = liftS (sd? t)
{-# CATCHALL #-}
sd? t            = nothing

pd? (h ⊗l q)     = distA h (sd? q)
pd? (p ∘l r)     = afterP (pd? p) r
{-# CATCHALL #-}
pd? t            = nothing

------------------------------------------------------------------------
-- 3. ★ The case after it, taken
------------------------------------------------------------------------

-- the arm a known side selects, after the side's rest
pick : ∀ {Γ E S A B C} → Tm Γ E A C → Tm Γ E B C → Arm {Γ} {E} S A B → Tm Γ E S C
pick f g (al k) = f ∘l k
pick f g (ar k) = g ∘l k

-- `[f , g]` after a known producer
foldTm : ∀ {Γ E S A B C} → Tm Γ E A C → Tm Γ E B C → Sd {Γ} {E} S (A ⊕t B) → Tm Γ E S C
foldTm f g (sk a)        = pick f g a
foldTm f g (ss a₁ a₂ r)  = lcase (pick f g a₁) (pick f g a₂) ∘l r

-- `[f , g] ∘ q`: taken where `q`'s tag is known, else as it was
caseK : ∀ {Γ E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (q : Tm Γ E S (A ⊕t B))
      → Maybe (Sd {Γ} {E} S (A ⊕t B)) → Tm Γ E S C
caseK f g q (just s) = foldTm f g s
caseK f g q nothing  = selC f g q (selV q)

-- whether a lifted term is a case (a view)
data CaseV {Γ : Cx} {E : LTy} : ∀ {A C} → Tm Γ E A C → Set where
  cv : ∀ {A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) → CaseV (lcase f g)
  ncv : ∀ {A C} {t : Tm Γ E A C} → CaseV t

caseV : ∀ {Γ E A C} (t : Tm Γ E A C) → CaseV t
caseV (lcase f g) = cv f g
{-# CATCHALL #-}
caseV t           = ncv

-- `blift [f , g] ∘ q`: its arms lifted, taken where `q`'s tag is known
liftCaseK : ∀ {Γ E S A B C} (f : Tm Γ One A C) (g : Tm Γ One B C) (q : Tm Γ E S (A ⊕t B))
          → Maybe (Sd {Γ} {E} S (A ⊕t B)) → Tm Γ E S C
liftCaseK f g q (just s) = foldTm (blift f) (blift g) s
liftCaseK f g q nothing  = blift (lcase f g) ∘l q

-- `blift t ∘ q`
liftK : ∀ {Γ E S A C} (t : Tm Γ One A C) (q : Tm Γ E S A) → CaseV t → Tm Γ E S C
liftK _ q (cv f g) = liftCaseK f g q (sd? q)
liftK t q ncv      = blift t ∘l q

------------------------------------------------------------------------
-- 4. ★ A composite's head, as the pass decides on it (a view): a many-use closure (the
-- closure rule's, `CoreOpt.Lifted`), a case, a lifted term, or anything else
------------------------------------------------------------------------

data CompV {Γ : Cx} {E : LTy} : ∀ {B C} → Tm Γ E B C → Set where
  cv-lamω : ∀ {X g A B} (t : Tm Γ X A B) (γ : Gd g t) → CompV (llamω {E = E} t γ)
  cv-case : ∀ {A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) → CompV (lcase f g)
  cv-lift : ∀ {A C} (t : Tm Γ One A C) → CompV (blift {E = E} t)
  cv-other : ∀ {B C} {f : Tm Γ E B C} → CompV f

compV : ∀ {Γ E B C} (f : Tm Γ E B C) → CompV f
compV (llamω t γ) = cv-lamω t γ
compV (lcase f g) = cv-case f g
compV (blift t)   = cv-lift t
{-# CATCHALL #-}
compV f           = cv-other

-- the known-tag rules at `f` (a closure is left as it is)
ktT : ∀ {Γ E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) → CompV f → Tm Γ E A C
ktT _ q (cv-case f g) = caseK f g q (sd? q)
ktT _ q (cv-lift t)   = liftK t q (caseV t)
ktT f q (cv-lamω t γ) = f ∘l q
ktT f q cv-other      = f ∘l q

-- (G5/A2, D799/D800) an owned call of a closure built just now runs its body (`CoreOpt.KnownClosure`),
-- else the known-tag rules
ktE : ∀ {Γ E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) → CompV f → Maybe (Ev lv-id f q) → Tm Γ E A C
ktE f q v (just e) = betaE e
ktE f q v nothing  = ktT f q v

-- ★ `f ∘ q` with the rules applied at `f`
ktC : ∀ {Γ E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) → CompV f → Tm Γ E A C
ktC f q v = ktE f q v (accAt at-call lv-id f q)

------------------------------------------------------------------------
-- 5. ★ The rules over a whole term, bottom-up, outside closures (`CoreOpt.Lifted` runs it on a
-- known closure's substituted body, where a case first meets the producer it was apart from:
-- the Iter round's adapter case and the step's sum)
------------------------------------------------------------------------

-- a loop over its rewritten round (its evidence decided again, else the old round)
ktIter : ∀ {Γ E A B} (f : Tm Γ E A (B ⊕t A)) → Blk f → (n : Tm Γ E A (B ⊕t A)) → Maybe (Blk n) → Tm Γ E A B
ktIter f β n (just β′) = liter n β′
ktIter f β n nothing   = liter f β

kt : ∀ {Γ E A B} → Tm Γ E A B → Tm Γ E A B
-- a loop: a list walk over its rewritten parts, the walk kept (`Rewrite.reroundL`); any other loop over its
-- rewritten round. (The skeleton's glue is not rewritten: a β redex `kt` leaves at `nc ∘l lswap` stays.)
ktIt : ∀ {Γ E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) → WalkV β → Tm Γ E A B

kt (f ∘l g)          = ktC (kt f) (kt g) (compV (kt f))
kt (f ⊗l g)           = kt f ⊗l kt g
kt (lcase f g)        = lcase (kt f) (kt g)
kt (lcata F {at = a} owns alg) = lcata F {at = a} owns (kt alg)
kt (lend b)           = lend (kt b)
kt (blift f)          = blift (kt f)
kt (bfst f)           = bfst (kt f)
kt (bsnd f)           = bsnd (kt f)
kt (bcaseE f g)       = bcaseE (kt f) (kt g)
kt (bout f)           = bout (kt f)
kt (liter f β)        = ktIt f β (walkV β)
{-# CATCHALL #-}
kt t                  = t

ktIt _ _ (wv-L {nc = nc} {st = st} βn βs) = keepL βn βs (reroundL (kt nc) (kt st))
ktIt _ _ (wv-N {nc = nc} {st = st} βn βs) = keepN βn βs (reroundN (kt nc) (kt st))
ktIt f β wv-no                            = ktIter f β (kt f) (blk? (kt f))
