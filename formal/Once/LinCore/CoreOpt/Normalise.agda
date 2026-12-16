-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Normalise — plan 0.159 T3b S3 (D764 (2), D768; docs/design/t3b/design.md §3):
-- ★ THE NORMALISER. A core term run on symbolic inputs, at compile time, over the program's table:
-- what the fold recognisers (`CoreOpt.Recognise.Monoid.monoidFold?`) read of an algebra. It replaces the
-- symbolic run `sev` (D625, D676) and follows what `sev` did (plumbing, known tags, what is lent,
-- literals, the compiler's own SigOps), and also
--
--   * a closure the term itself built, applied: its body runs (`lev`, `levω`, `bev`);
--   * a label the table holds, applied: its body runs (`lapp`, `bapp`), over the labels before it.
--
-- Not followed (`unread`): a fold, a loop, a cell built or opened, a ν, an SigOp that is the world's
-- (D676), and a case or a call on an input it knows nothing of (`sv-hidden`).
--
-- A closure's or a label's body is not a subterm of its call, so the run goes by FUEL, twice: `nf d`
-- recurs on the depth `d` (Agda's measure), and every term run takes one step from a budget that
-- siblings share (`Fuelled`: what is left is returned), so the work is at most the budget, whatever
-- the algebra copies. A term deeper than the depth has spent as many steps, so with both at `cap` the
-- depth never ends a run the budget would not. Over the cap the algebra is not read and its fold is
-- the general one: never wrong, only slower code.
--
-- Sound (`CoreOpt.NormaliseSound`): a term it follows runs as it says, showing the world nothing.
-- RECOGNITION ONLY: no code is emitted from a normal form.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Normalise (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
import Data.Maybe
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.SigOp.Info using (SigOpSem; blockV; primV; module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax fmt

------------------------------------------------------------------------
-- 1. Symbolic values
------------------------------------------------------------------------

-- the structure a term builds from named inputs (`sv-var`). A closure is its body, the table it was
-- built over and its environment (the machine value's `Lam`, `Core.Values`); a label's, its
-- environment (`Ct`: its type names the code, so its call finds it)
data SV : Set where
  sv-unit : SV
  sv-pair : SV → SV → SV
  sv-inl sv-inr : SV → SV
  sv-var  : ℕ → SV
  sv-hidden : SV                                                   -- something nothing is known of: never called, never read
  sv-lit  : ∀ {b} → Lit b → SV
  sv-op   : Sig → SV → SV
  sv-lam1  : ∀ {Γ X A B} → Defs Γ → LTm Γ (X ⊗t A) B → SV → SV     -- `llam`: one-shot
  sv-lamω  : ∀ {Γ X A B} → Defs Γ → Tm Γ X A B → SV → SV           -- `llamω`: many-use, its body lent
  sv-lamωᶜ : ∀ {Γ X A B} → Defs Γ → LTm Γ (X ⊗t A) B → SV → SV     -- `llamωᶜ`: many-use, its body owned (D480)
  sv-ct    : SV → SV                                               -- a label's (`lclo Idf`)
  sv-in    : SV → SV                                               -- (prototype, SA) a node built (`lIn`)
  sv-cond  : SV → SV → SV → SV                                     -- (prototype, SA) a case on a test `c`: its inl's, its inr's
  sv-app   : ℕ → SV → SV                                           -- (plan 0.159 C7) a symbol that is a function, called

-- (prototype, SA) a distribution over a sum's value: its sides, a conditional's each
distV : SV → SV → Maybe SV
distM : SV → Maybe SV → Maybe SV → Maybe SV
distV x (sv-inl a)      = just (sv-inl (sv-pair x a))
distV x (sv-inr b)      = just (sv-inr (sv-pair x b))
distV x (sv-cond c a b) = distM c (distV x a) (distV x b)
{-# CATCHALL #-}
distV x v               = nothing
distM c (just a) (just b) = just (sv-cond c a b)
{-# CATCHALL #-}
distM c a b = nothing

-- a lent environment's symbolic value from its type: its structure, hidden below it
envOf : LTy → SV
envOf One      = sv-unit
envOf (A ⊗t B) = sv-pair (envOf A) (envOf B)
{-# CATCHALL #-}
envOf _        = sv-hidden

------------------------------------------------------------------------
-- 2. What is followed: the compiler's own SigOps, and the table's bodies
------------------------------------------------------------------------

-- D658, D676: a SigOp the symbolic run follows is the COMPILER'S OWN value function (an arith block, a
-- primitive: `SigOp.Info.Internal`): no event, no halt, whatever the world. A result it drops drops nothing
-- the machine would observe. (A `Pure`-shaped FFI contract is the world's: unlinked, it halts.)
internalSem : ∀ {A B} → SigOpSem A B → Bool
internalSem (blockV _ _ _) = true
internalSem (primV _)      = true
{-# CATCHALL #-}
internalSem _              = false

pureSig : Sig → Bool
pureSig s = internalSem (SigOpInfo.sem (Sig.info s))

-- a label's body, with where it is
data Found {Γ l σ} (ds : Defs Γ) (p : Γ ∋[ l ] σ) : Set where
  found : ∀ {Δ} {ds′ : Defs Δ} (b : Body Δ σ) → Look ds p ds′ b → Found ds p

findBody : ∀ {Γ l σ} (ds : Defs Γ) (p : Γ ∋[ l ] σ) → Found ds p
findBody (ds ▸ b) here      = found b lk-here
findBody (ds ▸ _) (there p) = deeper (findBody ds p)
  where
    deeper : Found ds p → Found (ds ▸ _) (there p)
    deeper (found b q) = found b (lk-there q)

------------------------------------------------------------------------
-- 3. Fuelled runs: from the steps left, the steps left after and the result
------------------------------------------------------------------------

Fuelled : Set → Set
Fuelled X = ℕ → Maybe (ℕ × X)

unread : ∀ {X} → Fuelled X
unread _ = nothing

give : ∀ {X} → X → Fuelled X
give x n = just (n , x)

-- in sequence: the second on what the first left
bindF : ∀ {X Y} → Fuelled X → (X → Fuelled Y) → Fuelled Y
bindF m k n = m n >>= λ r → k (proj₂ r) (proj₁ r)

-- one step spent
maybeF : ∀ {X} → Maybe X → Fuelled X
maybeF (just x) = give x
maybeF nothing  = unread

tick : ∀ {X} → Fuelled X → Fuelled X
tick m zero    = nothing
tick m (suc n) = m n

------------------------------------------------------------------------
-- 4. The run
------------------------------------------------------------------------

mutual
  -- ★ the run of a term: `nf d ds t e x`, reading the lent `e`, on the input `x`
  nf : ℕ → ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → SV → SV → Fuelled SV
  nf zero    ds t e x = unread
  nf (suc d) ds t e x = tick (stepC d ds t e x)

  -- (prototype, SA) a term on a conditional value: the conditional of the term on each side
  stepC : ℕ → ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → SV → SV → Fuelled SV
  stepC d ds t e (sv-cond c a b) = bindF (nf d ds t e a) λ a′ → bindF (nf d ds t e b) λ b′ → give (sv-cond c a′ b′)
  {-# CATCHALL #-}
  stepC d ds t e x = step d ds t e x

  -- by the term's generator
  step : ℕ → ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → SV → SV → Fuelled SV
  step d ds lid e x            = give x
  step d ds (f ∘l g) e x       = bindF (nf d ds g e x) (nf d ds f e)
  step d ds (f ⊗l g) e (sv-pair a b) =
    bindF (nf d ds f e a) λ a′ → bindF (nf d ds g e b) λ b′ → give (sv-pair a′ b′)
  step d ds ρl e (sv-pair a _) = give a
  step d ds ρl⁻ e x            = give (sv-pair x sv-unit)
  step d ds lul e (sv-pair _ b) = give b
  step d ds lul⁻ e x           = give (sv-pair sv-unit x)
  step d ds lassoc e (sv-pair (sv-pair a b) c)  = give (sv-pair a (sv-pair b c))
  step d ds lassoc⁻ e (sv-pair a (sv-pair b c)) = give (sv-pair (sv-pair a b) c)
  step d ds lswap e (sv-pair a b) = give (sv-pair b a)
  step d ds dup e x            = give (sv-pair x x)
  step d ds drop e x           = give sv-unit
  step d ds linl e x           = give (sv-inl x)
  step d ds linr e x           = give (sv-inr x)
  step d ds (lcase f g) e (sv-inl a) = nf d ds f e a
  step d ds (lcase f g) e (sv-inr b) = nf d ds g e b
  step d ds ldist e (sv-pair x (sv-inl a)) = give (sv-inl (sv-pair x a))
  step d ds ldist e (sv-pair x (sv-inr b)) = give (sv-inr (sv-pair x b))
  -- (prototype, SA) a test's sides, its payload hidden; a conditional's sides distributed each
  step d ds ldist e (sv-pair x (sv-op s v)) = give (sv-cond (sv-op s v) (sv-inl (sv-pair x sv-hidden)) (sv-inr (sv-pair x sv-hidden)))
  step d ds ldist e (sv-pair x (sv-cond c a b)) = maybeF (distV x (sv-cond c a b))
  step d ds (lcase f g) e (sv-op s v) =
    bindF (nf d ds f e sv-hidden) λ a′ → bindF (nf d ds g e sv-hidden) λ b′ → give (sv-cond (sv-op s v) a′ b′)
  step d ds (lend b) e (sv-pair x a) = bindF (nf d ds b (sv-pair e x) a) λ y → give (sv-pair x y)
  step d ds (blift f) e x      = nf d ds f sv-unit x
  step d ds (bfst f) (sv-pair e₁ _) x = nf d ds f e₁ x
  step d ds (bsnd f) (sv-pair _ e₂) x = nf d ds f e₂ x
  step d ds (bcaseE f g) (sv-inl e₁) x = nf d ds f e₁ x
  step d ds (bcaseE f g) (sv-inr e₂) x = nf d ds g e₂ x
  step d ds bcopy e x          = give e
  step d ds (lconst v) e x     = give (sv-lit v)
  step d ds lIn e x            = give (sv-in x)
  step d ds (lop s) e x        = if pureSig s then give (sv-op s x) else unread
  -- closures built
  step d ds (llam b γ) e x     = give (sv-lam1 ds b x)
  step d ds (llamω b γ) e x    = give (sv-lamω ds b x)
  step d ds (llamωᶜ b γ) e x   = give (sv-lamωᶜ ds b x)
  step d ds (lclo Idf p) e x   = give (sv-ct x)
  -- closures applied: owned, then lent (D480: a kept owned body, lent, runs on a copy)
  step d ds lev e (sv-pair (sv-lam1 ds′ b c) a)   = nf d ds′ b sv-unit (sv-pair c a)
  step d ds levω e (sv-pair (sv-lamω ds′ b c) a)  = nf d ds′ (ownω b) sv-unit (sv-pair c a)
  step d ds levω e (sv-pair (sv-lamωᶜ ds′ b c) a) = nf d ds′ b sv-unit (sv-pair c a)
  step d ds levω e (sv-pair (sv-var k) a)         = give (sv-app k a)
  step d ds bev (sv-lamω ds′ b c) x  = nf d ds′ b c x
  step d ds bev (sv-lamωᶜ ds′ b c) x = nf d ds′ (cin b) c x
  -- (plan 0.159 C10) a symbol that is a function, called lent
  step d ds bev (sv-var k) x         = give (sv-app k x)
  -- labels applied
  step d ds (lapp p) e (sv-pair (sv-ct c) a) = label1 d (findBody ds p) c a
  step d ds (bapp p) (sv-ct c) x = labelω d (findBody ds p) c x
  {-# CATCHALL #-}
  step d ds _ e x              = unread

  -- a label's body, run: one-shot on its environment and the argument, many-use with it lent
  label1 : ℕ → ∀ {Γ l g X A B} {ds : Defs Γ} {p : Γ ∋[ l ] sg once g X A B} → Found ds p → SV → SV → Fuelled SV
  label1 d (found {ds′ = ds′} (b1 b γ) q) c a = nf d ds′ b sv-unit (sv-pair c a)

  labelω : ℕ → ∀ {Γ l g X A B} {ds : Defs Γ} {p : Γ ∋[ l ] sg many g X A B} → Found ds p → SV → SV → Fuelled SV
  labelω d (found {ds′ = ds′} (bω b γ) q) c x = nf d ds′ b c x

-- the steps a term may take (D764's size cap)
cap : ℕ
cap = 4096

-- ★ a term's normal form on symbolic inputs (`nothing`: something it does not follow, or over the cap)
normal : ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → SV → SV → Maybe SV
normal ds t e x = Data.Maybe.map proj₂ (nf cap ds t e x cap)
