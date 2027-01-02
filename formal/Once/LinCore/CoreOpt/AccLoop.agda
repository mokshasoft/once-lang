-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.AccLoop — plan 0.159 roadmap step 9, M-Acc (exp-cata L1; the law is
-- `CoreOpt.AccLoopLaws`):
-- ★ A FOLD INTO AN EXPONENTIAL, APPLIED AT ONCE, IS A LOOP. A list's (or counter's) fold whose carrier is
-- a function, `foldr (λ x k acc. k (h x acc)) (λ acc. n acc) xs`, applied to an accumulator, is the left
-- fold `foldl h` followed by `n` (fold universality, the Cayley form of a left fold):
--
--   levω ∘ ((λu ∘ (drop ⊗ id) ∘ lend (bsnd (cata F owns [nArm , cArm]))) ⊗ a)
--     ↦  λu ∘ (drop ⊗ id) ∘ lend (bsnd (iter round)) ∘ assoc ∘ (id ⊗ a)
--
-- where `round` takes the list's next layer: nil, the nil arm's call on the accumulator (`inl`); a node,
-- the accumulator stepped by the cons arm's body with its tail call of `k` taken away (`inr`, the tail and
-- the new accumulator). The algebra's environment stays lent across the loop, as across the fold.
--
-- The fold is a leaf of the call's operand (`KnownClosure.kc-loop`, found by `fdW?` like a closure built
-- just now), so the rule is the β rule of `KnownClosure` with one more kind of leaf (`accLeaf`).
--
-- Conditions: the functor is a `LoopL` one; the algebra a case of two arms, each a closure built from the
-- arm's input (`fd? at-acc`) through maps with no event alone (`pureFd`); the cons arm's body ends in its one call of `k` (`tailO` for an owned body,
-- `tailE` for a lent one), `k` moved there by structural maps only, and read nowhere else (`sub` with
-- `kno`); the round a finite block.
--
-- The fold sits inside finite blocks (the bench rows' fold is in an `ana` round's arm, a closure of grade
-- `act`), so the loop must be one: its round is a LIST WALK (`Syntax.k-roundL`/`k-roundN`, built here by
-- `roundB`), and a loop over a list walk is a finite block (`Syntax.k-walkL`/`k-walkN`), finite by the list's
-- induction; the enclosing closure's grade, decided again, reads it (`Rewrite.walkV`). (Decided 2026-12-14:
-- a `liter` whose state walks down a list, no new term former.)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.AccLoop (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; m2; KEnv; kid; k⊗; kno; sub; reroundL; reroundN)
open import Once.LinCore.CoreOpt.Structural fmt using (Still; still?)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf)
open import Once.LinCore.CoreOpt.KnownClosure fmt
  using (Kc; kc-c; kc-l; kc-loop; kc-loopE; kcAt; At; at-acc; Leaf; Pos; here; pl; pr; put; Pl; pl-id; pl-∘; pl-⊗l; pl-⊗r;
         pl-a₁; pl-a₂; pl-a₃; pl-a⁻₁; pl-a⁻₂; pl-a⁻₃; pl-sl; pl-sr; pl-ρ; pl-ρ⁻; pl-λ; pl-λ⁻; pl-b; plTm; pl?;
         Fd; fd-k; fd-f; fd-g; fd-l; fd-r; fd-b; fdX; fdRest; fdBody; enTm; fd?; Lv; Ev; evW; orM; PlAt)

------------------------------------------------------------------------
-- A leaf moved FORWARD through a structural map (`KnownClosure.pl?` the other way)
------------------------------------------------------------------------

PlTo : ∀ {Γ E T U Y} → Tm Γ E T U → Pos T Y → Set
PlTo {U = U} {Y = Y} w π₀ = Σ (Pos U Y) (λ π → Pl w π π₀)

private
  fwC : ∀ {Γ E T U V Y} {g : Tm Γ E T U} {π₀ : Pos T Y} {π₁ : Pos U Y} → Pl g π₁ π₀ → (f : Tm Γ E U V)
      → Maybe (PlTo f π₁) → Maybe (PlTo (f ∘l g) π₀)
  fwC p′ f (just (π , p)) = just (π , pl-∘ p p′)
  fwC p′ f nothing        = nothing

  fwL : ∀ {Γ E A B C D Y} {f : Tm Γ E A B} {π₀ : Pos A Y} → Maybe (PlTo f π₀) → (g : Tm Γ E C D) → Maybe (PlTo (f ⊗l g) (pl π₀))
  fwL (just (π , p)) g = just (pl π , pl-⊗l p g)
  fwL nothing        g = nothing

  fwR : ∀ {Γ E A B C D Y} {g : Tm Γ E C D} {π₀ : Pos C Y} (f : Tm Γ E A B) → Maybe (PlTo g π₀) → Maybe (PlTo (f ⊗l g) (pr π₀))
  fwR f (just (π , p)) = just (pr π , pl-⊗r f p)
  fwR f nothing        = nothing

  fwB : ∀ {Γ E T U Y} {f : Tm Γ One T U} {π₀ : Pos T Y} → Maybe (PlTo {Γ} {One} f π₀) → Maybe (PlTo (blift {E = E} f) π₀)
  fwB (just (π , p)) = just (π , pl-b p)
  fwB nothing        = nothing

plF? : ∀ {Γ E T U Y} (w : Tm Γ E T U) (π₀ : Pos T Y) → Maybe (PlTo w π₀)
fwComp : ∀ {Γ E T U V Y} (f : Tm Γ E U V) (g : Tm Γ E T U) {π₀ : Pos T Y} → Maybe (PlTo g π₀) → Maybe (PlTo (f ∘l g) π₀)
fwComp f g (just (π₁ , p′)) = fwC p′ f (plF? f π₁)
fwComp f g nothing          = nothing
plF? lid π₀                  = just (π₀ , pl-id)
plF? (f ∘l g) π₀             = fwComp f g (plF? g π₀)
plF? (f ⊗l g) (pl π₀)        = fwL (plF? f π₀) g
plF? (f ⊗l g) (pr π₀)        = fwR f (plF? g π₀)
plF? lassoc (pl (pl π))      = just (pl π , pl-a₁)
plF? lassoc (pl (pr π))      = just (pr (pl π) , pl-a₂)
plF? lassoc (pr π)           = just (pr (pr π) , pl-a₃)
plF? lassoc⁻ (pl π)          = just (pl (pl π) , pl-a⁻₁)
plF? lassoc⁻ (pr (pl π))     = just (pl (pr π) , pl-a⁻₂)
plF? lassoc⁻ (pr (pr π))     = just (pr π , pl-a⁻₃)
plF? lswap (pr π)            = just (pl π , pl-sl)
plF? lswap (pl π)            = just (pr π , pl-sr)
plF? ρl (pl π)               = just (π , pl-ρ)
plF? ρl⁻ π                   = just (pl π , pl-ρ⁻)
plF? lul (pr π)              = just (π , pl-λ)
plF? lul⁻ π                  = just (pr π , pl-λ⁻)
plF? (blift f) π             = fwB (plF? f π)
{-# CATCHALL #-}
plF? w π                     = nothing

------------------------------------------------------------------------
-- ★ The structural maps a leaf moves through (`CoreOpt.Structural.Still`: no event). `Pl` itself names a leaf's way through a map whose other parts
-- are any terms (`pl-⊗l`, `pl-⊗r`); where the rule moves a call past such a map (`postE`, `postO`), or an arm
-- before one (`pureFd`), an event in those parts would change places with the call's.
------------------------------------------------------------------------

-- a leaf's way back through a map, the map structural whatever the leaf's type (`plTm p X`: at `X`)
PlS : ∀ {Γ E T U Y} → Tm Γ E T U → Pos U Y → LTy → Set
PlS {T = T} {Y = Y} w π X = Σ (Pos T Y) (λ π₀ → Σ (Pl w π π₀) (λ p → Still (plTm p X)))

purePl : ∀ {Γ E T U Y} {w : Tm Γ E T U} {π : Pos U Y} (X : LTy) → Maybe (PlAt w π) → Maybe (PlS w π X)
purePl X (just (π₀ , p)) = m1 (λ s → π₀ , p , s) (still? (plTm p X))
purePl X nothing         = nothing

------------------------------------------------------------------------
-- ★ The tail call of `k` taken away: the body returns the argument it would have passed to `k`
------------------------------------------------------------------------

-- the lent environment with the leaf at `π` gone
kNo : ∀ {Γ E Y} (π : Pos E Y) → KEnv {Γ} E (put π One)
kNo here   = kno
kNo (pl π) = k⊗ (kNo π) kid
kNo (pr π) = k⊗ kid (kNo π)

-- (the terms a tail call is looked for in, a view per way of calling `k`)
data TlE {Γ : Cx} : ∀ {E S U} → Tm Γ E S U → Set where
  te-ev    : ∀ {g A B} → TlE (bev {g = g} {A} {B})
  te-fst   : ∀ {E₁ E₂ A B} (f : Tm Γ E₁ A B) → TlE (bfst {E₂ = E₂} f)
  te-snd   : ∀ {E₁ E₂ A B} (f : Tm Γ E₂ A B) → TlE (bsnd {E₁ = E₁} f)
  te-lend  : ∀ {E X A B} (b : Tm Γ (E ⊗t X) A B) → TlE (lend b)
  te-∘     : ∀ {E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) → TlE (f ∘l g)
  te-other : ∀ {E A B} {t : Tm Γ E A B} → TlE t

tlE : ∀ {Γ E A B} (t : Tm Γ E A B) → TlE t
tlE bev      = te-ev
tlE (bfst f) = te-fst f
tlE (bsnd f) = te-snd f
tlE (lend b) = te-lend b
tlE (f ∘l g) = te-∘ f g
{-# CATCHALL #-}
tlE t        = te-other

data TlO {Γ : Cx} : ∀ {E S U} → Tm Γ E S U → Set where
  to-ev    : ∀ {E g A B} → TlO (levω {g = g} {A} {B} {E})
  to-∘     : ∀ {E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) → TlO (f ∘l g)
  to-b     : ∀ {E A B} (f : Tm Γ One A B) → TlO (blift {E = E} f)
  to-other : ∀ {E A B} {t : Tm Γ E A B} → TlO t

tlO : ∀ {Γ E A B} (t : Tm Γ E A B) → TlO t
tlO levω      = to-ev
tlO (f ∘l g)  = to-∘ f g
tlO (blift f) = to-b f
{-# CATCHALL #-}
tlO t         = to-other

-- `k` read from the LENT environment at `π`, called lent (`bev`); its result at `σ` of the output
tailE : ∀ {Γ E S U g A R} (b : Tm Γ E S U) (π : Pos E (Fn many g A R)) (σ : Pos U R) → Maybe (Tm Γ (put π One) S (put σ A))
tailBev : ∀ {Γ g A R g′ A′ B′} (π : Pos (Fn many g′ A′ B′) (Fn many g A R)) (σ : Pos B′ R) → Maybe (Tm Γ (put π One) A′ (put σ A))
tailBev here here   = just lid
tailBev here (pl σ) = nothing
tailBev here (pr σ) = nothing
tailFst : ∀ {Γ E₁ E₂ S U g A R} (π : Pos (E₁ ⊗t E₂) (Fn many g A R)) (f : Tm Γ E₁ S U) (σ : Pos U R) → Maybe (Tm Γ (put π One) S (put σ A))
tailFst (pl π) f σ = m1 bfst (tailE f π σ)
tailFst (pr π) f σ = nothing
tailSnd : ∀ {Γ E₁ E₂ S U g A R} (π : Pos (E₁ ⊗t E₂) (Fn many g A R)) (f : Tm Γ E₂ S U) (σ : Pos U R) → Maybe (Tm Γ (put π One) S (put σ A))
tailSnd (pl π) f σ = nothing
tailSnd (pr π) f σ = m1 bsnd (tailE f π σ)
tailLend : ∀ {Γ E X A₁ B₁ g A R} (b : Tm Γ (E ⊗t X) A₁ B₁) (π : Pos E (Fn many g A R)) (σ : Pos (X ⊗t B₁) R)
         → Maybe (Tm Γ (put π One) (X ⊗t A₁) (put σ A))
tailLend b π here   = nothing
tailLend b π (pl σ) = nothing
tailLend b π (pr σ) = m1 lend (tailE b (pl π) σ)
-- after the call, a structural map moving its result (`f`, `pl? f σ`), with no event (`purePl`, decided
-- 2026-12-15: the loop runs it before what the call did); else before it, a step reading no `k`
postE : ∀ {Γ E S T U gk A R} (f : Tm Γ E T U) (g : Tm Γ E S T) (π : Pos E (Fn many gk A R)) (σ : Pos U R)
      → Maybe (PlS f σ A) → Maybe (Tm Γ (put π One) S (put σ A))
postE {A = A} f g π σ (just (σ₀ , p , s)) = m2 _∘l_ (sub (kNo π) (plTm p A)) (tailE g π σ₀)
postE f g π σ nothing                 = nothing
preE : ∀ {Γ E S T U gk A R} (f : Tm Γ E T U) (π : Pos E (Fn many gk A R)) (σ : Pos U R)
     → Maybe (Tm Γ (put π One) S T) → Maybe (Tm Γ (put π One) S (put σ A))
preE f π σ (just g′) = m1 (_∘l g′) (tailE f π σ)
preE f π σ nothing   = nothing
tailByE : ∀ {Γ E S U g A R} (b : Tm Γ E S U) → TlE b → (π : Pos E (Fn many g A R)) (σ : Pos U R) → Maybe (Tm Γ (put π One) S (put σ A))
tailByE _ te-ev π σ               = tailBev π σ
tailByE _ (te-fst f) π σ          = tailFst π f σ
tailByE _ (te-snd f) π σ          = tailSnd π f σ
tailByE _ (te-lend b) π σ         = tailLend b π σ
tailByE {A = A} _ (te-∘ f g) π σ  = orM (postE f g π σ (purePl A (pl? f σ))) (preE f π σ (sub (kNo π) g))
tailByE b te-other π σ            = nothing
tailE b π σ = tailByE b (tlE b) π σ

-- `k` in the OWNED input at `π`, called owned (`levω`); its result at `σ` of the output
tailO : ∀ {Γ E S U g A R} (b : Tm Γ E S U) (π : Pos S (Fn many g A R)) (σ : Pos U R) → Maybe (Tm Γ E (put π One) (put σ A))
tailEv : ∀ {Γ E g A R g′ A′ B′} (π : Pos (Fn many g′ A′ B′ ⊗t A′) (Fn many g A R)) (σ : Pos B′ R)
       → Maybe (Tm Γ E (put π One) (put σ A))
tailEv (pl here) here   = just lul
tailEv (pl here) (pl σ) = nothing
tailEv (pl here) (pr σ) = nothing
tailEv (pr π) σ         = nothing
-- `k` moved by a structural map before the call (`plF? g π`); else the call before a structural map
moveO : ∀ {Γ E S T U gk A R} (f : Tm Γ E T U) (g : Tm Γ E S T) (π : Pos S (Fn many gk A R)) (σ : Pos U R)
      → Maybe (PlTo g π) → Maybe (Tm Γ E (put π One) (put σ A))
moveO f g π σ (just (π′ , p)) = m1 (_∘l plTm p One) (tailO f π′ σ)
moveO f g π σ nothing         = nothing
postO : ∀ {Γ E S T U gk A R} (f : Tm Γ E T U) (g : Tm Γ E S T) (π : Pos S (Fn many gk A R)) (σ : Pos U R)
      → Maybe (PlS f σ A) → Maybe (Tm Γ E (put π One) (put σ A))
postO {A = A} f g π σ (just (σ₀ , p , s)) = m1 (plTm p A ∘l_) (tailO g π σ₀)
postO f g π σ nothing                 = nothing
tailByO : ∀ {Γ E S U g A R} (b : Tm Γ E S U) → TlO b → (π : Pos S (Fn many g A R)) (σ : Pos U R) → Maybe (Tm Γ E (put π One) (put σ A))
tailByO _ to-ev π σ              = tailEv π σ
tailByO {A = A} _ (to-∘ f g) π σ = orM (moveO f g π σ (plF? g π)) (postO f g π σ (purePl A (pl? f σ)))
tailByO _ (to-b f) π σ           = m1 blift (tailO f π σ)
tailByO b to-other π σ           = nothing
tailO b π σ = tailByO b (tlO b) π σ

-- the closure's call with its tail call of `k` (at `πk` of its environment) taken away
kcTail : ∀ {Γ E X g A R} {c : Tm Γ E X (Fn many g A R)} → Kc c → ∀ {g′} (πk : Pos X (Fn many g′ A R))
       → Maybe (Tm Γ E (put πk One ⊗t A) A)
kcTail (kc-c b₀ γ) πk  = m1 blift (tailO b₀ (pl πk) here)
kcTail (kc-l t γ) πk   = m1 (λ t′ → lul ∘l ((drop ⊗l lid) ∘l lend (bsnd t′))) (tailE t πk here)
kcTail (kc-loop c b) πk = nothing
kcTail (kc-loopE c b) πk = nothing

fdTail : ∀ {Γ E S T g A R} {q : Tm Γ E S T} {π : Pos T (Fn many g A R)} (d : Fd q π) → ∀ {g′} (πk : Pos (fdX d) (Fn many g′ A R))
       → Maybe (Tm Γ E (put πk One ⊗t A) A)
fdTail (fd-k k) πk   = kcTail k πk
fdTail (fd-f d g) πk = fdTail d πk
fdTail (fd-g p d) πk = fdTail d πk
fdTail (fd-l d g) πk = fdTail d πk
fdTail (fd-r f d) πk = fdTail d πk
fdTail (fd-b d) πk   = m1 blift (fdTail d πk)

------------------------------------------------------------------------
-- The arms: a closure built from the arm's input, under reads of the algebra's environment
------------------------------------------------------------------------

-- ★ (decided 2026-12-15) AN ARM BUILDS ITS CLOSURE WITHOUT AN EVENT. The fold runs every arm before the
-- call, innermost layer first; the loop runs the nil arm's environment last and each cons arm's at its
-- round, so an arm whose environment emits an event (an `lop`, an `lapp`) would reorder the trace: the rule
-- was unsound there. What is left of the arm once its closure is found (`fdRest`: a pair's other halves, a
-- composite's first part) must return at once (`Still`: structure, drops, a copy of the algebra's lent environment, which every arm makes).
PureFd : ∀ {Γ E S T Y} → Tm Γ E S T → Pos T Y → Set
PureFd q π = Σ (Fd q π) (λ d → Still (enTm (fdRest d)))

pureFd : ∀ {Γ E S T Y} {q : Tm Γ E S T} {π : Pos T Y} → Maybe (Fd q π) → Maybe (PureFd q π)
pureFd (just d) = m1 (d ,_) (still? (enTm (fdRest d)))
pureFd nothing  = nothing

-- (whether a term reads a part of its environment, a view so the arms split only there)
data RdV {Γ : Cx} : ∀ {X T C} → Tm Γ X T C → Set where
  rd-fst   : ∀ {X₁ X₂ T C} (f : Tm Γ X₁ T C) → RdV (bfst {E₂ = X₂} f)
  rd-snd   : ∀ {X₁ X₂ T C} (f : Tm Γ X₂ T C) → RdV (bsnd {E₁ = X₁} f)
  rd-other : ∀ {X T C} {t : Tm Γ X T C} → RdV t

rdV : ∀ {Γ X T C} (t : Tm Γ X T C) → RdV t
rdV (bfst f) = rd-fst f
rdV (bsnd f) = rd-snd f
{-# CATCHALL #-}
rdV t        = rd-other

-- the nil arm's call on the accumulator
armCall : ∀ {Γ X T g A B} → Tm Γ X T (Fn many g A B) → Maybe (Tm Γ X (T ⊗t A) B)
callFd : ∀ {Γ X T g A B} {c : Tm Γ X T (Fn many g A B)} → Maybe (PureFd c here) → Maybe (Tm Γ X (T ⊗t A) B)
callFd (just (d , s)) = just (fdBody d ∘l (enTm (fdRest d) ⊗l lid))
callFd nothing  = nothing
armBy : ∀ {Γ X T g A B} (c : Tm Γ X T (Fn many g A B)) → RdV c → Maybe (Tm Γ X (T ⊗t A) B)
armBy _ (rd-fst f) = m1 bfst (armCall f)
armBy _ (rd-snd f) = m1 bsnd (armCall f)
armBy c rd-other   = callFd (pureFd (fd? at-acc c here))
armCall c = armBy c (rdV c)

-- the cons arm's step: `k` at `π₀` of its input, the accumulator stepped
armStep : ∀ {Γ X T g A R} (π₀ : Pos T (Fn many g A R)) → Tm Γ X T (Fn many g A R) → Maybe (Tm Γ X (put π₀ One ⊗t A) A)
stepMv : ∀ {Γ X T U g A R} {c : Tm Γ X T U} {π : Pos U (Fn many g A R)} (d : Fd c π) {w : Tm Γ X T (fdX d)}
       (π₀ : Pos T (Fn many g A R)) → Maybe (PlTo w π₀) → Maybe (Tm Γ X (put π₀ One ⊗t A) A)
stepMv d π₀ (just (πk , p)) = m1 (_∘l (plTm p One ⊗l lid)) (fdTail d πk)
stepMv d π₀ nothing                 = nothing
stepFd : ∀ {Γ X T g A R} {c : Tm Γ X T (Fn many g A R)} (π₀ : Pos T (Fn many g A R)) → Maybe (PureFd c here)
       → Maybe (Tm Γ X (put π₀ One ⊗t A) A)
stepFd π₀ (just (d , s)) = stepMv d {w = enTm (fdRest d)} π₀ (plF? (enTm (fdRest d)) π₀)
stepFd π₀ nothing  = nothing
stepBy : ∀ {Γ X T g A R} (π₀ : Pos T (Fn many g A R)) (c : Tm Γ X T (Fn many g A R)) → RdV c
       → Maybe (Tm Γ X (put π₀ One ⊗t A) A)
stepBy π₀ _ (rd-fst f) = m1 bfst (armStep π₀ f)
stepBy π₀ _ (rd-snd f) = m1 bsnd (armStep π₀ f)
stepBy π₀ c rd-other   = stepFd π₀ (pureFd (fd? at-acc c here))
armStep π₀ c = stepBy π₀ c (rdV c)

------------------------------------------------------------------------
-- The loop
------------------------------------------------------------------------

-- a loop functor's node layer, its tail at `consP`
consT : ∀ {F} → LoopL F → LTy → LTy
consT (l-list {b}) X = Bt b ⊗t X
consT l-nat X        = X

consP : ∀ {F} (l : LoopL F) (X : LTy) → Pos (consT l X) X
consP l-list X = pr here
consP l-nat X  = here

-- (the layer, at the loop functor's form)
layer : ∀ {Γ E F X C} (l : LoopL F) → Tm Γ E (LF∙ F X) C → Tm Γ E (One ⊕t consT l X) C
layer l-list t = t
layer l-nat t  = t

-- (the node's other parts, whatever the tail's type)
castP : ∀ {Γ E F S B} (l : LoopL F) (X Y : LTy) → Tm Γ E (put (consP l X) One ⊗t S) B → Tm Γ E (put (consP l Y) One ⊗t S) B
castP l-list X Y t = t
castP l-nat X Y t  = t

-- ★ one round's loop: the list walk over its parts (`Rewrite.reroundL`/`reroundN`; the round, `Syntax.k-roundL`'s
-- index: the next layer; nil, the nil arm's call (`inl`); a node, the tail and the stepped accumulator), a finite
-- block when the parts are
roundW : ∀ {Γ X F A B} (l : LoopL F) → Tm Γ X (One ⊗t A) B → Tm Γ X (put (consP l (μt F)) One ⊗t A) A
       → Maybe (Tm Γ X (μt F ⊗t A) B)
roundW l-list nc st = reroundL nc st
roundW l-nat  nc st = reroundN nc st

-- the loop over the lent algebra environment
loopB : ∀ {Γ X F A B} → Maybe (Tm Γ X (μt F ⊗t A) B) → Maybe (LTm Γ ((X ⊗t μt F) ⊗t A) B)
loopB (just w) = just (lul ∘l ((drop ⊗l lid) ∘l (lend (bsnd w) ∘l lassoc)))
loopB nothing  = nothing

loopR : ∀ {Γ X F A B} (l : LoopL F) → Maybe (Tm Γ X (One ⊗t A) B) → Maybe (Tm Γ X (put (consP l (μt F)) One ⊗t A) A)
      → Maybe (LTm Γ ((X ⊗t μt F) ⊗t A) B)
loopR l (just nc) (just st) = loopB (roundW l nc st)
loopR l (just nc) nothing   = nothing
loopR l nothing   _         = nothing

-- (whether a term is a case, a view)
data CsV {Γ : Cx} {X : LTy} : ∀ {T C} → Tm Γ X T C → Set where
  cs-case  : ∀ {S₁ S₂ C} (n : Tm Γ X S₁ C) (k : Tm Γ X S₂ C) → CsV (lcase n k)
  cs-other : ∀ {T C} {t : Tm Γ X T C} → CsV t

csV : ∀ {Γ X T C} (t : Tm Γ X T C) → CsV t
csV (lcase n k) = cs-case n k
{-# CATCHALL #-}
csV t           = cs-other

-- the algebra a case of two arms
loopC : ∀ {Γ X F g A B} (l : LoopL F) (alg : Tm Γ X (One ⊕t consT l (Fn many g A B)) (Fn many g A B)) → CsV alg
      → Maybe (LTm Γ ((X ⊗t μt F) ⊗t A) B)
loopC {F = F} {g} {A} {B} l _ (cs-case n k) =
  loopR l (armCall n) (m1 (castP l (Fn many g A B) (μt F)) (armStep (consP l (Fn many g A B)) k))
loopC l alg cs-other = nothing

-- ★ (plan 0.159 C7) a TREE's fold: the call of its answer put beside it, over the lent environment. The lowering
-- (`VCode.Compile.Lower.lowS`, its site stages) makes the two one call of the key's entry with its accumulator. Its arms closures built of their inputs, so that the
-- fold has no event
builtArms : ∀ {Γ X T g A B} (alg : Tm Γ X T (Fn many g A B)) → CsV alg → Bool
builtArms _ (cs-case n k) = is-just (armCall n) ∧ is-just (armCall k)
builtArms alg cs-other    = false

callT : ∀ {Γ X F g A B} → SrcPath → Tm Γ X (LF∙ F (Fn many g A B)) (Fn many g A B) → LTm Γ ((X ⊗t μt F) ⊗t A) B
callT {F = F} pa alg = lul ∘l ((drop ⊗l lid) ∘l (lend (bsnd (levω ∘l (lcata F {at = pa} owns alg ⊗l lid))) ∘l lassoc))

loopF : ∀ {Γ X F g A B} → Maybe (LoopL F) → SrcPath → Tm Γ X (LF∙ F (Fn many g A B)) (Fn many g A B)
      → Maybe (LTm Γ ((X ⊗t μt F) ⊗t A) B)
-- (plan 0.159 arm 3, foldl) a list's fold, as a tree's, stays a fold and its call side by side, in one form (`callT`:
-- its image the fixed site `unpair ⨾ call κ ⨾ pair ⨾ oncify ⨾ icall` the lowering takes as one call of the fold's
-- accumulator entry, `Lowering.AccWalkCode`); a counter's has no entry, and keeps the loop
loopF (just l-nat)     pa alg = loopC l-nat (layer l-nat alg) (csV (layer l-nat alg))
loopF {F = F} (just l-list) pa alg = if builtArms alg (csV alg) then just (callT pa alg) else nothing
loopF {F = F} nothing  pa alg = if is-just (layerOf F) ∧ builtArms alg (csV alg) then just (callT pa alg) else nothing

-- (a lent fold's algebra reads its lent environment's own half, `bsnd`, around the case)
-- (a view at general indices)
data BsV {Γ : Cx} : ∀ {X T C} → Tm Γ X T C → Set where
  bs   : ∀ {E₁ E₂ T C} (a : Tm Γ E₂ T C) → BsV (bsnd {E₁ = E₁} a)
  bs-o : ∀ {X T C} {t : Tm Γ X T C} → BsV t

bsV : ∀ {Γ X T C} (t : Tm Γ X T C) → BsV t
bsV (bsnd a) = bs a
{-# CATCHALL #-}
bsV t        = bs-o

builtBy : ∀ {Γ X T g A B} (alg : Tm Γ X T (Fn many g A B)) → BsV alg → Bool
builtBy _ (bs a)     = builtArms a (csV a)
builtBy alg bs-o     = builtArms alg (csV alg)

builtR : ∀ {Γ X T g A B} → Tm Γ X T (Fn many g A B) → Bool
builtR alg = builtBy alg (bsV alg)

-- ★ (plan 0.159 arm 3, foldl) a LENT list's fold and its call side by side: the list in the environment, the
-- algebra's lent environment made by `r` from the leaf's input, at once (`Still`) (its image the same fixed site, at `kbfold`)
callTB : ∀ {Γ Xa S F g A B} → SrcPath → (p : lentOn ≡ true)
       → Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) (Fn many g A B)) (Fn many g A B) → Tm Γ (μt F) S (Xa ⊗t One)
       → Tm Γ (μt F) (S ⊗t A) B
callTB {F = F} pa p alg r = lul ∘l ((drop ⊗l lid) ∘l (lend (levω ∘l (lcata F {at = pa} (borrows p) alg ⊗l lid)) ∘l (lassoc ∘l (r ⊗l lid))))

loopLent : ∀ {Γ Xa S F g A B} → Maybe (LoopL F) → SrcPath → (p : lentOn ≡ true)
      → Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) (Fn many g A B)) (Fn many g A B) → Tm Γ (μt F) S (Xa ⊗t One)
      → Maybe (Tm Γ (μt F) (S ⊗t A) B)
loopLent (just l-list) pa p alg r = if builtR alg then m1 (λ _ → callTB pa p alg r) (still? r) else nothing
-- (the lent list-map's arm's next, the tree walks: tree-flatten borrowed) a lent TREE's, as `loopF`'s owned one
loopLent {F = F} nothing pa p alg r = if is-just (layerOf F) ∧ builtR alg then m1 (λ _ → callTB pa p alg r) (still? r) else nothing
{-# CATCHALL #-}
loopLent ml pa p alg r            = nothing

-- (the shape: a fold, its algebra's environment lent and dropped after; a view)
data AcV {Γ : Cx} {E : LTy} : ∀ {X Y} → Tm Γ E X Y → Set where
  av       : ∀ {Xa F C} {at : SrcPath} (alg : Tm Γ Xa (LF∙ F C) C)
           → AcV (lul ∘l ((drop ⊗l lid) ∘l lend (bsnd {E₁ = E} (lcata F {at = at} owns alg))))
  av-other : ∀ {X Y} {t : Tm Γ E X Y} → AcV t

-- (the shape read one generator at a time, each view at general indices, so no split gets stuck on a
-- functor's layer)
data LuV {Γ : Cx} {E : LTy} : ∀ {X Y} → Tm Γ E X Y → Set where
  lu   : ∀ {X Y} (g : Tm Γ E X (One ⊗t Y)) → LuV (lul ∘l g)
  lu-o : ∀ {X Y} {t : Tm Γ E X Y} → LuV t

luV : ∀ {Γ E X Y} (t : Tm Γ E X Y) → LuV t
luV (lul ∘l g) = lu g
{-# CATCHALL #-}
luV t          = lu-o

data DrV {Γ : Cx} {E : LTy} : ∀ {X Y} → Tm Γ E X Y → Set where
  dr   : ∀ {X Z Y} (h : Tm Γ E X (Z ⊗t Y)) → DrV ((drop ⊗l lid) ∘l h)
  dr-o : ∀ {X Y} {t : Tm Γ E X Y} → DrV t

drV : ∀ {Γ E X Y} (t : Tm Γ E X Y) → DrV t
drV ((drop ⊗l lid) ∘l h) = dr h
{-# CATCHALL #-}
drV t                    = dr-o

data LeV {Γ : Cx} {E : LTy} : ∀ {X Y} → Tm Γ E X Y → Set where
  le   : ∀ {Xa F C} {at : SrcPath} (alg : Tm Γ Xa (LF∙ F C) C) → LeV (lend (bsnd {E₁ = E} (lcata F {at = at} owns alg)))
  le-o : ∀ {X Y} {t : Tm Γ E X Y} → LeV t

leV : ∀ {Γ E X Y} (t : Tm Γ E X Y) → LeV t
leV (lend (bsnd (lcata F owns alg))) = le alg
{-# CATCHALL #-}
leV t                                = le-o

acE : ∀ {Γ E X Z Y} (h : Tm Γ E X (Z ⊗t Y)) → LeV h → AcV (lul ∘l ((drop ⊗l lid) ∘l h))
acE _ (le alg) = av alg
acE h le-o     = av-other

acD : ∀ {Γ E X Y} (g : Tm Γ E X (One ⊗t Y)) → DrV g → AcV (lul ∘l g)
acD _ (dr h) = acE h (leV h)
acD g dr-o   = av-other

acL : ∀ {Γ E X Y} (c : Tm Γ E X Y) → LuV c → AcV c
acL _ (lu g) = acD g (drV g)
acL c lu-o   = av-other

acV : ∀ {Γ E X Y} (c : Tm Γ E X Y) → AcV c
acV c = acL c (luV c)

-- (the carrier a many-use function type, a view)
data FnV : LTy → Set where
  fv       : ∀ g A B → FnV (Fn many g A B)
  fv-other : ∀ {C} → FnV C

fnV : (C : LTy) → FnV C
fnV (Fn many g A B) = fv g A B
{-# CATCHALL #-}
fnV C               = fv-other

acFn : ∀ {Γ E Xa F C} {at : SrcPath} (alg : Tm Γ Xa (LF∙ F C) C) → FnV C
     → Maybe (Kc (lul ∘l ((drop ⊗l lid) ∘l lend (bsnd {E₁ = E} (lcata F {at = at} owns alg)))))
acFn {F = F} {at = pa} alg (fv g A B) = m1 (kc-loop _) (loopF (loopL? F) pa alg)
acFn alg fv-other           = nothing

-- (the lent shape: the fold's environment the list beside the algebra's, made by `r`; a view at the environment
-- as an index, read one generator at a time)
data LbV {Γ : Cx} : ∀ {E X Y} → Tm Γ E X Y → Set where
  lb   : ∀ {Xa F C S} {at : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) C) C)
         (r : Tm Γ (μt F) S (Xa ⊗t One)) → LbV (lend (lcata F {at = at} (borrows p) alg) ∘l r)
  lb-o : ∀ {E X Y} {t : Tm Γ E X Y} → LbV t

lbV : ∀ {Γ E X Y} (t : Tm Γ E X Y) → LbV t
lbV (lend (lcata F (borrows p) alg) ∘l r) = lb p alg r
{-# CATCHALL #-}
lbV t                                     = lb-o

abFn : ∀ {Γ Xa S F C} {at : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) C) C)
       (r : Tm Γ (μt F) S (Xa ⊗t One)) → FnV C
     → Maybe (Kc (lul ∘l ((drop ⊗l lid) ∘l (lend (lcata F {at = at} (borrows p) alg) ∘l r))))
abFn {F = F} {at = pa} p alg r (fv g A B) = m1 (kc-loopE _) (loopLent (loopL? F) pa p alg r)
abFn p alg r fv-other                     = nothing

abE : ∀ {Γ E X Z Y} (h : Tm Γ E X (Z ⊗t Y)) → LbV h → Maybe (Kc (lul ∘l ((drop ⊗l lid) ∘l h)))
abE _ (lb {C = C} p alg r) = abFn p alg r (fnV C)
abE h lb-o                 = nothing

abD : ∀ {Γ E X Y} (g : Tm Γ E X (One ⊗t Y)) → DrV g → Maybe (Kc (lul ∘l g))
abD _ (dr h) = abE h (lbV h)
abD g dr-o   = nothing

abL : ∀ {Γ E X Y} (c : Tm Γ E X Y) → LuV c → Maybe (Kc c)
abL _ (lu g) = abD g (drV g)
abL c lu-o   = nothing

acBy : ∀ {Γ E X Y} (c : Tm Γ E X Y) → AcV c → Maybe (Kc c)
acBy _ (av {C = C} alg) = acFn alg (fnV C)
acBy c av-other         = nothing

-- ★ the fold into an exponential, its algebra's environment lent and dropped after: its call a loop
ac? : ∀ {Γ E X Y} (c : Tm Γ E X Y) → Maybe (Kc c)
ac? c = acBy c (acV c)

-- ★ (plan 0.159 arm 3, foldl) the lent fold's leaf: found by `CoreOpt.LentPass`, after it has made the fold's
-- algebra (`LentArm`: the producer's closures in it), so the call rule over it runs there
lentLeaf : ∀ {Γ} → Leaf Γ
lentLeaf c = abL c (luV c)

accLentAt : ∀ {Γ E E′ S B C} (lv : Lv E′ E) (f : Tm Γ E′ B C) (q : Tm Γ E S B) → Maybe (Ev lv f q)
accLentAt lv f q = evW lentLeaf lv f q

-- the leaves the call rule takes: a closure built just now (`kcAt tl`), else a fold into an exponential
accLeaf : ∀ {Γ} → At → Leaf Γ
accLeaf tl c = orM (kcAt tl c) (ac? c)

-- ★ the call rule over them (`CoreOpt.KnownTag.ktC`, `CoreOpt.Lifted.rootC`)
accAt : ∀ {Γ E E′ S B C} → At → (lv : Lv E′ E) (f : Tm Γ E′ B C) (q : Tm Γ E S B) → Maybe (Ev lv f q)
accAt tl lv f q = evW (accLeaf tl) lv f q
