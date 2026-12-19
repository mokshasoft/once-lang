-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.PrimShallow (was `PrimDet`, T4b) — plan 0.159 R2b (D673, D675): ★ AN IMAGE PRIM'S
-- RUN IS SHALLOW. The image emits as `prim` only single generators
-- (`PrimG`): the SMC moves, the leaves (a node or a closure built, a node
-- opened, a drop), an int constant, a SigOp. A run of one of them that
-- gives a value is its move, its leaf or its SigOp's contract path
-- (`shallow`): `Run`'s relational freedom (temporaries woven in, `r-tmp`)
-- changes nothing, and a prim is no view and no call. What
-- `Image.StepFunction.step-F` computes an `i-prim` from.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (inj₁)
open import Data.Empty using (⊥; ⊥-elim)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.Image.PrimShallow
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.BoolSwap fmt using (bswap)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mvF)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; Move; Leaf; View; Call; OpPath; gives; er;
  r-move; r-leaf; r-op; r-tmp; r-view; r-call; r-∘; r-⊗; r-cata; r-cata-reuse; r-bcata; r-lend; r-iter)

------------------------------------------------------------------------
-- 1. The image's prims
------------------------------------------------------------------------

-- ★ what `compᴵ` and the loop, copy and free blocks emit as `prim`
data PrimG {Γ} : ∀ {E A B} → Tm Γ E A B → Set where
  pg-ρ     : ∀ {A E} → PrimG (ρl {A = A} {E})
  pg-ρ⁻    : ∀ {A E} → PrimG (ρl⁻ {A = A} {E})
  pg-λ     : ∀ {A E} → PrimG (lul {A = A} {E})
  pg-λ⁻    : ∀ {A E} → PrimG (lul⁻ {A = A} {E})
  pg-α     : ∀ {A B C E} → PrimG (lassoc {A = A} {B} {C} {E})
  pg-α⁻    : ∀ {A B C E} → PrimG (lassoc⁻ {A = A} {B} {C} {E})
  pg-swap  : ∀ {A B E} → PrimG (lswap {A = A} {B} {E})
  pg-inl   : ∀ {A B E} → PrimG (linl {A = A} {B} {E})
  pg-inr   : ∀ {A B E} → PrimG (linr {A = A} {B} {E})
  pg-dist  : ∀ {X A B E} → PrimG (ldist {X = X} {A} {B} {E})
  pg-In    : ∀ {F E} → PrimG (lIn {F = F} {E})
  pg-Outμ  : ∀ {F E} → PrimG (lOutμ {F = F} {E})
  pg-drop  : ∀ {A E} → PrimG (drop {A = A} {E})
  pg-clo   : ∀ {F l k g X A B E} {p : Γ ∋[ l ] sg k g X A B} → PrimG (lclo F {E = E} p)
  pg-const : ∀ {E b} {v : Lit b} → PrimG (lconst {E = E} v)
  pg-op    : ∀ {E s} → PrimG (lop s {E = E})
  pg-lam   : ∀ {g X A B E} {b : Tm Γ One (X ⊗t A) B} {γ : Gd g b} → PrimG (llam {E = E} b γ)
  pg-lamω  : ∀ {g X A B E} {b : Tm Γ X A B} {γ : Gd g b} → PrimG (llamω {E = E} b γ)
  pg-lamωᶜ : ∀ {g X A B E} {b₀ : Tm Γ One (X ⊗t A) B} {γ : Gd g b₀} → PrimG (llamωᶜ {E = E} b₀ γ)
  pg-unf   : ∀ {F S E} → PrimG (lunf {F = F} {S} {E})

-- ★ an image prim: a generator above, or the braiding of a sum (plan 0.159 bool L1: `BoolSwap.bswap`, a case of the
-- swapped injections, emitted by `caseᴵ` as one prim; its run is a view, `vw-case₁`/`vw-case₂`, then an injection)
data PrimI {Γ} : ∀ {E A B} → Tm Γ E A B → Set where
  pi-g   : ∀ {E A B} {g : Tm Γ E A B} → PrimG g → PrimI g
  pi-bsw : ∀ {E} → PrimI (bswap {Γ} {E})

-- a prim is no view and no call
noView : ∀ {Γ E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀}
       → PrimG f → View f e v g e′ v′ t₀ → ⊥
noView pg-ρ ()
noView pg-ρ⁻ ()
noView pg-λ ()
noView pg-λ⁻ ()
noView pg-α ()
noView pg-α⁻ ()
noView pg-swap ()
noView pg-inl ()
noView pg-inr ()
noView pg-dist ()
noView pg-In ()
noView pg-Outμ ()
noView pg-drop ()
noView pg-clo ()
noView pg-const ()
noView pg-op ()
noView pg-lam ()
noView pg-lamω ()
noView pg-lamωᶜ ()
noView pg-unf ()

noCall : ∀ {Γ} {ds : Defs Γ} {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀}
       → PrimG f → Call ds f e v ds′ g e′ v′ t₀ → ⊥
noCall pg-ρ ()
noCall pg-ρ⁻ ()
noCall pg-λ ()
noCall pg-λ⁻ ()
noCall pg-α ()
noCall pg-α⁻ ()
noCall pg-swap ()
noCall pg-inl ()
noCall pg-inr ()
noCall pg-dist ()
noCall pg-In ()
noCall pg-Outμ ()
noCall pg-drop ()
noCall pg-clo ()
noCall pg-const ()
noCall pg-op ()
noCall pg-lam ()
noCall pg-lamω ()
noCall pg-lamωᶜ ()
noCall pg-unf ()

------------------------------------------------------------------------
-- 2. A prim's run, its shallow rule
------------------------------------------------------------------------

-- a run of a single generator: a move, a leaf, a SigOp's contract
data Shallow {Γ} (ds : Defs Γ) : ∀ {E A B} → Tm Γ E A B → MV E → MV A → ℕ → MV B → ℕ → Set where
  s-move : ∀ {E A B} {f : Tm Γ E A B} {e : MV E} {v w n} → Move f v w → Shallow ds f e v n w n
  s-leaf : ∀ {E A B} {f : Tm Γ E A B} {e : MV E} {v w n n′ t} → Leaf ds f e v n w n′ t → Shallow ds f e v n w n′
  s-op   : ∀ {E s} {e : MV E} {x : MV ⌜ sdom s ⌝} {y n t}
         → OpPath (opF s (toF (sdom s) (er x))) t (inj₁ y) → Shallow ds (lop s) e x n (mvF (scod s) y) n

-- ★ a prim's run giving a value is shallow: temporaries woven in change nothing
shallow : ∀ {Γ} {ds : Defs Γ} {E A B} {g : Tm Γ E A B} {e v w n n′ t}
        → PrimG g → Run ds g e v n (gives w n′) t → Shallow ds g e v n w n′
shallow p (r-move m)       = s-move m
shallow p (r-leaf l)       = s-leaf l
shallow p (r-op o)         = s-op o
shallow p (r-tmp r _ _)    = shallow p r
shallow p (r-view v _)     = ⊥-elim (noView p v)
shallow p (r-call c _)     = ⊥-elim (noCall p c)
shallow () (r-∘ _ _)
shallow () (r-⊗ _ _)
shallow () (r-cata _ _ _)
shallow () (r-cata-reuse _ _)
shallow () (r-bcata _ _)
shallow () (r-lend _)
shallow () (r-iter _ _)
