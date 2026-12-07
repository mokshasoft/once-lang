-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.PrimDet — plan 0.159 R2b (D673): ★ AN IMAGE PRIM'S RUN IS
-- DETERMINED. The image emits as `prim` only single generators (`PrimG`):
-- the SMC moves, the leaves (a node or a closure built, a node opened, a
-- drop), an int constant, a PURE SigOp (D658). Any two runs of one of them
-- from the same input that give a value give the same value and counter:
-- `Run`'s relational freedom (temporaries woven in, `r-tmp`; a cut) changes
-- neither, and a pure SigOp's contract is a `ret` (or a halt, which gives
-- no value). What `StepI`'s determinism needs at an `i-prim`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; [])
open import Data.Sum using (inj₁; inj₂)
open import Data.Product using (_×_; _,_)
open import Data.Bool using (Bool; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; T; ret)
open import Once.LinCore.Flat using (Base; int; Lit)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; blockV; primV; emitsV; haltsV; ffiV; callsV; effect-of)
open import Once.Res using (Res; returns; stopped)
import Once.Res
open import Once.Denotation.DenotTrace using (sigOpSemT)
import Once.IR.Semantics.Boundary
import Once.IR.Semantics.Trace

module Once.LinCore.PrimDet
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.CoreOpt fmt using (pureShape; pureSig)
open import Once.LinCore.NbEPLinCore fmt ans using (opF)
open import Once.LinCore.Values fmt bw using (MV; Trace; mvF)
open import Once.LinCore.Events fmt ans bw using (Run; Move; Leaf; View; Call; OpPath; p-ret; gives; er;
  r-move; r-leaf; r-op; r-tmp; r-view; r-call; r-∘; r-⊗; r-cata; r-cata-reuse; r-bcata; r-lend; r-iter;
  mv-id; mv-ρ; mv-ρ⁻; mv-λ; mv-λ⁻; mv-α; mv-α⁻; mv-swap; mv-inl; mv-inr; mv-dist₁; mv-dist₂; mv-clo; mv-const;
  lf-dup; lf-drop; lf-In; lf-Outμ; lf-copy; lf-lam; lf-lamω; lf-lamωᶜ; lf-unf; halted)

------------------------------------------------------------------------
-- 1. A pure SigOp's contract: one value, no event
------------------------------------------------------------------------

-- a world's answer as a computation: a value, or a halt (no value)
private
  res-det : ∀ {X Y : Set} (f : X → Y) (r : Res X) {t₁ t₂ y₁ y₂}
          → OpPath (fmapT f (Once.IR.Semantics.Trace.resT r)) t₁ (inj₁ y₁)
          → OpPath (fmapT f (Once.IR.Semantics.Trace.resT r)) t₂ (inj₁ y₂)
          → y₁ ≡ y₂ × t₁ ≡ [] × t₂ ≡ []
  res-det f (returns x) p-ret p-ret = refl , refl , refl
  res-det f stopped () _

-- ★ a pure contract's paths giving a value: the same value, no event
op-det : ∀ {A B X} (si : SigOpInfo A B) (z : SigOpSem A B) (f : _ → X) a {t₁ t₂ y₁ y₂}
       → pureShape (effect-of z) ≡ true
       → OpPath (fmapT f (sigOpSemT fmt ans si z a)) t₁ (inj₁ y₁)
       → OpPath (fmapT f (sigOpSemT fmt ans si z a)) t₂ (inj₁ y₂)
       → y₁ ≡ y₂ × t₁ ≡ [] × t₂ ≡ []
op-det si (blockV e refl refl) f a pu p-ret p-ret = refl , refl , refl
op-det si (primV p) f a pu p-ret p-ret = refl , refl , refl
op-det {A} {B} si ffiV f a pu p₁ p₂ =
  res-det f (Once.Res.mapRes (Once.IR.Semantics.Boundary.atTarget fmt B) (ans (SigOpInfo.name si) A B a)) p₁ p₂
op-det si (emitsV e) f a () p₁ p₂
op-det si (haltsV e) f a () p₁ p₂
op-det si callsV f a () p₁ p₂

------------------------------------------------------------------------
-- 2. The image's prims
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
  pg-op    : ∀ {E s} → pureSig s ≡ true → PrimG (lop s {E = E})
  pg-lam   : ∀ {g X A B E} {b : Tm Γ One (X ⊗t A) B} {γ : Gd g b} → PrimG (llam {E = E} b γ)
  pg-lamω  : ∀ {g X A B E} {b : Tm Γ X A B} {γ : Gd g b} → PrimG (llamω {E = E} b γ)
  pg-lamωᶜ : ∀ {g X A B E} {b₀ : Tm Γ One (X ⊗t A) B} {γ : Gd g b₀} → PrimG (llamωᶜ {E = E} b₀ γ)
  pg-unf   : ∀ {F S E} → PrimG (lunf {F = F} {S} {E})

-- a prim is no view and no call
private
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
  noView (pg-op _) ()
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
  noCall (pg-op _) ()
  noCall pg-lam ()
  noCall pg-lamω ()
  noCall pg-lamωᶜ ()
  noCall pg-unf ()

------------------------------------------------------------------------
-- 3. A prim's run, its shallow rule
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

------------------------------------------------------------------------
-- 4. Determinism
------------------------------------------------------------------------

private
  move-det : ∀ {Γ E A B} {f : Tm Γ E A B} {v w₁ w₂} → Move f v w₁ → Move f v w₂ → w₁ ≡ w₂
  move-det mv-id    mv-id    = refl
  move-det mv-ρ     mv-ρ     = refl
  move-det mv-ρ⁻    mv-ρ⁻    = refl
  move-det mv-λ     mv-λ     = refl
  move-det mv-λ⁻    mv-λ⁻    = refl
  move-det mv-α     mv-α     = refl
  move-det mv-α⁻    mv-α⁻    = refl
  move-det mv-swap  mv-swap  = refl
  move-det mv-inl   mv-inl   = refl
  move-det mv-inr   mv-inr   = refl
  move-det mv-dist₁ mv-dist₁ = refl
  move-det mv-dist₂ mv-dist₂ = refl
  move-det mv-clo   mv-clo   = refl
  move-det mv-const mv-const = refl

  leaf-det : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n w₁ n₁ t₁ w₂ n₂ t₂}
           → Leaf ds f e v n w₁ n₁ t₁ → Leaf ds f e v n w₂ n₂ t₂ → w₁ ≡ w₂ × n₁ ≡ n₂
  leaf-det lf-dup   lf-dup   = refl , refl
  leaf-det lf-drop  lf-drop  = refl , refl
  leaf-det lf-In    lf-In    = refl , refl
  leaf-det lf-Outμ  lf-Outμ  = refl , refl
  leaf-det lf-copy  lf-copy  = refl , refl
  leaf-det lf-lam   lf-lam   = refl , refl
  leaf-det lf-lamω  lf-lamω  = refl , refl
  leaf-det lf-lamωᶜ lf-lamωᶜ = refl , refl
  leaf-det lf-unf   lf-unf   = refl , refl

  -- a move is no leaf
  move-leaf : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v w n w′ n′ t} → Move f v w → Leaf ds f e v n w′ n′ t → ⊥
  move-leaf mv-id    ()
  move-leaf mv-ρ     ()
  move-leaf mv-ρ⁻    ()
  move-leaf mv-λ     ()
  move-leaf mv-λ⁻    ()
  move-leaf mv-α     ()
  move-leaf mv-α⁻    ()
  move-leaf mv-swap  ()
  move-leaf mv-inl   ()
  move-leaf mv-inr   ()
  move-leaf mv-dist₁ ()
  move-leaf mv-dist₂ ()
  move-leaf mv-clo   ()
  move-leaf mv-const ()

  shallow-det : ∀ {Γ} {ds : Defs Γ} {E A B} {g : Tm Γ E A B} {e v n w₁ n₁ w₂ n₂}
              → PrimG g → Shallow ds g e v n w₁ n₁ → Shallow ds g e v n w₂ n₂ → w₁ ≡ w₂ × n₁ ≡ n₂
  shallow-det p (s-move m₁) (s-move m₂) = move-det m₁ m₂ , refl
  shallow-det p (s-move m₁) (s-leaf l₂) = ⊥-elim (move-leaf m₁ l₂)
  shallow-det p (s-move ()) (s-op _)
  shallow-det p (s-leaf l₁) (s-move m₂) = ⊥-elim (move-leaf m₂ l₁)
  shallow-det p (s-leaf l₁) (s-leaf l₂) = leaf-det l₁ l₂
  shallow-det p (s-leaf ()) (s-op _)
  shallow-det p (s-op _) (s-move ())
  shallow-det p (s-op _) (s-leaf ())
  shallow-det {g = lop s} (pg-op pu) (s-op {x = x} o₁) (s-op o₂) = at (op-det (Sig.info s) _ _ _ pu o₁ o₂)
    where
      at : ∀ {y₁ y₂ t₁ t₂} → y₁ ≡ y₂ × t₁ ≡ [] × t₂ ≡ [] → mvF (scod s) y₁ ≡ mvF (scod s) y₂ × _
      at (refl , _) = refl , refl

-- ★ an image prim's runs giving values: the same value and counter
prim-det : ∀ {Γ} {ds : Defs Γ} {E A B} {g : Tm Γ E A B} {e v n w₁ n₁ t₁ w₂ n₂ t₂}
         → PrimG g → Run ds g e v n (gives w₁ n₁) t₁ → Run ds g e v n (gives w₂ n₂) t₂ → w₁ ≡ w₂ × n₁ ≡ n₂
prim-det p r₁ r₂ = shallow-det p (shallow p r₁) (shallow p r₂)

------------------------------------------------------------------------
-- 5. A pure SigOp does not halt where it gives
------------------------------------------------------------------------

private
  res-halt : ∀ {X Y : Set} (f : X → Y) (r : Res X) {t₁ t₂ y}
           → OpPath (fmapT f (Once.IR.Semantics.Trace.resT r)) t₁ (inj₁ y)
           → OpPath (fmapT f (Once.IR.Semantics.Trace.resT r)) t₂ (inj₂ halted) → ⊥
  res-halt f (returns x) p-ret ()
  res-halt f stopped () _

op-halt : ∀ {A B X} (si : SigOpInfo A B) (z : SigOpSem A B) (f : _ → X) a {t₁ t₂ y}
        → pureShape (effect-of z) ≡ true
        → OpPath (fmapT f (sigOpSemT fmt ans si z a)) t₁ (inj₁ y)
        → OpPath (fmapT f (sigOpSemT fmt ans si z a)) t₂ (inj₂ halted) → ⊥
op-halt si (blockV e refl refl) f a pu p-ret ()
op-halt si (primV p) f a pu p-ret ()
op-halt {A} {B} si ffiV f a pu p₁ p₂ =
  res-halt f (Once.Res.mapRes (Once.IR.Semantics.Boundary.atTarget fmt B) (ans (SigOpInfo.name si) A B a)) p₁ p₂
op-halt si (emitsV e) f a () p₁ p₂
op-halt si (haltsV e) f a () p₁ p₂
op-halt si callsV f a () p₁ p₂

-- ★ a pure SigOp's run giving a value: no contract path of it halts
prim-halt : ∀ {Γ} {ds : Defs Γ} {E s} {e : MV E} {x : MV ⌜ sdom s ⌝} {w n n′ t t′}
          → PrimG (lop s {E = E}) → Run ds (lop s) e x n (gives w n′) t
          → OpPath (opF s (toF (sdom s) (er x))) t′ (inj₂ halted) → ⊥
prim-halt {E = E} {s = s} {e = e} {x = x} {n = n} p@(pg-op pu) r q = at (shallow p r)
  where
    at : ∀ {w n′} → Shallow _ (lop s) e x n w n′ → ⊥
    at (s-move ())
    at (s-leaf ())
    at (s-op o) = op-halt (Sig.info s) _ _ _ pu o q
