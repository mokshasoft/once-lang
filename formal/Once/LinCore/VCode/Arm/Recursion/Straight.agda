-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Straight — plan 0.159, the other tree walks, height B, H4: ★ A STRAIGHT
-- EXPRESSION HAS A VALUE. A pick's node normal form is `sv-cond c a b` (`Recognise.Recursion.pickParts`: each part
-- straight — symbols, literals, pairs, pure ops); its meaning gives a derivation of the test and the TAKEN side only
-- (`m-condˡ`, `m-condʳ`), but the node's cuts (`Cut.CX.cutsX-mt`, the split, child 0's cuts) ask one of each of
-- a, b and c. The untaken side has one too: its type inferred on the code (`infer`: the symbols at their static bases,
-- a pure op at its domain), its value made over symbols defined at their bases (`straight-mt`: a pure op is total,
-- `NormaliseSound.op-ret`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int; float; ⟦_⟧b; FTy; funit; fvoid; fw; _f*_; _f+_)

module Once.LinCore.VCode.Arm.Recursion.Straight (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Once.LinCore.Core.Syntax fmt using (⌜_⌝; Sig; sdom; scod; lit)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; sv-lit; sv-pair; sv-op; pureSig)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; mvF)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-var; m-lit; m-pair; m-op; op-ret)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.Recursion.Decide using (∧-l; ∧-r)

-- (flat types compared)
eqB : Base → Base → Bool
eqB int   int   = true
eqB float float = true
{-# CATCHALL #-}
eqB _     _     = false

eqF : FTy Base → FTy Base → Bool
eqF funit    funit    = true
eqF fvoid    fvoid    = true
eqF (fw a)   (fw b)   = eqB a b
eqF (a f* b) (c f* d) = eqF a c ∧ eqF b d
eqF (a f+ b) (c f+ d) = eqF a c ∧ eqF b d
{-# CATCHALL #-}
eqF _        _        = false

eqB-ok : ∀ a b → eqB a b ≡ true → a ≡ b
eqB-ok int   int   q = refl
eqB-ok float float q = refl
eqB-ok int   float ()
eqB-ok float int   ()

eqF-ok : ∀ a b → eqF a b ≡ true → a ≡ b
eqF-ok funit    funit    q = refl
eqF-ok fvoid    fvoid    q = refl
eqF-ok (fw a)   (fw b)   q = cong fw (eqB-ok a b q)
eqF-ok (a f* b) (c f* d) q = cong₂ _f*_ (eqF-ok a c (∧-l (eqF a c) q)) (eqF-ok b d (∧-r (eqF a c) q))
eqF-ok (a f+ b) (c f+ d) q = cong₂ _f+_ (eqF-ok a c (∧-l (eqF a c) q)) (eqF-ok b d (∧-r (eqF a c) q))
eqF-ok funit    fvoid    ()
eqF-ok funit    (fw _)   ()
eqF-ok funit    (_ f* _) ()
eqF-ok funit    (_ f+ _) ()
eqF-ok fvoid    funit    ()
eqF-ok fvoid    (fw _)   ()
eqF-ok fvoid    (_ f* _) ()
eqF-ok fvoid    (_ f+ _) ()
eqF-ok (fw _)   funit    ()
eqF-ok (fw _)   fvoid    ()
eqF-ok (fw _)   (_ f* _) ()
eqF-ok (fw _)   (_ f+ _) ()
eqF-ok (_ f* _) funit    ()
eqF-ok (_ f* _) fvoid    ()
eqF-ok (_ f* _) (fw _)   ()
eqF-ok (_ f* _) (_ f+ _) ()
eqF-ok (_ f+ _) funit    ()
eqF-ok (_ f+ _) fvoid    ()
eqF-ok (_ f+ _) (fw _)   ()
eqF-ok (_ f+ _) (_ f* _) ()

-- ★ a straight expression's type, its symbols at their static bases `τ` (decided on the code)
inferP : Maybe (FTy Base) → Maybe (FTy Base) → Maybe (FTy Base)
inferP (just A) (just B) = just (A f* B)
{-# CATCHALL #-}
inferP _        _        = nothing

inferO : Sig → Maybe (FTy Base) → Maybe (FTy Base)
inferO s (just A) = if pureSig s ∧ eqF A (sdom s) then just (scod s) else nothing
inferO s nothing  = nothing

infer : (ℕ → Maybe Base) → SV → Maybe (FTy Base)
infer τ (sv-var k)        = Data.Maybe.Base.map fw (τ k)
infer τ (sv-lit {b} z)    = just (fw b)
infer τ (sv-pair a b)     = inferP (infer τ a) (infer τ b)
infer τ (sv-op s a)       = inferO s (infer τ a)
{-# CATCHALL #-}
infer τ _                 = nothing

-- the symbols `τ` types are held, each at its base
Def : Syms → (ℕ → Maybe Base) → Set
Def ss τ = ∀ k b → τ k ≡ just b → Σ ⟦ b ⟧b λ h → (k , (b , h)) ∈ ss

-- ★★ a typed straight expression has a value, over symbols defined at their bases
straight-mt : ∀ ss τ → Def ss τ → ∀ e A → infer τ e ≡ just A → Σ (MV ⌜ A ⌝) (Mt (σS ss) e ⌜ A ⌝)
straight-mt ss τ D (sv-var k) A q = byV (τ k) refl q
  where
    byV : ∀ m → τ k ≡ m → Data.Maybe.Base.map fw m ≡ just A → Σ (MV ⌜ A ⌝) (Mt (σS ss) (sv-var k) ⌜ A ⌝)
    byV (just b) eq refl = mbase (proj₁ (D k b eq)) , m-var (0 , (b , proj₁ (D k b eq)) , proj₂ (D k b eq) , refl)
    byV nothing  eq ()
straight-mt ss τ D (sv-lit z) A refl = mbase (lit z) , m-lit
straight-mt ss τ D (sv-pair a b) A q = byP (infer τ a) (infer τ b) refl refl q
  where
    byP : ∀ ma mb → infer τ a ≡ ma → infer τ b ≡ mb → inferP ma mb ≡ just A → Σ (MV ⌜ A ⌝) (Mt (σS ss) (sv-pair a b) ⌜ A ⌝)
    byP (just A₁) (just B₁) ea eb refl =
      mpair (proj₁ (straight-mt ss τ D a A₁ ea)) (proj₁ (straight-mt ss τ D b B₁ eb))
      , m-pair (proj₂ (straight-mt ss τ D a A₁ ea)) (proj₂ (straight-mt ss τ D b B₁ eb))
    byP (just A₁) nothing  ea eb ()
    byP nothing   _        ea eb ()
straight-mt ss τ D (sv-op s a) A q = byO (infer τ a) refl q
  where
    toDom : ∀ {A′} → A′ ≡ sdom s → Σ (MV ⌜ A′ ⌝) (Mt (σS ss) a ⌜ A′ ⌝) → Σ (MV ⌜ sdom s ⌝) (Mt (σS ss) a ⌜ sdom s ⌝)
    toDom refl r = r

    byB : ∀ A′ → infer τ a ≡ just A′ → ∀ t → pureSig s ∧ eqF A′ (sdom s) ≡ t → (if t then just (scod s) else nothing) ≡ just A
        → Σ (MV ⌜ A ⌝) (Mt (σS ss) (sv-op s a) ⌜ A ⌝)
    byB A′ ea true  et refl =
      let r = toDom (eqF-ok A′ (sdom s) (∧-r (pureSig s) et)) (straight-mt ss τ D a A′ ea)
          y = op-ret s _ (∧-l (pureSig s) et)
      in mvF (scod s) (proj₁ y) , m-op refl (proj₂ r) (proj₂ y) refl
    byB A′ ea false et ()

    byO : ∀ ma → infer τ a ≡ ma → inferO s ma ≡ just A → Σ (MV ⌜ A ⌝) (Mt (σS ss) (sv-op s a) ⌜ A ⌝)
    byO (just A′) ea q′ = byB A′ ea (pureSig s ∧ eqF A′ (sdom s)) refl q′
    byO nothing   ea ()
