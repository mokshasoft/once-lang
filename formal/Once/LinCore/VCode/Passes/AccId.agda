-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.AccId — plan 0.159 route 1: the accumulation and the loops taken are the identity where no
-- pass acts (over ANY program: `Passes.Compiled.compiled-vp-eq` instantiates it, `Passes.Compiled.noPass?` decides it).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.List.Base using (List; []; _∷_; map; _++_)
import Data.List.Properties
import Data.Maybe
open import Data.List.Relation.Unary.All using (All; []; _∷_; all?)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; _×-dec_)
open import Data.Nat.Base using (ℕ)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw; ldConst)

module Once.LinCore.VCode.Passes.AccId (FS : FrameSemantics) where

open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Accumulate

-- ★ pickLoops is the identity where no block has a loop form
module _ (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.EmitAt (fs-numerics FS) ldConst k ro (λ _ → k) using (pickLoops)

  NoForms : List (List (VFun ℕ)) → Set
  NoForms = All (_≡ [])

  noForms? : ∀ gs → Dec (NoForms gs)
  noForms? = all? nil?
    where
      nil? : (g : List (VFun ℕ)) → Dec (g ≡ [])
      nil? []      = yes refl
      nil? (_ ∷ _) = no (λ ())

  pick-id : ∀ fs gs → NoForms gs → pickLoops fs gs ≡ fs
  pick-id []       gs         n          = refl
  pick-id (f ∷ fs) []         n          = refl
  pick-id (f ∷ fs) (.[] ∷ gs) (refl ∷ n) = cong (f ∷_) (pick-id fs gs n)

-- the accumulation and the loops taken, over ANY program, forms and entries (D700: the concrete program is never
-- compared by evaluation; `N` instantiates these at it)
module Gen (k : ℕ) (ro : RegOps) {E : Set} (nm : E → CanonicalName × CanonicalName) (fn : E → VFun ℕ) (lp : E → List (VFun ℕ)) where
  open Once.LinCore.VCode.Compile.Emit.EmitAt (fs-numerics FS) ldConst k ro (λ _ → k) using (pickLoops)
  open Once.LinCore.VCode.Compile.Accumulate (fs-numerics FS) bw using (siteF)

  acc-id : ∀ (vp : List (VFun ℕ)) (vl : List (List (VFun ℕ))) (es : List E) → es ≡ [] → NoForms k ro vl
         → pickLoops (map (siteF (map nm es)) vp ++ map fn es) (vl ++ map lp es) ≡ vp
  acc-id vp vl .[] refl nf =
    trans (cong₂ pickLoops (trans (Data.List.Properties.++-identityʳ (map (λ g → g) vp)) (Data.List.Properties.map-id vp))
                           (Data.List.Properties.++-identityʳ vl))
          (pick-id k ro vp vl nf)

  main-id : ∀ (m : VFun ℕ) (es : List E) → es ≡ [] → siteF (map nm es) m ≡ m
  main-id m .[] refl = refl

