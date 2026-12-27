-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Cover — plan 0.159, the other tree walks, map B1: ★ THE CODE'S FACTS OF A TREE
-- WRITTEN NODE BY NODE (`Recognise.Tree.tnode`: map, mirror, prune), as `TreeWalk.CoverSum` for the sum. Here the
-- owned map's (no test kept, `mapOwned`): the reader's normal forms, the node read as `tnode nothing fs`
-- (`Node.nodeOf`), the layer's children and width, the fields' code (`TreeWrite.inPlace`), and the walk's function
-- (`TreeWrite.mapFun`) as the loop the walk lowering gives (`loop-map`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≡ᵇ_; _<ᵇ_)
open import Data.List using (List; []; _∷_; length; filterᵇ)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (isPerm)
open import Data.Bool.ListAction using (all)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
import Data.List.Properties
import Data.Nat
open import Relation.Nullary.Decidable.Core using (yes; no)
import Relation.Nullary.Decidable.Core
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.Cover (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; tnode; treeFold?; layIn; kidsOf; sameL; module Node; isNil; isVar; fieldsOf)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-inl; sv-inr; sv-in)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (flat-flatL; wCT)
open import Data.List.Membership.Propositional using (_∈_)

-- ★ where the reader's node reads the normal forms as a written node, the walk reader reads it
tf-node : ∀ {Γ E X G} {ds : Defs Γ} {alg : Tm Γ E X (μt (Kone ⊕f G))} (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true)
            {z c : SV} {t : TreeFold}
        → normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z → normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c
        → sameL G G ≡ true → Node.nodeOf G (proj₂ (layIn G 0)) z c ≡ just t
        → treeFold? ds (Kone ⊕f G) alg ≡ just t
tf-node {E = E} {G = G} {ds} {alg} fG kids {z} {c} {t} nilS nodeT sl ne =
  trans (cong (λ b → (if b then just G else nothing) >>= λ G′ → READ G′) (cong₂ _∧_ (flat-flatL fG) kids))
   (trans (cong (λ b → if b then AT else nothing) sl)
    (trans (cong (λ m → m >>= λ z′ → normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) >>= λ c′ → Node.nodeOf G (proj₂ (layIn G 0)) z′ c′) nilS)
     (trans (cong (λ m → m >>= λ c′ → Node.nodeOf G (proj₂ (layIn G 0)) z c′) nodeT) ne)))
  where
    AT : Maybe TreeFold
    AT = normal ds alg (envOf E) (sv-inl sv-unit) >>= λ z′ → normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) >>= λ c′ →
         Node.nodeOf G (proj₂ (layIn G 0)) z′ c′
    READ : LF → Maybe TreeFold
    READ G′ = if sameL G′ G
              then (normal ds alg (envOf E) (sv-inl sv-unit) >>= λ z′ → normal ds alg (envOf E) (sv-inr (proj₁ (layIn G′ 0))) >>= λ c′ →
                    Node.nodeOf G′ (proj₂ (layIn G′ 0)) z′ c′)
              else nothing

-- ★ a node built at the layer's right side, its fields placed, each child once: the reader's written node
node-at : ∀ (G : LF) (n : ℕ) {z c y : SV} {fs : List SV} → isNil z ≡ true → c ≡ sv-in (sv-inr y) → fieldsOf G y ≡ just fs
        → (Node.placed G n 0 fs ∧ all (λ k → length (filterᵇ (isVar k) fs) ≡ᵇ 1) (kidsOf G 0)) ≡ true
        → Node.nodeOf G n z c ≡ just (tnode nothing fs)
node-at G n {z} {c} {y} {fs} nz refl fe ok =
  trans (cong (λ b → if b then Node.node G n (sv-in (sv-inr y)) else nothing) nz)
   (trans (cong (λ m → m >>= λ fs′ → if Node.placed G n 0 fs′ ∧ all (λ k → length (filterᵇ (isVar k) fs′) ≡ᵇ 1) (kidsOf G 0)
                                     then just (tnode nothing fs′) else nothing) fe)
          (cong (λ b → if b then just (tnode nothing fs) else nothing) ok))

module CN (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (module TreeWrite; module TreeNames; treeFoldLoop)

  -- ★ the owned map's facts: its fields `fs` (each child at its field, the node's own words elsewhere), its fields'
  -- code `is`, first free name `fr`
  record CovN {Γ′} (ds′ : Defs Γ′) {E X} (G : LF) (alg : Tm Γ′ E X (μt (Kone ⊕f G))) (x : ℕ) : Set where
    field
      fG     : Flat G
      kids   : (1 <ᵇ length (kidsOf G 0)) ≡ true
      z c    : SV
      nilS   : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z
      nodeT  : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c
      sl     : sameL G G ≡ true
      fs     : List SV
      nodeE  : Node.nodeOf G (proj₂ (layIn G 0)) z c ≡ just (tnode nothing fs)
      -- (the reader's checks, kept: the nil a nil, each field placed and each child once)
      nz     : isNil z ≡ true
      ok     : (Node.placed G (proj₂ (layIn G 0)) 0 fs ∧ all (λ k → length (filterᵇ (isVar k) fs) ≡ᵇ 1) (kidsOf G 0)) ≡ true
      y      : SV
      cE     : c ≡ sv-in (sv-inr y)
      fsE    : fieldsOf G y ≡ just fs
      p      : ℕ
      qs     : List ℕ
      tO     : treeOf (Kone ⊕f G) ≡ just (p , qs)
      kE     : p ∷ qs ≡ kidsOf G 0
      wE     : (proj₂ (layIn G 0) ≡ᵇ wCT G) ≡ true
      -- (the children's fields a permutation of them: a map each its own, a mirror two swapped)
      isP    : isPerm (Data.List.map (TreeWrite.src x (wCT G) p qs fs) (p ∷ qs)) (p ∷ qs) ≡ true
      -- (each child's field a variable, of the walked child moved there)
      kidV   : all (λ i → isVar (TreeWrite.src x (wCT G) p qs fs i) (Lowering.fieldAt U ncty fs i)) (p ∷ qs) ≡ true
      is     : List (VIns ℕ)
      fr     : ℕ
      isE    : TreeWrite.inPlace x (wCT G) p qs fs [] (TreeNames.flds x + wCT G) ≡ just (is , fr)

  -- ★★ the key's owned walk is the map's function, at the block's index
  loop-map : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} (C : CovN ds′ G alg x) j ps
           → treeFoldLoop true j x ps (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg)
             ≡ just (TreeWrite.mapFun x (wCT G) (CovN.p C) (CovN.qs C) (CovN.fs C) j ps (CovN.is C , CovN.fr C))
  loop-map {ds′ = ds′} {E} {X} {G} {alg} {x} C j ps =
    trans (cong (λ m → Lowering.treeWalk U ncty true j x ps (wCT G) (treeOf (Kone ⊕f G)) (Lowering.wordsEach U ncty (Kone ⊕f G) m))
                (tf-node {E = E} {X} {G} {ds′} {alg} fG kids nilS nodeT sl nodeE))
     (trans (cong (λ b → Lowering.treeWalk U ncty true j x ps (wCT G) (treeOf (Kone ⊕f G)) (if b then just (tnode nothing fs) else nothing)) wE)
      (trans (cong (λ t → Lowering.treeWalk U ncty true j x ps (wCT G) t (just (tnode nothing fs))) tO)
             (cong (map (TreeWrite.mapFun x (wCT G) p qs fs j ps)) isE)))
    where open CovN C

  private
    got : ∀ {A : Set} (m : Maybe A) → Maybe (Σ A λ y → m ≡ just y)
    got (just y) = just (y , refl)
    got nothing  = nothing

    isT : (b : Bool) → Maybe (b ≡ true)
    isT true  = just refl
    isT false = nothing

    eqL : (a b : List ℕ) → Maybe (a ≡ b)
    eqL a b = dec (Data.List.Properties.≡-dec Data.Nat._≟_ a b)
      where
        dec : Relation.Nullary.Decidable.Core.Dec (a ≡ b) → Maybe (a ≡ b)
        dec (yes e) = just e
        dec (no _)  = nothing

    -- a node built at the layer's right side
    inR : (c : SV) → Maybe (Σ SV λ y → c ≡ sv-in (sv-inr y))
    inR (sv-in (sv-inr y)) = just (y , refl)
    {-# CATCHALL #-}
    inR c = nothing

  -- ★ the facts, decided (the layer's flatness and kids the caller's)
  covN? : ∀ {Γ′} (ds′ : Defs Γ′) {E X} (G : LF) (alg : Tm Γ′ E X (μt (Kone ⊕f G))) (x : ℕ)
        → Flat G → (1 <ᵇ length (kidsOf G 0)) ≡ true → Maybe (CovN ds′ G alg x)
  covN? ds′ {E} G alg x fG kids =
    got (normal ds′ alg (envOf E) (sv-inl sv-unit)) >>= λ Z →
    got (normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0)))) >>= λ Cn →
    isT (sameL G G) >>= λ SL →
    inR (proj₁ Cn) >>= λ Y →
    got (fieldsOf G (proj₁ Y)) >>= λ N →
    isT (isNil (proj₁ Z)) >>= λ NZ →
    isT (Node.placed G (proj₂ (layIn G 0)) 0 (proj₁ N) ∧ all (λ k → length (filterᵇ (isVar k) (proj₁ N)) ≡ᵇ 1) (kidsOf G 0)) >>= λ OK →
    got (treeOf (Kone ⊕f G)) >>= λ T →
    eqL (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T)) (kidsOf G 0) >>= λ K →
    isT (proj₂ (layIn G 0) ≡ᵇ wCT G) >>= λ Wd →
    isT (isPerm (Data.List.map (TreeWrite.src x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N)) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) >>= λ IPl →
    isT (all (λ i → isVar (TreeWrite.src x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N) i) (Lowering.fieldAt U ncty (proj₁ N) i)) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) >>= λ KV →
    got (TreeWrite.inPlace x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N) [] (TreeNames.flds x + wCT G)) >>= λ IP →
    just (record { fG = fG ; kids = kids ; z = proj₁ Z ; c = proj₁ Cn ; nilS = proj₂ Z ; nodeT = proj₂ Cn ; sl = SL
                 ; fs = proj₁ N ; nodeE = node-at G (proj₂ (layIn G 0)) NZ (proj₂ Y) (proj₂ N) OK ; nz = NZ ; ok = OK ; y = proj₁ Y ; cE = proj₂ Y ; fsE = proj₂ N ; p = proj₁ (proj₁ T) ; qs = proj₂ (proj₁ T) ; tO = proj₂ T ; kE = K ; wE = Wd ; isP = IPl ; kidV = KV
                 ; is = proj₁ (proj₁ IP) ; fr = proj₂ (proj₁ IP) ; isE = proj₂ IP })
