-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum — plan 0.159, the other tree walks W6: ★ A COVERED TREE SUM'S FACTS,
-- DECIDED (`Arm.ListMap.Cover.CovM`'s form). The reader's sum (`CoreOpt.Recognise.Tree.sumOf`: each child once, the
-- rest the node's own) at the walk reader's normal forms (`nilS`, `nodeT`), the cell's kids (`treeOf`) the layer's
-- (`kidsOf`, first `p`, waiting `qs`), each field one word, and the terms' code (`TreeSumCode.terms`, no block's index
-- in it). Then the walk reader reads the sum (`tf-sum`) and the key's walk is `sumF` at the block's index (`loop-sum`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_; _<ᵇ_)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_; length; filterᵇ)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Maybe using (_<∣>_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Integer using (+_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Relation.Nullary.Decidable.Core
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.TreeWalk.CoverSum (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; Idf; Kb; _⊕f_; _⊗f_; Sig)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; tsum; treeFold?; sumOf; layIn; kidsOf; flatL; layerOf; addends; isKid)
import Once.LinCore.CoreOpt.Recognise.Tree
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-inl; sv-inr; sv-var)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; vlit; _⨾_)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf; cellW; muLay; st)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.CCC.Label using (e-fn)
open import Data.List.Membership.Propositional using (_∈_)

-- a flat layer is `flatL`'s
flat-flatL : ∀ {G} → Flat G → flatL G ≡ true
flat-flatL f-id           = refl
flat-flatL f-one          = refl
flat-flatL f-b            = refl
flat-flatL (f-pair fa fb) = cong₂ _∧_ (flat-flatL fa) (flat-flatL fb)

-- ★ where the reader's sum reads the normal forms, the walk reader reads it
tf-sum : ∀ {Γ E G} {ds : Defs Γ} {alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)} (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true)
           {z c : SV} {t : TreeFold}
       → normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z → normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c
       → sumOf (kidsOf G 0) (proj₂ (layIn G 0)) z c ≡ just t
       → treeFold? ds (Kone ⊕f G) alg ≡ just t
tf-sum {E = E} {G} {ds} {alg} fG kids {z} {c} {t} nilS nodeT se =
  trans (cong (λ b → (if b then just G else nothing) >>= λ G′ → READ G′) (cong₂ _∧_ (flat-flatL fG) kids))
   (trans (cong (λ m → m >>= λ z′ → normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) >>= λ c′ → WALK z′ c′) nilS)
    (trans (cong (λ m → m >>= λ c′ → WALK z c′) nodeT)
           (cong (λ m → m <∣> Once.LinCore.CoreOpt.Recognise.Tree.Height.hgtOf fmt (kidsOf G 0) z c) se)))
  where
    WALK : SV → SV → Maybe TreeFold
    WALK z′ c′ = sumOf (kidsOf G 0) (proj₂ (layIn G 0)) z′ c′ <∣> Once.LinCore.CoreOpt.Recognise.Tree.Height.hgtOf fmt (kidsOf G 0) z′ c′
    READ : LF → Maybe TreeFold
    READ G′ = normal ds alg (envOf E) (sv-inl sv-unit) >>= λ z′ → normal ds alg (envOf E) (sv-inr (proj₁ (layIn G′ 0))) >>= λ c′ →
              sumOf (kidsOf G′ 0) (proj₂ (layIn G′ 0)) z′ c′ <∣> Once.LinCore.CoreOpt.Recognise.Tree.Height.hgtOf fmt (kidsOf G′ 0) z′ c′

-- ★ the fields a list of variables reads, in order
kidIdx : List SV → Maybe (List ℕ)
kidIdx []               = just []
kidIdx (sv-var i ∷ xs)  = map (i ∷_) (kidIdx xs)
{-# CATCHALL #-}
kidIdx (x ∷ xs)         = nothing

-- the node's addends that are children
kidAdds : List ℕ → SV → List SV
kidAdds ks c = filterᵇ (isKid ks) (addends c)

-- the cell's width of a tree of layer `G`
wCT : LF → ℕ
wCT G = cellW (muLay (Kone ⊕f G)) (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))))

module CS (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (module TreeSumCode; module TreeNames; mkFun; treeFoldLoop; asIs)

  -- ★ the walk function of a tree sum at block `j`: the terms' code `tc`, its first free name `fr′`
  sumF : Bool → ℕ → ℕ → ℕ → List ℕ → Sig → ℕ → List ℕ → VCode ℕ → ℕ → VFun ℕ
  sumF own x wC p qs s j ps tc fr′ =
    mkFun (e-fn (nameOf j)) ps (vlit {b = int} (TreeNames.acc x) (+ zero) ⨾ TreeSumCode.D.entryC own x wC p qs s ,
                                st fr′ (TreeSumCode.D.blocks own x wC p qs s asIs tc))

  -- ★ THE CODE'S FACTS OF A TREE SUM: owned (`own`) or lent, its node's words from `x` on
  record CovT {Γ′} (ds′ : Defs Γ′) {E G} (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)) (own : Bool) : Set where
    field
      fG     : Flat G
      kids   : (1 <ᵇ length (kidsOf G 0)) ≡ true
      z c    : SV
      nilS   : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z
      nodeT  : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c
      s      : Sig
      es     : List SV
      sumE   : sumOf (kidsOf G 0) (proj₂ (layIn G 0)) z c ≡ just (tsum s es)
      p      : ℕ
      qs     : List ℕ
      tO     : treeOf (Kone ⊕f G) ≡ just (p , qs)
      kE     : p ∷ qs ≡ kidsOf G 0
      wE     : (proj₂ (layIn G 0) ≡ᵇ wCT G) ≡ true
      tc     : VCode ℕ
      fr′    : ℕ
      kidV   : kidIdx (kidAdds (kidsOf G 0) c) ≡ just (kidsOf G 0)
      tcE    : TreeSumCode.terms own (wsz E) (wCT G) p qs s es (TreeNames.flds (wsz E) + wCT G) (λ _ → TreeSumCode.D.nextC own (wsz E) (wCT G) p qs s)
               ≡ just (tc , fr′)

  -- ★★ the key's walk is the tree sum's function, at the block's index
  loop-sum : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)} {own} (C : CovT ds′ alg own) j ps
           → treeFoldLoop own j (wsz E) ps (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg)
             ≡ just (sumF own (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) j ps (CovT.tc C) (CovT.fr′ C))
  loop-sum {ds′ = ds′} {E} {G} {alg} {own} C j ps =
    trans (cong (λ m → Lowering.treeWalk U ncty own j (wsz E) ps (wCT G) (treeOf (Kone ⊕f G)) (Lowering.wordsEach U ncty (Kone ⊕f G) m))
                (tf-sum {E = E} {G} {ds′} {alg} fG kids nilS nodeT sumE))
     (trans (cong (λ b → Lowering.treeWalk U ncty own j (wsz E) ps (wCT G) (treeOf (Kone ⊕f G)) (if b then just (tsum s es) else nothing)) wE)
      (trans (cong (λ t → Lowering.treeWalk U ncty own j (wsz E) ps (wCT G) t (just (tsum s es))) tO)
             (cong (map (λ q → mkFun (e-fn (nameOf j)) ps (vlit {b = int} (TreeNames.acc (wsz E)) (+ zero) ⨾ TreeSumCode.D.entryC own (wsz E) (wCT G) p qs s ,
                                                            st (proj₂ q) (TreeSumCode.D.blocks own (wsz E) (wCT G) p qs s asIs (proj₁ q))))) tcE)))
    where open CovT C

  private
    got : ∀ {A : Set} (m : Maybe A) → Maybe (Σ A λ x → m ≡ just x)
    got (just x) = just (x , refl)
    got nothing  = nothing

    sumV : (m : Maybe TreeFold) → Maybe (Σ Sig λ s → Σ (List SV) λ es → m ≡ just (tsum s es))
    sumV (just (tsum s es)) = just (s , es , refl)
    {-# CATCHALL #-}
    sumV m                  = nothing

    isT : (b : Bool) → Maybe (b ≡ true)
    isT true  = just refl
    isT false = nothing

    eqL : (a b : List ℕ) → Maybe (a ≡ b)
    eqL a b = dec (Data.List.Properties.≡-dec Data.Nat._≟_ a b)
      where
        dec : Relation.Nullary.Decidable.Core.Dec (a ≡ b) → Maybe (a ≡ b)
        dec (yes e) = just e
        dec (no _)  = nothing

  -- ★ the facts, decided (the layer's flatness and kids the recursion reader's)
  covT? : ∀ {Γ′} (ds′ : Defs Γ′) {E G} (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)) (own : Bool)
        → Flat G → (1 <ᵇ length (kidsOf G 0)) ≡ true → Maybe (CovT ds′ alg own)
  covT? ds′ {E} {G} alg own fG kids =
    got (normal ds′ alg (envOf E) (sv-inl sv-unit)) >>= λ Z →
    got (normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0)))) >>= λ Cn →
    sumV (sumOf (kidsOf G 0) (proj₂ (layIn G 0)) (proj₁ Z) (proj₁ Cn)) >>= λ S →
    got (kidIdx (kidAdds (kidsOf G 0) (proj₁ Cn))) >>= λ KI →
    eqL (proj₁ KI) (kidsOf G 0) >>= λ KE →
    got (treeOf (Kone ⊕f G)) >>= λ T →
    eqL (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T)) (kidsOf G 0) >>= λ K →
    isT (proj₂ (layIn G 0) ≡ᵇ wCT G) >>= λ Wd →
    got (TreeSumCode.terms own (wsz E) (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ S) (proj₁ (proj₂ S))
           (TreeNames.flds (wsz E) + wCT G) (λ _ → TreeSumCode.D.nextC own (wsz E) (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ S))) >>= λ TC →
    just (record { fG = fG ; kids = kids ; z = proj₁ Z ; c = proj₁ Cn ; nilS = proj₂ Z ; nodeT = proj₂ Cn
                 ; s = proj₁ S ; es = proj₁ (proj₂ S) ; sumE = proj₂ (proj₂ S)
                 ; p = proj₁ (proj₁ T) ; qs = proj₂ (proj₁ T) ; tO = proj₂ T ; kE = K ; wE = Wd
                 ; kidV = trans (proj₂ KI) (cong just KE) ; tc = proj₁ (proj₁ TC) ; fr′ = proj₂ (proj₁ TC) ; tcE = proj₂ TC })
