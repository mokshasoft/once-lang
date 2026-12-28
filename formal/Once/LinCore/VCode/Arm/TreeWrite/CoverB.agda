-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB — plan 0.159, the other tree walks, map B24: ★ THE LENT TREE MAP'S COVER.
-- `Cover.CN.CovN`'s reading of the node (the reader's normal forms, the node read as `tnode nothing fs`, a map: each
-- child at its own field) with the lent copy's words (`Lowering.TreeWrite.intoCopy`) for the owned map's in-place ones;
-- the key's lent walk is then the copy's function (`loop-mapB`, `TreeWrite.copyFun`) and its block that function
-- (`block-mapB`, `Lowering.lentArmOr`'s `general` case), as `TreeWalk.CoverSum.CS.block-walkB` for the lent sum.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≡ᵇ_; _<ᵇ_)
open import Data.List using (List; []; _∷_; _++_; length; upTo)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (isPerm)
open import Data.Bool.ListAction using (all)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map; is-just; is-nothing)
import Data.List.Properties
open import Relation.Nullary.Decidable.Core using (yes; no)
import Relation.Nullary.Decidable.Core
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.SourcePath using (SrcPath)

module Once.LinCore.VCode.Arm.TreeWrite.CoverB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; tnode; treeFold?; layIn; kidsOf; sameL; module Node; isNil; isVar; fieldsOf)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-inl; sv-inr; sv-in)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf; walkOn; genOf; verdictOf; recGate)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (general; forward-monoid; store-map)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.LinCore.Image.Machine fmt bw using (kbfold; blockᴵ)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.Cover fmt ans bw using (tf-node; node-at)
open import Data.List.Membership.Propositional using (_∈_)

module CNB (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (module TreeWrite; module TreeNames; treeFoldLoop; blockFun; lentArmOr; recWrap; recForm-off; listOr; lowBlock;
                              lentWalkArm?; lentListArm?; named)
  open In U using (CIn)

  -- ★ the lent map's facts: `Cover.CN.CovN`'s, its fields' code the copy's
  record CovNB {Γ′} (ds′ : Defs Γ′) {E X} (G : LF) (alg : Tm Γ′ E X (μt (Kone ⊕f G))) (x : ℕ) : Set where
    field
      fG     : Flat G
      kids   : (1 <ᵇ length (kidsOf G 0)) ≡ true
      z c    : SV
      nilS   : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z
      nodeT  : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c
      sl     : sameL G G ≡ true
      fs     : List SV
      nodeE  : Node.nodeOf G (proj₂ (layIn G 0)) z c ≡ just (tnode nothing fs)
      nz     : isNil z ≡ true
      ok     : (Node.placed G (proj₂ (layIn G 0)) 0 fs ∧ all (λ k → length (Data.List.filterᵇ (isVar k) fs) ≡ᵇ 1) (kidsOf G 0)) ≡ true
      y      : SV
      cE     : c ≡ sv-in (sv-inr y)
      fsE    : fieldsOf G y ≡ just fs
      p      : ℕ
      qs     : List ℕ
      tO     : treeOf (Kone ⊕f G) ≡ just (p , qs)
      kE     : p ∷ qs ≡ kidsOf G 0
      wE     : (proj₂ (layIn G 0) ≡ᵇ wCT G) ≡ true
      isP    : isPerm (Data.List.map (TreeWrite.src x (wCT G) p qs fs) (p ∷ qs)) (p ∷ qs) ≡ true
      kidV   : all (λ i → isVar (TreeWrite.src x (wCT G) p qs fs i) (Lowering.fieldAt U ncty fs i)) (p ∷ qs) ≡ true
      is     : List (VIns ℕ)
      fr     : ℕ
      cpE    : TreeWrite.intoCopy x (wCT G) p qs fs [] (TreeWrite.words x (wCT G) p qs fs) (TreeNames.flds x + wCT G) ≡ just (is , fr)

  -- ★★ the key's lent walk is the copy's function, at the block's index
  loop-mapB : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} (C : CovNB ds′ G alg x) j ps
            → treeFoldLoop false j x ps (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg)
              ≡ just (TreeWrite.copyFun x (wCT G) (CovNB.p C) (CovNB.qs C) (CovNB.fs C) j ps (CovNB.is C , CovNB.fr C))
  loop-mapB {ds′ = ds′} {E} {X} {G} {alg} {x} C j ps =
    trans (cong (λ m → Lowering.treeWalk U ncty false j x ps (wCT G) (treeOf (Kone ⊕f G)) (Lowering.wordsEach U ncty (Kone ⊕f G) m))
                (tf-node {E = E} {X} {G} {ds′} {alg} fG kids nilS nodeT sl nodeE))
     (trans (cong (λ b → Lowering.treeWalk U ncty false j x ps (wCT G) (treeOf (Kone ⊕f G)) (if b then just (tnode nothing fs) else nothing)) wE)
      (trans (cong (λ t → Lowering.treeWalk U ncty false j x ps (wCT G) t (just (tnode nothing fs))) tO)
             (cong (map (TreeWrite.copyFun x (wCT G) p qs fs j ps)) cpE)))
    where open CovNB C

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

    inR : (c : SV) → Maybe (Σ SV λ y → c ≡ sv-in (sv-inr y))
    inR (sv-in (sv-inr y)) = just (y , refl)
    {-# CATCHALL #-}
    inR c = nothing

    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  _ = refl
    ∧-l false ()

  -- ★ the facts, decided (the layer's flatness and kids the caller's)
  covNB? : ∀ {Γ′} (ds′ : Defs Γ′) {E X} (G : LF) (alg : Tm Γ′ E X (μt (Kone ⊕f G))) (x : ℕ)
         → Flat G → (1 <ᵇ length (kidsOf G 0)) ≡ true → Maybe (CovNB ds′ G alg x)
  covNB? ds′ {E} G alg x fG kids =
    got (normal ds′ alg (envOf E) (sv-inl sv-unit)) >>= λ Z →
    got (normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0)))) >>= λ Cn →
    isT (sameL G G) >>= λ SL →
    inR (proj₁ Cn) >>= λ Y →
    got (fieldsOf G (proj₁ Y)) >>= λ N →
    isT (isNil (proj₁ Z)) >>= λ NZ →
    isT (Node.placed G (proj₂ (layIn G 0)) 0 (proj₁ N) ∧ all (λ k → length (Data.List.filterᵇ (isVar k) (proj₁ N)) ≡ᵇ 1) (kidsOf G 0)) >>= λ OK →
    got (treeOf (Kone ⊕f G)) >>= λ T →
    eqL (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T)) (kidsOf G 0) >>= λ K →
    isT (proj₂ (layIn G 0) ≡ᵇ wCT G) >>= λ Wd →
    isT (isPerm (Data.List.map (TreeWrite.src x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N)) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) >>= λ IPl →
    isT (all (λ i → isVar (TreeWrite.src x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N) i) (Lowering.fieldAt U ncty (proj₁ N) i)) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) >>= λ KV →
    got (TreeWrite.intoCopy x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N) [] (TreeWrite.words x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N)) (TreeNames.flds x + wCT G)) >>= λ IP →
    just (record { fG = fG ; kids = kids ; z = proj₁ Z ; c = proj₁ Cn ; nilS = proj₂ Z ; nodeT = proj₂ Cn ; sl = SL
                 ; fs = proj₁ N ; nodeE = node-at G (proj₂ (layIn G 0)) NZ (proj₂ Y) (proj₂ N) OK ; nz = NZ ; ok = OK ; y = proj₁ Y ; cE = proj₂ Y ; fsE = proj₂ N ; p = proj₁ (proj₁ T) ; qs = proj₂ (proj₁ T) ; tO = proj₂ T ; kE = K ; wE = Wd ; isP = IPl ; kidV = KV
                 ; is = proj₁ (proj₁ IP) ; fr = proj₂ (proj₁ IP) ; cpE = proj₂ IP })

  -- ★★ a lent walk key's block is its walk's function, where the reader reads its node (`tf`) and the walk is `F′`
  block-lent : ∀ j {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                 (ev : CIn (blockᴵ (kbfold {at = pa} ds′ (Kone ⊕f G) p alg))) {tf : TreeFold} {F′ : VFun ℕ}
             → treeFold? ds′ (Kone ⊕f G) alg ≡ just tf
             → treeFoldLoop false j (wsz E) (wsz E ∷ upTo (wsz E)) (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg) ≡ just F′
             → named j F′ ≡ F′
             → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
             → blockFun j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ev ≡ F′
  block-lent j {ds′ = ds′} {E} {G} {pa} {p} {alg} ev {F′ = F′} TF LP NM w = go (verdictOf κ) refl (∧-l (genOf (verdictOf κ)) w)
    where
      κ = kbfold {at = pa} ds′ (Kone ⊕f G) p alg
      ps = wsz E ∷ upTo (wsz E)
      shut : recGate ds′ (Kone ⊕f G) alg ≡ false
      shut = cong (λ t → is-nothing t ∧ (is-nothing (listWrite? ds′ (Kone ⊕f G) alg) ∧ is-just (recursion? ds′ (Kone ⊕f G) alg))) TF
      WA : lentWalkArm? ds′ j (Kone ⊕f G) alg ≡ just F′
      WA = trans (cong (λ b → if b then map (named j) (treeFoldLoop false j (wsz E) ps (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg)) else nothing)
                       (cong is-just TF))
                 (trans (cong (map (named j)) LP) (cong just NM))
      go : ∀ m → verdictOf κ ≡ m → genOf m ≡ true → lentArmOr ds′ j (Kone ⊕f G) {pa = pa} p alg ev (verdictOf κ) ≡ F′
      go (just (general r)) q _ =
        trans (cong (lentArmOr ds′ j (Kone ⊕f G) {pa = pa} p alg ev) q)
              (cong₂ (λ m g → recWrap j m (listOr j g (listOr j (lentListArm? ds′ j (Kone ⊕f G) alg) (lowBlock j κ ev))))
                     (recForm-off false j (wsz E) ps ds′ (Kone ⊕f G) (μt (Kone ⊕f G)) alg shut) WA)
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()

  -- ★★ a covered lent map's block is the copy's function
  block-mapB : ∀ j {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                 (ev : CIn (blockᴵ (kbfold {at = pa} ds′ (Kone ⊕f G) p alg))) (C : CovNB ds′ G alg (wsz E))
             → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
             → blockFun j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ev
               ≡ TreeWrite.copyFun (wsz E) (wCT G) (CovNB.p C) (CovNB.qs C) (CovNB.fs C) j (wsz E ∷ upTo (wsz E)) (CovNB.is C , CovNB.fr C)
  block-mapB j {ds′ = ds′} {E} {G} {pa} {p} {alg} ev C w =
    block-lent j ev (tf-node {E = LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E} {G = G} {ds = ds′} {alg = alg} (CovNB.fG C) (CovNB.kids C) (CovNB.nilS C) (CovNB.nodeT C) (CovNB.sl C) (CovNB.nodeE C))
               (loop-mapB C j (wsz E ∷ upTo (wsz E))) refl w
