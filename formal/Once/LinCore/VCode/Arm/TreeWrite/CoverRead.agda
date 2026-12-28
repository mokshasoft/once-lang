-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead — plan 0.159, the other tree walks, map B38: ★ WHAT A TREE MAP'S COVER
-- READS OF ITS NODE (`CR.CovR`): the reader's normal forms, the node read as `tnode nothing fs`, each child at its own
-- field, without the code of its words. The owned map's cover (`Cover.CN.CovN`, the in-place words) and the lent map's
-- (`CoverB.CNB.CovNB`, the copy's) both give it (`ofN`, `ofNB`); what the core's run means at a node (`MapMeaning`,
-- `MapCellFacts`, `MapNode`, `MapAgree`) is read from it, so the owned and the lent map share it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≡ᵇ_; _<ᵇ_)
open import Data.List using (List; []; _∷_; length; filterᵇ)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (isPerm)
open import Data.Bool.ListAction using (all)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.CoverRead (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; μt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (tnode; layIn; kidsOf; sameL; module Node; isNil; isVar; fieldsOf)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-inl; sv-inr; sv-in)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.Cover fmt ans bw using (module CN)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB fmt ans bw using (module CNB)
open import Once.LinCore.VCode.Syntax fmt using (VIns)
open import Data.List.Membership.Propositional using (_∈_)

module CR (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (module TreeWrite; module TreeNames)

  -- ★ the node a tree map's cover reads: `CN.CovN`'s fields but the words' code
  record CovR (G : LF) (x : ℕ) : Set where
    field
      fG     : Flat G
      kids   : (1 <ᵇ length (kidsOf G 0)) ≡ true
      z c    : SV
      sl     : sameL G G ≡ true
      fs     : List SV
      nodeE  : Node.nodeOf G (proj₂ (layIn G 0)) z c ≡ just (tnode nothing fs)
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
      isP    : isPerm (Data.List.map (TreeWrite.src x (wCT G) p qs fs) (p ∷ qs)) (p ∷ qs) ≡ true
      kidV   : all (λ i → isVar (TreeWrite.src x (wCT G) p qs fs i) (Lowering.fieldAt U ncty fs i)) (p ∷ qs) ≡ true

  -- ★ the owned map's cover reads it
  ofN : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} → CN.CovN U ncty ds′ G alg x → CovR G x
  ofN C = record
    { fG = CN.CovN.fG C ; kids = CN.CovN.kids C ; z = CN.CovN.z C ; c = CN.CovN.c C
    ; sl = CN.CovN.sl C ; fs = CN.CovN.fs C ; nodeE = CN.CovN.nodeE C ; nz = CN.CovN.nz C ; ok = CN.CovN.ok C ; y = CN.CovN.y C
    ; cE = CN.CovN.cE C ; fsE = CN.CovN.fsE C ; p = CN.CovN.p C ; qs = CN.CovN.qs C ; tO = CN.CovN.tO C ; kE = CN.CovN.kE C
    ; wE = CN.CovN.wE C ; isP = CN.CovN.isP C ; kidV = CN.CovN.kidV C }

  -- ★ the lent map's cover reads it
  ofNB : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} → CNB.CovNB U ncty ds′ G alg x → CovR G x
  ofNB C = record
    { fG = CNB.CovNB.fG C ; kids = CNB.CovNB.kids C ; z = CNB.CovNB.z C ; c = CNB.CovNB.c C
    ; sl = CNB.CovNB.sl C ; fs = CNB.CovNB.fs C ; nodeE = CNB.CovNB.nodeE C ; nz = CNB.CovNB.nz C
    ; ok = CNB.CovNB.ok C ; y = CNB.CovNB.y C ; cE = CNB.CovNB.cE C ; fsE = CNB.CovNB.fsE C ; p = CNB.CovNB.p C ; qs = CNB.CovNB.qs C
    ; tO = CNB.CovNB.tO C ; kE = CNB.CovNB.kE C ; wE = CNB.CovNB.wE C ; isP = CNB.CovNB.isP C ; kidV = CNB.CovNB.kidV C }

  -- ★ (the other tree walks, drop D2) a lent copy's code: the copy's words' code at the cover's fields
  record CopyCode {G : LF} {x : ℕ} (C : CovR G x) : Set where
    field
      is     : List (VIns ℕ)
      fr     : ℕ
      cpE    : TreeWrite.intoCopy x (wCT G) (CovR.p C) (CovR.qs C) (CovR.fs C) []
                 (TreeWrite.words x (wCT G) (CovR.p C) (CovR.qs C) (CovR.fs C)) (TreeNames.flds x + wCT G) ≡ just (is , fr)

  -- ★ a lent copy's cover: its node's read and its code (the lent map's, `ofNBc`; a tree's copy, at the identity fields)
  record CovCp (G : LF) (x : ℕ) : Set where
    field
      rd     : CovR G x
      cc     : CopyCode rd

  ofNBc : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} → CNB.CovNB U ncty ds′ G alg x → CovCp G x
  ofNBc C = record { rd = ofNB C ; cc = record { is = CNB.CovNB.is C ; fr = CNB.CovNB.fr C ; cpE = CNB.CovNB.cpE C } }
