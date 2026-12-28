-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyCover — plan 0.159, the other tree walks, drop D2: ★ A TREE'S COPY'S COVER. A
-- tree's copy (`Lowering.treeCopyOr`) is the lent tree map's copy at the identity fields (`treeCopy?`: x = 0, the
-- fields `map sv-var (upTo wC)`): its node read as the identity's (a leaf the nil, a node the layer's own fields,
-- `layIn`), decided (`covCopy?`) as the lent map's cover is (`CoverB.CNB.covNB?`); its block the copy's function
-- (`block-copy`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_; _<ᵇ_)
import Data.Nat
import Relation.Nullary.Decidable.Core
import Data.Bool.ListAction
import Data.List
import Data.Maybe
import Once.LinCore.CoreOpt.Recognise.Tree
import Once.LinCore.VCode.Arm.TreeWrite.Walked
import Once.LinCore.VCode.Arm.TreeWrite.MapStatic
open import Data.List using (List; []; _∷_; length; map; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.CopyCover (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; μt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (tnode; layIn; kidsOf; sameL; module Node; fieldsOf; flatL)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; sv-unit; sv-inl; sv-inr; sv-in)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.Image.Machine fmt bw using (blockᴵ; kcopy)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; flat-of)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.Decide using (got; isT; eqL)

-- two lists of names' words equal
eqVars : (a b : List SV) → Maybe (a ≡ b)
eqVars []             []             = just refl
eqVars (sv-var i ∷ as) (sv-var j ∷ bs) = by (Data.Nat._≟_ i j) (eqVars as bs)
  where
    by : Relation.Nullary.Decidable.Core.Dec (i ≡ j) → Maybe (as ≡ bs) → Maybe (sv-var i ∷ as ≡ sv-var j ∷ bs)
    by (Relation.Nullary.Decidable.Core.yes e) (just e′) = just (cong₂ (λ a b → sv-var a ∷ b) e e′)
    {-# CATCHALL #-}
    by d m = nothing
{-# CATCHALL #-}
eqVars as bs = nothing

module CC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (module TreeWrite; module TreeNames; blockFun; lowBlock; treeCopyOr; named)
  open In U using (CIn)
  open CR U ncty using (CovR; module CovR; CopyCode; module CopyCode; CovCp; module CovCp)

  -- the identity's fields: every word of the cell, in order
  fsI : LF → List SV
  fsI G = map sv-var (upTo (wCT G))

  -- ★ a tree's copy's cover: a lent copy's at the identity fields
  record CovCopy (G : LF) : Set where
    field
      cp     : CovCp G 0
      fs≡    : CovR.fs (CovCp.rd cp) ≡ fsI G
      c≡     : CovR.c (CovCp.rd cp) ≡ sv-in (sv-inr (proj₁ (layIn G 0)))

  private
    -- (a node read at the layer's fields: its fields, the test that places them)
    node-at : ∀ G y (fs : List SV) → fieldsOf G y ≡ just fs
            → (Node.placed G (proj₂ (layIn G 0)) 0 fs ∧ Data.Bool.ListAction.all (λ k → length (Data.List.filterᵇ (Once.LinCore.CoreOpt.Recognise.Tree.isVar fmt k) fs) ≡ᵇ 1) (kidsOf G 0)) ≡ true
            → Node.nodeOf G (proj₂ (layIn G 0)) (sv-in (sv-inl sv-unit)) (sv-in (sv-inr y)) ≡ just (tnode nothing fs)
    node-at G y fs fE ok =
      subst (λ m → (m >>= λ fs′ → if Node.placed G (proj₂ (layIn G 0)) 0 fs′ ∧ Data.Bool.ListAction.all (λ k → length (Data.List.filterᵇ (Once.LinCore.CoreOpt.Recognise.Tree.isVar fmt k) fs′) ≡ᵇ 1) (kidsOf G 0)
                                              then just (tnode nothing fs′) else nothing) ≡ just (tnode nothing fs))
            (sym fE)
            (subst (λ b → (if b then just (tnode nothing fs) else nothing) ≡ just (tnode nothing fs)) (sym ok) refl)

  -- ★ the copy's cover decided, at a tree's fields (the key's `treeOf`)
  covCopy? : ∀ G p qs → treeOf (Kone ⊕f G) ≡ just (p , qs) → Maybe (CovCopy G)
  covCopy? G p qs tO =
    isT (flatL G) >>= λ ef →
    isT (1 <ᵇ length (kidsOf G 0)) >>= λ kids →
    isT (sameL G G) >>= λ sl →
    got (fieldsOf G y) >>= λ F →
    eqVars (proj₁ F) fs >>= λ fe →
    isT (Node.placed G (proj₂ (layIn G 0)) 0 fs ∧ Data.Bool.ListAction.all (λ k → length (Data.List.filterᵇ (Once.LinCore.CoreOpt.Recognise.Tree.isVar fmt k) fs) ≡ᵇ 1) (kidsOf G 0)) >>= λ ok →
    eqL (p ∷ qs) (kidsOf G 0) >>= λ kE →
    isT (proj₂ (layIn G 0) ≡ᵇ wCT G) >>= λ wE →
    isT (Once.LinCore.VCode.Arm.TreeWrite.Walked.isPerm (map (TreeWrite.src 0 (wCT G) p qs fs) (p ∷ qs)) (p ∷ qs)) >>= λ isP →
    isT (Data.Bool.ListAction.all (λ i → Once.LinCore.CoreOpt.Recognise.Tree.isVar fmt (TreeWrite.src 0 (wCT G) p qs fs i) (Lowering.fieldAt U ncty fs i)) (p ∷ qs)) >>= λ kidV →
    got (TreeWrite.intoCopy 0 (wCT G) p qs fs [] (TreeWrite.words 0 (wCT G) p qs fs) (TreeNames.flds 0 + wCT G)) >>= λ IC →
    just (record
      { cp = record
          { rd = record
              { fG = flat-of G ef ; kids = kids ; z = sv-in (sv-inl sv-unit) ; c = sv-in (sv-inr y) ; sl = sl ; fs = fs
              ; nodeE = node-at G y fs (trans (proj₂ F) (cong just fe)) ok ; nz = refl ; ok = ok ; y = y ; cE = refl
              ; fsE = trans (proj₂ F) (cong just fe)
              ; p = p ; qs = qs ; tO = tO ; kE = kE ; wE = wE ; isP = isP ; kidV = kidV }
          ; cc = record { is = proj₁ (proj₁ IC) ; fr = proj₂ (proj₁ IC) ; cpE = proj₂ IC } }
      ; fs≡ = refl ; c≡ = refl })
    where
      y = proj₁ (layIn G 0)
      fs = fsI G

  -- ★ a covered copy's block is the copy's function (`Lowering.blockFun` at `treeCopyOr`)
  block-copy : ∀ j {G} (ev : CIn (blockᴵ (kcopy (μt (Kone ⊕f G))))) (C : CovCopy G)
             → blockFun j (kcopy (μt (Kone ⊕f G))) ev
               ≡ TreeWrite.copyFun 0 (wCT G) (CovR.p (CovCp.rd (CovCopy.cp C))) (CovR.qs (CovCp.rd (CovCopy.cp C))) (CovR.fs (CovCp.rd (CovCopy.cp C)))
                   j (0 ∷ []) (CopyCode.is (CovCp.cc (CovCopy.cp C)) , CopyCode.fr (CovCp.cc (CovCopy.cp C)))
  block-copy j {G} ev C =
    trans (cong (λ m → treeCopyOr j (Kone ⊕f G) m (lowBlock j (kcopy (μt (Kone ⊕f G))) ev)) (CovR.tO R))
      (trans (cong (λ m → Lowering.listOr U ncty j (Data.Maybe.map (named j) (Data.Maybe.map (TreeWrite.copyFun 0 (wCT G) p qs (fsI G) j (0 ∷ [])) m))
                                          (lowBlock j (kcopy (μt (Kone ⊕f G))) ev)) cpI)
             (cong (λ fs → TreeWrite.copyFun 0 (wCT G) p qs fs j (0 ∷ []) (CopyCode.is K , CopyCode.fr K)) (sym (CovCopy.fs≡ C))))
    where
      R = CovCp.rd (CovCopy.cp C)
      K = CovCp.cc (CovCopy.cp C)
      p = CovR.p R
      qs = CovR.qs R
      cpI : TreeWrite.intoCopy 0 (wCT G) p qs (fsI G) [] (TreeWrite.words 0 (wCT G) p qs (fsI G)) (TreeNames.flds 0 + wCT G)
            ≡ just (CopyCode.is K , CopyCode.fr K)
      cpI = subst (λ fs → TreeWrite.intoCopy 0 (wCT G) p qs fs [] (TreeWrite.words 0 (wCT G) p qs fs) (TreeNames.flds 0 + wCT G)
                          ≡ just (CopyCode.is K , CopyCode.fr K)) (CovCopy.fs≡ C) (CopyCode.cpE K)

  private
    -- (the identity's field `j` names `f j`, if any)
    field-up : ∀ (f : ℕ → ℕ) n j k → Lowering.fieldAt U ncty (map sv-var (Data.List.applyUpTo f n)) j ≡ sv-var k → f j ≡ k
    field-up f zero j k ()
    field-up f (suc n) zero k refl = refl
    field-up f (suc n) (suc j) k e = field-up (λ i → f (suc i)) n j k e

  -- ★ at the identity fields each child stays in place
  src-id : ∀ {G} (C : CovCopy G) {k} → k ∈ kidsOf G 0
         → TreeWrite.src 0 (wCT G) (CovR.p (CovCp.rd (CovCopy.cp C))) (CovR.qs (CovCp.rd (CovCopy.cp C))) (CovR.fs (CovCp.rd (CovCopy.cp C))) k ≡ k
  src-id {G} C {k} m =
    sym (field-up (λ i → i) (wCT G) k _
          (subst (λ fs → Lowering.fieldAt U ncty fs k ≡ sv-var (TreeWrite.src 0 (wCT G) (CovR.p R) (CovR.qs R) (CovR.fs R) k)) (CovCopy.fs≡ C)
                 (Once.LinCore.VCode.Arm.TreeWrite.MapStatic.MS.kid-src fmt ans bw U ncty 0 (wCT G) (CovR.p R) (CovR.qs R) (CovR.fs R) G (CovR.kE R)
                    (CovR.kidV R) (subst (k ∈_) (sym (CovR.kE R)) m))))
    where
      R = CovCp.rd (CovCopy.cp C)
