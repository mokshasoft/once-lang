-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CoverPrune — plan 0.159, the other tree walks, prune B P1: ★ THE CODE'S FACTS OF AN
-- OWNED PRUNE (`Recognise.Tree.tnode (just (t , inr))`: a node kept on one side of an own test `t`, nil on the other),
-- as `TreeWrite.Cover` for the map. The reader's normal forms, the node `sv-cond` over the kept node and a nil
-- (`condOf`), the kept node read as the map's (`ofP`: `CoverRead.CR.CovR`, its `c` the kept side), the test's code at
-- the root and again in the loop, the fields' code (`TreeWrite.inPlace` with the test's reads had), and the walk's
-- function (`TreeWrite.Prune.pruneFun`) as the loop the walk lowering gives (`loop-prune`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≡ᵇ_; _<ᵇ_)
open import Data.List using (List; []; _∷_; _++_; length; filterᵇ; upTo)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (isPerm)
open import Data.Bool.ListAction using (all)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.CoverPrune (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; tnode; treeFold?; layIn; kidsOf; sameL; module Node; isNil; isVar; fieldsOf; own)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-inl; sv-inr; sv-in; sv-cond)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.Image.Machine fmt bw using (kfold; kbfold; blockᴵ)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.VCode.Syntax fmt using (VIns)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf; walkOn)
import Once.LinCore.VCode.Arm.TreeWrite.CoverB
open import Once.LinCore.VCode.Arm.TreeWrite.BlockMap fmt ans bw using (module BM)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.Cover fmt ans bw using (tf-node; node-at)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.Decide using (got; isT; eqL)
open import Data.List.Membership.Propositional using (_∈_)

-- ★ a prune's node: the test `t`, the kept node `k` on the side `inr` names, the nil `o` on the other
condOf : Bool → SV → SV → SV → SV
condOf false t k o = sv-cond t k o
condOf true  t k o = sv-cond t o k

-- ★ the reader reads such a node as a node kept under its test, at the kept node's fields
node-atP : ∀ (G : LF) (n : ℕ) {z t y o : SV} {fs : List SV} inr → isNil z ≡ true → own (kidsOf G 0) n t ≡ true → isNil o ≡ true
         → fieldsOf G y ≡ just fs
         → (Node.placed G n 0 fs ∧ all (λ k → length (filterᵇ (isVar k) fs) ≡ᵇ 1) (kidsOf G 0)) ≡ true
         → Node.nodeOf G n z (condOf inr t (sv-in (sv-inr y)) o) ≡ just (tnode (just (t , inr)) fs)
node-atP G n {z} {t} {y} {o} {fs} false nz ow oN fe ok =
  trans (cong (λ b → if b then Node.node G n (sv-cond t (sv-in (sv-inr y)) o) else nothing) nz)
   (trans (cong (λ b → if b then (if isNil o then Node.kept G n (just (t , false)) (sv-in (sv-inr y))
                                  else if isNil (sv-in (sv-inr y)) then Node.kept G n (just (t , true)) o else nothing)
                       else nothing) ow)
    (trans (cong (λ b → if b then Node.kept G n (just (t , false)) (sv-in (sv-inr y))
                        else if isNil (sv-in (sv-inr y)) then Node.kept G n (just (t , true)) o else nothing) oN)
     (trans (cong (λ m → m >>= λ fs′ → if Node.placed G n 0 fs′ ∧ all (λ k → length (filterᵇ (isVar k) fs′) ≡ᵇ 1) (kidsOf G 0)
                                       then just (tnode (just (t , false)) fs′) else nothing) fe)
            (cong (λ b → if b then just (tnode (just (t , false)) fs) else nothing) ok))))
node-atP G n {z} {t} {y} {o} {fs} true nz ow oN fe ok =
  trans (cong (λ b → if b then Node.node G n (sv-cond t o (sv-in (sv-inr y))) else nothing) nz)
   (trans (cong (λ b → if b then (if isNil o then Node.kept G n (just (t , true)) (sv-in (sv-inr y)) else nothing)
                       else nothing) ow)
    (trans (cong (λ b → if b then Node.kept G n (just (t , true)) (sv-in (sv-inr y)) else nothing) oN)
     (trans (cong (λ m → m >>= λ fs′ → if Node.placed G n 0 fs′ ∧ all (λ k → length (filterᵇ (isVar k) fs′) ≡ᵇ 1) (kidsOf G 0)
                                       then just (tnode (just (t , true)) fs′) else nothing) fe)
            (cong (λ b → if b then just (tnode (just (t , true)) fs) else nothing) ok))))

-- ★ a prune's node, decided (the kept node on the left first, as the reader)
condP : (c : SV) → Maybe (Σ SV λ t → Σ Bool λ inr → Σ SV λ y → Σ SV λ o → (c ≡ condOf inr t (sv-in (sv-inr y)) o) × (isNil o ≡ true))
condP (sv-cond t a b) = onL a b
  where
    onR : (a b : SV) → Maybe (Σ SV λ t′ → Σ Bool λ inr → Σ SV λ y → Σ SV λ o → (sv-cond t a b ≡ condOf inr t′ (sv-in (sv-inr y)) o) × (isNil o ≡ true))
    onR o (sv-in (sv-inr y)) = map (λ oN → t , true , y , o , refl , oN) (isT (isNil o))
    {-# CATCHALL #-}
    onR a b = nothing
    onL : (a b : SV) → Maybe (Σ SV λ t′ → Σ Bool λ inr → Σ SV λ y → Σ SV λ o → (sv-cond t a b ≡ condOf inr t′ (sv-in (sv-inr y)) o) × (isNil o ≡ true))
    onL (sv-in (sv-inr y)) o = map (λ oN → t , false , y , o , refl , oN) (isT (isNil o))
    {-# CATCHALL #-}
    onL a b = onR a b
{-# CATCHALL #-}
condP c = nothing

module CP (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (module TreeWrite; module TreeNames; treeFoldLoop; svCE; envF; readsF; code1; blockFun)
  open In U using (CIn)

  -- the kept node's fields' code: owned in place, lent into the copy (`TreeWrite.pruneOwned`, `TreeWrite.copied`)
  fieldsC : Bool → (x wC p : ℕ) (qs : List ℕ) (fs : List SV) → List ℕ → ℕ → Maybe (List (VIns ℕ) × ℕ)
  fieldsC true  x wC p qs fs rd f = TreeWrite.inPlace x wC p qs fs rd f
  fieldsC false x wC p qs fs rd f = TreeWrite.intoCopy x wC p qs fs rd (TreeWrite.words x wC p qs fs) f

  -- ★ the prune's facts, owned or lent (`owned`): the map's at the kept node, the test `t` on the side `inr`, the test's
  -- code at the root (`rs`, its answer `rg`) and in the loop (`ts`, `g`), the fields' code `is` (the test's reads had),
  -- first free `fr`
  record CovP {Γ′} (ds′ : Defs Γ′) {E X} (G : LF) (alg : Tm Γ′ E X (μt (Kone ⊕f G))) (x : ℕ) (owned : Bool) : Set where
    field
      fG     : Flat G
      kids   : (1 <ᵇ length (kidsOf G 0)) ≡ true
      z c    : SV
      nilS   : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z
      nodeT  : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c
      sl     : sameL G G ≡ true
      t      : SV
      inr    : Bool
      y o    : SV
      cE     : c ≡ condOf inr t (sv-in (sv-inr y)) o
      oN     : isNil o ≡ true
      tOwn   : own (kidsOf G 0) (proj₂ (layIn G 0)) t ≡ true
      fs     : List SV
      fsE    : fieldsOf G y ≡ just fs
      nz     : isNil z ≡ true
      ok     : (Node.placed G (proj₂ (layIn G 0)) 0 fs ∧ all (λ k → length (filterᵇ (isVar k) fs) ≡ᵇ 1) (kidsOf G 0)) ≡ true
      p      : ℕ
      qs     : List ℕ
      tO     : treeOf (Kone ⊕f G) ≡ just (p , qs)
      kE     : p ∷ qs ≡ kidsOf G 0
      wE     : (proj₂ (layIn G 0) ≡ᵇ wCT G) ≡ true
      isP    : isPerm (Data.List.map (TreeWrite.src x (wCT G) p qs fs) (p ∷ qs)) (p ∷ qs) ≡ true
      kidV   : all (λ i → isVar (TreeWrite.src x (wCT G) p qs fs i) (Lowering.fieldAt U ncty fs i)) (p ∷ qs) ≡ true
      rs     : List (VIns ℕ)
      rg fr₁ : ℕ
      rsE    : svCE t (envF (TreeNames.flds x)) (TreeNames.flds x + wCT G) ≡ just (rs , rg ∷ [] , fr₁)
      ts     : List (VIns ℕ)
      g fr₂  : ℕ
      tsE    : svCE t (envF (TreeNames.flds x)) fr₁ ≡ just (ts , g ∷ [] , fr₂)
      is     : List (VIns ℕ)
      fr     : ℕ
      isE    : fieldsC owned x (wCT G) p qs fs (readsF t []) fr₂ ≡ just (is , fr)

  -- ★ the reader of the kept node: the map's (its `c` the kept node)
  ofP : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} {owned} → CovP ds′ G alg x owned → CR.CovR U ncty G x
  ofP {G = G} C = record
    { fG = fG ; kids = kids ; z = z ; c = sv-in (sv-inr y) ; sl = sl ; fs = fs
    ; nodeE = node-at G (proj₂ (layIn G 0)) nz refl fsE ok ; nz = nz ; ok = ok ; y = y ; cE = refl ; fsE = fsE
    ; p = p ; qs = qs ; tO = tO ; kE = kE ; wE = wE ; isP = isP ; kidV = kidV }
    where open CovP C

  -- ★ the reader reads the key's node as the prune's
  tf-prune : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} {owned} (C : CovP ds′ G alg x owned)
           → treeFold? ds′ (Kone ⊕f G) alg ≡ just (tnode (just (CovP.t C , CovP.inr C)) (CovP.fs C))
  tf-prune {ds′ = ds′} {E} {X} {G} {alg} C =
    tf-node {E = E} {X} {G} {ds′} {alg} fG kids nilS nodeT sl
            (trans (cong (Node.nodeOf G (proj₂ (layIn G 0)) z) cE) (node-atP G (proj₂ (layIn G 0)) inr nz tOwn oN fsE ok))
    where open CovP C

  -- ★★ the key's owned walk is the prune's function, at the block's index
  loop-prune : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} (C : CovP ds′ G alg x true) j ps
             → treeFoldLoop true j x ps (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg)
               ≡ just (TreeWrite.Prune.pruneFun x (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (CovP.t C) (CovP.inr C) j ps
                         (CovP.rs C) (CovP.rg C) (CovP.ts C) (CovP.g C) (CovP.is C , CovP.fr C))
  loop-prune {ds′ = ds′} {E} {X} {G} {alg} {x} C j ps =
    trans (cong (λ m → Lowering.treeWalk U ncty true j x ps (wCT G) (treeOf (Kone ⊕f G)) (Lowering.wordsEach U ncty (Kone ⊕f G) m))
                (tf-prune C))
     (trans (cong (λ b → Lowering.treeWalk U ncty true j x ps (wCT G) (treeOf (Kone ⊕f G)) (if b then just (tnode (just (t , inr)) fs) else nothing)) wE)
      (trans (cong (λ q → Lowering.treeWalk U ncty true j x ps (wCT G) q (just (tnode (just (t , inr)) fs))) tO)
       (trans (cong (λ m → code1 m λ rs′ rg′ f₁ → code1 (svCE t (envF FL) f₁) λ ts′ g′ f₂ →
                             map (TreeWrite.Prune.pruneFun x (wCT G) p qs fs t inr j ps rs′ rg′ ts′ g′) (TreeWrite.inPlace x (wCT G) p qs fs (readsF t []) f₂)) rsE)
        (trans (cong (λ m → code1 m λ ts′ g′ f₂ →
                              map (TreeWrite.Prune.pruneFun x (wCT G) p qs fs t inr j ps rs rg ts′ g′) (TreeWrite.inPlace x (wCT G) p qs fs (readsF t []) f₂)) tsE)
               (cong (map (TreeWrite.Prune.pruneFun x (wCT G) p qs fs t inr j ps rs rg ts g)) isE)))))
    where
      open CovP C
      FL = TreeNames.flds x

  -- ★★ a covered owned prune's block is the prune's function
  block-prune : ∀ j {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                  (ev : CIn (blockᴵ (kfold {at = pa} ds′ (Kone ⊕f G) alg))) (C : CovP ds′ G alg (wsz E) true)
              → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
              → blockFun j (kfold {at = pa} ds′ (Kone ⊕f G) alg) ev
                ≡ TreeWrite.Prune.pruneFun (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (CovP.t C) (CovP.inr C) j (upTo (wsz E) ++ wsz E ∷ [])
                    (CovP.rs C) (CovP.rg C) (CovP.ts C) (CovP.g C) (CovP.is C , CovP.fr C)
  block-prune j ev C w = BM.block-walk U ncty j ev (tf-prune C) (loop-prune C j _) w

  -- ★★ the key's lent walk is the lent prune's function (`TreeWrite.PruneB.pruneBFun`), at the block's index
  loop-pruneB : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} (C : CovP ds′ G alg x false) j ps
              → treeFoldLoop false j x ps (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg)
                ≡ just (TreeWrite.PruneB.pruneBFun x (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (CovP.t C) (CovP.inr C) j ps
                          (CovP.rs C) (CovP.rg C) (CovP.ts C) (CovP.g C) (CovP.is C , CovP.fr C))
  loop-pruneB {ds′ = ds′} {E} {X} {G} {alg} {x} C j ps =
    trans (cong (λ m → Lowering.treeWalk U ncty false j x ps (wCT G) (treeOf (Kone ⊕f G)) (Lowering.wordsEach U ncty (Kone ⊕f G) m))
                (tf-prune C))
     (trans (cong (λ b → Lowering.treeWalk U ncty false j x ps (wCT G) (treeOf (Kone ⊕f G)) (if b then just (tnode (just (t , inr)) fs) else nothing)) wE)
      (trans (cong (λ q → Lowering.treeWalk U ncty false j x ps (wCT G) q (just (tnode (just (t , inr)) fs))) tO)
       (trans (cong (λ m → code1 m λ rs′ rg′ f₁ → code1 (svCE t (envF FL) f₁) λ ts′ g′ f₂ →
                             map (TreeWrite.PruneB.pruneBFun x (wCT G) p qs fs t inr j ps rs′ rg′ ts′ g′) (fieldsC false x (wCT G) p qs fs (readsF t []) f₂)) rsE)
        (trans (cong (λ m → code1 m λ ts′ g′ f₂ →
                              map (TreeWrite.PruneB.pruneBFun x (wCT G) p qs fs t inr j ps rs rg ts′ g′) (fieldsC false x (wCT G) p qs fs (readsF t []) f₂)) tsE)
               (cong (map (TreeWrite.PruneB.pruneBFun x (wCT G) p qs fs t inr j ps rs rg ts g)) isE)))))
    where
      open CovP C
      FL = TreeNames.flds x

  -- ★★ a covered lent prune's block is the lent prune's function
  block-pruneB : ∀ j {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
                   {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                   (ev : CIn (blockᴵ (kbfold {at = pa} ds′ (Kone ⊕f G) p alg))) (C : CovP ds′ G alg (wsz E) false)
               → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
               → blockFun j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ev
                 ≡ TreeWrite.PruneB.pruneBFun (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (CovP.t C) (CovP.inr C) j (wsz E ∷ upTo (wsz E))
                     (CovP.rs C) (CovP.rg C) (CovP.ts C) (CovP.g C) (CovP.is C , CovP.fr C)
  block-pruneB j ev C w = Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.block-lent fmt ans bw U ncty j ev (tf-prune C) (loop-pruneB C j _) refl w

  private
    -- an expression's code of one answer, with its equation
    one : (m : Maybe (List (VIns ℕ) × List ℕ × ℕ))
        → Maybe (Σ (List (VIns ℕ) × ℕ × ℕ) λ r → m ≡ just (proj₁ r , proj₁ (proj₂ r) ∷ [] , proj₂ (proj₂ r)))
    one (just (is , (r ∷ []) , f)) = just ((is , r , f) , refl)
    {-# CATCHALL #-}
    one m = nothing

  -- ★ the facts, decided (the layer's flatness and kids the caller's)
  covP? : ∀ {Γ′} (ds′ : Defs Γ′) {E X} (G : LF) (alg : Tm Γ′ E X (μt (Kone ⊕f G))) (x : ℕ) (owned : Bool)
        → Flat G → (1 <ᵇ length (kidsOf G 0)) ≡ true → Maybe (CovP ds′ G alg x owned)
  covP? ds′ {E} G alg x owned fG kids =
    got (normal ds′ alg (envOf E) (sv-inl sv-unit)) >>= λ Z →
    got (normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0)))) >>= λ Cn →
    isT (sameL G G) >>= λ SL →
    condP (proj₁ Cn) >>= λ K →
    isT (own (kidsOf G 0) (proj₂ (layIn G 0)) (proj₁ K)) >>= λ OW →
    got (fieldsOf G (proj₁ (proj₂ (proj₂ K)))) >>= λ N →
    isT (isNil (proj₁ Z)) >>= λ NZ →
    isT (Node.placed G (proj₂ (layIn G 0)) 0 (proj₁ N) ∧ all (λ k → length (filterᵇ (isVar k) (proj₁ N)) ≡ᵇ 1) (kidsOf G 0)) >>= λ OK →
    got (treeOf (Kone ⊕f G)) >>= λ T →
    eqL (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T)) (kidsOf G 0) >>= λ KE →
    isT (proj₂ (layIn G 0) ≡ᵇ wCT G) >>= λ Wd →
    isT (isPerm (Data.List.map (TreeWrite.src x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N)) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) >>= λ IPl →
    isT (all (λ i → isVar (TreeWrite.src x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N) i) (Lowering.fieldAt U ncty (proj₁ N) i)) (proj₁ (proj₁ T) ∷ proj₂ (proj₁ T))) >>= λ KV →
    one (svCE (proj₁ K) (envF (TreeNames.flds x)) (TreeNames.flds x + wCT G)) >>= λ R →
    one (svCE (proj₁ K) (envF (TreeNames.flds x)) (proj₂ (proj₂ (proj₁ R)))) >>= λ S →
    got (fieldsC owned x (wCT G) (proj₁ (proj₁ T)) (proj₂ (proj₁ T)) (proj₁ N) (readsF (proj₁ K) []) (proj₂ (proj₂ (proj₁ S)))) >>= λ IP →
    just (record
      { fG = fG ; kids = kids ; z = proj₁ Z ; c = proj₁ Cn ; nilS = proj₂ Z ; nodeT = proj₂ Cn ; sl = SL
      ; t = proj₁ K ; inr = proj₁ (proj₂ K) ; y = proj₁ (proj₂ (proj₂ K)) ; o = proj₁ (proj₂ (proj₂ (proj₂ K)))
      ; cE = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ K)))) ; oN = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ K)))) ; tOwn = OW
      ; fs = proj₁ N ; fsE = proj₂ N ; nz = NZ ; ok = OK ; p = proj₁ (proj₁ T) ; qs = proj₂ (proj₁ T) ; tO = proj₂ T ; kE = KE
      ; wE = Wd ; isP = IPl ; kidV = KV
      ; rs = proj₁ (proj₁ R) ; rg = proj₁ (proj₂ (proj₁ R)) ; fr₁ = proj₂ (proj₂ (proj₁ R)) ; rsE = proj₂ R
      ; ts = proj₁ (proj₁ S) ; g = proj₁ (proj₂ (proj₁ S)) ; fr₂ = proj₂ (proj₂ (proj₁ S)) ; tsE = proj₂ S
      ; is = proj₁ (proj₁ IP) ; fr = proj₂ (proj₁ IP) ; isE = proj₂ IP })
