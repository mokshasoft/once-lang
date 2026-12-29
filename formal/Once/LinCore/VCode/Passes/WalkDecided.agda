-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.WalkDecided — plan 0.159, the other tree walks W7: ★ THE WALK LANDING'S DECISIONS at a
-- program, as text (`Passes.Decided`'s `walkCov`). Each walk key (`walkOn`) is run down the same chain
-- `Shape.WalkLands.WL.Lands.walk-lands` takes: the recursion reader's form (`recursion?`, `rec-inv`'s layered form at an
-- `Int` answer), the node's normal form, the tree sum's cover (`CoverSum.CS.covT?`), its op an add, its terms plain,
-- and, owned, the first child's offset off the link word; an owned walk the reader does not read, the tree map's cover
-- (`Shape.TreeMapLands.TML.map-land`), a lent one the lent map's (`Shape.TreeMapLandsB.TMLB.map-landB`). `true` at every walk key: no walk's landing reaches
-- `walk-fn-owed`, `walk-fn-owedB` or `arm-lands-owed`. Nothing here is proved: it only runs the decisions.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Passes.WalkDecided (FS : FrameSemantics) where

open import Data.Nat.Base using (ℕ; suc; _<ᵇ_)
open import Data.List.Base using (length)
import Data.Nat
import Data.List.Relation.Unary.All
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (does)
open import Once.LinCore.Core.FlatTypes using (int)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.Machine.Literals FS bw using (ldConst)
open import Once.LinCore.Core.Syntax (fs-numerics FS) using (Defs; LTm; Tm; One; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; Bt)
open import Once.LinCore.Image.Universe (fs-numerics FS) bw using (univ; allK; module ProgramW)
open import Once.LinCore.Image.Machine (fs-numerics FS) bw using (Key; kfold; kbfold)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics FS) bw using (walkOn; module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics FS) (fs-ffi FS) bw using (RecInv; rinv; layered; w-bt; rec-inv; flat-of)
open import Once.LinCore.CoreOpt.Recognise.Recursion (fs-numerics FS) using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.Tree (fs-numerics FS) using (layIn; kidsOf; flatL)
open import Once.LinCore.CoreOpt.Normalise (fs-numerics FS) using (SV; normal; envOf; sv-inr)
open import Once.LinCore.CoreOpt.Rewrite (fs-numerics FS) using (isAdd)
open import Once.LinCore.Core.Values (fs-numerics FS) bw using (wsz)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum (fs-numerics FS) (fs-ffi FS) bw using (module CS; wCT)
import Once.LinCore.VCode.Arm.Recursion.Expr
open import Once.LinCore.VCode.Arm.TreeWrite.Cover (fs-numerics FS) (fs-ffi FS) bw using (module CN)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB (fs-numerics FS) (fs-ffi FS) bw using (module CNB)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune (fs-numerics FS) (fs-ffi FS) bw using (module CP)
open import Once.LinCore.VCode.Arm.TreeWrite.SameLayer (fs-numerics FS) using (eqF?)

module _ {Γ} (ds : Defs Γ) (f : LTm Γ One One) where
  private
    V = univ ds f
    NCTY = ProgramW.ncty ds f V refl
    open CS V NCTY using (CovT; module CovT; covT?)
    open Lowering V NCTY using (cellOff)

    plainE : SV → Bool
    plainE = Once.LinCore.VCode.Arm.Recursion.Expr.PL.plainE (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst

    -- the tree sum's side conditions, at the cover's reading
    ownC : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (Bt int)} {x} → Maybe (CovT ds′ G alg x true) → Bool
    ownC {G = G} (just C) = isAdd (CovT.s C) ∧ (all plainE (CovT.es C) ∧ does (cellOff (wCT G) (CovT.p C) Data.Nat.≟ suc (CovT.p C)))
    ownC nothing          = false

    lentC : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (Bt int)} {x} → Maybe (CovT ds′ G alg x false) → Bool
    lentC (just C) = isAdd (CovT.s C) ∧ all plainE (CovT.es C)
    lentC nothing  = false

    -- ★ an owned walk key, down `walk-ownR`, `walk-own`, `walk-ownM`, `walk-fn`
    ownI : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ E (LF∙ F A) A) → RecInv ds′ F alg → Bool
    ownI ds′ {E = E} alg (rinv {G} (layered fG kids) (w-bt {int}) nilS nodeS) = byN (normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))))
      where
        byN : Maybe SV → Bool
        byN (just c) = ownC (covT? ds′ G alg (wsz E) true fG kids)
        byN nothing  = false
    {-# CATCHALL #-}
    ownI ds′ alg I = false

    -- ★ an owned walk key the reader does not read, down `Shape.TreeMapLands.TML.map-land`: the answer's layer the
    -- tree's, flat, with children, the map's cover, its writes plain
    mapC : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} → Maybe (CN.CovN V NCTY ds′ G alg (wsz E)) → Bool
    mapC {E = E} {G = G} (just C) =
      all (λ w → plainE (proj₂ w)) (Lowering.TreeWrite.changed V NCTY (wsz E) (wCT G) (CN.CovN.p C) (CN.CovN.qs C) (CN.CovN.fs C))
    mapC nothing = false

    mapF : ∀ {Γ′} (ds′ : Defs Γ′) {E G} (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G)))
         → ∀ a → flatL G ≡ a → ∀ c → (1 <ᵇ length (kidsOf G 0)) ≡ c → Bool
    mapF ds′ {E} {G} alg true fl true kd = mapC (CN.covN? V NCTY ds′ G alg (wsz E) (flat-of G fl) kd)
    {-# CATCHALL #-}
    mapF ds′ alg a fl c kd = false

    mapE : ∀ {Γ′} (ds′ : Defs Γ′) {E G G′} (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G′))) (μt (Kone ⊕f G′))) → Maybe (G ≡ G′) → Bool
    mapE ds′ {G = G} alg (just refl) = mapF ds′ alg (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl
    mapE ds′ alg nothing = false

    mapW : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ E (LF∙ F A) A) → Bool
    mapW ds′ {F = Kone ⊕f G} {A = μt (Kone ⊕f G′)} alg = mapE ds′ alg (eqF? G G′)
    {-# CATCHALL #-}
    mapW ds′ alg = false

    -- ★ else down `Shape.PruneLands.PL.prune-land`: the answer's layer the tree's, flat, with children, the prune's
    -- cover, its writes and test plain, its first child's field the word after the tag
    pruneC : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} → Maybe (CP.CovP V NCTY ds′ G alg (wsz E) true) → Bool
    pruneC {E = E} {G = G} (just C) =
      all (λ w → plainE (proj₂ w)) (Lowering.TreeWrite.changed V NCTY (wsz E) (wCT G) (CP.CovP.p C) (CP.CovP.qs C) (CP.CovP.fs C))
      ∧ (plainE (CP.CovP.t C) ∧ does (cellOff (wCT G) (CP.CovP.p C) Data.Nat.≟ suc (CP.CovP.p C)))
    pruneC nothing = false

    pruneF : ∀ {Γ′} (ds′ : Defs Γ′) {E G} (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G)))
           → ∀ a → flatL G ≡ a → ∀ c → (1 <ᵇ length (kidsOf G 0)) ≡ c → Bool
    pruneF ds′ {E} {G} alg true fl true kd = pruneC (CP.covP? V NCTY ds′ G alg (wsz E) true (flat-of G fl) kd)
    {-# CATCHALL #-}
    pruneF ds′ alg a fl c kd = false

    pruneE : ∀ {Γ′} (ds′ : Defs Γ′) {E G G′} (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G′))) (μt (Kone ⊕f G′))) → Maybe (G ≡ G′) → Bool
    pruneE ds′ {G = G} alg (just refl) = pruneF ds′ alg (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl
    pruneE ds′ alg nothing = false

    pruneW : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ E (LF∙ F A) A) → Bool
    pruneW ds′ {F = Kone ⊕f G} {A = μt (Kone ⊕f G′)} alg = pruneE ds′ alg (eqF? G G′)
    {-# CATCHALL #-}
    pruneW ds′ alg = false

    ownR : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ E (LF∙ F A) A) → ∀ m → recursion? ds′ F alg ≡ m → Bool
    ownR ds′ {F} alg (just rc) er = ownI ds′ alg (rec-inv ds′ F alg er)
    ownR ds′ alg nothing   er = mapW ds′ alg ∨ pruneW ds′ alg


    -- ★ a lent walk key the reader does not read, down `Shape.TreeMapLandsB.TMLB.map-landB`: the answer's layer the
    -- tree's, flat, with children, the lent map's cover, its copy's words plain
    mapCB : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} → Maybe (CNB.CovNB V NCTY ds′ G alg x) → Bool
    mapCB {G = G} {x = x} (just C) =
      all (λ w → plainE (proj₂ w)) (Lowering.TreeWrite.words V NCTY x (wCT G) (CNB.CovNB.p C) (CNB.CovNB.qs C) (CNB.CovNB.fs C))
    mapCB nothing = false

    mapFB : ∀ {Γ′} (ds′ : Defs Γ′) {E G} (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G)))
          → ∀ a → flatL G ≡ a → ∀ c → (1 <ᵇ length (kidsOf G 0)) ≡ c → Bool
    mapFB ds′ {E} {G} alg true fl true kd = mapCB (CNB.covNB? V NCTY ds′ G alg (wsz E) (flat-of G fl) kd)
    {-# CATCHALL #-}
    mapFB ds′ alg a fl c kd = false

    mapEB : ∀ {Γ′} (ds′ : Defs Γ′) {E G G′} (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G′))) (μt (Kone ⊕f G′)))
          → Maybe (G ≡ G′) → Bool
    mapEB ds′ {G = G} alg (just refl) = mapFB ds′ alg (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl
    mapEB ds′ alg nothing = false

    mapWB : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → Bool
    mapWB ds′ {F = Kone ⊕f G} {A = μt (Kone ⊕f G′)} alg = mapEB ds′ alg (eqF? G G′)
    {-# CATCHALL #-}
    mapWB ds′ alg = false

    -- ★ else down `Shape.PruneLandsB.PLB.prune-landB`: the answer's layer the tree's, flat, with children, the prune's
    -- cover read lent, its copy's words and its test plain, its children in place
    pruneCB : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} → Maybe (CP.CovP V NCTY ds′ G alg x false) → Bool
    pruneCB {G = G} {x = x} (just C) =
      all (λ w → plainE (proj₂ w)) (Lowering.TreeWrite.words V NCTY x (wCT G) (CP.CovP.p C) (CP.CovP.qs C) (CP.CovP.fs C))
      ∧ (plainE (CP.CovP.t C)
         ∧ does (Data.List.Relation.Unary.All.all? (λ k → Lowering.TreeWrite.src V NCTY x (wCT G) (CP.CovP.p C) (CP.CovP.qs C) (CP.CovP.fs C) k Data.Nat.≟ k) (kidsOf G 0)))
    pruneCB nothing = false

    pruneFB : ∀ {Γ′} (ds′ : Defs Γ′) {E G} (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G)))
            → ∀ a → flatL G ≡ a → ∀ c → (1 <ᵇ length (kidsOf G 0)) ≡ c → Bool
    pruneFB ds′ {E} {G} alg true fl true kd = pruneCB (CP.covP? V NCTY ds′ G alg (wsz E) false (flat-of G fl) kd)
    {-# CATCHALL #-}
    pruneFB ds′ alg a fl c kd = false

    pruneEB : ∀ {Γ′} (ds′ : Defs Γ′) {E G G′} (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G′))) (μt (Kone ⊕f G′)))
            → Maybe (G ≡ G′) → Bool
    pruneEB ds′ {G = G} alg (just refl) = pruneFB ds′ alg (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl
    pruneEB ds′ alg nothing = false

    pruneWB : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → Bool
    pruneWB ds′ {F = Kone ⊕f G} {A = μt (Kone ⊕f G′)} alg = pruneEB ds′ alg (eqF? G G′)
    {-# CATCHALL #-}
    pruneWB ds′ alg = false

    -- ★ a lent walk key, down `walk-lentR`, `walk-lent`, `walk-lentM`, `walk-fnB`
    lentI : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → RecInv ds′ F alg → Bool
    lentI ds′ {E = E} alg (rinv {G} (layered fG kids) (w-bt {int}) nilS nodeS) =
      byN (normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))))
      where
        byN : Maybe SV → Bool
        byN (just c) = lentC (covT? ds′ G alg (wsz E) false fG kids)
        byN nothing  = false
    {-# CATCHALL #-}
    lentI ds′ alg I = false

    lentR : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → ∀ m → recursion? ds′ F alg ≡ m → Bool
    lentR ds′ {F} alg (just rc) er = lentI ds′ alg (rec-inv ds′ F alg er)
    lentR ds′ alg nothing   er = mapWB ds′ alg ∨ pruneWB ds′ alg

    keyOK : ∀ {σ} → Key σ → Bool
    keyOK κ@(kfold ds′ F alg)    = if walkOn κ then ownR ds′ alg (recursion? ds′ F alg) refl else true
    keyOK κ@(kbfold ds′ F p alg) = if walkOn κ then lentR ds′ alg (recursion? ds′ F alg) refl else true
    {-# CATCHALL #-}
    keyOK κ = true

  -- ★ every walk key lands on the proved path
  walkCov? : Bool
  walkCov? = all (λ x → keyOK (proj₂ x)) (allK V)
