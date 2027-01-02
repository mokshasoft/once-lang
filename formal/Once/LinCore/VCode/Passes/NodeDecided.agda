-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.NodeDecided — plan 0.159 arm 2 B (A1): the tree recursion's node facts DECIDED at a
-- program (`--report`, as `Passes.Decided`): every recursion key the lowering takes (`recOn`), owned or lent, is an
-- `Int` answer's fold over a layer of two children whose node code passes `Shape.OwedArmLands.nodeOK` (lent:
-- `nodeOKB`, at the lent fold and code) and whose nil is plain (`z-run`, `z-runB`). `yes` is the tree recursion's node
-- step and nil off every postulate (`worded-owed` proved, D892).
--
-- Report only (`Passes.Decided`'s rule: nothing here is proved). The decision is the same Bool the root decides
-- (`NodeStep.NSt.facts?` over the code); the sizing, program and world's contract it is applied at never enter its
-- value (the gates read the code alone), so here they are stand-ins (`frD`, `PvD`, `oVD`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Passes.NodeDecided (FS : FrameSemantics) where

open import Data.Nat.Base using (ℕ; suc)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; _∧_; not)
import Data.Bool.ListAction
open import Data.List.Base using (List; []; _∷_; _++_; upTo; reverse)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Relation.Nullary using (yes; no)
open import Once.LinCore.Core.FlatTypes using (int)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.Machine.Literals FS bw using (ldConst; wordOf)
open import Once.LinCore.Core.Syntax (fs-numerics FS) using (Defs; LTm; One; Kone; _⊕f_; Bt)
open import Once.LinCore.Image.Universe (fs-numerics FS) bw using (univ; allK; module ProgramW; AKey)
open import Once.LinCore.Image.Machine (fs-numerics FS) bw using (Key; kfold; kbfold)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics FS) bw using (recOn; genOf; verdictOf; module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics FS) (fs-ffi FS) bw using (RecInv; rinv; layered; w-bt; rec-inv)
open import Once.LinCore.VCode.Arm.Recursion.Words (fs-numerics FS) (fs-ffi FS) bw using (rec-of; rec-ofB)
open import Once.LinCore.CoreOpt.Recognise.Tree (fs-numerics FS) using (kidsOf)
open import Once.LinCore.Core.Values (fs-numerics FS) bw using (wsz)
open import Once.LinCore.Lower (fs-numerics FS) bw using (nameR)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Once.LinCore.VCode.Arm.Recursion.NodeStep
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.CoreOpt.Recognise.Recursion
import Once.LinCore.VCode.Arm.Recursion.NodeStepPick
import Once.LinCore.VCode.Arm.Recursion.ShapeEqs
import Once.LinCore.VCode.Arm.Recursion.Form
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Apex.OwedMachine

private
  ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧₂ true  q = q
  ∧₂ false ()

module _ {Γ} (ds : Defs Γ) (f : LTm Γ One One) where
  private
    NCTY = ProgramW.ncty ds f (univ ds f) refl

    frD : VFun ℕ → ℕ
    frD _ = 0

    PvD : List (VFun ℕ)
    PvD = []

  -- (report only: the world's contract the gates are typed at; their value never reads it)
  postulate
    oVD : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD

  private
    lokD = Once.LinCore.VCode.Apex.OwedMachine.M.lit-ok FS bw (univ ds f) NCTY frD PvD

    keyOK : ℕ → ∀ {σ} → Key σ → Bool
    keyOK j κ@(kfold {at = pa} ds′ (Kone ⊕f G) {E} {Bt int} alg) = byR (recOn κ) refl
      where
        byR : ∀ b → recOn κ ≡ b → Bool
        byR false _ = true
        byR true e = byI (rec-inv ds′ (Kone ⊕f G) alg (proj₂ (rec-of {ds′ = ds′} {F = Kone ⊕f G} {pa = pa} {alg = alg} e)))
          where
            byI : RecInv ds′ (Kone ⊕f G) alg → Bool
            byI (rinv (layered fG kids) w-bt nilS nodeS) =
              byF (Lowering.recForm (univ ds f) NCTY true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg) refl
              where
                byF : ∀ m → Lowering.recForm (univ ds f) NCTY true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ m → Bool
                byF nothing   _ = false
                byF (just fs) q = byP (Once.LinCore.VCode.Arm.Recursion.Form.FM.shape (fs-numerics FS) bw (univ ds f) NCTY j ds′ (Kone ⊕f G) alg (∧₂ (genOf (verdictOf κ)) e) q)
                  where
                  -- (a pick: decided by its node step's decision, `NodeStepPick.pickStep` at the lent fold)
                  byP : Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape (fs-numerics FS) bw (univ ds f) NCTY ds′ (Kone ⊕f G) alg j fs ⊎ Once.LinCore.VCode.Arm.Recursion.Form.FM.ShapeT (fs-numerics FS) bw (univ ds f) NCTY Once.LinCore.CoreOpt.Recognise.Recursion.pick true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) alg j fs → Bool
                  -- (a pick: decided by its node step's decision, `NodeStepPick.pickStep`)
                  byP (inj₂ S) = byK (kidsOf G 0) refl
                   where
                    zS = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.zS S
                    cS = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.cS S
                    tp = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.tp S
                    tqs = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.tqs S
                    hd : ∀ {x y : _} → Data.List.Base.List._∷_ x [] ≡ y ∷ [] → x ≡ y
                    hd refl = refl
                    byK : ∀ ks → kidsOf G 0 ≡ ks → Bool
                    byK (i ∷ l ∷ []) k2 = byE (Data.List.Properties.≡-dec Data.Nat._≟_ (tp ∷ reverse tqs) (i ∷ l ∷ []))
                      where
                        byE : Relation.Nullary.Dec (tp ∷ reverse tqs ≡ i ∷ l ∷ []) → Bool
                        byE (yes eK) =
                          Data.Maybe.Base.is-just
                            (Once.LinCore.VCode.Arm.Recursion.NodeStepPick.NSP.pickStep (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics FS) (fs-ffi FS) bw ds′ pa alg fG kids nilS nodeS) true (nameR j) (wsz E) i l (zS ∷ []) (Once.LinCore.VCode.Arm.Recursion.Form.FM.nodesOf (fs-numerics FS) bw (univ ds f) NCTY Once.LinCore.CoreOpt.Recognise.Recursion.pick cS) lokD (λ {s} {x} {y₀} → oVD {s} {x} {y₀}) k2 cS (sym (hd (Once.LinCore.VCode.Arm.Recursion.ShapeEqs.SE.cS-eq (fs-numerics FS) (fs-ffi FS) bw (univ ds f) NCTY S nodeS))) refl (Once.LinCore.VCode.Arm.Recursion.ShapeEqs.SE.zS-eq (fs-numerics FS) (fs-ffi FS) bw (univ ds f) NCTY S nilS)
                               (Once.LinCore.VCode.Arm.Recursion.NodeStepPick.NSP.eg2-fromP (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics FS) (fs-ffi FS) bw ds′ pa alg fG kids nilS nodeS) true (nameR j) (wsz E) i l (zS ∷ []) (Once.LinCore.VCode.Arm.Recursion.Form.FM.nodesOf (fs-numerics FS) bw (univ ds f) NCTY Once.LinCore.CoreOpt.Recognise.Recursion.pick cS) lokD (λ {s} {x} {y₀} → oVD {s} {x} {y₀}) k2 eK (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.eg S)))
                        byE (no _) = false
                    {-# CATCHALL #-}
                    byK _ _ = false
                  byP (inj₁ S) = byK (kidsOf G 0) refl
                   where
                    zS = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.zS S
                    cS = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.cS S
                    tp = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.tp S
                    tqs = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.tqs S
                    byK : ∀ ks → kidsOf G 0 ≡ ks → Bool
                    byK (i ∷ l ∷ []) k2 =
                      Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD zS ∧ byE (Data.List.Properties.≡-dec Data.Nat._≟_ (tp ∷ reverse tqs) (i ∷ l ∷ []))
                      where
                        byE : Relation.Nullary.Dec (tp ∷ reverse tqs ≡ i ∷ l ∷ []) → Bool
                        byE (yes eK) =
                          Once.LinCore.VCode.Arm.Recursion.NodeStep.NSt.facts? (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD
                            fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics FS) (fs-ffi FS) bw ds′ pa alg fG kids nilS nodeS) true (nameR j) (wsz E) i l (zS ∷ []) (cS ∷ []) lokD (λ {s} {x} {y₀} → oVD {s} {x} {y₀}) k2
                            (Once.LinCore.VCode.Arm.Recursion.NodeStep.NSt.eg2-from (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD
                               fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics FS) (fs-ffi FS) bw ds′ pa alg fG kids nilS nodeS) true (nameR j) (wsz E) i l (zS ∷ []) (cS ∷ []) lokD (λ {s} {x} {y₀} → oVD {s} {x} {y₀}) k2
                               eK (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.eg S))
                        byE (no _) = false
                    {-# CATCHALL #-}
                    byK _ _ = false
    -- (L1) a lent fold: as the owned, at the lent code (`Form.FM.shapeG false`) and the lent fold (`NodeVal.foldI-lent`)
    keyOK j κ@(kbfold {at = pa} ds′ (Kone ⊕f G) {E} {Bt int} p alg) = byR (recOn κ) refl
      where
        byR : ∀ b → recOn κ ≡ b → Bool
        byR false _ = true
        byR true e = byI (rec-inv ds′ (Kone ⊕f G) alg (proj₂ (rec-ofB {ds′ = ds′} {F = Kone ⊕f G} {pa = pa} {p = p} {alg = alg} e)))
          where
            byI : RecInv ds′ (Kone ⊕f G) alg → Bool
            byI (rinv (layered fG kids) w-bt nilS nodeS) =
              byF (Lowering.recForm (univ ds f) NCTY false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg) refl
              where
                byF : ∀ m → Lowering.recForm (univ ds f) NCTY false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ m → Bool
                byF nothing   _ = false
                byF (just fs) q = byP (Once.LinCore.VCode.Arm.Recursion.Form.FM.shapeG (fs-numerics FS) bw (univ ds f) NCTY false (wsz E) (wsz E ∷ upTo (wsz E)) j ds′ (Kone ⊕f G) alg (∧₂ (genOf (verdictOf κ)) e) q)
                  where
                  -- (a pick: its run owed, uncovered)
                  byP : Once.LinCore.VCode.Arm.Recursion.Form.FM.ShapeG (fs-numerics FS) bw (univ ds f) NCTY false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg j fs ⊎ Once.LinCore.VCode.Arm.Recursion.Form.FM.ShapeT (fs-numerics FS) bw (univ ds f) NCTY Once.LinCore.CoreOpt.Recognise.Recursion.pick false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg j fs → Bool
                  byP (inj₂ S) = byK (kidsOf G 0) refl
                   where
                    zS = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.zS S
                    cS = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.cS S
                    tp = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.tp S
                    tqs = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.tqs S
                    hd : ∀ {x y : _} → Data.List.Base.List._∷_ x [] ≡ y ∷ [] → x ≡ y
                    hd refl = refl
                    byK : ∀ ks → kidsOf G 0 ≡ ks → Bool
                    byK (i ∷ l ∷ []) k2 = byE (Data.List.Properties.≡-dec Data.Nat._≟_ (tp ∷ reverse tqs) (i ∷ l ∷ []))
                      where
                        byE : Relation.Nullary.Dec (tp ∷ reverse tqs ≡ i ∷ l ∷ []) → Bool
                        byE (yes eK) =
                          Data.Maybe.Base.is-just
                            (Once.LinCore.VCode.Arm.Recursion.NodeStepPick.NSP.pickStep (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics FS) (fs-ffi FS) bw ds′ pa {p} alg fG kids nilS nodeS) false (nameR j) (wsz E) i l (zS ∷ []) (Once.LinCore.VCode.Arm.Recursion.Form.FM.nodesOf (fs-numerics FS) bw (univ ds f) NCTY Once.LinCore.CoreOpt.Recognise.Recursion.pick cS) lokD (λ {s} {x} {y₀} → oVD {s} {x} {y₀}) k2 cS (sym (hd (Once.LinCore.VCode.Arm.Recursion.ShapeEqs.SE.cS-eq (fs-numerics FS) (fs-ffi FS) bw (univ ds f) NCTY S nodeS))) refl (Once.LinCore.VCode.Arm.Recursion.ShapeEqs.SE.zS-eq (fs-numerics FS) (fs-ffi FS) bw (univ ds f) NCTY S nilS)
                               (Once.LinCore.VCode.Arm.Recursion.NodeStepPick.NSP.eg2-fromP (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics FS) (fs-ffi FS) bw ds′ pa {p} alg fG kids nilS nodeS) false (nameR j) (wsz E) i l (zS ∷ []) (Once.LinCore.VCode.Arm.Recursion.Form.FM.nodesOf (fs-numerics FS) bw (univ ds f) NCTY Once.LinCore.CoreOpt.Recognise.Recursion.pick cS) lokD (λ {s} {x} {y₀} → oVD {s} {x} {y₀}) k2 eK (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.eg S)))
                        byE (no _) = false
                    {-# CATCHALL #-}
                    byK _ _ = false
                  byP (inj₁ S) = byK (kidsOf G 0) refl
                   where
                    zS = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.zS S
                    cS = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.cS S
                    tp = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.tp S
                    tqs = Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.tqs S
                    byK : ∀ ks → kidsOf G 0 ≡ ks → Bool
                    byK (i ∷ l ∷ []) k2 =
                      Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD zS ∧ byE (Data.List.Properties.≡-dec Data.Nat._≟_ (tp ∷ reverse tqs) (i ∷ l ∷ []))
                      where
                        byE : Relation.Nullary.Dec (tp ∷ reverse tqs ≡ i ∷ l ∷ []) → Bool
                        byE (yes eK) =
                          Once.LinCore.VCode.Arm.Recursion.NodeStep.NSt.facts? (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD
                            fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics FS) (fs-ffi FS) bw ds′ pa {p} alg fG kids nilS nodeS) false (nameR j) (wsz E) i l (zS ∷ []) (cS ∷ []) lokD (λ {s} {x} {y₀} → oVD {s} {x} {y₀}) k2
                            (Once.LinCore.VCode.Arm.Recursion.NodeStep.NSt.eg2-from (fs-numerics FS) (fs-ffi FS) bw {FS} (univ ds f) NCTY wordOf ldConst frD PvD
                               fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics FS) (fs-ffi FS) bw ds′ pa {p} alg fG kids nilS nodeS) false (nameR j) (wsz E) i l (zS ∷ []) (cS ∷ []) lokD (λ {s} {x} {y₀} → oVD {s} {x} {y₀}) k2
                               eK (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.eg S))
                        byE (no _) = false
                    {-# CATCHALL #-}
                    byK _ _ = false
    {-# CATCHALL #-}
    keyOK j κ@(kbfold _ _ _ _) = not (recOn κ)
    -- (another answer's or functor's recursion: owed)
    {-# CATCHALL #-}
    keyOK j κ@(kfold _ _ _)    = not (recOn κ)
    {-# CATCHALL #-}
    keyOK j κ = true

    lentK : ∀ {σ} → Key σ → Bool
    lentK κ@(kbfold _ _ _ _) = recOn κ
    {-# CATCHALL #-}
    lentK κ = false

    go : List AKey → ℕ → Bool
    go []              j = true
    go ((σ , κ) ∷ ks) j = keyOK j κ ∧ go ks (suc j)

  -- ★ the decision (the owned and the lent recursions')
  nodesOK? : Bool
  nodesOK? = go (allK (univ ds f)) 0

  -- …and whether a lent recursion is there (its node facts decided in `nodesOK?` since D903)
  lentRec? : Bool
  lentRec? = Data.Bool.ListAction.any (λ x → lentK (proj₂ x)) (allK (univ ds f))
