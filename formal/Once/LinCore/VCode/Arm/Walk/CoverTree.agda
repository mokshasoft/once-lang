-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.CoverTree — plan 0.159, the other tree walks, FLATTEN B F1: ★ A COVERED TREE
-- ACCUMULATOR WALK'S FACTS, DECIDED, over the universe alone (`Arm.Walk.CoverRev`'s form, its second instance: the push
-- reader `CoverRev.PushReadAt` at a tree's layer).
--
-- The tree `TREE int` (`1 + Id × (Int × Id)`), its fold into an `Int`-list function whose node closure is flatten's:
-- `\acc -> first (cons word (second acc))` — the second child's (the right's, field 2) call on the accumulator, the
-- node's word consed on its answer, the first child's (the left's, field 0) call on that. Read (`accum-pushT`): the
-- second child walked first with the accumulator as it is, the step the build `[v 1, v 3]`, the first child last
-- (`Recognise.Accumulate`'s tree case). The key's entry is `AccWalkCode.fn`'s tree walk (the nodes still to visit
-- pushed, bench/cata/hand/tree-flatten.s), owned (`accT`: each node freed) or lent (`accTB`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
import Data.Maybe
open import Data.Product.Base using (_,_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.Walk.CoverTree (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Fn; many; lentOn; shapeF; _⊗t_; Kone; _⊕f_; _⊗f_; Kb; Idf)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (Accum; accum; build; callSV; callL; accum?; readNode)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (isVar)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-in; sv-app)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw using (kfold; kbfold)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.Lower fmt bw using (nameA)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.VCode.Arm.Walk.CoverRev fmt bw using (PushReadAt; module PushReadAt; pushReadAt?)
open import Data.List.Membership.Propositional using (_∈_)

-- ★ the tree: a node of a left child, a word, a right child
TREE : Base → LF
TREE b = Kone ⊕f (Idf ⊗f (Kb b ⊗f Idf))

-- the node layer's symbols (`Recognise.Tree.layIn`'s), the accumulator `v 3`
nodeX : SV
nodeX = sv-pair (sv-var 0) (sv-pair (sv-var 1) (sv-var 2))

-- ★ the node closure's call: the left child's on the word consed onto the right child's on the accumulator
pushT : SV
pushT = sv-app 0 (sv-in (sv-inr (sv-pair (sv-var 1) (sv-app 2 (sv-var 3)))))

-- the step's fields: the node's word, the accumulator
pushFT : List SV
pushFT = sv-var 1 ∷ sv-var 3 ∷ []

-- ★ what is read: the right child first, the accumulator as it is; the cons; the left child last
accT₀ : Accum
accT₀ = accum (just (2 , nothing)) 0 (build pushFT)

-- ★ THE TREE PUSH READER
PushReadT : ∀ {Γ E X g B} (ds : Defs Γ) (alg : Tm Γ E X (Fn many g B B)) → Set
PushReadT ds alg = PushReadAt ds alg nodeX 3 pushT

private
  isPushT : (m : Maybe SV) → Maybe (m ≡ just pushT)
  isPushT (just (sv-app 0 (sv-in (sv-inr (sv-pair (sv-var 1) (sv-app 2 (sv-var 3))))))) = just refl
  {-# CATCHALL #-}
  isPushT m                                                                          = nothing

pushReadT? : ∀ {Γ E X g B} (ds : Defs Γ) (alg : Tm Γ E X (Fn many g B B)) → Maybe (PushReadT ds alg)
pushReadT? ds alg = pushReadAt? ds alg nodeX 3 isPushT

-- ★ the accumulator read at a tree push reader
accum-pushT : ∀ {Γ E X g} {ds : Defs Γ} {alg : Tm Γ E X (Fn many g (μt (LIST int)) (μt (LIST int)))} (R : PushReadT ds alg)
            → accum? ds (TREE int) alg ≡ just accT₀
accum-pushT {E = E} {ds = ds} {alg = alg} R =
  trans (cong (λ m → m >>= λ z → APC >>= λ c → if isVar 3 z then RN c else nothing) APn)
        (cong (λ m → m >>= λ c → if isVar 3 (sv-var 3) then RN c else nothing) APc)
  where
    open PushReadAt R
    RN = readNode (0 ∷ 2 ∷ []) (μt (LIST int)) 3
    APC = normal ds alg (envOf E) (sv-inr nodeX) >>= λ f → callL f (sv-var 3) >>= λ _ → callSV f (sv-var 3)
    APn : (normal ds alg _ (sv-inl sv-unit) >>= λ f → callL f (sv-var 3) >>= λ _ → callSV f (sv-var 3)) ≡ just (sv-var 3)
    APn = trans (cong (λ m → m >>= λ f → callL f (sv-var 3) >>= λ _ → callSV f (sv-var 3)) nilA)
                (trans (cong (λ m → m >>= λ _ → callSV fz (sv-var 3)) nilL) nilO)
    APc : APC ≡ just pushT
    APc = trans (cong (λ m → m >>= λ f → callL f (sv-var 3) >>= λ _ → callSV f (sv-var 3)) consA)
                (trans (cong (λ m → m >>= λ _ → callSV fc (sv-var 3)) consL) consO)

module CT (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (accFn₀; module AccWalkCode; accOf)

  -- the tree's cell width, as the code reads it
  wCT : ℕ
  wCT = cellW (muLay (TREE int)) (wsz (LF∙ (TREE int) (μt (TREE int))))

  -- ★ THE TREE WALK at the node's `xN` (`own`: owned, else lent), at the parameters `ps`
  module CodeT (own : Bool) (xN : ℕ) where
    module AW = AccWalkCode own xN wCT 3 (μt (LIST int)) accT₀

    walkT : List ℕ → Maybe (VFun ℕ)
    walkT = AW.fn (nameA 0)

  -- ★ the code's facts of a tree accumulator walk (a tree's cell is three words by computation: no width fact)
  record CovT {Γ′} (ds′ : Defs Γ′) {E X g} (alg : Tm Γ′ E X (Fn many g (μt (LIST int)) (μt (LIST int)))) : Set where
    field
      R : PushReadT ds′ alg

  -- ★ the key's entry, owned
  accT : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath}
           {alg : Tm Γ′ E (LF∙ (TREE int) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
           (C : CovT ds′ alg)
       → accFn₀ (kfold {at = pa} ds′ (TREE int) alg) ≡ CodeT.walkT true (wsz E) (upTo (wsz E) ++ wsz E ∷ [])
  accT {E = E} {g} C =
    cong (accOf (nameA 0) true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (TREE int) (Fn many g (μt (LIST int)) (μt (LIST int)))) (accum-pushT (CovT.R C))

  -- the owned walk's function, by computation
  walkTO : ℕ → VFun ℕ
  walkTO xN = Data.Maybe.from-just (CodeT.walkT true xN (upTo xN ++ xN ∷ []))

  accTO′ : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath}
             {alg : Tm Γ′ E (LF∙ (TREE int) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
             (C : CovT ds′ alg)
         → accFn₀ (kfold {at = pa} ds′ (TREE int) alg) ≡ just (walkTO (wsz E))
  accTO′ {ds′ = ds′} {E = E} {g = g} {pa = pa} {alg = alg} C = accT {ds′ = ds′} {E = E} {g = g} {pa = pa} {alg = alg} C

  -- ★ …and lent
  accTB : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath} {p : lentOn ≡ true}
            {alg : Tm Γ′ (LF∙ (TREE int) (μt (TREE int)) ⊗t E) (LF∙ (shapeF (TREE int)) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
            (C : CovT ds′ alg)
        → accFn₀ (kbfold {at = pa} ds′ (TREE int) p alg) ≡ CodeT.walkT false (wsz E) (wsz E ∷ upTo (wsz E))
  accTB {E = E} {g} C =
    cong (accOf (nameA 0) false (wsz E) (wsz E ∷ upTo (wsz E)) (TREE int) (Fn many g (μt (LIST int)) (μt (LIST int)))) (accum-pushT (CovT.R C))

  -- ★ the lent walk's function, by computation (`CodeR.walkRB`'s place: the code's `just`, its blocks read by `refl`)
  walkTB : ℕ → VFun ℕ
  walkTB xN = Data.Maybe.from-just (CodeT.walkT false xN (xN ∷ upTo xN))

  accTB′ : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (TREE int) (μt (TREE int)) ⊗t E) (LF∙ (shapeF (TREE int)) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
             (C : CovT ds′ alg)
         → accFn₀ (kbfold {at = pa} ds′ (TREE int) p alg) ≡ just (walkTB (wsz E))
  accTB′ {ds′ = ds′} {E = E} {g = g} {pa = pa} {p = p} {alg = alg} C = accTB {ds′ = ds′} {E = E} {g = g} {pa = pa} {p = p} {alg = alg} C
