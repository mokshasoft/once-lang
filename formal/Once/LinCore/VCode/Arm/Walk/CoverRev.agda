-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.CoverRev — plan 0.159 arm 4 (rev) B3: ★ A COVERED REVERSING WALK'S FACTS, DECIDED, over
-- the universe alone (`Arm.Walk.CoverFacts`'s form, the narrowed milestone: the step is exactly the push
-- `Arm.Walk.CorePush.push`, a cell of the node's head and the accumulator, rev's).
--
-- The reader (`PushRead`): the algebra's nil and cons layers read as `Arm.Walk.Read.ListRead`'s, the cons closure's call
-- the walk's at the push. Then the accumulator's reading is the build `[v 0, v 2]` (`accum-push`), and, owned, the
-- key's entry is the reusing walk (`accR`: `AccWalkCode.listReuse`, its step the one store of the accumulator into the
-- walked cell's link, `walkR`); lent, the lent walk at the build (`accRB`: `AccWalkCode.listLent`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≡ᵇ_)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Walk.CoverRev (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Fn; many; lentOn; shapeF; _⊗t_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (Accum; accum; build; callSV; callL; accum?; readNode)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (isVar)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-in; sv-app)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw using (kfold; kbfold)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vst; valloc; vmov)
open import Once.LinCore.Lower fmt bw using (nameA)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.VCode.Arm.Walk.Read fmt using (bind-eq)
open import Data.List.Membership.Propositional using (_∈_)

-- ★ the push step's fields: the node's head, the accumulator
pushF : List SV
pushF = sv-var 0 ∷ sv-var 2 ∷ []

-- ★ THE PUSH READER: the algebra's layers read, the cons closure's call the walk's at the push
record PushRead {Γ E X g B} (ds : Defs Γ) (alg : Tm Γ E X (Fn many g B B)) : Set where
  field
    fz zl fc cl : SV
    nilA  : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just fz
    nilL  : callL fz (sv-var 2) ≡ just zl
    nilO  : callSV fz (sv-var 2) ≡ just (sv-var 2)
    consA : normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just fc
    consL : callL fc (sv-var 2) ≡ just cl
    consO : callSV fc (sv-var 2) ≡ just (sv-app 1 (sv-in (sv-inr (sv-pair (sv-var 0) (sv-var 2)))))

private
  got : ∀ {A : Set} (m : Maybe A) → Maybe (Σ A λ x → m ≡ just x)
  got (just x) = just (x , refl)
  got nothing  = nothing

  isV2 : (m : Maybe SV) → Maybe (m ≡ just (sv-var 2))
  isV2 (just (sv-var 2)) = just refl
  {-# CATCHALL #-}
  isV2 m                 = nothing

  isPush : (m : Maybe SV) → Maybe (m ≡ just (sv-app 1 (sv-in (sv-inr (sv-pair (sv-var 0) (sv-var 2))))))
  isPush (just (sv-app 1 (sv-in (sv-inr (sv-pair (sv-var 0) (sv-var 2)))))) = just refl
  {-# CATCHALL #-}
  isPush m                                                               = nothing

pushRead? : ∀ {Γ E X g B} (ds : Defs Γ) (alg : Tm Γ E X (Fn many g B B)) → Maybe (PushRead ds alg)
pushRead? {E = E} ds alg =
  got (normal ds alg (envOf E) (sv-inl sv-unit)) >>= λ Z →
  got (callL (proj₁ Z) (sv-var 2)) >>= λ ZL →
  isV2 (callSV (proj₁ Z) (sv-var 2)) >>= λ ZO →
  got (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))) >>= λ C →
  got (callL (proj₁ C) (sv-var 2)) >>= λ CL →
  isPush (callSV (proj₁ C) (sv-var 2)) >>= λ CO →
  just (record { fz = proj₁ Z ; zl = proj₁ ZL ; fc = proj₁ C ; cl = proj₁ CL
               ; nilA = proj₂ Z ; nilL = proj₂ ZL ; nilO = ZO ; consA = proj₂ C ; consL = proj₂ CL ; consO = CO })

-- ★ the accumulator read at a push reader: the build of the head and the accumulator
accum-push : ∀ {Γ E X g b} {ds : Defs Γ} {alg : Tm Γ E X (Fn many g (μt (LIST b)) (μt (LIST b)))} (R : PushRead ds alg)
           → accum? ds (LIST b) alg ≡ just (accum nothing 1 (build pushF))
accum-push {E = E} {ds = ds} {alg = alg} R =
  trans (cong (λ m → m >>= λ z → APC >>= λ c → if isVar 2 z then RN c else nothing) APn)
        (cong (λ m → m >>= λ c → if isVar 2 (sv-var 2) then RN c else nothing) APc)
  where
    open PushRead R
    RN = readNode (1 ∷ []) (μt (LIST _)) 2
    APC = normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2)
    APn : (normal ds alg _ (sv-inl sv-unit) >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2)) ≡ just (sv-var 2)
    APn = trans (cong (λ m → m >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2)) nilA)
                (trans (cong (λ m → m >>= λ _ → callSV fz (sv-var 2)) nilL) nilO)
    APc : APC ≡ just (sv-app 1 (sv-in (sv-inr (sv-pair (sv-var 0) (sv-var 2)))))
    APc = trans (cong (λ m → m >>= λ f → callL f (sv-var 2) >>= λ _ → callSV f (sv-var 2)) consA)
                (trans (cong (λ m → m >>= λ _ → callSV fc (sv-var 2)) consL) consO)

module CR (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (accFn₀; module AccWalkCode; accOf; cellOff)

  -- a list's cell width, as the code reads it
  wCL : Base → ℕ
  wCL b = cellW (muLay (LIST b)) (wsz (LF∙ (LIST b) (μt (LIST b))))

  -- ★ THE REVERSING WALK'S NAMES at the node's `xN` (`own`: owned, else lent)
  module CodeR (b : Base) (own : Bool) (xN : ℕ) where
    module AW = AccWalkCode own xN (wCL b) 2 (μt (LIST b)) (accum nothing 1 (build pushF))
    c : ℕ
    c = 3 + AW.acc
    psA : List ℕ
    psA = upTo xN ++ xN ∷ []

    -- the step, owned: the accumulator stored into the walked cell's link
    stepR : List (VIns ℕ)
    stepR = vst xN (cellOff (wCL b) 1) AW.acc ∷ []

    walkR : VFun ℕ
    walkR = AW.listReuse (nameA 0) psA (stepR , c)

    -- the step, lent: a fresh cell, the head and the accumulator stored in it, the accumulator the cell
    stepL : List (VIns ℕ)
    stepL = valloc AW.m AW.wA ∷ AW.ldA 0 ∷ vst AW.m (cellOff AW.wA 0) (AW.flds + 0) ∷ vst AW.m (cellOff AW.wA 1) AW.acc ∷ vmov AW.acc AW.m ∷ []

    walkRB : VFun ℕ
    walkRB = AW.listLent (nameA 0) (xN ∷ upTo xN) (stepL , c)

  -- ★ the code's facts of a reversing walk (a list's cell is two words by computation: no width fact)
  record CovR {Γ′} (ds′ : Defs Γ′) {b E X g} (alg : Tm Γ′ E X (Fn many g (μt (LIST b)) (μt (LIST b)))) : Set where
    field
      R : PushRead ds′ alg

  -- ★ the key's entry, owned, is the reusing walk
  accR : ∀ {Γ′} {ds′ : Defs Γ′} {b E g} {pa : SrcPath}
           {alg : Tm Γ′ E (LF∙ (LIST b) (Fn many g (μt (LIST b)) (μt (LIST b)))) (Fn many g (μt (LIST b)) (μt (LIST b)))}
           (C : CovR ds′ alg)
       → accFn₀ (kfold {at = pa} ds′ (LIST b) alg) ≡ just (CodeR.walkR b true (wsz E))
  accR {b = b} {E} {g} C =
    cong (accOf (nameA 0) true (wsz E) (CodeR.psA b true (wsz E)) (LIST b) (Fn many g (μt (LIST b)) (μt (LIST b)))) (accum-push (CovR.R C))

  -- ★ …and lent, the lent walk at the build
  accRB : ∀ {Γ′} {ds′ : Defs Γ′} {b E g} {pa : SrcPath} {p : lentOn ≡ true}
            {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (shapeF (LIST b)) (Fn many g (μt (LIST b)) (μt (LIST b)))) (Fn many g (μt (LIST b)) (μt (LIST b)))}
            (C : CovR ds′ alg)
        → accFn₀ (kbfold {at = pa} ds′ (LIST b) p alg) ≡ just (CodeR.walkRB b false (wsz E))
  accRB {b = b} {E} {g} C =
    cong (accOf (nameA 0) false (wsz E) (wsz E ∷ upTo (wsz E)) (LIST b) (Fn many g (μt (LIST b)) (μt (LIST b)))) (accum-push (CovR.R C))
