-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VFind — plan 0.159 R2b (D696): ★ A BLOCK'S NAME FINDS ITS
-- FUNCTION. In VLower's program (`ProgramV.funsOf`: each block's function,
-- `e-fn (nameOf j)`, then its trampolines, `e-thunk`), the call of block
-- `j`'s name (`VLower.lowI`'s `vcall (nameOf (idx κ∈))`) finds block `j`'s
-- function (`blockFun`): what a call step's `findFn` reads.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_)
open import Data.Nat.Properties using (+-identityʳ; +-suc; <-irrefl; m<m+n)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Relation.Nullary using (¬_; does)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk; _≟ᴱ_)

module Once.LinCore.VFind
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Tm; LF∙; μt)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.LabelsI fmt ans bw using (nameOf-inj)
open import Once.LinCore.VCode fmt using (VFun; module VFun; module Machine)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.CoreOpt fmt using (sumFold?)

private
  if-true : ∀ {A : Set} {b} (x y : A) → b ≡ true → (if b then x else y) ≡ x
  if-true x y refl = refl

  if-false : ∀ {A : Set} {b} (x y : A) → b ≡ false → (if b then x else y) ≡ y
  if-false x y refl = refl

  e-fn-inj : ∀ {a b} → e-fn a ≡ e-fn b → a ≡ b
  e-fn-inj refl = refl

module FB {Γ} (ds : Defs Γ) (f : LTm Γ One One) {FS : FrameSemantics}
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-all)
  open ProgramV ds f (univ ds f) refl using (funsOf; vprog; mainV)
  open Lowering U ncty using (blockFun; sumFoldOr; lowBlock; tramp; sumFoldFun)
  open In U using (BIn; lookupA)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)

  -- a block's function is named by its index
  name-low : ∀ {σ} j (κ : Key σ) e → VFun.name (lowBlock j κ e) ≡ e-fn (nameOf j)
  name-low {bsig nothing A B}  j κ e = refl
  name-low {bsig (just E) A B} j κ e = refl

  name-block : ∀ {σ} j (κ : Key σ) e → VFun.name (blockFun j κ e) ≡ e-fn (nameOf j)
  name-block j (kfold ds′ F alg) e = go (sumFold? F alg)
    where
      go : ∀ m → VFun.name (sumFoldOr ds′ j F alg e m) ≡ e-fn (nameOf j)
      go (just r)              = refl
      go nothing               = name-low j (kfold ds′ F alg) e
  name-block j κ@(kbody1 _ _ _)   e = name-low j κ e
  name-block j κ@(kbodyω _ _ _)   e = name-low j κ e
  name-block j κ@(kbfold _ _ _ _) e = name-low j κ e
  name-block j κ@(kobs _ _ _)     e = name-low j κ e
  name-block j κ@(kcopy _)        e = name-low j κ e
  name-block j κ@(kfree _)        e = name-low j κ e
  name-block j κ@(ktr1 _ _ _)     e = name-low j κ e
  name-block j κ@(ktrω _ _ _)     e = name-low j κ e
  name-block j κ@(ktro _ _ _)     e = name-low j κ e
  name-block j κ@(ktrc _ _)       e = name-low j κ e
  name-block j κ@(ktrf _ _)       e = name-low j κ e

  -- a trampoline is a thunk: no function's name
  Thunk : VFun ℕ → Set
  Thunk g = ∀ n → does (VFun.name g ≟ᴱ e-fn n) ≡ false

  private
    allIf : ∀ (b : Bool) (xs : List (VFun ℕ)) → All Thunk xs → All Thunk (if b then xs else [])
    allIf true  xs a = a
    allIf false xs a = []

  tramp-thunk : ∀ {σ} j (κ : Key σ) → All Thunk (tramp j κ)
  tramp-thunk j (kbody1 _ _ _)   = (λ _ → refl) ∷ []
  tramp-thunk j (kbodyω _ _ _)   = (λ _ → refl) ∷ []
  tramp-thunk j (kobs _ _ _)     = (λ _ → refl) ∷ []
  tramp-thunk j (kcopy _)        = allIf _ _ ((λ _ → refl) ∷ [])
  tramp-thunk j (kfree _)        = allIf _ _ ((λ _ → refl) ∷ [])
  tramp-thunk j (kfold _ _ _)    = []
  tramp-thunk j (kbfold _ _ _ _) = []
  tramp-thunk j (ktr1 _ _ _)     = []
  tramp-thunk j (ktrω _ _ _)     = []
  tramp-thunk j (ktro _ _ _)     = []
  tramp-thunk j (ktrc _ _)       = []
  tramp-thunk j (ktrf _ _)       = []

  -- thunks are passed over
  skip : ∀ xs ys n → All Thunk xs → findFn (xs ++ ys) (e-fn n) ≡ findFn ys (e-fn n)
  skip []       ys n []       = refl
  skip (g ∷ xs) ys n (t ∷ ts) = trans (if-false _ _ (t n)) (skip xs ys n ts)

  -- ★★ block `j + idx p`'s name finds its function
  find-block : ∀ ks (es : All BIn ks) j {σ} {κ : Key σ} (p : (σ , κ) ∈ ks)
             → findFn (funsOf ks es j) (e-fn (nameOf (j + idx p))) ≡ just (blockFun (j + idx p) κ (lookupA es p))
  find-block ((σ , κ) ∷ ks) (e ∷ es) j (here refl) =
    subst (λ i → findFn (funsOf ((σ , κ) ∷ ks) (e ∷ es) j) (e-fn (nameOf i)) ≡ just (blockFun i κ e)) (sym (+-identityʳ j))
      (if-true _ _ (dec-true (VFun.name (blockFun j κ e) ≟ᴱ e-fn (nameOf j)) (name-block j κ e)))
  find-block ((σ′ , κ′) ∷ ks) (e ∷ es) j {κ = κ} (there p) =
    trans (if-false _ _ (dec-false (VFun.name (blockFun j κ′ e) ≟ᴱ e-fn (nameOf (j + suc (idx p))))
                           (λ q → ne (nameOf-inj (e-fn-inj (trans (sym (name-block j κ′ e)) q))))))
      (trans (skip (tramp j κ′) (funsOf ks es (suc j)) _ (tramp-thunk j κ′))
        (subst (λ i → findFn (funsOf ks es (suc j)) (e-fn (nameOf i)) ≡ just (blockFun i κ (lookupA es p)))
               (sym (+-suc j (idx p))) (find-block ks es (suc j) p)))
    where
      ne : ¬ j ≡ j + suc (idx p)
      ne q = <-irrefl q (m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))

  -- ★ a recognised fold's block function is the arm's
  block-sum : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A) e {r}
            → sumFold? F alg ≡ just r
            → blockFun j (kfold ds′ F alg) e
              ≡ sumFoldFun j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r
  block-sum j ds′ F alg e q = cong (sumFoldOr ds′ j F alg e) q

  private
    idx< : ∀ {A : Set} {x : A} {xs} (p : x ∈ xs) → idx p < Data.List.length xs
    idx< (here _)  = Data.Nat.s≤s Data.Nat.z≤n
    idx< (there p) = Data.Nat.s≤s (idx< p)

  -- ★★ D699: in the whole program (`mainV ∷ vprog`), a block's name finds its function: `mainV`'s name
  -- (`nameOf (length (allK U))`) is past every block's
  find-prog : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U)
            → findFn (mainV ∷ vprog) (e-fn (nameOf (idx p))) ≡ just (blockFun (idx p) κ (lookupA blocks-all p))
  find-prog p =
    trans (if-false _ _ (dec-false (VFun.name mainV ≟ᴱ e-fn (nameOf (idx p)))
                           (λ q → <-irrefl (sym (nameOf-inj (e-fn-inj q))) (idx< p))))
          (find-block (allK U) blocks-all 0 p)
