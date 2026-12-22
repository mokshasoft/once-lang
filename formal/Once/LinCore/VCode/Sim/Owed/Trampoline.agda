-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Owed.Trampoline (was `VTFnOwed`, T4b) — plan 0.159 (D740): ★ A TRAMPOLINE IS FOUND UNDER
-- ITS INDEX'S THUNK NAME. `VCode.Sim.Base.Assembly.BB.Owed.o-tfn` at the lowering's program
-- (`VCode.Sim.Owed.Function.F.Prog`: each block's function and its
-- trampolines). Block `j`'s trampoline (`Lowering.tramp j κ`, made by
-- `tfun j`) is named `e-thunk (tl j)`; main and every block function are
-- named `e-fn _`, and another index's trampolines `e-thunk (tl j′)` with
-- `j′ ≠ j` (`tl` injective by `LabelsI.nameOf-inj`), so the walk passes
-- them all and stops at it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.Nat.Properties using (+-identityʳ; +-suc; <-irrefl; m<m+n)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_; does)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue)
open import Once.CCC.Label using (EntryId; LabelId; e-fn; e-thunk; _≟ᴱ_)

module Once.LinCore.VCode.Sim.Owed.Trampoline
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw using (Key; BSig; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Lower fmt bw using (idx; tl; nameR; nameA)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; module ProgramV)
open import Once.LinCore.LabelsI fmt ans bw using (nameOf-inj)
import Once.LinCore.VCode.Lowering.FindFunction
import Once.LinCore.VCode.Sim.Owed.Function

private
  e-thunk-inj : ∀ {a b} → e-thunk a ≡ e-thunk b → a ≡ b
  e-thunk-inj refl = refl

  -- (`Lower.tl`: the owner is the index's name)
  tl-inj : ∀ {a b} → tl a ≡ tl b → a ≡ b
  tl-inj {a} {b} e = nameOf-inj {a} {b} (cong LabelId.owner e)

  fn≢thunk : ∀ {n l} → ¬ e-fn n ≡ e-thunk l
  fn≢thunk ()

  head1 : ∀ {A : Set} {P : A → Set} {x : A} → All P (x ∷ []) → P x
  head1 (px ∷ []) = px

module T {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (blockFun; tramp; recMore; recFns; accMore)
  open In U using (BIn)
  open ProgramV ds f (univ ds f) refl using (funsOf; mainV)
  open Once.LinCore.VCode.Lowering.FindFunction.FB fmt ans bw ds f {FS} ldConst fr using (skip1; hit1; name-block; recMore-named; accMore-named)
  open Once.LinCore.VCode.Sim.Owed.Function.F fmt ans bw {FS} ds f ldConst fr wordOf using (Prog)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)

  -- block `j`'s trampolines are named by its index's thunk
  Named : ℕ → VFun ℕ → Set
  Named j g = VFun.name g ≡ e-thunk (tl j)

  private
    allIf : ∀ j (b : Bool) (xs : List (VFun ℕ)) → All (Named j) xs → All (Named j) (if b then xs else [])
    allIf j true  xs a = a
    allIf j false xs a = []

  tramp-named : ∀ {σ} j (κ : Key σ) → All (Named j) (tramp j κ)
  tramp-named j (kbody1 _ _ _)   = refl ∷ []
  tramp-named j (kbodyω _ _ _)   = refl ∷ []
  tramp-named j (kobs _ _ _)     = refl ∷ []
  tramp-named j (kcopy _)        = allIf j _ _ (refl ∷ [])
  tramp-named j (kfree _)        = allIf j _ _ (refl ∷ [])
  tramp-named j (kfold _ _ _)    = []
  tramp-named j (kbfold _ _ _ _) = []
  tramp-named j (ktr1 _ _ _)     = []
  tramp-named j (ktrω _ _ _)     = []
  tramp-named j (ktro _ _ _)     = []
  tramp-named j (ktrc _ _)       = []
  tramp-named j (ktrf _ _)       = []

  -- the one trampoline of block `j` is named by `j`
  name-tr : ∀ {σ} j (κ : Key σ) {g} → tramp j κ ≡ g ∷ [] → Named j g
  name-tr j κ q = head1 (subst (All (Named j)) q (tramp-named j κ))

  -- functions not named `x` are passed over
  Miss : EntryId → VFun ℕ → Set
  Miss x g = does (VFun.name g ≟ᴱ x) ≡ false

  skipL : ∀ xs ys x → All (Miss x) xs → findFn (xs ++ ys) x ≡ findFn ys x
  skipL []       ys x []       = refl
  skipL (g ∷ xs) ys x (m ∷ ms) = trans (skip1 g (xs ++ ys) x m) (skipL xs ys x ms)

  -- another index's trampolines miss `j`'s thunk name
  miss-other : ∀ {j i} → ¬ j ≡ i → ∀ {g} → Named j g → Miss (e-thunk (tl i)) g
  miss-other {j} {i} ne {g} n =
    dec-false (VFun.name g ≟ᴱ e-thunk (tl i)) (λ q → ne (tl-inj {j} {i} (e-thunk-inj {tl j} {tl i} (trans (sym n) q))))

  miss-all : ∀ {j i} → ¬ j ≡ i → ∀ xs → All (Named j) xs → All (Miss (e-thunk (tl i))) xs
  miss-all ne []       []       = []
  miss-all ne (g ∷ xs) (n ∷ ns) = miss-other ne {g} n ∷ miss-all ne xs ns

  -- a block function misses every thunk name
  miss-block : ∀ {σ} j (κ : Key σ) e l → Miss (e-thunk l) (blockFun j κ e)
  miss-block j κ e l =
    dec-false (VFun.name (blockFun j κ e) ≟ᴱ e-thunk l) (λ q → fn≢thunk (trans (sym (name-block j κ e)) q))

  -- (arm 2 B) the tree recursion's own functions miss every thunk name
  miss-rec : ∀ j m l → All (Miss (e-thunk l)) (recMore j m)
  miss-rec j m l = go (recMore j m) (recMore-named j m)
    where
      go : ∀ xs → All (λ g → VFun.name g ≡ e-fn (nameR j)) xs → All (Miss (e-thunk l)) xs
      go []       []       = []
      go (g ∷ xs) (n ∷ ns) = dec-false (VFun.name g ≟ᴱ e-thunk l) (λ q → fn≢thunk (trans (sym n) q)) ∷ go xs ns

  -- (arm 3 B) a key's accumulator entry misses every thunk name
  miss-acc : ∀ {σ} j (κ : Key σ) l → All (Miss (e-thunk l)) (accMore j κ)
  miss-acc j κ l = go (accMore j κ) (accMore-named j κ)
    where
      go : ∀ xs → All (λ g → VFun.name g ≡ e-fn (nameA j)) xs → All (Miss (e-thunk l)) xs
      go []       []       = []
      go (g ∷ xs) (n ∷ ns) = dec-false (VFun.name g ≟ᴱ e-thunk l) (λ q → fn≢thunk (trans (sym n) q)) ∷ go xs ns

  -- at the block itself: its function passed, its trampoline found
  find-here : ∀ {σ} (κ : Key σ) ks (e : BIn (σ , κ)) (es : All BIn ks) j {g}
            → tramp j κ ≡ g ∷ [] → findFn (funsOf ((σ , κ) ∷ ks) (e ∷ es) j) (e-thunk (tl j)) ≡ just g
  find-here κ ks e es j {g} q =
    trans (skip1 (blockFun j κ e) (accMore j κ ++ recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (e-thunk (tl j)) (miss-block j κ e (tl j)))
      (trans (skipL (accMore j κ) (recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (e-thunk (tl j)) (miss-acc j κ (tl j)))
      (trans (skipL (recMore j (recFns j κ)) (tramp j κ ++ funsOf ks es (suc j)) (e-thunk (tl j)) (miss-rec j (recFns j κ) (tl j)))
      (trans (cong (λ l → findFn (l ++ funsOf ks es (suc j)) (e-thunk (tl j))) q)
        (hit1 g (funsOf ks es (suc j)) (e-thunk (tl j)) (dec-true (VFun.name g ≟ᴱ e-thunk (tl j)) (name-tr j κ q))))))

  private
    ne-suc : ∀ j i → ¬ j ≡ j + suc i
    ne-suc j i q = <-irrefl q (m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))

  -- ★★ block `j + idx p`'s trampoline is found under its thunk name
  find-tr : ∀ ks (es : All BIn ks) j {σ} {κ : Key σ} (p : (σ , κ) ∈ ks) {g}
          → tramp (j + idx p) κ ≡ g ∷ [] → findFn (funsOf ks es j) (e-thunk (tl (j + idx p))) ≡ just g
  find-tr ((σ , κ) ∷ ks) (e ∷ es) j (here refl) {g} =
    subst (λ i → tramp i κ ≡ g ∷ [] → findFn (funsOf ((σ , κ) ∷ ks) (e ∷ es) j) (e-thunk (tl i)) ≡ just g)
          (sym (+-identityʳ j)) (find-here κ ks e es j)
  find-tr ((σ′ , κ′) ∷ ks) (e ∷ es) j {κ = κ} (there p) {g} q =
    trans (skip1 (blockFun j κ′ e) (accMore j κ′ ++ recMore j (recFns j κ′) ++ tramp j κ′ ++ funsOf ks es (suc j)) (e-thunk (tl (j + suc (idx p))))
            (miss-block j κ′ e (tl (j + suc (idx p)))))
      (trans (skipL (accMore j κ′) (recMore j (recFns j κ′) ++ tramp j κ′ ++ funsOf ks es (suc j)) (e-thunk (tl (j + suc (idx p))))
               (miss-acc j κ′ (tl (j + suc (idx p)))))
      (trans (skipL (recMore j (recFns j κ′)) (tramp j κ′ ++ funsOf ks es (suc j)) (e-thunk (tl (j + suc (idx p))))
               (miss-rec j (recFns j κ′) (tl (j + suc (idx p)))))
      (trans (skipL (tramp j κ′) (funsOf ks es (suc j)) (e-thunk (tl (j + suc (idx p))))
               (miss-all (ne-suc j (idx p)) (tramp j κ′) (tramp-named j κ′)))
        (subst (λ i → tramp i κ ≡ g ∷ [] → findFn (funsOf ks es (suc j)) (e-thunk (tl i)) ≡ just g)
               (sym (+-suc j (idx p))) (find-tr ks es (suc j) p) q))))

  -- (D743) any program that is the blocks' functions
  o-tfn-via : ∀ (P : List (VFun ℕ)) (es : All BIn (allK U)) → P ≡ funsOf (allK U) es 0
            → ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) {g}
            → Lowering.tramp (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) κ ≡ g ∷ []
            → findFn P (e-thunk (tl (idx p))) ≡ just g
  o-tfn-via P es e p {g} q =
    subst (λ P′ → findFn P′ (e-thunk (tl (idx p))) ≡ just g) (sym e) (find-tr (allK U) es 0 p q)

  -- ★★ D740 `o-tfn` at `Pv = VCode.Sim.Owed.Function.F.Prog`. Main and the evidence list are `Prog`'s own, taken by
  -- unification (D700: `Prog`'s `blocks-all` against this module's copy is compared by evaluating the
  -- universe's evidence, 134 s; as metas, 0.1 s)
  o-tfn-proof : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) {g}
              → Lowering.tramp (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) κ ≡ g ∷ []
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-thunk (tl (idx p))) ≡ just g
  o-tfn-proof p q = o-tfn-via Prog _ refl p q
