-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Lowering.FindFunction (was `VFind`, T4b) — plan 0.159 R2b (D696): ★ A BLOCK'S NAME FINDS ITS
-- FUNCTION. In VLower's program (`ProgramV.funsOf`: each block's function,
-- `e-fn (nameOf j)`, then its trampolines, `e-thunk`), the call of block
-- `j`'s name (`VCode.Compile.Lower.lowI`'s `vcall (nameOf (idx κ∈))`) finds block `j`'s
-- function (`blockFun`): what a call step's `findFn` reads.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_)
open import Data.Nat.Properties using (+-identityʳ; +-suc; <-irrefl; m<m+n)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just; nothing)
import Data.Maybe
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Data.Empty
open import Relation.Nullary using (¬_; does)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.CCC.Label using (e-fn; _≟ᴱ_)

module Once.LinCore.VCode.Lowering.FindFunction
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; _⊗t_; shapeF; lentOn)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; nameR; nameA; idx; fam-r; fam-b; fam-a)
open import Once.LinCore.LabelsI fmt ans bw using (nameOf-inj; nameF-inj)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; monoidWhy; lent-no-arm)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead; lentBack; lent?; storeOr; monoidVerdict; forward-monoid)
open import Once.LinCore.CoreOpt.Recognise.Store fmt using (storeFold?)
import Once.LinCore.VCode.Lowering.BlockChoice
open import Once.LinCore.VCode.Lowering.ArmCases fmt bw using (module Arms)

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
  open Lowering U ncty using (blockFun; lentArmOr; lowBlock; tramp; monoidFoldFun; lentFoldFun; trampCm; trampFm;
                              armOr; recMore; recNamed; recFns; accMore; accNamed; accFn₀)
  open In U using (BIn; lookupA)
  open Once.LinCore.VCode.Lowering.BlockChoice.Choice fmt ans bw U ncty using (block-sum)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)

  -- a block's function is named by its index
  name-low : ∀ {σ} j (κ : Key σ) e → VFun.name (lowBlock j κ e) ≡ e-fn (nameOf j)
  name-low {bsig nothing A B}  j κ e = refl
  name-low {bsig (just E) A B} j κ e = refl

  -- ★ a block's function is named by its index, whichever its arm
  name-block : ∀ {σ} j (κ : Key σ) e → VFun.name (blockFun j κ e) ≡ e-fn (nameOf j)
  name-block j κ e = Arms.blockFun-p U ncty {λ g → VFun.name g ≡ e-fn (nameOf j)} j κ e (λ _ _ _ _ → refl) (name-low j κ e)

  -- a trampoline is a thunk: no function's name
  Thunk : VFun ℕ → Set
  Thunk g = ∀ n → does (VFun.name g ≟ᴱ e-fn n) ≡ false

  private
    allIf : ∀ (b : Bool) (xs : List (VFun ℕ)) → All Thunk xs → All Thunk (if b then xs else [])
    allIf true  xs a = a
    allIf false xs a = []

  -- (G1) a cell's copy or free trampoline, its type flat or not
  thunkC : ∀ j T₀ m → Thunk (trampCm j T₀ m)
  thunkC j T₀ m = λ _ → refl

  thunkF : ∀ j T₀ m → Thunk (trampFm j T₀ m)
  thunkF j T₀ m = λ _ → refl

  tramp-thunk : ∀ {σ} j (κ : Key σ) → All Thunk (tramp j κ)
  tramp-thunk j (kbody1 _ _ _)   = (λ _ → refl) ∷ []
  tramp-thunk j (kbodyω _ _ _)   = (λ _ → refl) ∷ []
  tramp-thunk j (kobs _ _ _)     = (λ _ → refl) ∷ []
  tramp-thunk j (kcopy T₀)       = allIf _ _ (thunkC j T₀ (flatK? (kcopy T₀)) ∷ [])
  tramp-thunk j (kfree T₀)       = allIf _ _ (thunkF j T₀ (flatK? (kfree T₀)) ∷ [])
  tramp-thunk j (kfold _ _ _)    = []
  tramp-thunk j (kbfold _ _ _ _) = []
  tramp-thunk j (ktr1 _ _ _)     = []
  tramp-thunk j (ktrω _ _ _)     = []
  tramp-thunk j (ktro _ _ _)     = []
  tramp-thunk j (ktrc _ _)       = []
  tramp-thunk j (ktrf _ _)       = []

  -- one function passed over, one found: over variables, so no lookup is ever evaluated (D700: `findFn`
  -- of the concrete program, reduced to compare, evaluates `mainV`'s name over the whole universe)
  skip1 : ∀ g fs x → does (VFun.name g ≟ᴱ x) ≡ false → findFn (g ∷ fs) x ≡ findFn fs x
  skip1 g fs x e = if-false (just g) (findFn fs x) e

  hit1 : ∀ g fs x → does (VFun.name g ≟ᴱ x) ≡ true → findFn (g ∷ fs) x ≡ just g
  hit1 g fs x e = if-true (just g) (findFn fs x) e

  -- thunks are passed over
  skip : ∀ xs ys n → All Thunk xs → findFn (xs ++ ys) (e-fn n) ≡ findFn ys (e-fn n)
  skip []       ys n []       = refl
  skip (g ∷ xs) ys n (t ∷ ts) = trans (skip1 g (xs ++ ys) (e-fn n) (t n)) (skip xs ys n ts)

  -- (arm 2 B) the tree recursion's own functions are named `nameR j`
  recMore-named : ∀ j m → All (λ g → VFun.name g ≡ e-fn (nameR j)) (recMore j m)
  recMore-named j (just (_ ∷ gs)) = go gs
    where
      go : ∀ gs → All (λ g → VFun.name g ≡ e-fn (nameR j)) (Data.List.map (recNamed j) gs)
      go []       = []
      go (g ∷ gs) = refl ∷ go gs
  recMore-named j (just [])       = []
  recMore-named j nothing         = []

  -- …and passed over: their names, `nameR j`, are no block's
  skipR : ∀ j m ys n → findFn (recMore j m ++ ys) (e-fn (nameOf n)) ≡ findFn ys (e-fn (nameOf n))
  skipR j (just (_ ∷ gs)) ys n = go gs
    where
      go : ∀ gs → findFn (Data.List.map (recNamed j) gs ++ ys) (e-fn (nameOf n)) ≡ findFn ys (e-fn (nameOf n))
      go []       = refl
      go (g ∷ gs) =
        trans (skip1 (recNamed j g) (Data.List.map (recNamed j) gs ++ ys) (e-fn (nameOf n))
                (dec-false (e-fn (nameR j) ≟ᴱ e-fn (nameOf n)) (λ q → fam (proj₁ (nameF-inj {fam-r} {fam-b} {j} {n} (e-fn-inj {nameR j} {nameOf n} q))))))
              (go gs)
        where
          fam : fam-r ≡ fam-b → Data.Empty.⊥
          fam ()
  skipR j (just [])       ys n = refl
  skipR j nothing         ys n = refl

  -- (arm 3 B) a key's accumulator entry is named `nameA j` (`accNamed`)…
  accMore-named : ∀ {σ} j (κ : Key σ) → All (λ g → VFun.name g ≡ e-fn (nameA j)) (accMore j κ)
  accMore-named j κ = go (accFn₀ κ)
    where
      go : ∀ m → All (λ g → VFun.name g ≡ e-fn (nameA j)) (Data.Maybe.maybe′ (λ g → accNamed j g ∷ []) [] m)
      go (just g) = refl ∷ []
      go nothing  = []

  -- …and passed over by a block's name and a recursion's
  skipA : ∀ {σ} j (κ : Key σ) ys n → findFn (accMore j κ ++ ys) (e-fn (nameOf n)) ≡ findFn ys (e-fn (nameOf n))
  skipA j κ ys n = go (accFn₀ κ)
    where
      fam : fam-a ≡ fam-b → Data.Empty.⊥
      fam ()
      go : ∀ m → findFn (Data.Maybe.maybe′ (λ g → accNamed j g ∷ []) [] m ++ ys) (e-fn (nameOf n)) ≡ findFn ys (e-fn (nameOf n))
      go (just g) = skip1 (accNamed j g) ys (e-fn (nameOf n))
                      (dec-false (e-fn (nameA j) ≟ᴱ e-fn (nameOf n)) (λ q → fam (proj₁ (nameF-inj {fam-a} {fam-b} {j} {n} (e-fn-inj {nameA j} {nameOf n} q)))))
      go nothing  = refl

  skipAR : ∀ {σ} j (κ : Key σ) ys n → findFn (accMore j κ ++ ys) (e-fn (nameR n)) ≡ findFn ys (e-fn (nameR n))
  skipAR j κ ys n = go (accFn₀ κ)
    where
      fam : fam-a ≡ fam-r → Data.Empty.⊥
      fam ()
      go : ∀ m → findFn (Data.Maybe.maybe′ (λ g → accNamed j g ∷ []) [] m ++ ys) (e-fn (nameR n)) ≡ findFn ys (e-fn (nameR n))
      go (just g) = skip1 (accNamed j g) ys (e-fn (nameR n))
                      (dec-false (e-fn (nameA j) ≟ᴱ e-fn (nameR n)) (λ q → fam (proj₁ (nameF-inj {fam-a} {fam-r} {j} {n} (e-fn-inj {nameA j} {nameR n} q)))))
      go nothing  = refl

  -- ★★ block `j + idx p`'s name finds its function
  find-block : ∀ ks (es : All BIn ks) j {σ} {κ : Key σ} (p : (σ , κ) ∈ ks)
             → findFn (funsOf ks es j) (e-fn (nameOf (j + idx p))) ≡ just (blockFun (j + idx p) κ (lookupA es p))
  find-block ((σ , κ) ∷ ks) (e ∷ es) j (here refl) =
    subst (λ i → findFn (funsOf ((σ , κ) ∷ ks) (e ∷ es) j) (e-fn (nameOf i)) ≡ just (blockFun i κ e)) (sym (+-identityʳ j))
      (hit1 (blockFun j κ e) (accMore j κ ++ recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameOf j)) (dec-true (VFun.name (blockFun j κ e) ≟ᴱ e-fn (nameOf j)) (name-block j κ e)))
  find-block ((σ′ , κ′) ∷ ks) (e ∷ es) j {κ = κ} (there p) =
    trans (skip1 (blockFun j κ′ e) (accMore j κ′ ++ recMore j (recFns j κ′) ++ tramp j κ′ ++ funsOf ks es (suc j)) (e-fn (nameOf (j + suc (idx p))))
            (dec-false (VFun.name (blockFun j κ′ e) ≟ᴱ e-fn (nameOf (j + suc (idx p))))
                           (λ q → ne (nameOf-inj {j} {j + suc (idx p)} (e-fn-inj {nameOf j} {nameOf (j + suc (idx p))} (trans (sym (name-block j κ′ e)) q))))))
      (trans (skipA j κ′ (recMore j (recFns j κ′) ++ tramp j κ′ ++ funsOf ks es (suc j)) (j + suc (idx p)))
      (trans (skipR j (recFns j κ′) (tramp j κ′ ++ funsOf ks es (suc j)) (j + suc (idx p)))
      (trans (skip (tramp j κ′) (funsOf ks es (suc j)) _ (tramp-thunk j κ′))
        (subst (λ i → findFn (funsOf ks es (suc j)) (e-fn (nameOf i)) ≡ just (blockFun i κ (lookupA es p)))
               (sym (+-suc j (idx p))) (find-block ks es (suc j) p)))))
    where
      ne : ¬ j ≡ j + suc (idx p)
      ne q = <-irrefl q (m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))

  private
    idx< : ∀ {A : Set} {x : A} {xs} (p : x ∈ xs) → idx p < Data.List.length xs
    idx< (here _)  = Data.Nat.s≤s Data.Nat.z≤n
    idx< (there p) = Data.Nat.s≤s (idx< p)

  -- from index 0, over variables (so the `0 +` goes without evaluating a program)
  find-block0 : ∀ ks (es : All BIn ks) {σ} {κ : Key σ} (p : (σ , κ) ∈ ks)
              → findFn (funsOf ks es 0) (e-fn (nameOf (idx p))) ≡ just (blockFun (idx p) κ (lookupA es p))
  find-block0 ks es p = find-block ks es 0 p

  -- ★★ D699: in the whole program (`mainV ∷ vprog`, its blocks spelled out: D700, `findFn` of the
  -- concrete program is never reduced to compare), a block's name finds its function: `mainV`'s name
  -- (`nameOf (length (allK U))`) is past every block's
  find-prog : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U)
            → findFn (mainV ∷ funsOf (allK U) blocks-all 0) (e-fn (nameOf (idx p))) ≡ just (blockFun (idx p) κ (lookupA blocks-all p))
  find-prog p =
    trans (skip1 mainV (funsOf (allK U) blocks-all 0) (e-fn (nameOf (idx p)))
            (dec-false (VFun.name mainV ≟ᴱ e-fn (nameOf (idx p)))
              (λ q → <-irrefl (sym (nameOf-inj {length (allK U)} {idx p} (e-fn-inj {nameOf (length (allK U))} {nameOf (idx p)} q))) (idx< p))))
          (find-block0 (allK U) blocks-all p)

  -- (arm 2 B) the recursion's own functions, named `nameR j`, are passed over by another recursion's name…
  skipRR : ∀ j m ys n → ¬ j ≡ n → findFn (recMore j m ++ ys) (e-fn (nameR n)) ≡ findFn ys (e-fn (nameR n))
  skipRR j (just (_ ∷ gs)) ys n ne = go gs
    where
      go : ∀ gs → findFn (Data.List.map (recNamed j) gs ++ ys) (e-fn (nameR n)) ≡ findFn ys (e-fn (nameR n))
      go []       = refl
      go (g ∷ gs) =
        trans (skip1 (recNamed j g) (Data.List.map (recNamed j) gs ++ ys) (e-fn (nameR n))
                (dec-false (e-fn (nameR j) ≟ᴱ e-fn (nameR n)) (λ q → ne (proj₂ (nameF-inj {fam-r} {fam-r} {j} {n} (e-fn-inj {nameR j} {nameR n} q))))))
              (go gs)
  skipRR j (just [])       ys n ne = refl
  skipRR j nothing         ys n ne = refl

  -- ★★ (arm 2 B) the recursion's name at block `j + idx p` finds its function (the second the recursion gives)
  find-rec : ∀ ks (es : All BIn ks) j {σ} {κ : Key σ} (p : (σ , κ) ∈ ks) {o g gs}
           → recFns (j + idx p) κ ≡ just (o ∷ g ∷ gs)
           → findFn (funsOf ks es j) (e-fn (nameR (j + idx p))) ≡ just (recNamed (j + idx p) g)
  find-rec ((σ , κ) ∷ ks) (e ∷ es) j (here refl) {o} {g} {gs} q =
    trans (skip1 (blockFun j κ e) (accMore j κ ++ recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameR (j + 0)))
            (dec-false (VFun.name (blockFun j κ e) ≟ᴱ e-fn (nameR (j + 0)))
              (λ q′ → fam (proj₁ (nameF-inj {fam-b} {fam-r} {j} {j + 0} (e-fn-inj {nameOf j} {nameR (j + 0)} (trans (sym (name-block j κ e)) q′)))))))
      (trans (skipAR j κ (recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (j + 0))
      (subst (λ i → findFn (recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameR i)) ≡ just (recNamed i g)) (sym (+-identityʳ j))
        (cong (λ m → findFn (recMore j m ++ tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameR j))) (subst (λ i → recFns i κ ≡ just (o ∷ g ∷ gs)) (+-identityʳ j) q)
          ◾ hit1 (recNamed j g) (Data.List.map (recNamed j) gs ++ tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameR j)) (dec-true (e-fn (nameR j) ≟ᴱ e-fn (nameR j)) refl))))
    where
      fam : fam-b ≡ fam-r → Data.Empty.⊥
      fam ()
      _◾_ : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
      _◾_ = trans
  find-rec ((σ′ , κ′) ∷ ks) (e ∷ es) j {κ = κ} (there p) {o} {g} {gs} q =
    trans (skip1 (blockFun j κ′ e) (accMore j κ′ ++ recMore j (recFns j κ′) ++ tramp j κ′ ++ funsOf ks es (suc j)) (e-fn (nameR (j + suc (idx p))))
            (dec-false (VFun.name (blockFun j κ′ e) ≟ᴱ e-fn (nameR (j + suc (idx p))))
              (λ q′ → fam (proj₁ (nameF-inj {fam-b} {fam-r} {j} {j + suc (idx p)} (e-fn-inj {nameOf j} {nameR (j + suc (idx p))} (trans (sym (name-block j κ′ e)) q′)))))))
      (trans (skipAR j κ′ (recMore j (recFns j κ′) ++ tramp j κ′ ++ funsOf ks es (suc j)) (j + suc (idx p)))
      (trans (skipRR j (recFns j κ′) (tramp j κ′ ++ funsOf ks es (suc j)) (j + suc (idx p)) ne)
      (trans (skip (tramp j κ′) (funsOf ks es (suc j)) _ (tramp-thunk j κ′))
        (subst (λ i → findFn (funsOf ks es (suc j)) (e-fn (nameR i)) ≡ just (recNamed i g))
               (sym (+-suc j (idx p))) (find-rec ks es (suc j) p (subst (λ i → recFns i κ ≡ just (o ∷ g ∷ gs)) (+-suc j (idx p)) q))))))
    where
      fam : fam-b ≡ fam-r → Data.Empty.⊥
      fam ()
      ne : ¬ j ≡ j + suc (idx p)
      ne q′ = <-irrefl q′ (m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))

  -- …in the whole program
  find-prog-rec : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {o g gs} → recFns (idx p) κ ≡ just (o ∷ g ∷ gs)
                → findFn (mainV ∷ funsOf (allK U) blocks-all 0) (e-fn (nameR (idx p))) ≡ just (recNamed (idx p) g)
  find-prog-rec p q =
    trans (skip1 mainV (funsOf (allK U) blocks-all 0) (e-fn (nameR (idx p)))
            (dec-false (VFun.name mainV ≟ᴱ e-fn (nameR (idx p)))
              (λ q′ → fam (proj₁ (nameF-inj {fam-b} {fam-r} {length (allK U)} {idx p} (e-fn-inj {nameOf (length (allK U))} {nameR (idx p)} q′))))))
          (find-rec (allK U) blocks-all 0 p q)
    where
      fam : fam-b ≡ fam-r → Data.Empty.⊥
      fam ()

  -- the whole program, named here once (D700): a user instantiates with `Prog` and `find-fold`, so no
  -- two spellings of it are ever compared (that reduces `mainV`, its whole code: minutes)
  Prog : List (VFun ℕ)
  Prog = mainV ∷ funsOf (allK U) blocks-all 0

  -- ★★ a recognised fold's name finds the arm, in the whole program (no block evidence in the statement)
  find-fold : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK U) {r}
            → monoidFold? ds′ F alg ≡ just r
            → findFn Prog (e-fn (nameOf (idx p))) ≡ just (monoidFoldFun (idx p) (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)
  find-fold ds′ F alg p q = trans (find-prog p) (cong just (block-sum (idx p) ds′ F alg (lookupA blocks-all p) q))

  -- (arm 3 B) another key's accumulator entry is passed over by an accumulator's name…
  skipAA : ∀ {σ} j (κ : Key σ) ys n → ¬ j ≡ n → findFn (accMore j κ ++ ys) (e-fn (nameA n)) ≡ findFn ys (e-fn (nameA n))
  skipAA j κ ys n ne = go (accFn₀ κ)
    where
      go : ∀ m → findFn (Data.Maybe.maybe′ (λ g → accNamed j g ∷ []) [] m ++ ys) (e-fn (nameA n)) ≡ findFn ys (e-fn (nameA n))
      go (just g) = skip1 (accNamed j g) ys (e-fn (nameA n))
                      (dec-false (e-fn (nameA j) ≟ᴱ e-fn (nameA n)) (λ q → ne (proj₂ (nameF-inj {fam-a} {fam-a} {j} {n} (e-fn-inj {nameA j} {nameA n} q)))))
      go nothing  = refl

  -- …and so are a recursion's functions
  skipRA : ∀ j m ys n → findFn (recMore j m ++ ys) (e-fn (nameA n)) ≡ findFn ys (e-fn (nameA n))
  skipRA j (just (_ ∷ gs)) ys n = go gs
    where
      fam : fam-r ≡ fam-a → Data.Empty.⊥
      fam ()
      go : ∀ gs → findFn (Data.List.map (recNamed j) gs ++ ys) (e-fn (nameA n)) ≡ findFn ys (e-fn (nameA n))
      go []       = refl
      go (g ∷ gs) =
        trans (skip1 (recNamed j g) (Data.List.map (recNamed j) gs ++ ys) (e-fn (nameA n))
                (dec-false (e-fn (nameR j) ≟ᴱ e-fn (nameA n)) (λ q → fam (proj₁ (nameF-inj {fam-r} {fam-a} {j} {n} (e-fn-inj {nameR j} {nameA n} q))))))
              (go gs)
  skipRA j (just [])       ys n = refl
  skipRA j nothing         ys n = refl

  -- ★★ (arm 3 B) the accumulator entry's name at block `j + idx p` finds its function
  find-acc : ∀ ks (es : All BIn ks) j {σ} {κ : Key σ} (p : (σ , κ) ∈ ks) {g}
           → accFn₀ κ ≡ just g
           → findFn (funsOf ks es j) (e-fn (nameA (j + idx p))) ≡ just (accNamed (j + idx p) g)
  find-acc ((σ , κ) ∷ ks) (e ∷ es) j (here refl) {g} q =
    trans (skip1 (blockFun j κ e) (accMore j κ ++ recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameA (j + 0)))
            (dec-false (VFun.name (blockFun j κ e) ≟ᴱ e-fn (nameA (j + 0)))
              (λ q′ → fam (proj₁ (nameF-inj {fam-b} {fam-a} {j} {j + 0} (e-fn-inj {nameOf j} {nameA (j + 0)} (trans (sym (name-block j κ e)) q′)))))))
      (subst (λ i → findFn (accMore j κ ++ recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameA i)) ≡ just (accNamed i g))
             (sym (+-identityʳ j))
        (trans (cong (λ m → findFn (Data.Maybe.maybe′ (λ g′ → accNamed j g′ ∷ []) [] m ++ recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j))
                                   (e-fn (nameA j))) q)
               (hit1 (accNamed j g) (recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameA j))
                     (dec-true (e-fn (nameA j) ≟ᴱ e-fn (nameA j)) refl))))
    where
      fam : fam-b ≡ fam-a → Data.Empty.⊥
      fam ()
  find-acc ((σ′ , κ′) ∷ ks) (e ∷ es) j {κ = κ} (there p) {g} q =
    trans (skip1 (blockFun j κ′ e) (accMore j κ′ ++ recMore j (recFns j κ′) ++ tramp j κ′ ++ funsOf ks es (suc j)) (e-fn (nameA (j + suc (idx p))))
            (dec-false (VFun.name (blockFun j κ′ e) ≟ᴱ e-fn (nameA (j + suc (idx p))))
              (λ q′ → fam (proj₁ (nameF-inj {fam-b} {fam-a} {j} {j + suc (idx p)} (e-fn-inj {nameOf j} {nameA (j + suc (idx p))} (trans (sym (name-block j κ′ e)) q′)))))))
      (trans (skipAA j κ′ (recMore j (recFns j κ′) ++ tramp j κ′ ++ funsOf ks es (suc j)) (j + suc (idx p)) ne)
      (trans (skipRA j (recFns j κ′) (tramp j κ′ ++ funsOf ks es (suc j)) (j + suc (idx p)))
      (trans (skip (tramp j κ′) (funsOf ks es (suc j)) _ (tramp-thunk j κ′))
        (subst (λ i → findFn (funsOf ks es (suc j)) (e-fn (nameA i)) ≡ just (accNamed i g))
               (sym (+-suc j (idx p))) (find-acc ks es (suc j) p q)))))
    where
      fam : fam-b ≡ fam-a → Data.Empty.⊥
      fam ()
      ne : ¬ j ≡ j + suc (idx p)
      ne q′ = <-irrefl q′ (m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))

  -- …in the whole program
  find-prog-acc : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                → findFn Prog (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)
  find-prog-acc p q =
    trans (skip1 mainV (funsOf (allK U) blocks-all 0) (e-fn (nameA (idx p)))
            (dec-false (VFun.name mainV ≟ᴱ e-fn (nameA (idx p)))
              (λ q′ → fam (proj₁ (nameF-inj {fam-b} {fam-a} {length (allK U)} {idx p} (e-fn-inj {nameOf (length (allK U))} {nameA (idx p)} q′))))))
          (find-acc (allK U) blocks-all 0 p q)
    where
      fam : fam-b ≡ fam-a → Data.Empty.⊥
      fam ()

