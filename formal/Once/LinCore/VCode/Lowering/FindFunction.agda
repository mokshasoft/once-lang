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
open import Data.Product.Base using (_,_)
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
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.LabelsI fmt ans bw using (nameOf-inj)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold; mcase)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead; storeOr; monoidVerdict; forward-monoid)
open import Once.LinCore.CoreOpt.Recognise.Store fmt using (storeFold?)
open import Once.LinCore.VCode.Lowering.ArmCases fmt bw using (module Arms)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidWhy)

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
  open Lowering U ncty using (blockFun; monoidFoldOr; lentFoldOr; lowBlock; tramp; monoidFoldFun; lentFoldFun; trampCm; trampFm;
                              armOr)
  open In U using (BIn; lookupA)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)

  -- a block's function is named by its index
  name-low : ∀ {σ} j (κ : Key σ) e → VFun.name (lowBlock j κ e) ≡ e-fn (nameOf j)
  name-low {bsig nothing A B}  j κ e = refl
  name-low {bsig (just E) A B} j κ e = refl

  -- (plan 0.159 store arms, prototype) each arm's function is named by its index, as its fallback is
  -- ★ an owned fold's block function, whatever its verdict, is named by its index
  name-arm : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) e v
           → VFun.name (armOr ds′ j F {pa = pa} alg e v) ≡ e-fn (nameOf j)
  name-arm j ds′ F {pa = pa} alg e v =
    Arms.armOr-p U ncty {λ g → VFun.name g ≡ e-fn (nameOf j)} j ds′ F alg e v (λ _ _ _ → refl) (name-low j (kfold {at = pa} ds′ F alg) e)

  name-block : ∀ {σ} j (κ : Key σ) e → VFun.name (blockFun j κ e) ≡ e-fn (nameOf j)
  name-block j κ@(kfold ds′ F alg) e = name-arm j ds′ F alg e (verdictOf κ)
  name-block j κ@(kbody1 _ _ _)   e = name-low j κ e
  name-block j κ@(kbodyω _ _ _)   e = name-low j κ e
  name-block j κ@(kbfold ds′ F p alg) e = go (lentRead ds′ F alg)
    where
      go : ∀ m → VFun.name (lentFoldOr ds′ j F p alg e m) ≡ e-fn (nameOf j)
      go (just (mfold c g s hf)) = refl
      go (just (mcase c z))      = refl
      go nothing                 = name-low j κ e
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

  -- (G1) a cell's copy or free trampoline, its type flat or not
  thunkC : ∀ j T₀ m → Thunk (trampCm j T₀ m)
  thunkC j T₀ nothing  = λ _ → refl
  thunkC j T₀ (just _) = λ _ → refl

  thunkF : ∀ j T₀ m → Thunk (trampFm j T₀ m)
  thunkF j T₀ nothing  = λ _ → refl
  thunkF j T₀ (just _) = λ _ → refl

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

  -- ★★ block `j + idx p`'s name finds its function
  find-block : ∀ ks (es : All BIn ks) j {σ} {κ : Key σ} (p : (σ , κ) ∈ ks)
             → findFn (funsOf ks es j) (e-fn (nameOf (j + idx p))) ≡ just (blockFun (j + idx p) κ (lookupA es p))
  find-block ((σ , κ) ∷ ks) (e ∷ es) j (here refl) =
    subst (λ i → findFn (funsOf ((σ , κ) ∷ ks) (e ∷ es) j) (e-fn (nameOf i)) ≡ just (blockFun i κ e)) (sym (+-identityʳ j))
      (hit1 (blockFun j κ e) (tramp j κ ++ funsOf ks es (suc j)) (e-fn (nameOf j)) (dec-true (VFun.name (blockFun j κ e) ≟ᴱ e-fn (nameOf j)) (name-block j κ e)))
  find-block ((σ′ , κ′) ∷ ks) (e ∷ es) j {κ = κ} (there p) =
    trans (skip1 (blockFun j κ′ e) (tramp j κ′ ++ funsOf ks es (suc j)) (e-fn (nameOf (j + suc (idx p))))
            (dec-false (VFun.name (blockFun j κ′ e) ≟ᴱ e-fn (nameOf (j + suc (idx p))))
                           (λ q → ne (nameOf-inj {j} {j + suc (idx p)} (e-fn-inj {nameOf j} {nameOf (j + suc (idx p))} (trans (sym (name-block j κ′ e)) q))))))
      (trans (skip (tramp j κ′) (funsOf ks es (suc j)) _ (tramp-thunk j κ′))
        (subst (λ i → findFn (funsOf ks es (suc j)) (e-fn (nameOf i)) ≡ just (blockFun i κ (lookupA es p)))
               (sym (+-suc j (idx p))) (find-block ks es (suc j) p)))
    where
      ne : ¬ j ≡ j + suc (idx p)
      ne q = <-irrefl q (m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))

  -- the monoid arm is read before a store arm
  storeOr-fm : ∀ m r → storeOr m (forward-monoid r) ≡ forward-monoid r
  storeOr-fm (just _) r = refl
  storeOr-fm nothing  r = refl

  -- ★ a recognised fold's block function is the arm's
  block-sum : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) e {r}
            → monoidFold? ds′ F alg ≡ just r
            → blockFun j (kfold {at = pa} ds′ F alg) e
              ≡ monoidFoldFun j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r
  block-sum j ds′ F {pa = pa} alg e {r} q =
    trans (cong (λ m → armOr ds′ j F {pa = pa} alg e (just (storeOr (storeFold? ds′ F alg) (monoidVerdict m (monoidWhy ds′ F alg))))) q)
          (cong (λ v → armOr ds′ j F {pa = pa} alg e (just v)) (storeOr-fm (storeFold? ds′ F alg) r))

  -- ★ (T3b S6b) a lent fold read as an arm: its block function is the lent arm's
  block-lent : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) e {r}
             → lentRead ds′ F alg ≡ just r
             → blockFun j (kbfold {at = pa} ds′ F p alg) e ≡ lentFoldFun j (wsz E) r
  block-lent j ds′ F p alg e q = cong (lentFoldOr ds′ j F p alg e) q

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

  -- the whole program, named here once (D700): a user instantiates with `Prog` and `find-fold`, so no
  -- two spellings of it are ever compared (that reduces `mainV`, its whole code: minutes)
  Prog : List (VFun ℕ)
  Prog = mainV ∷ funsOf (allK U) blocks-all 0

  -- ★★ a recognised fold's name finds the arm, in the whole program (no block evidence in the statement)
  find-fold : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK U) {r}
            → monoidFold? ds′ F alg ≡ just r
            → findFn Prog (e-fn (nameOf (idx p))) ≡ just (monoidFoldFun (idx p) (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)
  find-fold ds′ F alg p q = trans (find-prog p) (cong just (block-sum (idx p) ds′ F alg (lookupA blocks-all p) q))

