-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLTop — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★★★ THE FOUR OBLIGATIONS of wave 4's shape report, over an ABSTRACT
-- universe `U` and program `VP` (D700):
--   (O1) `lowSh`  : every key's image-code function has `Shape`, given
--                   `CallH` (the direct calls' check);
--   (O2) `lowRet` : its returns are its key's result words (no `CallH`:
--                   no circularity, `CallH` is built from `lowRet`);
--   (O3) `mainSh` : main's `Shape` (given `CallH`), main a variable code;
--   (O4) `mainRet`: main returns nothing.
-- A function the builder made from no blocks (`fun-ok`): its blocks are
-- the run's region, scoped at the run's ghost scopes (`lookupS Ss`), so
-- `closed-of` gives `Closed`; the rest is each check, entry and blocks.
-- A trampoline key's code starts with its cell part: `leave` (`blk-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLTop (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
open import Data.Bool.ListAction using (all)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (LTy; One)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Code fmt bw using (Sh; _∣_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty; module In)
open import Once.LinCore.VCode fmt using (VFun; module VFun; VBlock; module VBlock; VCode; ret; leave)
open import Once.LinCore.VAlloc fmt using (blockAt)
open import Once.LinCore.VCheckSound fmt using (codeT; callsC; allI; retC; retF; uniqB)
open import Once.LinCore.VShScope fmt using (_⊆_; BlocksSc; closed-of)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.NoCell fmt ans bw using (NoCellC; block-nc)
open import Once.LinCore.VShLBase fmt bw {FSm}
open import Once.LinCore.VShLow fmt ans bw {FSm} using (module Lw)
import Once.LinCore.VPvAll
import Once.LinCore.VPvFix

private
  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

-- a return of `w` names, at `just w`
ret-ok : ∀ (a : List ℕ) {w} → length a ≡ w → retC (just w) (ret a) ≡ true
ret-ok a refl = ≡ᵇ-refl (length a)

module Tp (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open Lowering U ncty
  open Once.LinCore.VPvAll.P fmt {FSm} ldConst k ro VP (Once.LinCore.VPvFix.fix-ok fmt) using (Shape)

  -- a region's block at a label: good at the label's ghost scope
  goodR-at : ∀ {bs S R Ss} → GoodR bs S R Ss → ∀ l {b} → blockAt R l ≡ just b → GoodB bs S (lookupS Ss l) b
  goodR-at (g ∷ r) zero    refl = g
  goodR-at (g ∷ r) (suc l) e    = goodR-at r l e

  -- a check of every block of a region
  goodR-all : ∀ {bs S R Ss} (p : VBlock ℕ → Bool) → (∀ {s b} → GoodB bs S s b → p b ≡ true) → GoodR bs S R Ss → all p R ≡ true
  goodR-all p h []      = refl
  goodR-all p h (g ∷ r) = ∧-i (h g) (goodR-all p h r)

  -- ★★ a function the builder made, from no blocks: its shape (under `CallH`), its returns
  fun-ok : ∀ x ps (r : VCode ℕ × St) → Run (λ _ _ → ⊤) [] ps r → (CallH → Shape (mkFun x ps r)) × retF mr (mkFun x ps r) ≡ true
  fun-ok x ps r (run R Ss ln fr ok) =
    (λ ch → closed-of (mkFun x ps r) S bsc (GoodC.sc GC) , uq , tg , ∧-i (GoodC.cl GC ch) (goodR-all _ (λ g → GoodC.cl (proj₂ g) ch) gR) , ai)
    , ∧-i (GoodC.rt GC) (goodR-all _ (λ g → GoodC.rt (proj₂ g)) gR)
    where
      bs = St.blks (proj₂ r)
      S = lookupS Ss
      G = ok bs S tt (subst (λ z → AgB z 0 R) (sym fr) (agB-self [] R)) (agS-self Ss)
      GC = proj₁ G
      gR : GoodR bs S bs Ss
      gR = subst (λ z → GoodR bs S z Ss) (sym fr) (proj₂ G)
      bsc : BlocksSc S bs
      bsc l e = GoodC.sc (proj₂ (goodR-at gR l e))
      uq = goodR-all (λ b → uniqB (VBlock.params b)) proj₁ gR
      tg = ∧-i (GoodC.tg GC) (goodR-all (λ b → codeT bs (VBlock.body b)) (λ g → GoodC.tg (proj₂ g)) gR)
      ai = ∧-i (GoodC.op GC) (goodR-all _ (λ g → GoodC.op (proj₂ g)) gR)

  -- the block's end: the result's words returned
  kret-ok : ∀ {Es B} → mr ≡ just (wsz B) → KH (λ _ _ → ⊤) [] (λ (nT : Nms (Es ∣ B ∷ [])) σ → ret (topO nT) , σ)
  kret-ok {B = B} eq (v ∥ₙ (a ∷ [])) σ D (ov , ((sa , la) , tt)) _ =
    run-none σ refl (λ _ _ _ → gc sa refl (λ _ → refl) refl (subst (λ m → retC m (ret a) ≡ true) (sym eq) (ret-ok a la)))

  -- main's end: the leave
  kleave-ok : ∀ {T} → KH (λ _ _ → ⊤) [] (λ (_ : Nms T) σ → leave , σ)
  kleave-ok nT σ D _ _ = run-leave σ

  open Lw U ncty ldConst VP mr using (lowC-ok)

  -- ★ a key's code at its block's names: a trampoline's cell part `leave`, every other cell-free
  blk-run : ∀ {σ} (κ : Key σ) (ev : In.CIn U (blockᴵ κ)) nm σ₀ D → mr ≡ just (wsz (BSig.cod σ)) → OkN D nm
          → Run (λ _ _ → ⊤) (St.blks σ₀) D (lowC nm (blockᴵ κ) ev (λ nT σ → ret (topO nT) , σ) σ₀)
  blk-run κ@(kbody1 _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kbodyω _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kfold _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kbfold _ _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kobs _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kcopy _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kfree _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run (ktr1 _ _ _) ev nm σ₀ D eq ok = run-leave σ₀
  blk-run (ktrω _ _ _) ev nm σ₀ D eq ok = run-leave σ₀
  blk-run (ktro _ _ _) ev nm σ₀ D eq ok = run-leave σ₀
  blk-run (ktrc _ _) ev nm σ₀ D eq ok = run-leave σ₀
  blk-run (ktrf _ _) ev nm σ₀ D eq ok = run-leave σ₀

  -- ★★ a key's block function
  block-ok : ∀ {σ} j (κ : Key σ) e → mr ≡ just (wsz (BSig.cod σ))
           → (CallH → Shape (lowBlock j κ e)) × retF mr (lowBlock j κ e) ≡ true
  block-ok {bsig nothing A B} j κ e eq =
    fun-ok (e-fn (nameOf j)) r₁ _ (blk-run κ e ([] ∥ₙ (r₁ ∷ [])) (proj₂ (freshN (wsz A) st₀)) r₁ eq
                                      (tt , ((⊆-refl , len-freshV (wsz A) (St.fresh st₀)) , tt)))
    where r₁ = proj₁ (freshN (wsz A) st₀)
  block-ok {bsig (just E) A B} j κ e eq =
    fun-ok (e-fn (nameOf j)) (r₁ ++ q₁) _
      (blk-run κ e ((r₁ ∷ []) ∥ₙ (q₁ ∷ [])) (proj₂ (freshN (wsz A) (proj₂ (freshN (wsz E) st₀)))) (r₁ ++ q₁) eq
         (((⊆-l r₁ {q₁} ⊆-refl , len-freshV (wsz E) (St.fresh st₀)) , tt)
         , ((⊆-r r₁ {q₁} ⊆-refl , len-freshV (wsz A) (St.fresh (proj₂ (freshN (wsz E) st₀)))) , tt)))
    where
      r₁ = proj₁ (freshN (wsz E) st₀)
      q₁ = proj₁ (freshN (wsz A) (proj₂ (freshN (wsz E) st₀)))

  -- ★★ main: any cell-free code from the start's names, its end the leave
  main-ok : ∀ x {T} (c : Codeᴵ (One ∷ [] ∣ One ∷ []) T) ev → NoCellC c
          → (CallH → Shape (mkFun x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀)))
            × retF mr (mkFun x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀)) ≡ true
  main-ok x c ev nc =
    fun-ok x [] _ (lowC-ok c (([] ∷ []) ∥ₙ ([] ∷ [])) ev _ st₀ nc (((⊆-[] , refl) , tt) , ((⊆-[] , refl) , tt)) ⊆-[] kleave-ok)

------------------------------------------------------------------------
-- ★★★ THE OBLIGATIONS, each at its own return width
------------------------------------------------------------------------

module Ob (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (VP : List (VFun ℕ)) where
  open Lowering U ncty
  open Once.LinCore.VPvAll.P fmt {FSm} ldConst k ro VP (Once.LinCore.VPvFix.fix-ok fmt) using (Shape)
  -- (`CallH` does not read the return width: any instance's)
  open L U ncty ldConst VP nothing using (CallH)

  -- (O2)
  lowRet : ∀ {σ} j (κ : Key σ) e → retF (just (wsz (BSig.cod σ))) (lowBlock j κ e) ≡ true
  lowRet {σ} j κ e = proj₂ (Tp.block-ok U ncty ldConst k ro VP (just (wsz (BSig.cod σ))) j κ e refl)

  -- (O1)
  lowSh : CallH → ∀ {σ} j (κ : Key σ) e → Shape (lowBlock j κ e)
  lowSh ch {σ} j κ e = proj₁ (Tp.block-ok U ncty ldConst k ro VP (just (wsz (BSig.cod σ))) j κ e refl) ch

  -- (O3), (O4): main, its code a variable (a user substitutes `ProgramV.mainV`'s, D700)
  mainSh : CallH → ∀ x {T} (c : Codeᴵ (One ∷ [] ∣ One ∷ []) T) ev → NoCellC c
         → Shape (mkFun x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀))
  mainSh ch x c ev nc = proj₁ (Tp.main-ok U ncty ldConst k ro VP nothing x c ev nc) ch

  mainRet : ∀ x {T} (c : Codeᴵ (One ∷ [] ∣ One ∷ []) T) ev → NoCellC c
          → retF nothing (mkFun x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀)) ≡ true
  mainRet x c ev nc = proj₂ (Tp.main-ok U ncty ldConst k ro VP nothing x c ev nc)
