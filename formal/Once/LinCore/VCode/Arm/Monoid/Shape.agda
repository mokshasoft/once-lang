-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Shape (was `ListSum.Shape`, `VShSum`, T4b) — plan 0.159, D743 item 4 (the lowering's half of
-- `pv`): ★ THE MONOID FOLD SCHEMA'S SHAPE (`VCode.Compile.Lower.monoidFoldFun`): its entry
-- closed, its blocks' parameters distinct, its jumps' targets there with
-- their arity, no direct call, its sigops (the recognised `Int` add) of two
-- arguments and one answer.
--
-- Its names are `wE + i` over the environment's width `wE`, abstract: a
-- name test `wE + i ≡ᵇ wE + j` is stuck, so the names are read as `nm i`
-- (`nm 0 = wE`) and their tests reduced to the indices' (`nm-eqb`). Every
-- other fact computes once the nil constant and the operand order are
-- split.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Monoid.Shape (fmt : TargetNum) {FS : FrameSemantics} (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; T)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.SigOp.Info using (mk-info')
open import Once.Spec.Type using (b-Int; b-*)
open import Once.LinCore.Core.Syntax fmt using (Sig; sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty; module Univ)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-head; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (mfold)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; blockAt; lookupL; livesF)
open import Once.LinCore.VCode.Compile.Check fmt using (subN)
open import Once.LinCore.VCode.Check.Soundness fmt using (uniqB; targetsF; callsF; allIF; all-mem)
open import Once.LinCore.VCode.Emit.Names fmt using (refl-ᵇ)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Sub; Closed)
open import Once.LinCore.VCode.Check.Valid fmt using (mem-++ʳ)
open import Once.LinCore.VCode.Shape.Scope fmt using (Sc; BlocksSc; closed-of; ⟨_⟩)
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Emit.Vop

private
  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

  ∨-split : ∀ a {b} → a ∨ b ≡ true → (a ≡ true) ⊎ (b ≡ true)
  ∨-split true  _ = inj₁ refl
  ∨-split false q = inj₂ q

  ∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r true  _ = refl
  ∨-r false e = e

  eqb : ∀ {a b} → (a ≡ᵇ b) ≡ true → a ≡ b
  eqb {a} {b} e = Data.Nat.Properties.≡ᵇ⇒≡ a b (subst T (sym e) tt)

  ≡ᵇ-+ : ∀ k x y → (k + x ≡ᵇ k + y) ≡ (x ≡ᵇ y)
  ≡ᵇ-+ zero    x y = refl
  ≡ᵇ-+ (suc k) x y = ≡ᵇ-+ k x y

  ≡ᵇ-+suc : ∀ k i → (k ≡ᵇ k + suc i) ≡ false
  ≡ᵇ-+suc zero    i = refl
  ≡ᵇ-+suc (suc k) i = ≡ᵇ-+suc k i

  +suc-≡ᵇ : ∀ k i → (k + suc i ≡ᵇ k) ≡ false
  +suc-≡ᵇ zero    i = refl
  +suc-≡ᵇ (suc k) i = +suc-≡ᵇ k i

----------------------------------------------------------------------
-- the schema's names, by index
----------------------------------------------------------------------

module Names (wE : ℕ) where
  nm : ℕ → ℕ
  nm zero    = wE
  nm (suc i) = wE + suc i

  nm-eqb : ∀ i j → (nm i ≡ᵇ nm j) ≡ (i ≡ᵇ j)
  nm-eqb zero    zero    = refl-ᵇ wE
  nm-eqb zero    (suc j) = ≡ᵇ-+suc wE j
  nm-eqb (suc i) zero    = +suc-≡ᵇ wE i
  nm-eqb (suc i) (suc j) = ≡ᵇ-+ wE (suc i) (suc j)

  mem-nm : ∀ i js → memN (nm i) (map nm js) ≡ memN i js
  mem-nm i []       = refl
  mem-nm i (j ∷ js) = cong₂ _∨_ (nm-eqb i j) (mem-nm i js)

  mem-nm-inv : ∀ n js → memN n (map nm js) ≡ true → Σ ℕ λ i → n ≡ nm i × memN i js ≡ true
  mem-nm-inv n []       ()
  mem-nm-inv n (j ∷ js) m = go (∨-split (n ≡ᵇ nm j) m)
    where
      go : ((n ≡ᵇ nm j) ≡ true) ⊎ (memN n (map nm js) ≡ true) → Σ ℕ λ i → n ≡ nm i × memN i (j ∷ js) ≡ true
      go (inj₁ e) = j , eqb e , subst (λ z → z ∨ memN j js ≡ true) (sym (refl-ᵇ j)) refl
      go (inj₂ q) = let (i , ei , mi) = mem-nm-inv n js q in i , ei , ∨-r (i ≡ᵇ j) mi

  -- ★ a containment between index lists, decided, is one between their names
  sb : ∀ is js → subN is js ≡ true → Sub (map nm is) (map nm js)
  sb is js q n m =
    let (i , ei , mi) = mem-nm-inv n is m
    in subst (λ z → memN z (map nm js) ≡ true) (sym ei)
             (trans (mem-nm i js) (all-mem (λ x → memN x js) is i q mi))

  -- a name among names, by its index
  mn : ∀ i js → memN i js ≡ true → memN (nm i) (map nm js) ≡ true
  mn i js q = trans (mem-nm i js) q

  -- distinct names, by their indices
  uniq-nm : ∀ is → uniqB (map nm is) ≡ uniqB is
  uniq-nm []       = refl
  uniq-nm (i ∷ is) = cong₂ (λ a b → not a ∧ b) (mem-nm i is) (uniq-nm is)


----------------------------------------------------------------------
-- ★★ THE SCHEMA'S SHAPE
----------------------------------------------------------------------

module Sum (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Once.LinCore.VCode.Compile.Lower.Lowering fmt bw U ncty using (monoidFoldFun)

  module At (j wE wC : ℕ) (s : Sig) where
    open Names wE

    F : ℤ → Gen → Bool → VFun ℕ
    F c g hf = monoidFoldFun j wE wC (mfold c g s hf)

    -- a literal operand's name, in scope through the loop (blocks 0 and 1) from the entry
    live : Gen → List ℕ
    live g-head    = []
    live (g-lit _) = nm 17 ∷ []

    S₀ : Gen → ℕ → List ℕ
    S₀ g 0             = live g
    S₀ g 1             = live g
    S₀ g (suc (suc _)) = []

    -- one more name in scope
    sub-∷ : ∀ xs ys y → Sub xs ys → Sub xs (y ∷ ys)
    sub-∷ xs ys y f n m = ∨-r (n ≡ᵇ y) (f n m)

    sub-hd : ∀ y ys → Sub (y ∷ []) (y ∷ ys)
    sub-hd y ys n m = go (∨-split (n ≡ᵇ y) m)
      where
        go : ((n ≡ᵇ y) ≡ true) ⊎ (false ≡ true) → memN n (y ∷ ys) ≡ true
        go (inj₁ e) = subst (λ z → z ∨ memN n ys ≡ true) (sym e) refl
        go (inj₂ ())

    -- the entry: the accumulator's zero, the jump to the head with the list
    ent : ∀ a b xs → Sub (a ∷ b ∷ []) (a ∷ xs ++ b ∷ [])
    ent a b xs n m = go (∨-split (n ≡ᵇ a) m)
      where
        go : ((n ≡ᵇ a) ≡ true) ⊎ (memN n (b ∷ []) ≡ true) → memN n (a ∷ xs ++ b ∷ []) ≡ true
        go (inj₁ e) = subst (λ z → z ∨ memN n (xs ++ b ∷ []) ≡ true) (sym e) refl
        go (inj₂ q) = two (∨-split (n ≡ᵇ b) q)
          where
            two : ((n ≡ᵇ b) ≡ true) ⊎ (false ≡ true) → memN n (a ∷ xs ++ b ∷ []) ≡ true
            two (inj₁ e) = ∨-r (n ≡ᵇ a) (mem-++ʳ n xs (b ∷ []) (subst (λ z → z ∨ false ≡ true) (sym e) refl))
            two (inj₂ ())

    sc-entry : ∀ c g hf → Sc (S₀ g) (VFun.params (F c g hf)) (VFun.entry (F c g hf))
    sc-entry c g-head hf = ⟨ (λ _ ()) ⟩ , (⟨ ent (nm 1) wE (Data.List.upTo wE) ⟩ , ⟨ (λ _ ()) ⟩)
    sc-entry c (g-lit k) hf =
      ⟨ (λ _ ()) ⟩ , (⟨ (λ _ ()) ⟩ , (⟨ sub-∷ (nm 1 ∷ wE ∷ []) xs (nm 17) (ent (nm 1) wE (Data.List.upTo wE)) ⟩ , ⟨ sub-hd (nm 17) xs ⟩))
      where xs = nm 1 ∷ Data.List.upTo wE ++ wE ∷ []

    -- ★ the blocks: the head, the cons, the end, the nil
    blk : ∀ l c g hf {b} → blockAt (VFun.blocks (F c g hf)) l ≡ just b → Sc (S₀ g) (VBlock.params b ++ S₀ g l) (VBlock.body b)
    blk 0 c g-head hf refl =
      mn 3 (2 ∷ 3 ∷ []) refl , (⟨ sb (2 ∷ []) (2 ∷ 3 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩) , (⟨ sb (2 ∷ 3 ∷ 3 ∷ []) (2 ∷ 3 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
    blk 0 c (g-lit k) hf refl =
      mn 3 (2 ∷ 3 ∷ 17 ∷ []) refl , (⟨ sb (2 ∷ []) (2 ∷ 3 ∷ 17 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
      , (⟨ sb (2 ∷ 3 ∷ 3 ∷ []) (2 ∷ 3 ∷ 17 ∷ []) refl ⟩ , ⟨ sb (17 ∷ []) (2 ∷ 3 ∷ 17 ∷ []) refl ⟩)
    blk 1 c g-head true refl =
      ⟨ sb (5 ∷ []) (4 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (⟨ sb (7 ∷ 4 ∷ []) (7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (16 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 16 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl
        , (⟨ sb (9 ∷ 6 ∷ 16 ∷ []) (8 ∷ 16 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (9 ∷ 8 ∷ 6 ∷ []) (8 ∷ 16 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)))))
    blk 1 c g-head false refl =
      ⟨ sb (5 ∷ []) (4 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (⟨ sb (4 ∷ 7 ∷ []) (7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (16 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 16 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl
        , (⟨ sb (9 ∷ 6 ∷ 16 ∷ []) (8 ∷ 16 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (9 ∷ 8 ∷ 6 ∷ []) (8 ∷ 16 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ 6 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)))))
    blk 1 c (g-lit k) true refl =
      ⟨ sb (17 ∷ 4 ∷ []) (4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl
        , (⟨ sb (9 ∷ 6 ∷ 16 ∷ []) (8 ∷ 16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (9 ∷ 8 ∷ 6 ∷ []) (8 ∷ 16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩ , ⟨ sb (17 ∷ []) (8 ∷ 16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩))))
    blk 1 c (g-lit k) false refl =
      ⟨ sb (4 ∷ 17 ∷ []) (4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl
        , (⟨ sb (9 ∷ 6 ∷ 16 ∷ []) (8 ∷ 16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (9 ∷ 8 ∷ 6 ∷ []) (8 ∷ 16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩ , ⟨ sb (17 ∷ []) (8 ∷ 16 ∷ 9 ∷ 4 ∷ 5 ∷ 6 ∷ 17 ∷ []) refl ⟩))))
    blk 2 c g hf refl =
      ⟨ sb (11 ∷ 12 ∷ []) (10 ∷ 11 ∷ 12 ∷ []) refl ⟩ , (⟨ sb (10 ∷ []) (10 ∷ 11 ∷ 12 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
    blk 3 (+_ zero) g hf refl = ⟨ sb (13 ∷ []) (13 ∷ []) refl ⟩
    blk 3 (+_ (suc n)) g true refl =
      ⟨ (λ _ ()) ⟩ , (⟨ sb (14 ∷ 13 ∷ []) (14 ∷ 13 ∷ []) refl ⟩ , ⟨ sb (15 ∷ []) (15 ∷ 14 ∷ 13 ∷ []) refl ⟩)
    blk 3 (+_ (suc n)) g false refl =
      ⟨ (λ _ ()) ⟩ , (⟨ sb (13 ∷ 14 ∷ []) (14 ∷ 13 ∷ []) refl ⟩ , ⟨ sb (15 ∷ []) (15 ∷ 14 ∷ 13 ∷ []) refl ⟩)
    blk 3 -[1+ n ] g true refl =
      ⟨ (λ _ ()) ⟩ , (⟨ sb (14 ∷ 13 ∷ []) (14 ∷ 13 ∷ []) refl ⟩ , ⟨ sb (15 ∷ []) (15 ∷ 14 ∷ 13 ∷ []) refl ⟩)
    blk 3 -[1+ n ] g false refl =
      ⟨ (λ _ ()) ⟩ , (⟨ sb (13 ∷ 14 ∷ []) (14 ∷ 13 ∷ []) refl ⟩ , ⟨ sb (15 ∷ []) (15 ∷ 14 ∷ 13 ∷ []) refl ⟩)
    blk (suc (suc (suc (suc l)))) c g hf ()

    sc-blocks : ∀ c g hf → BlocksSc (S₀ g) (VFun.blocks (F c g hf))
    sc-blocks c g hf l = blk l c g hf


    -- ★ closed
    closed : ∀ c g hf → Closed (lookupL (livesF (F c g hf))) (F c g hf)
    closed c g hf = closed-of (F c g hf) (S₀ g) (sc-blocks c g hf) (sc-entry c g hf)

    -- ★ every block's parameters distinct
    uniq : ∀ c g hf → all (λ b → uniqB (VBlock.params b)) (VFun.blocks (F c g hf)) ≡ true
    uniq c g hf = cong₂ _∧_ (uniq-nm (2 ∷ 3 ∷ []))
                  (cong₂ _∧_ (uniq-nm (4 ∷ 5 ∷ 6 ∷ []))
                    (cong₂ _∧_ (uniq-nm (10 ∷ 11 ∷ 12 ∷ []))
                      (cong₂ _∧_ (uniq-nm (13 ∷ [])) refl)))

    -- ★ the jumps' targets
    targets : ∀ c g hf → targetsF (F c g hf) ≡ true
    targets (+_ zero)    g-head    hf = refl
    targets (+_ zero)    (g-lit _) hf = refl
    targets (+_ (suc n)) g-head    hf = refl
    targets (+_ (suc n)) (g-lit _) hf = refl
    targets -[1+ n ]     g-head    hf = refl
    targets -[1+ n ]     (g-lit _) hf = refl

    -- ★ no direct call
    calls : ∀ VP c g hf → callsF VP (F c g hf) ≡ true
    calls VP (+_ zero)    g-head    hf = refl
    calls VP (+_ zero)    (g-lit _) hf = refl
    calls VP (+_ (suc n)) g-head    hf = refl
    calls VP (+_ (suc n)) (g-lit _) hf = refl
    calls VP -[1+ n ]     g-head    hf = refl
    calls VP -[1+ n ]     (g-lit _) hf = refl

  -- ★ the sigops: the add, two arguments and one answer
  module VopAt (ldConst : ∀ {b} → Lit b → AbstractInstr) (j wE wC : ℕ) where
    open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

    allI-sum : ∀ s → isAdd s ≡ true → ∀ c g hf → allIF vopI (monoidFoldFun j wE wC (mfold c g s hf)) ≡ true
    allI-sum (sig (mk-info' n e bA cB)) h c g hf = go e bA cB (isAdd-inv e h) c g hf
      where
        go : ∀ {A B} (e : _) bA cB → IsAdd {A} {B} e → ∀ c g hf → allIF vopI (monoidFoldFun j wE wC (mfold c g (sig (mk-info' n e bA cB)) hf)) ≡ true
        go _ (b-* b-Int b-Int) b-Int add-01 (+_ zero)    g-head    true  = refl
        go _ (b-* b-Int b-Int) b-Int add-01 (+_ zero)    g-head    false = refl
        go _ (b-* b-Int b-Int) b-Int add-01 (+_ zero)    (g-lit _) true  = refl
        go _ (b-* b-Int b-Int) b-Int add-01 (+_ zero)    (g-lit _) false = refl
        go _ (b-* b-Int b-Int) b-Int add-01 (+_ (suc m)) g-head    true  = refl
        go _ (b-* b-Int b-Int) b-Int add-01 (+_ (suc m)) g-head    false = refl
        go _ (b-* b-Int b-Int) b-Int add-01 (+_ (suc m)) (g-lit _) true  = refl
        go _ (b-* b-Int b-Int) b-Int add-01 (+_ (suc m)) (g-lit _) false = refl
        go _ (b-* b-Int b-Int) b-Int add-01 -[1+ m ]     g-head    true  = refl
        go _ (b-* b-Int b-Int) b-Int add-01 -[1+ m ]     g-head    false = refl
        go _ (b-* b-Int b-Int) b-Int add-01 -[1+ m ]     (g-lit _) true  = refl
        go _ (b-* b-Int b-Int) b-Int add-01 -[1+ m ]     (g-lit _) false = refl
        go _ (b-* b-Int b-Int) b-Int add-10 (+_ zero)    g-head    true  = refl
        go _ (b-* b-Int b-Int) b-Int add-10 (+_ zero)    g-head    false = refl
        go _ (b-* b-Int b-Int) b-Int add-10 (+_ zero)    (g-lit _) true  = refl
        go _ (b-* b-Int b-Int) b-Int add-10 (+_ zero)    (g-lit _) false = refl
        go _ (b-* b-Int b-Int) b-Int add-10 (+_ (suc m)) g-head    true  = refl
        go _ (b-* b-Int b-Int) b-Int add-10 (+_ (suc m)) g-head    false = refl
        go _ (b-* b-Int b-Int) b-Int add-10 (+_ (suc m)) (g-lit _) true  = refl
        go _ (b-* b-Int b-Int) b-Int add-10 (+_ (suc m)) (g-lit _) false = refl
        go _ (b-* b-Int b-Int) b-Int add-10 -[1+ m ]     g-head    true  = refl
        go _ (b-* b-Int b-Int) b-Int add-10 -[1+ m ]     g-head    false = refl
        go _ (b-* b-Int b-Int) b-Int add-10 -[1+ m ]     (g-lit _) true  = refl
        go _ (b-* b-Int b-Int) b-Int add-10 -[1+ m ]     (g-lit _) false = refl
