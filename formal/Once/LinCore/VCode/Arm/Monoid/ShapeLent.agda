-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.ShapeLent — plan 0.159 T3b S6b (D768): ★ THE BORROWED ARMS' SHAPES
-- (`VCode.Compile.Lower.lentFoldFun`, its blocks `LentCaseCode` and `LentOpCode`), as `Arm.Monoid.ShapeCase`
-- and `Arm.Monoid.Shape.Sum` are the owned ones': the entry closed, the blocks' parameters distinct, the
-- jumps' targets there with their arity, no direct call; the case form no sigop, the op form's the add.
-- In the case form no name is live across blocks, so every block's scope is its parameters; in the op form
-- only a literal operand (`nm 17`, from the entry through blocks 0 and 1). The names are `wE + i`, read as
-- `Shape.Names.nm i`; the list is the first parameter (`nm 0`), the environment's words after it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Monoid.ShapeLent (fmt : TargetNum) {FS : FrameSemantics} (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_)
import Data.List
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty; module Univ)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock)
open import Once.LinCore.VCode.Compile.Alloc fmt using (blockAt; lookupL; livesF)
open import Once.LinCore.VCode.Check.Soundness fmt using (uniqB; targetsF; callsF; allIF)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Closed; Sub)
open import Once.LinCore.VCode.Shape.Scope fmt using (Sc; BlocksSc; closed-of; ⟨_⟩)
open import Once.LinCore.VCode.Arm.Monoid.Shape fmt {FS} bw using (module Names)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (mcase; mfold)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-head; g-lit)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.Core.Syntax fmt using (Sig; sig)
open import Once.SigOp.Info using (mk-info')
open import Once.Spec.Type using (b-Int; b-*)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Emit.Vop

private
  orL : ∀ a {b} → a ∨ false ≡ true → a ∨ b ≡ true
  orL true  _ = refl
  orL false ()

  -- the first name is among the names it heads
  sub-hd : ∀ x ys → Sub (x ∷ []) (x ∷ ys)
  sub-hd x ys n m = orL (n ≡ᵇ x) m

  orL2 : ∀ a b {c} → a ∨ (b ∨ false) ≡ true → a ∨ (b ∨ c) ≡ true
  orL2 true  b     _ = refl
  orL2 false true  _ = refl
  orL2 false false ()

  orR : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  orR true  _ = refl
  orR false e = e

  -- the first two names are among the names they head
  sub-hd2 : ∀ x y ys → Sub (x ∷ y ∷ []) (x ∷ y ∷ ys)
  sub-hd2 x y ys n m = orL2 (n ≡ᵇ x) (n ≡ᵇ y) m

  -- one more name in scope
  sub-∷ : ∀ xs ys y → Sub xs ys → Sub xs (y ∷ ys)
  sub-∷ xs ys y f n m = orR (n ≡ᵇ y) (f n m)

module LentCase (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Once.LinCore.VCode.Compile.Lower.Lowering fmt bw U ncty using (lentFoldFun)

  module At (j wE : ℕ) where
    open Names wE

    F : Bool → Bool → VFun ℕ
    F c z = lentFoldFun j wE (mcase c z)

    -- no name live across blocks
    S₀ : ℕ → List ℕ
    S₀ _ = []

    sc-entry : ∀ c z → Sc S₀ (VFun.params (F c z)) (VFun.entry (F c z))
    sc-entry c z = ⟨ sub-hd wE (Data.List.upTo wE) ⟩ , ⟨ (λ _ ()) ⟩

    -- ★ the blocks: the head, the cons, the next node, the nil, the zero
    blk : ∀ l c z {b} → blockAt (VFun.blocks (F c z)) l ≡ just b → Sc S₀ (VBlock.params b ++ S₀ l) (VBlock.body b)
    blk 0 c z refl = mn 1 (1 ∷ []) refl , (⟨ (λ _ ()) ⟩ , ⟨ (λ _ ()) ⟩) , (⟨ sb (1 ∷ []) (1 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
    blk 1 c z refl =
      ⟨ sb (2 ∷ []) (2 ∷ []) refl ⟩
      , (mn 3 (3 ∷ 2 ∷ []) refl
        , (⟨ sb (2 ∷ []) (3 ∷ 2 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (2 ∷ []) (3 ∷ 2 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩))
    blk 2 c z refl =
      ⟨ sb (4 ∷ []) (4 ∷ []) refl ⟩
      , (mn 5 (5 ∷ 4 ∷ []) refl
        , (⟨ (λ _ ()) ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (5 ∷ []) (5 ∷ 4 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩))
    blk 3 c z refl = ⟨ (λ _ ()) ⟩ , ⟨ sb (6 ∷ []) (6 ∷ []) refl ⟩
    blk 4 c z refl = ⟨ (λ _ ()) ⟩ , ⟨ sb (8 ∷ []) (8 ∷ 7 ∷ []) refl ⟩
    blk (suc (suc (suc (suc (suc l))))) c z ()

    sc-blocks : ∀ c z → BlocksSc S₀ (VFun.blocks (F c z))
    sc-blocks c z l = blk l c z

    -- ★ closed
    closed : ∀ c z → Closed (lookupL (livesF (F c z))) (F c z)
    closed c z = closed-of (F c z) S₀ (sc-blocks c z) (sc-entry c z)

    -- ★ every block's parameters distinct
    uniq : ∀ c z → all (λ b → uniqB (VBlock.params b)) (VFun.blocks (F c z)) ≡ true
    uniq c z = cong₂ _∧_ (uniq-nm (1 ∷ []))
                 (cong₂ _∧_ (uniq-nm (2 ∷ []))
                   (cong₂ _∧_ (uniq-nm (4 ∷ []))
                     (cong₂ _∧_ (uniq-nm (7 ∷ [])) refl)))

    -- ★ the jumps' targets
    targets : ∀ c z → targetsF (F c z) ≡ true
    targets false false = refl
    targets false true  = refl
    targets true  false = refl
    targets true  true  = refl

    -- ★ no direct call
    calls : ∀ VP c z → callsF VP (F c z) ≡ true
    calls VP false false = refl
    calls VP false true  = refl
    calls VP true  false = refl
    calls VP true  true  = refl

  -- ★ no sigop
  module VopAt (ldConst : ∀ {b} → Lit b → AbstractInstr) (j wE : ℕ) where
    open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

    allI-lent : ∀ c z → allIF vopI (lentFoldFun j wE (mcase c z)) ≡ true
    allI-lent false false = refl
    allI-lent false true  = refl
    allI-lent true  false = refl
    allI-lent true  true  = refl

----------------------------------------------------------------------
-- ★★ THE BORROWED OP FORM'S SHAPE (`LentOpCode`)
----------------------------------------------------------------------

module LentOp (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Once.LinCore.VCode.Compile.Lower.Lowering fmt bw U ncty using (lentFoldFun)

  module At (j wE : ℕ) (s : Sig) where
    open Names wE

    F : ℤ → Gen → Bool → VFun ℕ
    F c g hf = lentFoldFun j wE (mfold c g s hf)

    -- a literal operand's name, in scope through the loop (blocks 0 and 1) from the entry
    live : Gen → List ℕ
    live g-head    = []
    live (g-lit _) = nm 17 ∷ []

    S₀ : Gen → ℕ → List ℕ
    S₀ g 0             = live g
    S₀ g 1             = live g
    S₀ g (suc (suc _)) = []

    sc-entry : ∀ c g hf → Sc (S₀ g) (VFun.params (F c g hf)) (VFun.entry (F c g hf))
    sc-entry c g-head hf = ⟨ (λ _ ()) ⟩ , (⟨ sub-hd2 (nm 1) wE (Data.List.upTo wE) ⟩ , ⟨ (λ _ ()) ⟩)
    sc-entry c (g-lit k) hf =
      ⟨ (λ _ ()) ⟩ , (⟨ (λ _ ()) ⟩ , (⟨ sub-∷ (nm 1 ∷ wE ∷ []) xs (nm 17) (sub-hd2 (nm 1) wE (Data.List.upTo wE)) ⟩ , ⟨ sub-hd (nm 17) xs ⟩))
      where xs = nm 1 ∷ wE ∷ Data.List.upTo wE

    -- ★ the blocks: the head, the cons, the nil
    blk : ∀ l c g hf {b} → blockAt (VFun.blocks (F c g hf)) l ≡ just b → Sc (S₀ g) (VBlock.params b ++ S₀ g l) (VBlock.body b)
    blk 0 c g-head hf refl =
      mn 3 (2 ∷ 3 ∷ []) refl , (⟨ sb (2 ∷ []) (2 ∷ 3 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩) , (⟨ sb (2 ∷ 3 ∷ []) (2 ∷ 3 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
    blk 0 c (g-lit k) hf refl =
      mn 3 (2 ∷ 3 ∷ 17 ∷ []) refl , (⟨ sb (2 ∷ []) (2 ∷ 3 ∷ 17 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
      , (⟨ sb (2 ∷ 3 ∷ []) (2 ∷ 3 ∷ 17 ∷ []) refl ⟩ , ⟨ sb (17 ∷ []) (2 ∷ 3 ∷ 17 ∷ []) refl ⟩)
    blk 1 c g-head true refl =
      ⟨ sb (5 ∷ []) (4 ∷ 5 ∷ []) refl ⟩
      , (⟨ sb (7 ∷ 4 ∷ []) (7 ∷ 4 ∷ 5 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (9 ∷ 7 ∷ 4 ∷ 5 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ []) refl
        , (⟨ sb (9 ∷ []) (8 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (9 ∷ 8 ∷ []) (8 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩))))
    blk 1 c g-head false refl =
      ⟨ sb (5 ∷ []) (4 ∷ 5 ∷ []) refl ⟩
      , (⟨ sb (4 ∷ 7 ∷ []) (7 ∷ 4 ∷ 5 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (9 ∷ 7 ∷ 4 ∷ 5 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ []) refl
        , (⟨ sb (9 ∷ []) (8 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (9 ∷ 8 ∷ []) (8 ∷ 9 ∷ 7 ∷ 4 ∷ 5 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩))))
    blk 1 c (g-lit k) true refl =
      ⟨ sb (17 ∷ 4 ∷ []) (4 ∷ 5 ∷ 17 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl
        , (⟨ sb (9 ∷ []) (8 ∷ 9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (9 ∷ 8 ∷ []) (8 ∷ 9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl ⟩ , ⟨ sb (17 ∷ []) (8 ∷ 9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl ⟩)))
    blk 1 c (g-lit k) false refl =
      ⟨ sb (4 ∷ 17 ∷ []) (4 ∷ 5 ∷ 17 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl
        , (⟨ sb (9 ∷ []) (8 ∷ 9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (9 ∷ 8 ∷ []) (8 ∷ 9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl ⟩ , ⟨ sb (17 ∷ []) (8 ∷ 9 ∷ 4 ∷ 5 ∷ 17 ∷ []) refl ⟩)))
    blk 2 (+_ zero) g hf refl = ⟨ sb (13 ∷ []) (13 ∷ []) refl ⟩
    blk 2 (+_ (suc n)) g true refl =
      ⟨ (λ _ ()) ⟩ , (⟨ sb (14 ∷ 13 ∷ []) (14 ∷ 13 ∷ []) refl ⟩ , ⟨ sb (15 ∷ []) (15 ∷ 14 ∷ 13 ∷ []) refl ⟩)
    blk 2 (+_ (suc n)) g false refl =
      ⟨ (λ _ ()) ⟩ , (⟨ sb (13 ∷ 14 ∷ []) (14 ∷ 13 ∷ []) refl ⟩ , ⟨ sb (15 ∷ []) (15 ∷ 14 ∷ 13 ∷ []) refl ⟩)
    blk 2 -[1+ n ] g true refl =
      ⟨ (λ _ ()) ⟩ , (⟨ sb (14 ∷ 13 ∷ []) (14 ∷ 13 ∷ []) refl ⟩ , ⟨ sb (15 ∷ []) (15 ∷ 14 ∷ 13 ∷ []) refl ⟩)
    blk 2 -[1+ n ] g false refl =
      ⟨ (λ _ ()) ⟩ , (⟨ sb (13 ∷ 14 ∷ []) (14 ∷ 13 ∷ []) refl ⟩ , ⟨ sb (15 ∷ []) (15 ∷ 14 ∷ 13 ∷ []) refl ⟩)
    blk (suc (suc (suc l))) c g hf ()

    sc-blocks : ∀ c g hf → BlocksSc (S₀ g) (VFun.blocks (F c g hf))
    sc-blocks c g hf l = blk l c g hf

    -- ★ closed
    closed : ∀ c g hf → Closed (lookupL (livesF (F c g hf))) (F c g hf)
    closed c g hf = closed-of (F c g hf) (S₀ g) (sc-blocks c g hf) (sc-entry c g hf)

    -- ★ every block's parameters distinct
    uniq : ∀ c g hf → all (λ b → uniqB (VBlock.params b)) (VFun.blocks (F c g hf)) ≡ true
    uniq c g hf = cong₂ _∧_ (uniq-nm (2 ∷ 3 ∷ []))
                  (cong₂ _∧_ (uniq-nm (4 ∷ 5 ∷ []))
                    (cong₂ _∧_ (uniq-nm (13 ∷ [])) refl))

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
  module VopAt (ldConst : ∀ {b} → Lit b → AbstractInstr) (j wE : ℕ) where
    open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

    private
      go : ∀ {n A B} (e : _) bA cB → IsAdd {A} {B} e → ∀ c g hf → allIF vopI (lentFoldFun j wE (mfold c g (sig (mk-info' n e bA cB)) hf)) ≡ true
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

    allI-lop : ∀ s → isAdd s ≡ true → ∀ c g hf → allIF vopI (lentFoldFun j wE (mfold c g s hf)) ≡ true
    allI-lop (sig (mk-info' n e bA cB)) h c g hf = go e bA cB (isAdd-inv e h) c g hf
