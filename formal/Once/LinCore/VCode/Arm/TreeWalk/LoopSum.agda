-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.LoopSum — plan 0.159, the other tree walks W6: the tree sum loop's measure and sums.
-- A tree's nodes (`sz`; a node's below are its children's, `szL-kids`; the pushed children's, `szs-pushK`), what the
-- pushes keep (`pushK-all`, `pushK-nd`), and the answers' sums over the word monoid: the sum's terms taken in one by
-- one (`accT-sum`, `accT-normed`), the pushed children's (`pushK-sum`), a node's (`node-val`), nil's (`nil-val`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Arm.TreeWalk.LoopSum (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mone; mpair)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; isZero)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (sumW)
open import Once.LinCore.VCode.Arm.TreeWalk.TermsRun fmt ans bw using (accT)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (module WS)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (wordMonoid; op-normed)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.TreeWalk.Pushes

module M = CommutativeMonoid (wordMonoid plus)

-- x ⊕ (y ⊕ z) ≈ (y ⊕ x) ⊕ z
swap3 : ∀ x y z → norm (x ⊕ (y ⊕ z)) ≡ norm ((y ⊕ x) ⊕ z)
swap3 x y z = M.trans (M.sym (M.assoc x y z)) (M.∙-congʳ (M.comm x y))

-- ★ the sum's terms taken in one by one: their sum added
accT-sum : ∀ ts a → norm (accT ts a) ≡ norm (sumW ts ⊕ a)
accT-sum []       a = M.sym (M.identityˡ a)
accT-sum (t ∷ ts) a = M.trans (accT-sum ts (t ⊕ a)) (M.trans (swap3 (sumW ts) t a) (M.∙-congʳ (M.∙-congˡ {t} M.refl)))

-- the sum stays a word in range
accT-normed : ∀ ts a → norm a ≡ a → norm (accT ts a) ≡ accT ts a
accT-normed []       a q = q
accT-normed (t ∷ ts) a q = accT-normed ts (t ⊕ a) (op-normed plus t a)

module LS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {Γ} (ds : Defs Γ) {E : LTy} {G : LF} (pa : SrcPath)
          (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)) (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true)
          {z c : SV} (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
          (nodeT : normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c) (e : MV E) (iz : isZero z ≡ true) where
  open WS ds pa alg fG kids nilS nodeT e using (T; ansF; cntF; ansW; nil-zero)
  open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG ansF cntF e using (mapN; kidsN)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (isNil; pushK)

  ------------------------------------------------------------------------
  -- 1. The measure: a tree's nodes
  ------------------------------------------------------------------------

  sz : MV T → ℕ
  szL : ∀ {H} → Flat H → MV (LF∙ H T) → ℕ
  sz (mmu i (minl _)) = 0
  sz (mmu i (minr pv)) = suc (szL fG pv)
  szL f-id v = sz v
  szL f-one _ = 0
  szL f-b _ = 0
  szL (f-pair fa fb) (mpair u w) = szL fa u + szL fb w

  szs : List (MV T × ℕ) → ℕ
  szs = foldr (λ vn k → sz (proj₁ vn) + k) 0

  szs-++ : ∀ as bs → szs (as ++ bs) ≡ szs as + szs bs
  szs-++ []       bs = refl
  szs-++ (a ∷ as) bs = trans (cong (sz (proj₁ a) +_) (szs-++ as bs)) (sym (Data.Nat.Properties.+-assoc (sz (proj₁ a)) (szs as) (szs bs)))

  -- a node's nodes below: its children's
  szL-kids : ∀ {H} (fH : Flat H) (u : MV (LF∙ H T)) k → szL fH u ≡ szs (kidsN fH u k)
  szL-kids f-id v k = sym (Data.Nat.Properties.+-identityʳ (sz v))
  szL-kids f-one u k = refl
  szL-kids f-b u k = refl
  szL-kids (f-pair fa fb) (mpair u w) k =
    trans (cong₂ _+_ (szL-kids fa u k) (szL-kids fb w (mapN fa u k))) (sym (szs-++ (kidsN fa u k) (kidsN fb w (mapN fa u k))))

  -- the pushed children: the nodes among them
  szs-pushK : ∀ ks pend → szs (pushK ks pend) ≡ szs ks + szs pend
  szs-pushK []                           pend = refl
  szs-pushK ((mmu j (minl _) , k) ∷ ks)  pend = szs-pushK ks pend
  szs-pushK ((mmu j (minr pv) , k) ∷ ks) pend =
    trans (szs-pushK ks ((mmu j (minr pv) , k) ∷ pend))
          (trans (sym (Data.Nat.Properties.+-assoc (szs ks) (sz (mmu j (minr pv))) (szs pend)))
                 (cong (_+ szs pend) (Data.Nat.Properties.+-comm (szs ks) (sz (mmu j (minr pv))))))

  Nd : MV T × ℕ → Set
  Nd vn = isNil (proj₁ vn) ≡ false

  pushK-all : ∀ {Q : MV T × ℕ → Set} ks pend → All Q ks → All Q pend → All Q (pushK ks pend)
  pushK-all []                           pend []       qp = qp
  pushK-all ((mmu j (minl _) , k) ∷ ks)  pend (q ∷ qk) qp = pushK-all ks pend qk qp
  pushK-all ((mmu j (minr pv) , k) ∷ ks) pend (q ∷ qk) qp = pushK-all ks _ qk (q ∷ qp)

  pushK-nd : ∀ ks pend → All Nd pend → All Nd (pushK ks pend)
  pushK-nd []                           pend qp = qp
  pushK-nd ((mmu j (minl _) , k) ∷ ks)  pend qp = pushK-nd ks pend qp
  pushK-nd ((mmu j (minr pv) , k) ∷ ks) pend qp = pushK-nd ks _ (refl ∷ qp)

  ------------------------------------------------------------------------
  -- 2. The answers' sums
  ------------------------------------------------------------------------

  S : List (MV T × ℕ) → Word
  S l = sumW (map ansW l)

  nil-val : ∀ j k A → norm A ≡ norm (ansW (mmu j (minl mone) , k) ⊕ A)
  nil-val j k A = sym (trans (cong (λ a → norm (a ⊕ A)) (nil-zero iz j k)) (M.identityˡ A))

  pushK-sum : ∀ ks pend → norm (S (pushK ks pend)) ≡ norm (S ks ⊕ S pend)
  pushK-sum []                              pend = M.sym (M.identityˡ (S pend))
  pushK-sum ((mmu j (minl mone) , k) ∷ ks)  pend =
    M.trans (pushK-sum ks pend) (M.∙-congʳ (M.sym (M.trans (M.∙-congʳ (cong norm (nil-zero iz j k))) (M.identityˡ (S ks)))))
  pushK-sum ((mmu j (minr pv) , k) ∷ ks)    pend =
    M.trans (pushK-sum ks ((mmu j (minr pv) , k) ∷ pend)) (swap3 (S ks) (ansW (mmu j (minr pv) , k)) (S pend))

  -- a node's: its terms, its first child's, then its pushed children's
  node-val : ∀ {a sk sw A A₁ A₂ A₃ L} → norm (S L) ≡ norm sk → norm A₁ ≡ norm (sw ⊕ A) → norm A₂ ≡ norm (a ⊕ A₁)
           → norm A₃ ≡ norm (S L ⊕ A₂) → norm A₃ ≡ norm ((sw ⊕ (a ⊕ sk)) ⊕ A)
  node-val {a} {sk} {sw} {A} {A₁} {A₂} {A₃} {L} hL h1 h2 h3 =
    M.trans h3 (M.trans (M.∙-cong hL (M.trans h2 (M.∙-congˡ {a} h1)))
      (M.trans (swap3 sk a (sw ⊕ A)) (M.trans (M.sym (M.assoc (a ⊕ sk) sw A)) (M.∙-congʳ (M.comm (a ⊕ sk) sw)))))
