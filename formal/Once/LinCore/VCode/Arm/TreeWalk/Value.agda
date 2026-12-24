-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Value — plan 0.159, the other tree walks W6: ★ AN ADD TREE'S VALUE, its addends'
-- summed. Where the walk reader read a node's normal form as a sum (`CoreOpt.Recognise.Tree.addends`: the leaves under
-- integer adds, `isAdd`, of either operand order: `CoreOpt.IsAdd`), what it stands for is its addends' values summed
-- by the target's wrapping add (`Spec.Word.Width._⊕_`), up to `norm`: the commutative monoid
-- `Arm.Monoid.WordOp.wordMonoid plus`, over which the walk's sum is reordered.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_; not)
open import Data.List.Base using (List; []; _∷_; _++_; foldr; filterᵇ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Properties using (filter-accept; filter-reject)
open import Relation.Nullary.Decidable.Core using (T?)
open import Data.Bool.Base using (T)
open import Data.Unit.Base using (tt)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
import Once.IR.Semantics.Trace
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Once.Spec.Type using (b-Int; b-*)
open import Once.SigOp.Info using (mk-info'; SigOpSem)
import Once.Spec.Type

module Once.LinCore.VCode.Arm.TreeWalk.Value (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; Bt)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-op; sv-pair; sv-unit; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (addends; addOf)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; Mt; m-pair; m-op)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (wordMonoid; op-normed)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)

private
  module M = CommutativeMonoid (wordMonoid plus)

  ret-inj : ∀ {X : Set} {a b : X} → Once.IR.Semantics.Trace.ret a ≡ Once.IR.Semantics.Trace.ret b → a ≡ b
  ret-inj refl = refl

-- ★ words summed by the wrapping add (the monoid's fold)
sumW : List Word → Word
sumW = foldr _⊕_ (norm 0)

sum-++ : ∀ xs ys → norm (sumW (xs ++ ys)) ≡ norm (sumW xs ⊕ sumW ys)
sum-++ []       ys = M.sym (M.identityˡ (sumW ys))
sum-++ (x ∷ xs) ys = M.trans (M.∙-congˡ {x} (sum-++ xs ys)) (M.sym (M.assoc x (sumW xs) (sumW ys)))

-- ★ leaves, each with the word it stands for
data Vals (σ : Asg) : List SV → List Word → Set where
  v[] : Vals σ [] []
  v∷  : ∀ {a as vs} {x : MV (Bt int)} → Mt σ a (Bt int) x → Vals σ as vs → Vals σ (a ∷ as) (er x ∷ vs)

vals-++ : ∀ {σ as bs vs ws} → Vals σ as vs → Vals σ bs ws → Vals σ (as ++ bs) (vs ++ ws)
vals-++ v[]        q = q
vals-++ (v∷ m p) q = v∷ m (vals-++ p q)

-- ★ an integer add's value: its operands' words added
add-mt : ∀ {σ} (s : Sig) {a b} {w : MV (Bt int)} → isAdd s ≡ true → Mt σ (sv-op s (sv-pair a b)) (Bt int) w
       → Σ (MV (Bt int)) λ x → Σ (MV (Bt int)) λ y → Mt σ a (Bt int) x × Mt σ b (Bt int) y × norm (er w) ≡ norm (er x ⊕ er y)
add-mt (sig (mk-info' n e bA cB)) q mt = go e (isAdd-inv e q) bA mt
  where
    go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → (bA : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) {cB : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B}
       → ∀ {σ a b} {w : MV (Bt int)} → Mt σ (sv-op (sig (mk-info' n e bA cB)) (sv-pair a b)) (Bt int) w
       → Σ (MV (Bt int)) λ x → Σ (MV (Bt int)) λ y → Mt σ a (Bt int) x × Mt σ b (Bt int) y × norm (er w) ≡ norm (er x ⊕ er y)
    go _ add-01 (b-* b-Int b-Int) {b-Int} (m-op refl (m-pair {x = x} {y = y} mx my) ey qv) =
      x , y , mx , my , cong norm (trans qv (sym (ret-inj ey)))
    go _ add-10 (b-* b-Int b-Int) {b-Int} (m-op refl (m-pair {x = x} {y = y} mx my) ey qv) =
      x , y , mx , my , trans (cong norm (trans qv (sym (ret-inj ey)))) (M.comm (er y) (er x))

-- ★ an integer add's value is a word in range (its sum's normal form)
add-normed : ∀ {σ} (s : Sig) {a b} {w : MV (Bt int)} → isAdd s ≡ true → Mt σ (sv-op s (sv-pair a b)) (Bt int) w → norm (er w) ≡ er w
add-normed (sig (mk-info' n e bA cB)) q mt = go e (isAdd-inv e q) bA mt
  where
    nrm : ∀ {u t : Word} → u ≡ t → norm t ≡ t → norm u ≡ u
    nrm refl h = h
    go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → (bA : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) {cB : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B}
       → ∀ {σ a b} {w : MV (Bt int)} → Mt σ (sv-op (sig (mk-info' n e bA cB)) (sv-pair a b)) (Bt int) w → norm (er w) ≡ er w
    go _ add-01 (b-* b-Int b-Int) {b-Int} (m-op refl (m-pair {x = x} {y = y} mx my) ey qv) =
      nrm {t = er x ⊕ er y} (trans qv (sym (ret-inj ey))) (op-normed plus (er x) (er y))
    go _ add-10 (b-* b-Int b-Int) {b-Int} (m-op refl (m-pair {x = x} {y = y} mx my) ey qv) =
      nrm {t = er y ⊕ er x} (trans qv (sym (ret-inj ey))) (op-normed plus (er y) (er x))

-- ★ a sum's value (its top an add, `addOf`) is a word in range
top-normed : ∀ {σ} (c : SV) {s} {w : MV (Bt int)} → addOf c ≡ just s → Mt σ c (Bt int) w → norm (er w) ≡ er w
top-normed (sv-op s′ (sv-pair a b)) {s} {w} e mt = by (isAdd s′) refl e
  where
    by : ∀ t → isAdd s′ ≡ t → (if t then just s′ else nothing) ≡ just s → norm (er w) ≡ er w
    by true  q _ = add-normed s′ q mt
    by false q ()
top-normed sv-unit () mt
top-normed (sv-pair _ _) () mt
top-normed (sv-inl _) () mt
top-normed (sv-inr _) () mt
top-normed (sv-var _) () mt
top-normed sv-hidden () mt
top-normed (sv-lit _) () mt
top-normed (sv-lam1 _ _ _) () mt
top-normed (sv-lamω _ _ _) () mt
top-normed (sv-lamωᶜ _ _ _) () mt
top-normed (sv-ct _) () mt
top-normed (sv-in _) () mt
top-normed (sv-cond _ _ _) () mt
top-normed (sv-app _ _) () mt
top-normed (sv-op _ sv-unit) () mt
top-normed (sv-op _ (sv-inl _)) () mt
top-normed (sv-op _ (sv-inr _)) () mt
top-normed (sv-op _ (sv-var _)) () mt
top-normed (sv-op _ sv-hidden) () mt
top-normed (sv-op _ (sv-lit _)) () mt
top-normed (sv-op _ (sv-lam1 _ _ _)) () mt
top-normed (sv-op _ (sv-lamω _ _ _)) () mt
top-normed (sv-op _ (sv-lamωᶜ _ _ _)) () mt
top-normed (sv-op _ (sv-ct _)) () mt
top-normed (sv-op _ (sv-in _)) () mt
top-normed (sv-op _ (sv-cond _ _ _)) () mt
top-normed (sv-op _ (sv-app _ _)) () mt
top-normed (sv-op _ (sv-op _ _)) () mt

-- (a leaf: its own word)
one : ∀ {σ c} {w : MV (Bt int)} → Mt σ c (Bt int) w → Σ (List Word) λ vs → Vals σ (c ∷ []) vs × norm (er w) ≡ norm (sumW vs)
one {w = w} mt = er w ∷ [] , v∷ mt v[] , M.sym (M.identityʳ (er w))

-- ★★ an add tree's value: its addends' words summed
add-val : ∀ {σ} (c : SV) {w : MV (Bt int)} → Mt σ c (Bt int) w → Σ (List Word) λ vs → Vals σ (addends c) vs × norm (er w) ≡ norm (sumW vs)
add-val (sv-op s (sv-pair a b)) {w} mt = by (isAdd s) refl
  where
    by : ∀ t → isAdd s ≡ t → Σ (List Word) λ vs → Vals _ (if t then addends a ++ addends b else sv-op s (sv-pair a b) ∷ []) vs × norm (er w) ≡ norm (sumW vs)
    by true  q =
      let (x , y , mx , my , ew) = add-mt s q mt
          (vs , Va , ea) = add-val a mx
          (ws , Vb , eb) = add-val b my
      in vs ++ ws , vals-++ Va Vb , M.trans ew (M.trans (M.∙-cong ea eb) (M.sym (sum-++ vs ws)))
    by false q = one mt
add-val sv-unit mt = one mt
add-val (sv-pair _ _) mt = one mt
add-val (sv-inl _) mt = one mt
add-val (sv-inr _) mt = one mt
add-val (sv-var _) mt = one mt
add-val sv-hidden mt = one mt
add-val (sv-lit _) mt = one mt
add-val (sv-lam1 _ _ _) mt = one mt
add-val (sv-lamω _ _ _) mt = one mt
add-val (sv-lamωᶜ _ _ _) mt = one mt
add-val (sv-ct _) mt = one mt
add-val (sv-in _) mt = one mt
add-val (sv-cond _ _ _) mt = one mt
add-val (sv-app _ _) mt = one mt
add-val (sv-op _ sv-unit) mt = one mt
add-val (sv-op _ (sv-inl _)) mt = one mt
add-val (sv-op _ (sv-inr _)) mt = one mt
add-val (sv-op _ (sv-var _)) mt = one mt
add-val (sv-op _ sv-hidden) mt = one mt
add-val (sv-op _ (sv-lit _)) mt = one mt
add-val (sv-op _ (sv-lam1 _ _ _)) mt = one mt
add-val (sv-op _ (sv-lamω _ _ _)) mt = one mt
add-val (sv-op _ (sv-lamωᶜ _ _ _)) mt = one mt
add-val (sv-op _ (sv-ct _)) mt = one mt
add-val (sv-op _ (sv-in _)) mt = one mt
add-val (sv-op _ (sv-cond _ _ _)) mt = one mt
add-val (sv-op _ (sv-app _ _)) mt = one mt
add-val (sv-op _ (sv-op _ _)) mt = one mt

-- ★ the words of the leaves a test keeps
pick : (SV → Bool) → List SV → List Word → List Word
pick p (a ∷ as) (v ∷ vs) = if p a then v ∷ pick p as vs else pick p as vs
{-# CATCHALL #-}
pick p as       vs       = []

vals-pick : ∀ {σ} (p : SV → Bool) {as vs} → Vals σ as vs → Vals σ (filterᵇ p as) (pick p as vs)
vals-pick p v[] = v[]
vals-pick p {a ∷ as} {_ ∷ vs} (v∷ {x = x} m V) = by (p a) refl
  where
    by : ∀ t → p a ≡ t → Vals _ (filterᵇ p (a ∷ as)) (if t then er x ∷ pick p as vs else pick p as vs)
    by true  q = subst (λ l → Vals _ l (er x ∷ pick p as vs)) (sym (filter-accept (λ y → T? (p y)) (subst T (sym q) tt))) (v∷ m (vals-pick p V))
    by false q = subst (λ l → Vals _ l (pick p as vs)) (sym (filter-reject (λ y → T? (p y)) (λ t → subst T q t))) (vals-pick p V)

-- ★★ the leaves' sum, split by a test: those it drops, then those it keeps
sum-pick : ∀ {σ} (p : SV → Bool) {as vs} → Vals σ as vs
         → norm (sumW vs) ≡ norm (sumW (pick (λ a → not (p a)) as vs) ⊕ sumW (pick p as vs))
sum-pick p v[] = M.sym (M.identityˡ (norm 0))
sum-pick p {a ∷ as} {_ ∷ vs} (v∷ {x = x} m V) = by (p a) refl
  where
    Tw = sumW (pick (λ a → not (p a)) as vs)
    Kw = sumW (pick p as vs)
    IH = sum-pick p V
    by : ∀ t → p a ≡ t
       → norm (er x ⊕ sumW vs) ≡ norm (sumW (if not t then er x ∷ pick (λ a → not (p a)) as vs else pick (λ a → not (p a)) as vs)
                                          ⊕ sumW (if t then er x ∷ pick p as vs else pick p as vs))
    by true  q =
      M.trans (M.∙-congˡ {er x} IH) (M.trans (M.sym (M.assoc (er x) Tw Kw)) (M.trans (M.∙-congʳ {Kw} (M.comm (er x) Tw)) (M.assoc Tw (er x) Kw)))
    by false q = M.trans (M.∙-congˡ {er x} IH) (M.sym (M.assoc (er x) Tw Kw))
