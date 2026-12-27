-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.RelabP — plan 0.159, the other tree walks, mirror M1: ★ A TREE'S ANSWER AT THE
-- WALKED TREE'S NAMES, ITS CHILDREN MOVED. A walk that writes each node in place may move its children: the node's
-- field `q` is the walked node's field `src q` (`Lowering.TreeWrite.src`; a map moves none, a mirror swaps two).
-- `relabP src v d` is `d`'s shape and words at `v`'s names, each node `v`'s node there, its child `q` `d`'s child `q`
-- at `v`'s child `src q` (`kidAt`). It recurses on `d`, so it is structural whatever `src` is. Its slots: a child's the
-- walked layer's child at `src q`, `d`'s at `q` (`rsP-kid`); a word's `d`'s, the walked layer's at `q` (`rsP-wrd`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List.Properties
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.TreeWrite.RelabP (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; Mu; inμ; FS; coh)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mpair; mbase; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; nth-++ˡ; nth-++ʳ; module SlotsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)

-- a layer's width: its fields, words and children
wd : ∀ {H} → Flat H → ℕ
wd f-id           = 1
wd f-one          = 0
wd f-b            = 1
wd (f-pair fa fb) = wd fa + wd fb

module RP {G : LF} (fG : Flat G) (src : ℕ → ℕ) where
  T : LTy
  T = μt (Kone ⊕f G)

  open SlotsOf {G} using (Slot; sb; sk; slots)

  slots-wd : ∀ {H} (fH : Flat H) (x : MV (LF∙ H T)) → length (slots fH x) ≡ wd fH
  slots-wd f-id x                  = refl
  slots-wd f-one x                 = refl
  slots-wd f-b (mbase h)           = refl
  slots-wd (f-pair fa fb) (mpair x y) =
    trans (Data.List.Properties.length-++ (slots fa x)) (cong₂ _+_ (slots-wd fa x) (slots-wd fb y))

  -- the walked layer's child at field `n` (else `v`: never, where `src` moves children onto children)
  slotKid : MV T → Maybe Slot → MV T
  slotKid v (just (sk w)) = w
  slotKid v (just (sb _)) = v
  slotKid v nothing       = v

  kidAt : List Slot → ℕ → MV T → MV T
  kidAt ss n v = slotKid v (nth ss n)

  -- ★ `d` at `v`'s names, the children moved by `src`: (`ss` the walked node's fields, `k` the field reached)
  relabP : MV T → Mu (Kone ⊕f G) → MV T
  fillL  : ∀ {H} → Flat H → List Slot → ℕ → MV (LF∙ H T) → FS H (Mu (Kone ⊕f G)) → MV (LF∙ H T)
  relabP (mmu i (minl a)) d              = mmu i (minl a)
  relabP (mmu i (minr p)) (inμ (inj₁ _)) = mmu i (minr p)
  relabP (mmu i (minr p)) (inμ (inj₂ d)) = mmu i (minr (fillL fG (slots fG p) 0 p d))
  fillL f-id ss k v d                       = relabP (kidAt ss (src k) v) d
  fillL f-one ss k v d                      = v
  fillL f-b ss k (mbase h) d                = mbase d
  fillL (f-pair fa fb) ss k (mpair x y) (a , b) = mpair (fillL fa ss k x a) (fillL fb ss (k + wd fa) y b)

  -- ★ the slots of a layer at the walked node's names (`k` the first field's number): a child `q`'s the walked node's
  -- child at `src k`, a word `d`'s the walked node's word at `k` replaced
  data RSP (ss : List Slot) : ℕ → List Slot → List Slot → Set where
    []  : ∀ {k} → RSP ss k [] []
    kid : ∀ {k b c v q} → nth ss (src k) ≡ just (sk v) → RSP ss (suc k) b c → RSP ss k (sk q ∷ b) (sk (relabP v (er q)) ∷ c)
    wrd : ∀ {k b c bs} {h d : ⟦ bs ⟧b} → nth ss k ≡ just (sb {bs} h) → RSP ss (suc k) b c → RSP ss k (sb {bs} d ∷ b) (sb {bs} d ∷ c)

  rsP-++ : ∀ {ss k b c b′ c′} → RSP ss k b c → RSP ss (k + length b) b′ c′ → RSP ss k (b ++ b′) (c ++ c′)
  rsP-++ {ss} {k} {b′ = b′} {c′} [] q = subst (λ n → RSP ss n b′ c′) (Data.Nat.Properties.+-identityʳ k) q
  rsP-++ {ss} {k} {sk _ ∷ b} {b′ = b′} {c′} (kid e p) q = kid e (rsP-++ p (subst (λ n → RSP ss n b′ c′) (Data.Nat.Properties.+-suc k (length b)) q))
  rsP-++ {ss} {k} {sb _ ∷ b} {b′ = b′} {c′} (wrd e p) q = wrd e (rsP-++ p (subst (λ n → RSP ss n b′ c′) (Data.Nat.Properties.+-suc k (length b)) q))

  -- (the second part at a field number equal to the first's end)
  rsP-++e : ∀ {ss k b c b′ c′ n} → RSP ss k b c → n ≡ k + length b → RSP ss n b′ c′ → RSP ss k (b ++ b′) (c ++ c′)
  rsP-++e {ss} {b′ = b′} {c′} p e q = rsP-++ p (subst (λ n → RSP ss n b′ c′) e q)

  -- (a field in the middle of a row)
  nth-at : ∀ {X : Set} (pre : List X) x post → nth (pre ++ x ∷ post) (length pre) ≡ just x
  nth-at []        x post = refl
  nth-at (y ∷ pre) x post = nth-at pre x post

  -- the layer `x` sits in the walked node's fields at `k`
  Sits : List Slot → ℕ → List Slot → Set
  Sits ss k xs = Σ (List Slot) λ pre → Σ (List Slot) λ post → (ss ≡ pre ++ xs ++ post) × (length pre ≡ k)

  at-k : ∀ {ss k x xs} → Sits ss k (x ∷ xs) → nth ss k ≡ just x
  at-k {k = k} (pre , post , refl , refl) = nth-at pre _ (_ ++ post)

  -- ★ `src` moves a child onto a child
  Moves : List Slot → Set
  Moves ss = ∀ n {w} → nth ss n ≡ just (sk w) → Σ (MV T) λ w′ → nth ss (src n) ≡ just (sk w′)

  -- ★★ a layer's answer at the walked node's names: its slots so
  relabP-slots : ∀ {H} (fH : Flat H) ss k (x x′ : MV (LF∙ H T)) → Sits ss k (slots fH x) → Moves ss
               → RSP ss k (slots fH x′) (slots fH (fillL fH ss k x (coh H T (er x′))))
  relabP-slots f-id ss k x x′ st mv = kid (kid-at (mv k (at-k st))) []
    where
      kid-at : (Σ (MV T) λ w′ → nth ss (src k) ≡ just (sk w′)) → nth ss (src k) ≡ just (sk (kidAt ss (src k) x))
      kid-at (w′ , e) = trans e (cong just (cong sk (sym (cong (slotKid x) e))))
  relabP-slots f-one ss k x x′ st mv = []
  relabP-slots f-b ss k (mbase h) (mbase d) st mv = wrd (at-k st) []
  relabP-slots (f-pair fa fb) _ _ (mpair x y) (mpair x′ y′) (pre , post , refl , refl) mv =
    rsP-++e (relabP-slots fa SS (length pre) x x′ (pre , slots fb y ++ post , cong (pre ++_) (Data.List.Properties.++-assoc (slots fa x) (slots fb y) post) , refl) mv)
            (cong (length pre +_) (sym (slots-wd fa x′)))
            (relabP-slots fb SS (length pre + wd fa) y y′ (pre ++ slots fa x , post , AS , LN) mv)
    where
      SS = pre ++ (slots fa x ++ slots fb y) ++ post
      AS : SS ≡ (pre ++ slots fa x) ++ slots fb y ++ post
      AS = trans (cong (pre ++_) (Data.List.Properties.++-assoc (slots fa x) (slots fb y) post))
                 (sym (Data.List.Properties.++-assoc pre (slots fa x) (slots fb y ++ post)))
      LN : length (pre ++ slots fa x) ≡ length pre + wd fa
      LN = trans (Data.List.Properties.length-++ pre) (cong (length pre +_) (slots-wd fa x))

  -- field `j` of the answer at the names: a child's (the walked node's at `src j`, `d`'s at `j`), or a word's
  rsP-kid : ∀ {ss k b c j r} → RSP ss k b c → nth c j ≡ just (sk r)
          → Σ (MV T) λ v → Σ (MV T) λ q → (nth ss (src (k + j)) ≡ just (sk v)) × (nth b j ≡ just (sk q)) × (r ≡ relabP v (er q))
  rsP-kid {ss} {k} {j = zero}  (kid {v = v} e p) refl = _ , _ , subst (λ n → nth ss (src n) ≡ just (sk v)) (sym (Data.Nat.Properties.+-identityʳ k)) e , refl , refl
  rsP-kid {j = zero}  (wrd e p) ()
  rsP-kid {ss} {k} {j = suc j} (kid e p) q = by (rsP-kid p q)
    where
      by : _ → _
      by (v , q′ , a , b , r) = v , q′ , subst (λ n → nth ss (src n) ≡ just (sk v)) (sym (Data.Nat.Properties.+-suc k j)) a , b , r
  rsP-kid {ss} {k} {j = suc j} (wrd e p) q = by (rsP-kid p q)
    where
      by : _ → _
      by (v , q′ , a , b , r) = v , q′ , subst (λ n → nth ss (src n) ≡ just (sk v)) (sym (Data.Nat.Properties.+-suc k j)) a , b , r

  rsP-wrd : ∀ {ss k b c j bs} {d : ⟦ bs ⟧b} → RSP ss k b c → nth c j ≡ just (sb {bs} d)
          → Σ ⟦ bs ⟧b λ h → (nth ss (k + j) ≡ just (sb {bs} h)) × (nth b j ≡ just (sb {bs} d))
  rsP-wrd {ss} {k} {j = zero}  (wrd {bs = bs} {h} e p) refl = _ , subst (λ n → nth ss n ≡ just (sb {bs} h)) (sym (Data.Nat.Properties.+-identityʳ k)) e , refl
  rsP-wrd {j = zero}  (kid e p) ()
  rsP-wrd {ss} {k} {j = suc j} (kid e p) q = by (rsP-wrd p q)
    where
      by : _ → _
      by (h , a , b) = h , subst (λ n → nth ss n ≡ just (sb h)) (sym (Data.Nat.Properties.+-suc k j)) a , b
  rsP-wrd {ss} {k} {j = suc j} (wrd e p) q = by (rsP-wrd p q)
    where
      by : _ → _
      by (h , a , b) = h , subst (λ n → nth ss n ≡ just (sb h)) (sym (Data.Nat.Properties.+-suc k j)) a , b
