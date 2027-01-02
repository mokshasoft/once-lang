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

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; map; concatMap)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional
import Data.List.Relation.Binary.Permutation.Propositional.Properties
import Data.List.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₂)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Sum.Base
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Membership.Propositional.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.TreeWrite.RelabP (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; _⊗f_; Mu; inμ; FS; coh)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf; layIn)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair; mbase; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ; occ-↭)
open import Once.LinCore.VCode.Arm.Walk.UniqueSub fmt ans bw using (occ-++)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)

-- a layer's width: its fields, words and children
wd : ∀ {H} → Flat H → ℕ
wd f-id           = 1
wd f-one          = 0
wd f-b            = 1
wd (f-pair fa fb) = wd fa + wd fb

-- a layer's fields start at `k` and end at `k + wd`
off-r : ∀ {H} (fH : Flat H) k → proj₂ (layIn H k) ≡ k + wd fH
off-r f-id k           = sym (Data.Nat.Properties.+-comm k 1)
off-r f-one k          = sym (Data.Nat.Properties.+-identityʳ k)
off-r f-b k            = sym (Data.Nat.Properties.+-comm k 1)
off-r {G ⊗f H} (f-pair fa fb) k =
  trans (off-r fb (proj₂ (layIn G k))) (trans (cong (_+ wd fb) (off-r fa k)) (Data.Nat.Properties.+-assoc k (wd fa) (wd fb)))

-- ★ a walked node whose answer is a nil, kept as it is (a map's, a mirror's, a copy's: their answers never cut)
keepN : ∀ {G : LF} → Id → MV (LF∙ G (μt (Kone ⊕f G))) → MV (μt (Kone ⊕f G))
keepN i p = mmu i (minr p)

-- (`cut i p`: a walked node `mmu i (minr p)` whose answer is a nil, at the walked names; a prune's, a nil placed at 0)
-- ★ a layer's ids: its children's, in field order (a walked layer's and an answer's alike)
layF : ∀ {T : LTy} → (MV T → List Id) → ∀ {H} → Flat H → MV (LF∙ H T) → List Id
layF F f-id v                     = F v
layF F f-one v                    = []
layF F f-b v                      = []
layF F (f-pair fa fb) (mpair a b) = layF F fa a ++ layF F fb b

module RP {G : LF} (fG : Flat G) (src : ℕ → ℕ) (cut : Id → MV (LF∙ G (μt (Kone ⊕f G))) → MV (μt (Kone ⊕f G))) where
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm; ++⁺; ++⁺ˡ; ∈-resp-↭)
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
  relabP (mmu i (minr p)) (inμ (inj₁ _)) = cut i p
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

  -- (the sub-layers of a pair sit at their offsets)
  sits-l : ∀ {H₁ H₂} (fa : Flat H₁) (fb : Flat H₂) {ss k} x y → Sits ss k (slots fa x ++ slots fb y) → Sits ss k (slots fa x)
  sits-l fa fb x y (pre , post , e , l) = pre , slots fb y ++ post , trans e (cong (pre ++_) (Data.List.Properties.++-assoc (slots fa x) (slots fb y) post)) , l

  sits-r : ∀ {H₁ H₂} (fa : Flat H₁) (fb : Flat H₂) {ss k} x y → Sits ss k (slots fa x ++ slots fb y) → Sits ss (k + wd fa) (slots fb y)
  sits-r fa fb x y (pre , post , e , l) =
    pre ++ slots fa x , post
    , trans e (trans (cong (pre ++_) (Data.List.Properties.++-assoc (slots fa x) (slots fb y) post))
                     (sym (Data.List.Properties.++-assoc pre (slots fa x) (slots fb y ++ post))))
    , trans (Data.List.Properties.length-++ pre) (cong₂ _+_ l (slots-wd fa x))

  -- ★ a kid field's slot holds a child
  slot-kid : ∀ {H} (fH : Flat H) ss k x → Sits ss k (slots fH x) → ∀ {j} → j ∈ kidsOf H k → Σ (MV T) λ w → nth ss j ≡ just (sk w)
  slot-kid f-id ss k x st (here refl) = x , at-k st
  slot-kid {H₁ ⊗f H₂} (f-pair fa fb) ss k (mpair x y) st {j} m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (kidsOf H₁ k) m)
    where
      by : _ → Σ (MV T) λ w → nth ss j ≡ just (sk w)
      by (inj₁ a) = slot-kid fa ss k x (sits-l fa fb x y st) a
      by (inj₂ b) = slot-kid fb ss (k + wd fa) y (sits-r fa fb x y st) (subst (λ n → j ∈ kidsOf H₂ n) (off-r fa k) b)

  -- ★ so `src` moves a child onto a child in every layer where it keeps the kid fields kid fields
  moves-of : (∀ {k} → k ∈ kidsOf G 0 → src k ∈ kidsOf G 0) → (∀ p {n w} → nth (slots fG p) n ≡ just (sk w) → n ∈ kidsOf G 0)
           → ∀ p → Moves (slots fG p)
  moves-of srcK kin p n e = slot-kid fG (slots fG p) 0 p ([] , [] , sym (Data.List.Properties.++-identityʳ (slots fG p)) , refl) (srcK (kin p e))

  -- a layer's ids of one kind: its children's in field order

  -- ★★ THE ANSWER'S IDS ARE THE WALKED TREE'S, REORDERED. For `F` a tree's ids of one kind (its nodes' `tids`, its nils'
  -- `nids`): a layer's are its children's in field order (`layF`); the walked layer's are its children's at the kid fields
  -- (`walked-ids`), the relabelled layer's its children's at `src` of them (`fill-ids`), so where `src` permutes the kid
  -- fields and moves a child onto a child in every layer the two are one list reordered (`F-relabP`).
  module Ids (F : MV T → List Id) (Fn : Id → List Id → List Id)
             (Feq : ∀ i p → F (mmu i (minr p)) ≡ Fn i (layF F fG p)) (Fresp : ∀ i {xs ys} → xs ↭ ys → Fn i xs ↭ Fn i ys)
             (mv : ∀ p → Moves (slots fG p)) (permK : map src (kidsOf G 0) ↭ kidsOf G 0) where

    FS′ : Maybe Slot → List Id
    FS′ (just (sk w)) = F w
    FS′ (just (sb _)) = []
    FS′ nothing       = []

    private
      cm-++ : ∀ {X : Set} (g : X → List Id) xs ys → concatMap g (xs ++ ys) ≡ concatMap g xs ++ concatMap g ys
      cm-++ g []       ys = refl
      cm-++ g (x ∷ xs) ys = trans (cong (g x ++_) (cm-++ g xs ys)) (sym (Data.List.Properties.++-assoc (g x) (concatMap g xs) (concatMap g ys)))

      cm-map : ∀ {X : Set} (g : X → List Id) (f : X → X) xs → concatMap (λ y → g (f y)) xs ≡ concatMap g (map f xs)
      cm-map g f []       = refl
      cm-map g f (x ∷ xs) = cong (g (f x) ++_) (cm-map g f xs)

      cm-↭ : ∀ {X : Set} (g : X → List Id) {xs ys} → xs ↭ ys → concatMap g xs ↭ concatMap g ys
      cm-↭ g Data.List.Relation.Binary.Permutation.Propositional.refl = ↭-refl
      cm-↭ g (Data.List.Relation.Binary.Permutation.Propositional.prep x p) = PP′.++⁺ˡ (g x) (cm-↭ g p)
      cm-↭ g (Data.List.Relation.Binary.Permutation.Propositional.swap {xs} {ys} x y p) =
        ↭-trans (↭-reflexive (sym (Data.List.Properties.++-assoc (g x) (g y) (concatMap g xs))))
          (↭-trans (PP′.++⁺ (PP′.++-comm (g x) (g y)) (cm-↭ g p))
                   (↭-reflexive (Data.List.Properties.++-assoc (g y) (g x) (concatMap g ys))))
      cm-↭ g (Data.List.Relation.Binary.Permutation.Propositional.trans p q) = ↭-trans (cm-↭ g p) (cm-↭ g q)



    -- ★ the walked layer's ids: its children's at its kid fields
    walked-ids : ∀ {H} (fH : Flat H) ss k x → Sits ss k (slots fH x) → layF F fH x ≡ concatMap (λ k′ → FS′ (nth ss k′)) (kidsOf H k)
    walked-ids f-id ss k x st = trans (sym (Data.List.Properties.++-identityʳ (F x))) (cong (λ s → FS′ s ++ []) (sym (at-k st)))
    walked-ids f-one ss k x st = refl
    walked-ids f-b ss k (mbase h) st = refl
    walked-ids {H₁ ⊗f H₂} (f-pair fa fb) ss k (mpair x y) st =
      trans (cong₂ _++_ (walked-ids fa ss k x (sits-l fa fb x y st))
                        (trans (walked-ids fb ss (k + wd fa) y (sits-r fa fb x y st)) (cong (λ n → concatMap (λ k′ → FS′ (nth ss k′)) (kidsOf H₂ n)) (sym (off-r fa k)))))
            (sym (cm-++ (λ k′ → FS′ (nth ss k′)) (kidsOf H₁ k) (kidsOf H₂ (proj₂ (layIn H₁ k)))))

    private
      st₀ : ∀ p → Sits (slots fG p) 0 (slots fG p)
      st₀ p = [] , [] , sym (Data.List.Properties.++-identityʳ (slots fG p)) , refl

    -- ★★ the answer's ids against the walked tree's, by any relation on id lists that equal lists, reordered lists and
    -- joined lists keep (`R-≡`, `R-↭`, `R-++`, transitive), that a node's ids keep from its children's (`R-Fn`), and
    -- that a cut's ids have against its node's (`R-cut`)
    module ByRel (R : List Id → List Id → Set) (R-≡ : ∀ {xs ys} → xs ≡ ys → R xs ys) (R-trans : ∀ {xs ys zs} → R xs ys → R ys zs → R xs zs)
                 (R-↭ : ∀ {xs ys} → xs ↭ ys → R xs ys) (R-++ : ∀ {xs xs′ ys ys′} → R xs xs′ → R ys ys′ → R (xs ++ ys) (xs′ ++ ys′))
                 (R-Fn : ∀ i {xs ys} → R xs ys → R (Fn i xs) (Fn i ys)) (R-cut : ∀ i p → R (F (cut i p)) (F (mmu i (minr p)))) where
      mutual
        F-relabR : ∀ v d → R (F (relabP v d)) (F v)
        F-relabR (mmu i (minl a)) d              = R-≡ refl
        F-relabR (mmu i (minr p)) (inμ (inj₁ _)) = R-cut i p
        F-relabR (mmu i (minr p)) (inμ (inj₂ d)) =
          R-trans (R-≡ (Feq i _))
            (R-trans (R-Fn i (fill-idsR fG (slots fG p) 0 p d (st₀ p) (mv p)))
              (R-trans (R-Fn i (R-trans (R-≡ (cm-map (λ k′ → FS′ (nth (slots fG p) k′)) src (kidsOf G 0)))
                                        (R-↭ (cm-↭ (λ k′ → FS′ (nth (slots fG p) k′)) permK))))
                       (R-≡ (trans (cong (Fn i) (sym (walked-ids fG (slots fG p) 0 p (st₀ p)))) (sym (Feq i p))))))

        -- the relabelled layer's ids: the walked children's at `src` of the kid fields
        fill-idsR : ∀ {H} (fH : Flat H) ss k x d → Sits ss k (slots fH x) → Moves ss
                  → R (layF F fH (fillL fH ss k x d)) (concatMap (λ k′ → FS′ (nth ss (src k′))) (kidsOf H k))
        fill-idsR f-id ss k x d st m = kidR ss k x d (m k (at-k st))
        fill-idsR f-one ss k x d st m = R-≡ refl
        fill-idsR f-b ss k (mbase h) d st m = R-≡ refl
        fill-idsR {H₁ ⊗f H₂} (f-pair fa fb) ss k (mpair x y) (a , b) st m =
          R-trans (R-++ (fill-idsR fa ss k x a (sits-l fa fb x y st) m)
                        (R-trans (fill-idsR fb ss (k + wd fa) y b (sits-r fa fb x y st) m)
                                 (R-≡ (cong (λ n → concatMap (λ k′ → FS′ (nth ss (src k′))) (kidsOf H₂ n)) (sym (off-r fa k))))))
                  (R-≡ (sym (cm-++ (λ k′ → FS′ (nth ss (src k′))) (kidsOf H₁ k) (kidsOf H₂ (proj₂ (layIn H₁ k))))))

        kidR : ∀ ss k x d → (Σ (MV T) λ w′ → nth ss (src k) ≡ just (sk w′)) → R (F (relabP (kidAt ss (src k) x) d)) (FS′ (nth ss (src k)) ++ [])
        kidR ss k x d (w′ , e) =
          R-trans (R-≡ (cong (λ s → F (relabP (slotKid x s) d)) e))
            (R-trans (F-relabR w′ d) (R-≡ (trans (sym (Data.List.Properties.++-identityʳ (F w′))) (cong (λ s → FS′ s ++ []) (sym e)))))

    -- ★★ the answer's ids, the walked tree's reordered, where a cut keeps a node's ids (a map: no cut)
    module Perm (Fcut : ∀ i p → F (cut i p) ↭ F (mmu i (minr p))) where
      F-relabP : ∀ v d → F (relabP v d) ↭ F v
      F-relabP = ByRel.F-relabR _↭_ ↭-reflexive ↭-trans (λ q → q) PP′.++⁺ Fresp Fcut

    -- ★★ the answer's ids among the walked tree's, where a cut's are among the node's (a prune: its leftmost nil)
    module Sub (Fmono : ∀ i {xs ys} → (∀ {j} → j ∈ xs → j ∈ ys) → ∀ {j} → j ∈ Fn i xs → j ∈ Fn i ys)
               (Fcut⊆ : ∀ i p {j} → j ∈ F (cut i p) → j ∈ F (mmu i (minr p))) where
      private
        In : List Id → List Id → Set
        In xs ys = ∀ {j} → j ∈ xs → j ∈ ys
        in-++ : ∀ {xs xs′ ys ys′} → In xs xs′ → In ys ys′ → In (xs ++ ys) (xs′ ++ ys′)
        in-++ {xs} {xs′} {ys} {ys′} f g {j} m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ xs m)
          where
            by : j ∈ xs ⊎ j ∈ ys → j ∈ xs′ ++ ys′
            by (inj₁ q) = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (f q)
            by (inj₂ q) = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ xs′ (g q)
      F-relabP⊆ : ∀ v d {j} → j ∈ F (relabP v d) → j ∈ F v
      F-relabP⊆ v d = ByRel.F-relabR In (λ e {j} m → subst (j ∈_) e m) (λ f g m → g (f m)) (λ q m → PP′.∈-resp-↭ q m) in-++ Fmono Fcut⊆ v d

    -- ★★ the answer's ids at most as often as the walked tree's, where a cut's are at most as often as the node's
    module Count (Fcnt : ∀ i {xs ys} → (∀ j → occ j xs ≤ occ j ys) → ∀ j → occ j (Fn i xs) ≤ occ j (Fn i ys))
                 (Fcut≤ : ∀ i p j → occ j (F (cut i p)) ≤ occ j (F (mmu i (minr p)))) where
      private
        Le : List Id → List Id → Set
        Le xs ys = ∀ j → occ j xs ≤ occ j ys
        le-++ : ∀ {xs xs′ ys ys′} → Le xs xs′ → Le ys ys′ → Le (xs ++ ys) (xs′ ++ ys′)
        le-++ {xs} {xs′} {ys} {ys′} f g j =
          subst₂ _≤_ (sym (occ-++ j xs ys)) (sym (occ-++ j xs′ ys′)) (Data.Nat.Properties.+-mono-≤ (f j) (g j))
      F-relabP≤ : ∀ v d j → occ j (F (relabP v d)) ≤ occ j (F v)
      F-relabP≤ = ByRel.F-relabR Le (λ {xs} {ys} e j → Data.Nat.Properties.≤-reflexive (cong (occ j) e))
                    (λ {xs} {ys} {zs} f g j → Data.Nat.Properties.≤-trans (f j) (g j))
                    (λ {xs} {ys} q j → Data.Nat.Properties.≤-reflexive (occ-↭ j q))
                    (λ {xs} {xs′} {ys} {ys′} → le-++ {xs} {xs′} {ys} {ys′}) (λ i {xs} {ys} → Fcnt i {xs} {ys}) Fcut≤


  -- ★ one shape, the children moved: a nil at a nil, a node at a node, its child `q` at the walked child `src q`; a node
  -- at a nil where the walk cuts it (`cut`'s answer that nil: a prune's; at `keepN` never, a node's erasure no nil's)
  data AgP : MV T → Mu (Kone ⊕f G) → Set
  data AgPL : ∀ {H} → Flat H → List Slot → ℕ → MV (LF∙ H T) → FS H (Mu (Kone ⊕f G)) → Set

  data AgP where
    agp-nil  : ∀ {i a d} → AgP (mmu i (minl a)) (inμ (inj₁ d))
    agp-node : ∀ {i p d} → AgPL fG (slots fG p) 0 p d → AgP (mmu i (minr p)) (inμ (inj₂ d))
    agp-cut  : ∀ {i p d} → er (cut i p) ≡ inμ (inj₁ d) → AgP (mmu i (minr p)) (inμ (inj₁ d))

  data AgPL where
    apl-id   : ∀ {ss k v d} → AgP (kidAt ss (src k) v) d → AgPL f-id ss k v d
    apl-one  : ∀ {ss k v d} → AgPL f-one ss k v d
    apl-b    : ∀ {b ss k v d} → AgPL (f-b {b}) ss k v d
    apl-pair : ∀ {H₁ H₂} {fa : Flat H₁} {fb : Flat H₂} {ss k a b d₁ d₂}
             → AgPL fa ss k a d₁ → AgPL fb ss (k + wd fa) b d₂ → AgPL (f-pair fa fb) ss k (mpair a b) (d₁ , d₂)

  -- (a value erasing to a nil is a nil)
  er-nil : ∀ (u : MV T) {d} → er u ≡ inμ (inj₁ d) → Σ Id λ j → Σ _ λ a → u ≡ mmu j (minl a)
  er-nil (mmu j (minl a)) q = j , a , refl
  er-nil (mmu j (minr p)) ()

  -- ★★ so the answer at the walked tree's names erases to the answer
  er-relabP : ∀ v d → AgP v d → er (relabP v d) ≡ d
  er-fillL  : ∀ {H} (fH : Flat H) ss k x d → AgPL fH ss k x d → coh H T (er (fillL fH ss k x d)) ≡ d
  er-relabP (mmu i (minl a)) (inμ (inj₁ d)) agp-nil = refl
  er-relabP (mmu i (minr p)) (inμ (inj₂ d)) (agp-node al) = cong (λ z → inμ (inj₂ z)) (er-fillL fG (slots fG p) 0 p d al)
  er-relabP (mmu i (minr p)) (inμ (inj₁ d)) (agp-cut q) = q
  er-fillL f-id ss k v d (apl-id ag) = er-relabP (kidAt ss (src k) v) d ag
  er-fillL f-one ss k mone d apl-one = refl
  er-fillL f-b ss k (mbase h) d apl-b = refl
  er-fillL (f-pair fa fb) ss k (mpair a b) (d₁ , d₂) (apl-pair x y) = cong₂ _,_ (er-fillL fa ss k a d₁ x) (er-fillL fb ss (k + wd fa) b d₂ y)

  -- (a field of a row: in its first part, or at the first part's length on in its second)
  nth-++⁻ : ∀ {X : Set} (A B : List X) j {z} → nth (A ++ B) j ≡ just z → (nth A j ≡ just z) ⊎ (Σ ℕ λ j′ → (j ≡ length A + j′) × (nth B j′ ≡ just z))
  nth-++⁻ []      B j       e = inj₂ (j , refl , e)
  nth-++⁻ (a ∷ A) B zero    e = inj₁ e
  nth-++⁻ (a ∷ A) B (suc j) e = Data.Sum.Base.map (λ e′ → e′) (λ { (j′ , q , e′) → j′ , cong suc q , e′ }) (nth-++⁻ A B j e)

  -- ★ and back: an agreeing layer's child slot `j` agrees with the walked child at `src j`, a child (`Moves`)
  agPL-at : ∀ {H} (fH : Flat H) ss k x (y : MV (LF∙ H T)) → Sits ss k (slots fH x) → Moves ss → AgPL fH ss k x (coh H T (er y))
          → ∀ j q → nth (slots fH y) j ≡ just (sk q) → Σ (MV T) λ w′ → (nth ss (src (k + j)) ≡ just (sk w′)) × AgP w′ (er q)
  agPL-at f-id ss k x y st mv (apl-id ag) zero .y refl = by (mv k (at-k st))
    where
      by : (Σ (MV T) λ w′ → nth ss (src k) ≡ just (sk w′)) → Σ (MV T) λ w′ → (nth ss (src (k + 0)) ≡ just (sk w′)) × AgP w′ (er y)
      by (w′ , e) = w′ , trans (cong (λ n → nth ss (src n)) (Data.Nat.Properties.+-identityʳ k)) e
                       , subst (λ z → AgP z (er y)) (cong (slotKid x) e) ag
  agPL-at f-id ss k x y st mv al (suc j) q ()
  agPL-at f-one ss k x y st mv al j q ()
  agPL-at f-b ss k x (mbase d) st mv al zero q ()
  agPL-at f-b ss k x (mbase d) st mv al (suc j) q ()
  agPL-at (f-pair fa fb) ss k (mpair a b) (mpair ya yb) st mv (apl-pair al₁ al₂) j q e =
    Data.Sum.Base.[ (λ e₁ → agPL-at fa ss k a ya (sits-l fa fb a b st) mv al₁ j q e₁)
                  , (λ { (j′ , jq , e₂) → by j′ jq (agPL-at fb ss (k + wd fa) b yb (sits-r fa fb a b st) mv al₂ j′ q e₂) }) ]′
      (nth-++⁻ (slots fa ya) (slots fb yb) j e)
    where
      by : ∀ j′ → j ≡ length (slots fa ya) + j′ → (Σ (MV T) λ w′ → (nth ss (src (k + wd fa + j′)) ≡ just (sk w′)) × AgP w′ (er q))
         → Σ (MV T) λ w′ → (nth ss (src (k + j)) ≡ just (sk w′)) × AgP w′ (er q)
      by j′ jq (w′ , e′ , ag) =
        w′ , trans (cong (λ n → nth ss (src (k + n))) (trans jq (cong (_+ j′) (slots-wd fa ya))))
                   (trans (cong (λ n → nth ss (src n)) (sym (Data.Nat.Properties.+-assoc k (wd fa) j′))) e′) , ag

  -- ★ one shape, slot by slot: each child slot `j` of the answer's layer `y` agrees with the walked child at `src j`
  agPL-of : ∀ {H} (fH : Flat H) ss k x (y : MV (LF∙ H T))
          → (∀ j q → nth (slots fH y) j ≡ just (sk q) → Σ (MV T) λ w′ → (nth ss (src (k + j)) ≡ just (sk w′)) × AgP w′ (er q))
          → AgPL fH ss k x (coh H T (er y))
  agPL-of f-id ss k x y h = by (h 0 y refl)
    where
      by : (Σ (MV T) λ w′ → (nth ss (src (k + 0)) ≡ just (sk w′)) × AgP w′ (er y)) → AgPL f-id ss k x (er y)
      by (w′ , e , ag) = apl-id (subst (λ z → AgP z (er y))
                                   (sym (cong (slotKid x) (trans (cong (λ n → nth ss (src n)) (sym (Data.Nat.Properties.+-identityʳ k))) e))) ag)
  agPL-of f-one ss k x y h = apl-one
  agPL-of f-b ss k x (mbase d) h = apl-b
  agPL-of (f-pair fa fb) ss k (mpair a b) (mpair ya yb) h =
    apl-pair (agPL-of fa ss k a ya (λ j q e → h j q (nth-++ˡ (slots fa ya) (slots fb yb) e)))
             (agPL-of fb ss (k + wd fa) b yb (λ j q e → by j q (h (wd fa + j) q (trans (cong (λ n → nth (slots fa ya ++ slots fb yb) (n + j)) (sym (slots-wd fa ya)))
                                                                                    (trans (nth-++ʳ (slots fa ya) (slots fb yb) j) e)))))
    where
      by : ∀ j q → (Σ (MV T) λ w′ → (nth ss (src (k + (wd fa + j))) ≡ just (sk w′)) × AgP w′ (er q))
         → Σ (MV T) λ w′ → (nth ss (src (k + wd fa + j)) ≡ just (sk w′)) × AgP w′ (er q)
      by j q (w′ , e , ag) = w′ , trans (cong (λ n → nth ss (src n)) (Data.Nat.Properties.+-assoc k (wd fa) j)) e , ag

  -- ★ where `src` keeps each child in place (the identity fields: a tree's copy), a tree at its own shape is itself
  module Self (kin : ∀ p {n w} → nth (slots fG p) n ≡ just (sk w) → n ∈ kidsOf G 0)
              (sid : ∀ {k} → k ∈ kidsOf G 0 → src k ≡ k) where
    relabP-self : ∀ v → relabP v (er v) ≡ v
    fill-self   : ∀ {H} (fH : Flat H) ss k (x : MV (LF∙ H T)) → Sits ss k (slots fH x)
                → (∀ {n w} → nth ss n ≡ just (sk w) → src n ≡ n) → fillL fH ss k x (coh H T (er x)) ≡ x
    relabP-self (mmu i (minl a)) = refl
    relabP-self (mmu i (minr p)) =
      cong (λ z → mmu i (minr z))
           (fill-self fG (slots fG p) 0 p ([] , [] , sym (Data.List.Properties.++-identityʳ (slots fG p)) , refl) (λ e → sid (kin p e)))
    fill-self f-id ss k v st ks =
      trans (cong (λ z → relabP z (er v)) (trans (cong (λ n → slotKid v (nth ss n)) (ks (at-k st))) (cong (slotKid v) (at-k st))))
            (relabP-self v)
    fill-self f-one ss k mone st ks = refl
    fill-self f-b ss k (mbase h) st ks = refl
    fill-self (f-pair fa fb) ss k (mpair a b) st ks =
      cong₂ mpair (fill-self fa ss k a (sits-l fa fb a b st) ks) (fill-self fb ss (k + wd fa) b (sits-r fa fb a b st) ks)

    -- ★ and a tree agrees with its own shape
    agP-self  : ∀ v → AgP v (er v)
    agPL-self : ∀ {H} (fH : Flat H) ss k (x : MV (LF∙ H T)) → Sits ss k (slots fH x)
              → (∀ {n w} → nth ss n ≡ just (sk w) → src n ≡ n) → AgPL fH ss k x (coh H T (er x))
    agP-self (mmu i (minl a)) = agp-nil
    agP-self (mmu i (minr p)) =
      agp-node (agPL-self fG (slots fG p) 0 p ([] , [] , sym (Data.List.Properties.++-identityʳ (slots fG p)) , refl) (λ e → sid (kin p e)))
    agPL-self f-id ss k v st ks =
      apl-id (subst (λ z → AgP z (er v)) (sym (trans (cong (λ n → slotKid v (nth ss n)) (ks (at-k st))) (cong (slotKid v) (at-k st)))) (agP-self v))
    agPL-self f-one ss k mone st ks = apl-one
    agPL-self f-b ss k (mbase h) st ks = apl-b
    agPL-self (f-pair fa fb) ss k (mpair a b) st ks =
      apl-pair (agPL-self fa ss k a (sits-l fa fb a b st) ks) (agPL-self fb ss (k + wd fa) b (sits-r fa fb a b st) ks)
