-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyOrder — plan 0.159, the other tree walks, map B46: ★ THE COPIES' BLOCKS. The
-- lent copy allocates a node's copy, then its first child's tree's, then the pushed children's trees' (`CopySetup`'s
-- `AOT`); `ord` lists a tree's ids in that order, and the placement `φOf d N t` puts them on the blocks from `N` on, one
-- each (`Walk.Assign.assign`), every other id where `d` puts it. Over a tree whose ids are held once that placement is
-- the copies' order (`aoT`); `ord` is the tree's ids reordered (`permF`), so the placement keeps every id not in the
-- tree (`φ-off`), puts the tree's on its blocks (`φ-in`), apart (`φ-inj`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.Maybe.Base using (Maybe)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.CopyOrder (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (δ)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; module Machine)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ; assign; assign-map; assign-off; assign-in; assign-inj)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng; rng-in)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts

private
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties

  -- (a list split where its parts are as long, under a map)
  ++-split : ∀ {X : Set} (xs ys : List X) {xs′ ys′ : List X} → length xs ≡ length ys → xs ++ xs′ ≡ ys ++ ys′ → (xs ≡ ys) × (xs′ ≡ ys′)
  ++-split []       []       _ e = refl , e
  ++-split (x ∷ xs) (y ∷ ys) l e =
    let (a , b) = ++-split xs ys (Data.Nat.Properties.suc-injective l) (Data.List.Properties.∷-injectiveʳ e)
    in cong₂ _∷_ (Data.List.Properties.∷-injectiveˡ e) a , b

  map-split : ∀ {X Y : Set} (f : X → Y) (a b : List X) (c d : List Y) → length a ≡ length c → map f (a ++ b) ≡ c ++ d
            → (map f a ≡ c) × (map f b ≡ d)
  map-split f a b c d l e =
    ++-split (map f a) c (trans (Data.List.Properties.length-map f a) l) (trans (sym (Data.List.Properties.map-++ f a b)) e)

-- ★ a run of blocks: as many as asked, one after another, apart
rng-len : ∀ N k → length (rng N k) ≡ k
rng-len N zero    = refl
rng-len N (suc k) = cong suc (rng-len (suc N) k)

rng-++ : ∀ N a b → rng N (a + b) ≡ rng N a ++ rng (N + a) b
rng-++ N zero    b = cong (λ M → rng M b) (sym (Data.Nat.Properties.+-identityʳ N))
rng-++ N (suc a) b = cong (N ∷_) (trans (rng-++ (suc N) a b) (cong (λ M → rng (suc N) a ++ rng M b) (sym (Data.Nat.Properties.+-suc N a))))

rng-uniq : ∀ N k → Unique (rng N k)
rng-uniq N zero    = []
rng-uniq N (suc k) =
  Data.List.Relation.Unary.All.tabulate (λ m e → Data.Nat.Properties.<-irrefl refl (subst (suc N ≤_) (sym e) (proj₁ (rng-in (suc N) k m))))
  ∷ rng-uniq (suc N) k

-- ★ an id's count: the same in a list reordered
occ-↭ : ∀ i {xs ys} → xs ↭ ys → occ i xs ≡ occ i ys
occ-↭ i Data.List.Relation.Binary.Permutation.Propositional.refl          = refl
occ-↭ i (Data.List.Relation.Binary.Permutation.Propositional.prep x p)    = cong (δ x i +_) (occ-↭ i p)
occ-↭ i (Data.List.Relation.Binary.Permutation.Propositional.swap {xs} {ys} x y p) =
  trans (cong (λ k → δ x i + (δ y i + k)) (occ-↭ i p))
    (trans (sym (Data.Nat.Properties.+-assoc (δ x i) (δ y i) (occ i ys)))
      (trans (cong (_+ occ i ys) (Data.Nat.Properties.+-comm (δ x i) (δ y i))) (Data.Nat.Properties.+-assoc (δ y i) (δ x i) (occ i ys))))
occ-↭ i (Data.List.Relation.Binary.Permutation.Propositional.trans p q)   = trans (occ-↭ i p) (occ-↭ i q)

module CO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {C : CSU.CCode {FS} U ncty wordOf ldConst fr P} {frm : ℕ} {bl : List (VBlock ℕ)}
          {st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)} (S : CSU.CSetup {FS} U ncty wordOf ldConst fr P C frm bl st)
          (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
  open CSU.CCode C using (G; fG; LS)
  open CSU.Loop {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀ using (AOT; AOL; ao-nil; ao-node; ao[]; ao∷; wk; wk-↭)
  open SM fG using (sz; szL; szs; szs-↭)
  open SlotsOf {G} using (T)
  open SM.LayerSem LS using (kidsN; sz-kids)
  open TCs fG using (cs; csL; css; css-↭)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (pushK)
  open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (css-pushK; szs-pushK; pushK-all)

  -- ★ a tree's ids in the order its copies are allocated (with fuel: a subtree is smaller)
  mutual
    ordF : ℕ → MV T × ℕ → List Id
    ordF zero    _                     = []
    ordF (suc f) (mmu j (minl _) , nv) = []
    ordF (suc f) (mmu i (minr pv) , nv) = i ∷ ordK f (wk (kidsN pv nv))

    ordK : ℕ → List (MV T × ℕ) → List Id
    ordK f []        = []
    ordK f (kp ∷ kq) = ordF f kp ++ ordL f (pushK kq [])

    ordL : ℕ → List (MV T × ℕ) → List Id
    ordL f []       = []
    ordL f (vn ∷ L) = ordF f vn ++ ordL f L

  Fu : ℕ → MV T × ℕ → Set
  Fu f vn = sz (proj₁ vn) < f

  fuelL : ∀ f L → szs L < f → All (Fu f) L
  fuelL f []       _  = []
  fuelL f (vn ∷ L) lt =
    Data.Nat.Properties.≤-<-trans (Data.Nat.Properties.m≤m+n (sz (proj₁ vn)) (szs L)) lt
    ∷ fuelL f L (Data.Nat.Properties.≤-<-trans (Data.Nat.Properties.m≤n+m (szs L) (sz (proj₁ vn))) lt)

  -- (the walked children's sizes the node's children's)
  szW : ∀ pv nv → szL fG pv ≡ szs (wk (kidsN pv nv))
  szW pv nv = trans (sz-kids pv nv) (szs-↭ (↭-sym (wk-↭ pv nv)))

  fuelK : ∀ f pv nv → suc (szL fG pv) < suc f → All (Fu f) (wk (kidsN pv nv))
  fuelK f pv nv lt = fuelL f (wk (kidsN pv nv)) (subst (_< f) (szW pv nv) (Data.Nat.Properties.≤-pred lt))

  -- (no walked children: no children)
  wk-nil : ∀ ks → wk ks ≡ [] → ks ≡ []
  wk-nil [] _ = refl

  pushS : ∀ kq → szs (pushK kq []) ≡ szs kq
  pushS kq = trans (szs-pushK kq []) (Data.Nat.Properties.+-identityʳ (szs kq))

  -- ★ as many as the tree's nodes
  mutual
    lenF : ∀ f vn → Fu f vn → length (ordF f vn) ≡ sz (proj₁ vn)
    lenF zero    vn                       ()
    lenF (suc f) (mmu j (minl _) , nv)    _  = refl
    lenF (suc f) (mmu i (minr pv) , nv)   lt = cong suc (trans (lenK f (wk (kidsN pv nv)) (fuelK f pv nv lt)) (sym (szW pv nv)))

    lenK : ∀ f ks → All (Fu f) ks → length (ordK f ks) ≡ szs ks
    lenK f []        _        = refl
    lenK f (kp ∷ kq) (a ∷ as) =
      trans (Data.List.Properties.length-++ (ordF f kp))
        (cong₂ _+_ (lenF f kp a) (trans (lenL f (pushK kq []) (pushK-all kq [] as [])) (pushS kq)))

    lenL : ∀ f L → All (Fu f) L → length (ordL f L) ≡ szs L
    lenL f []       _        = refl
    lenL f (vn ∷ L) (a ∷ as) = trans (Data.List.Properties.length-++ (ordF f vn)) (cong₂ _+_ (lenF f vn a) (lenL f L as))

  module Ord (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) (kc : ∀ pv nv → ¬ (kidsN pv nv ≡ [])) where
    -- ★ the tree's ids, reordered
    mutual
      permF : ∀ f vn → Fu f vn → ordF f vn ↭ cs (proj₁ vn)
      permF zero    vn                       ()
      permF (suc f) (mmu j (minl _) , nv)    _  = ↭-refl
      permF (suc f) (mmu i (minr pv) , nv)   lt =
        Data.List.Relation.Binary.Permutation.Propositional.prep i
          (↭-trans (permK f (wk (kidsN pv nv)) (fuelK f pv nv lt)) (↭-trans (css-↭ (wk-↭ pv nv)) (↭-reflexive (sym (csK pv nv)))))

      permK : ∀ f ks → All (Fu f) ks → ordK f ks ↭ css ks
      permK f []        _        = ↭-refl
      permK f (kp ∷ kq) (a ∷ as) =
        PP′.++⁺ (permF f kp a)
          (↭-trans (permL f (pushK kq []) (pushK-all kq [] as []))
            (↭-trans (css-pushK kq []) (↭-reflexive (Data.List.Properties.++-identityʳ (css kq)))))

      permL : ∀ f L → All (Fu f) L → ordL f L ↭ css L
      permL f []       _        = ↭-refl
      permL f (vn ∷ L) (a ∷ as) = PP′.++⁺ (permF f vn a) (permL f L as)

    -- ★ placed on a run of blocks in that order: the copies' order
    mutual
      aotF : ∀ φ f N vn → Fu f vn → map φ (ordF f vn) ≡ rng N (sz (proj₁ vn)) → AOT φ N vn
      aotF φ zero    N vn                         () e
      aotF φ (suc f) N (mmu j (minl mone) , nv)   _  e = ao-nil
      aotF φ (suc f) N (mmu i (minr pv) , nv)     lt e =
        aotN φ f N i pv nv (wk (kidsN pv nv)) refl (fuelK f pv nv lt) (trans e (cong (λ k → N ∷ rng (suc N) k) (szW pv nv)))

      aotN : ∀ φ f N i pv nv ks → wk (kidsN pv nv) ≡ ks → All (Fu f) ks → map φ (i ∷ ordK f ks) ≡ N ∷ rng (suc N) (szs ks)
           → AOT φ N (mmu i (minr pv) , nv)
      aotN φ f N i pv nv []        kN _        e = ⊥-elim (kc pv nv (wk-nil (kidsN pv nv) kN))
      aotN φ f N i pv nv (kp ∷ kq) kN (a ∷ as) e =
        ao-node (Data.List.Properties.∷-injectiveˡ e) kN (aotF φ f (suc N) kp a (proj₁ SP))
                (aotL φ f (suc N + sz (proj₁ kp)) (pushK kq []) (pushK-all kq [] as []) (proj₂ SP))
        where
          TL : map φ (ordF f kp ++ ordL f (pushK kq [])) ≡ rng (suc N) (sz (proj₁ kp)) ++ rng (suc N + sz (proj₁ kp)) (szs (pushK kq []))
          TL = trans (Data.List.Properties.∷-injectiveʳ e)
                 (trans (cong (λ k → rng (suc N) (sz (proj₁ kp) + k)) (sym (pushS kq))) (rng-++ (suc N) (sz (proj₁ kp)) (szs (pushK kq []))))
          SP = map-split φ (ordF f kp) (ordL f (pushK kq [])) _ _ (trans (lenF f kp a) (sym (rng-len (suc N) (sz (proj₁ kp))))) TL

      aotL : ∀ φ f N L → All (Fu f) L → map φ (ordL f L) ≡ rng N (szs L) → AOL φ N L
      aotL φ f N []       _        e = ao[]
      aotL φ f N (vn ∷ L) (a ∷ as) e = ao∷ (aotF φ f N vn a (proj₁ SP)) (aotL φ f (N + sz (proj₁ vn)) L as (proj₂ SP))
        where
          SP = map-split φ (ordF f vn) (ordL f L) _ _ (trans (lenF f vn a) (sym (rng-len N (sz (proj₁ vn)))))
                 (trans e (rng-++ N (sz (proj₁ vn)) (szs L)))

    -- ★★ the placement of a tree's copies, from block N
    ord : MV T × ℕ → List Id
    ord vn = ordF (suc (sz (proj₁ vn))) vn

    fu : ∀ vn → Fu (suc (sz (proj₁ vn))) vn
    fu vn = Data.Nat.Properties.n<1+n (sz (proj₁ vn))

    φOf : (Id → ℕ) → ℕ → MV T × ℕ → Id → ℕ
    φOf d N vn = assign (ord vn) (rng N (sz (proj₁ vn))) d

    occ-ord : ∀ vn i → occ i (ord vn) ≡ occ i (cs (proj₁ vn))
    occ-ord vn i = occ-↭ i (permF (suc (sz (proj₁ vn))) vn (fu vn))

    len-ord : ∀ vn N → length (ord vn) ≡ length (rng N (sz (proj₁ vn)))
    len-ord vn N = trans (lenF (suc (sz (proj₁ vn))) vn (fu vn)) (sym (rng-len N (sz (proj₁ vn))))

    -- over a tree whose ids are held once: the copies' order
    aoT : ∀ d N vn → (∀ i → occ i (cs (proj₁ vn)) ≤ 1) → AOT (φOf d N vn) N vn
    aoT d N vn u =
      aotF (φOf d N vn) (suc (sz (proj₁ vn))) N vn (fu vn)
        (assign-map (ord vn) (rng N (sz (proj₁ vn))) d (λ i → subst (_≤ 1) (sym (occ-ord vn i)) (u i)) (len-ord vn N))

    -- every id not in the tree kept
    φ-off : ∀ d N vn i → occ i (cs (proj₁ vn)) ≡ 0 → φOf d N vn i ≡ d i
    φ-off d N vn i o = assign-off (ord vn) (rng N (sz (proj₁ vn))) d i (trans (occ-ord vn i) o)

    -- the tree's on its blocks
    φ-in : ∀ d N vn i → 1 ≤ occ i (cs (proj₁ vn)) → φOf d N vn i ∈ rng N (sz (proj₁ vn))
    φ-in d N vn i o = assign-in (ord vn) (rng N (sz (proj₁ vn))) d i (len-ord vn N) (subst (1 ≤_) (sym (occ-ord vn i)) o)

    -- apart
    φ-inj : ∀ d N vn i i′ → 1 ≤ occ i (cs (proj₁ vn)) → 1 ≤ occ i′ (cs (proj₁ vn)) → φOf d N vn i ≡ φOf d N vn i′ → i ≡ i′
    φ-inj d N vn i i′ o o′ =
      assign-inj (ord vn) (rng N (sz (proj₁ vn))) d (len-ord vn N) (rng-uniq N (sz (proj₁ vn))) i i′
        (subst (1 ≤_) (sym (occ-ord vn i)) o) (subst (1 ≤_) (sym (occ-ord vn i′)) o′)
