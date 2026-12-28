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

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Membership.Propositional.Properties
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
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ; occ-↭; assign; assign-map; assign-off; assign-in; assign-inj)
open import Once.LinCore.VCode.Arm.Walk.UniqueSub fmt ans bw using (occ-++)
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


module CO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {C : CSU.CCode {FS} U ncty wordOf ldConst fr P} {frm : ℕ} {bl : List (VBlock ℕ)}
          {st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)} (S : CSU.CSetup {FS} U ncty wordOf ldConst fr P C frm bl st)
          (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
  open CSU.CCode C using (G; fG; LS; keep)
  open CSU.Loop {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀ using (AOT; AOL; ao-nil; ao-node; ao-cut; ao[]; ao∷; wk; wk-↭; KIn; kin-here; kin-kid; kin-nd)
  open SM fG using (sz; szL; szs; szs-↭)
  open SlotsOf {G} using (T)
  open SM.LayerSem LS using (kidsN; sz-kids)
  open TCs fG using (cs; csL; css; css-↭)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (pushK)
  open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (css-pushK; szs-pushK; pushK-all; pushK-mem)

  -- a node's ids: its own, then its subtrees' (kept); none (cut)
  ordN : Bool → Id → List Id → List Id
  ordN true  i l = i ∷ l
  ordN false i l = []

  -- ★ a tree's ids in the order its copies are allocated, the kept nodes' (with fuel: a subtree is smaller)
  mutual
    ordF : ℕ → MV T × ℕ → List Id
    ordF zero    _                     = []
    ordF (suc f) (mmu j (minl _) , nv) = []
    ordF (suc f) (mmu i (minr pv) , nv) = ordN (keep i pv nv) i (ordK f (wk (kidsN pv nv)))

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

  -- ★ placed on a run of blocks in that order: the copies' order, as many as the kept nodes
  module Gen (kc : ∀ pv nv → ¬ (kidsN pv nv ≡ [])) where
    mutual
      aotF : ∀ φ f N vn → Fu f vn → map φ (ordF f vn) ≡ rng N (length (ordF f vn)) → AOT φ N vn (length (ordF f vn))
      aotF φ zero    N vn                         () e
      aotF φ (suc f) N (mmu j (minl mone) , nv)   _  e = ao-nil
      aotF φ (suc f) N (mmu i (minr pv) , nv)     lt e = aotB φ f N i pv nv (keep i pv nv) refl (wk (kidsN pv nv)) refl (fuelK f pv nv lt) e

      aotB : ∀ φ f N i pv nv b → keep i pv nv ≡ b → ∀ ks → wk (kidsN pv nv) ≡ ks → All (Fu f) ks
           → map φ (ordN b i (ordK f ks)) ≡ rng N (length (ordN b i (ordK f ks))) → AOT φ N (mmu i (minr pv) , nv) (length (ordN b i (ordK f ks)))
      aotB φ f N i pv nv false kf ks        kN _        e = ao-cut kf
      aotB φ f N i pv nv true  kk []        kN _        e = ⊥-elim (kc pv nv (wk-nil (kidsN pv nv) kN))
      aotB φ f N i pv nv true  kk (kp ∷ kq) kN (a ∷ as) e =
        subst (AOT φ N (mmu i (minr pv) , nv)) (cong suc (sym (Data.List.Properties.length-++ (ordF f kp))))
          (ao-node kk (Data.List.Properties.∷-injectiveˡ e) kN (aotF φ f (suc N) kp a (proj₁ SP))
                   (aotL φ f (suc N + length (ordF f kp)) (pushK kq []) (pushK-all kq [] as []) (proj₂ SP)))
        where
          TL : map φ (ordF f kp ++ ordL f (pushK kq [])) ≡ rng (suc N) (length (ordF f kp)) ++ rng (suc N + length (ordF f kp)) (length (ordL f (pushK kq [])))
          TL = trans (Data.List.Properties.∷-injectiveʳ e)
                 (trans (cong (rng (suc N)) (Data.List.Properties.length-++ (ordF f kp))) (rng-++ (suc N) (length (ordF f kp)) (length (ordL f (pushK kq [])))))
          SP = map-split φ (ordF f kp) (ordL f (pushK kq [])) _ _ (sym (rng-len (suc N) (length (ordF f kp)))) TL

      aotL : ∀ φ f N L → All (Fu f) L → map φ (ordL f L) ≡ rng N (length (ordL f L)) → AOL φ N L (length (ordL f L))
      aotL φ f N []       _        e = ao[]
      aotL φ f N (vn ∷ L) (a ∷ as) e =
        subst (AOL φ N (vn ∷ L)) (sym (Data.List.Properties.length-++ (ordF f vn)))
          (ao∷ (aotF φ f N vn a (proj₁ SP)) (aotL φ f (N + length (ordF f vn)) L as (proj₂ SP)))
        where
          SP = map-split φ (ordF f vn) (ordL f L) _ _ (sym (rng-len N (length (ordF f vn))))
                 (trans e (trans (cong (rng N) (Data.List.Properties.length-++ (ordF f vn))) (rng-++ N (length (ordF f vn)) (length (ordL f L)))))

  -- (four lists, the middle two swapped)
  swap-mid : ∀ (a b c d : List Id) → (a ++ b) ++ (c ++ d) ↭ (a ++ c) ++ (b ++ d)
  swap-mid a b c d =
    ↭-trans (↭-reflexive (Data.List.Properties.++-assoc a b (c ++ d)))
      (↭-trans (PP′.++⁺ˡ a (↭-trans (↭-reflexive (sym (Data.List.Properties.++-assoc b c d)))
                             (↭-trans (PP′.++⁺ʳ d (PP′.++-comm b c)) (↭-reflexive (Data.List.Properties.++-assoc c b d)))))
               (↭-reflexive (sym (Data.List.Properties.++-assoc a c (b ++ d)))))

  -- ★ a kept-path node is copied
  mutual
    kin-ord : ∀ f vn → Fu f vn → ∀ {j} → KIn j vn → j ∈ ordF f vn
    kin-ord zero    vn                       ()  ki
    kin-ord (suc f) (mmu j (minl _) , nv)    _   ()
    kin-ord (suc f) (mmu i (minr pv) , nv)   lt  (kin-here k) =
      subst (λ b → i ∈ ordN b i (ordK f (wk (kidsN pv nv)))) (sym k) (here refl)
    kin-ord (suc f) (mmu i (minr pv) , nv)   lt {j} (kin-kid k km ki) =
      subst (λ b → j ∈ ordN b i (ordK f (wk (kidsN pv nv)))) (sym k)
        (there (kinK f (wk (kidsN pv nv)) (fuelK f pv nv lt) (PP′.∈-resp-↭ (↭-sym (wk-↭ pv nv)) km) ki))

    kinK : ∀ f ks → All (Fu f) ks → ∀ {kv j} → kv ∈ ks → KIn j kv → j ∈ ordK f ks
    kinK f (kp ∷ kq) (a ∷ as) (here refl) ki = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (kin-ord f kp a ki)
    kinK f (kp ∷ kq) (a ∷ as) (there m)   ki =
      Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (ordF f kp) (kinL f (pushK kq []) (pushK-all kq [] as []) (pushK-mem kq [] m (kin-nd ki)) ki)

    kinL : ∀ f L → All (Fu f) L → ∀ {kv j} → kv ∈ L → KIn j kv → j ∈ ordL f L
    kinL f (vn ∷ L) (a ∷ as) (here refl) ki = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (kin-ord f vn a ki)
    kinL f (vn ∷ L) (a ∷ as) (there m)   ki = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (ordF f vn) (kinL f L as m ki)

  -- ★ a tree's ids: its copies' order, then the rest (its cut subtrees')
  module Sub (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) where
    mutual
      subF : ∀ f vn → Fu f vn → Σ (List Id) λ r → ordF f vn ++ r ↭ cs (proj₁ vn)
      subF zero    vn                       ()
      subF (suc f) (mmu j (minl _) , nv)    _  = [] , ↭-refl
      subF (suc f) (mmu i (minr pv) , nv)   lt = subB f i pv nv (keep i pv nv) (fuelK f pv nv lt)

      subB : ∀ f i pv nv b → All (Fu f) (wk (kidsN pv nv)) → Σ (List Id) λ r → ordN b i (ordK f (wk (kidsN pv nv))) ++ r ↭ cs (mmu i (minr pv))
      subB f i pv nv false as = cs (mmu i (minr pv)) , ↭-refl
      subB f i pv nv true  as =
        let (r , q) = subK f (wk (kidsN pv nv)) as
        in r , Data.List.Relation.Binary.Permutation.Propositional.prep i
                 (↭-trans q (↭-trans (css-↭ (wk-↭ pv nv)) (↭-reflexive (sym (csK pv nv)))))

      subK : ∀ f ks → All (Fu f) ks → Σ (List Id) λ r → ordK f ks ++ r ↭ css ks
      subK f []        _        = [] , ↭-refl
      subK f (kp ∷ kq) (a ∷ as) =
        let (r₁ , q₁) = subF f kp a
            (r₂ , q₂) = subL f (pushK kq []) (pushK-all kq [] as [])
        in r₁ ++ r₂ , ↭-trans (swap-mid (ordF f kp) (ordL f (pushK kq [])) r₁ r₂)
                        (PP′.++⁺ q₁ (↭-trans q₂ (↭-trans (css-pushK kq []) (↭-reflexive (Data.List.Properties.++-identityʳ (css kq))))))

      subL : ∀ f L → All (Fu f) L → Σ (List Id) λ r → ordL f L ++ r ↭ css L
      subL f []       _        = [] , ↭-refl
      subL f (vn ∷ L) (a ∷ as) =
        let (r₁ , q₁) = subF f vn a
            (r₂ , q₂) = subL f L as
        in r₁ ++ r₂ , ↭-trans (swap-mid (ordF f vn) (ordL f L) r₁ r₂) (PP′.++⁺ q₁ q₂)

  -- ★★ the placement of a tree's kept nodes' copies, from block N, as many blocks as kept nodes
  module KOrd (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) (kc : ∀ pv nv → ¬ (kidsN pv nv ≡ [])) where
    open Gen kc using (aotF)
    open Sub csK using (subF)

    ord : MV T × ℕ → List Id
    ord vn = ordF (suc (sz (proj₁ vn))) vn

    fu : ∀ vn → Fu (suc (sz (proj₁ vn))) vn
    fu vn = Data.Nat.Properties.n<1+n (sz (proj₁ vn))

    kN : MV T × ℕ → ℕ
    kN vn = length (ord vn)

    φOf : (Id → ℕ) → ℕ → MV T × ℕ → Id → ℕ
    φOf d N vn = assign (ord vn) (rng N (kN vn)) d

    len-ord : ∀ vn N → length (ord vn) ≡ length (rng N (kN vn))
    len-ord vn N = sym (rng-len N (kN vn))

    -- the copied ids among the tree's, each at most as often
    ord-cs : ∀ vn {j} → j ∈ ord vn → j ∈ cs (proj₁ vn)
    ord-cs vn m = PP′.∈-resp-↭ (proj₂ (subF _ vn (fu vn))) (Data.List.Membership.Propositional.Properties.∈-++⁺ˡ m)

    occ-ord≤ : ∀ vn i → occ i (ord vn) ≤ occ i (cs (proj₁ vn))
    occ-ord≤ vn i =
      Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (occ i (ord vn)) (occ i (proj₁ (subF _ vn (fu vn)))))
        (Data.Nat.Properties.≤-reflexive (trans (sym (occ-++ i (ord vn) (proj₁ (subF _ vn (fu vn))))) (occ-↭ i (proj₂ (subF _ vn (fu vn))))))

    -- over a tree whose ids are held once: the copies' order
    aoT : ∀ d N vn → (∀ i → occ i (cs (proj₁ vn)) ≤ 1) → AOT (φOf d N vn) N vn (kN vn)
    aoT d N vn u = aotF (φOf d N vn) (suc (sz (proj₁ vn))) N vn (fu vn)
                     (assign-map (ord vn) (rng N (kN vn)) d (λ i → Data.Nat.Properties.≤-trans (occ-ord≤ vn i) (u i)) (len-ord vn N))

    -- every id not copied kept, the copied on their blocks, apart
    φ-off : ∀ d N vn i → occ i (ord vn) ≡ 0 → φOf d N vn i ≡ d i
    φ-off d N vn i o = assign-off (ord vn) (rng N (kN vn)) d i o

    φ-in : ∀ d N vn i → 1 ≤ occ i (ord vn) → φOf d N vn i ∈ rng N (kN vn)
    φ-in d N vn i o = assign-in (ord vn) (rng N (kN vn)) d i (len-ord vn N) o

    φ-inj : ∀ d N vn i i′ → 1 ≤ occ i (ord vn) → 1 ≤ occ i′ (ord vn) → φOf d N vn i ≡ φOf d N vn i′ → i ≡ i′
    φ-inj d N vn i i′ o o′ = assign-inj (ord vn) (rng N (kN vn)) d (len-ord vn N) (rng-uniq N (kN vn)) i i′ o o′

  module Ord (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) (kc : ∀ pv nv → ¬ (kidsN pv nv ≡ [])) (allK : ∀ i pv nv → keep i pv nv ≡ true) where
    open Gen kc using (aotF)

    -- ★ as many as the tree's nodes
    mutual
      lenF : ∀ f vn → Fu f vn → length (ordF f vn) ≡ sz (proj₁ vn)
      lenF zero    vn                       ()
      lenF (suc f) (mmu j (minl _) , nv)    _  = refl
      lenF (suc f) (mmu i (minr pv) , nv)   lt =
        trans (cong (λ b → length (ordN b i (ordK f (wk (kidsN pv nv))))) (allK i pv nv))
              (cong suc (trans (lenK f (wk (kidsN pv nv)) (fuelK f pv nv lt)) (sym (szW pv nv))))

      lenK : ∀ f ks → All (Fu f) ks → length (ordK f ks) ≡ szs ks
      lenK f []        _        = refl
      lenK f (kp ∷ kq) (a ∷ as) =
        trans (Data.List.Properties.length-++ (ordF f kp))
          (cong₂ _+_ (lenF f kp a) (trans (lenL f (pushK kq []) (pushK-all kq [] as [])) (pushS kq)))

      lenL : ∀ f L → All (Fu f) L → length (ordL f L) ≡ szs L
      lenL f []       _        = refl
      lenL f (vn ∷ L) (a ∷ as) = trans (Data.List.Properties.length-++ (ordF f vn)) (cong₂ _+_ (lenF f vn a) (lenL f L as))

    -- ★ the tree's ids, reordered
    mutual
      permF : ∀ f vn → Fu f vn → ordF f vn ↭ cs (proj₁ vn)
      permF zero    vn                       ()
      permF (suc f) (mmu j (minl _) , nv)    _  = ↭-refl
      permF (suc f) (mmu i (minr pv) , nv)   lt =
        ↭-trans (↭-reflexive (cong (λ b → ordN b i (ordK f (wk (kidsN pv nv)))) (allK i pv nv)))
          (Data.List.Relation.Binary.Permutation.Propositional.prep i
            (↭-trans (permK f (wk (kidsN pv nv)) (fuelK f pv nv lt)) (↭-trans (css-↭ (wk-↭ pv nv)) (↭-reflexive (sym (csK pv nv))))))

      permK : ∀ f ks → All (Fu f) ks → ordK f ks ↭ css ks
      permK f []        _        = ↭-refl
      permK f (kp ∷ kq) (a ∷ as) =
        PP′.++⁺ (permF f kp a)
          (↭-trans (permL f (pushK kq []) (pushK-all kq [] as []))
            (↭-trans (css-pushK kq []) (↭-reflexive (Data.List.Properties.++-identityʳ (css kq)))))

      permL : ∀ f L → All (Fu f) L → ordL f L ↭ css L
      permL f []       _        = ↭-refl
      permL f (vn ∷ L) (a ∷ as) = PP′.++⁺ (permF f vn a) (permL f L as)

    -- ★★ the placement of a tree's copies, from block N: every node kept, as many blocks as nodes
    module K = KOrd csK kc

    occ-ord : ∀ vn i → occ i (K.ord vn) ≡ occ i (cs (proj₁ vn))
    occ-ord vn i = occ-↭ i (permF (suc (sz (proj₁ vn))) vn (K.fu vn))

    kN-sz : ∀ vn → K.kN vn ≡ sz (proj₁ vn)
    kN-sz vn = lenF (suc (sz (proj₁ vn))) vn (K.fu vn)

    -- over a tree whose ids are held once: the copies' order
    aoT : ∀ d N vn → (∀ i → occ i (cs (proj₁ vn)) ≤ 1) → AOT (K.φOf d N vn) N vn (sz (proj₁ vn))
    aoT d N vn u = subst (AOT (K.φOf d N vn) N vn) (kN-sz vn) (K.aoT d N vn u)

    -- every id not in the tree kept
    φ-off : ∀ d N vn i → occ i (cs (proj₁ vn)) ≡ 0 → K.φOf d N vn i ≡ d i
    φ-off d N vn i o = K.φ-off d N vn i (trans (occ-ord vn i) o)

    -- the tree's on its blocks
    φ-in : ∀ d N vn i → 1 ≤ occ i (cs (proj₁ vn)) → K.φOf d N vn i ∈ rng N (sz (proj₁ vn))
    φ-in d N vn i o = subst (λ k → K.φOf d N vn i ∈ rng N k) (kN-sz vn) (K.φ-in d N vn i (subst (1 ≤_) (sym (occ-ord vn i)) o))

    -- apart
    φ-inj : ∀ d N vn i i′ → 1 ≤ occ i (cs (proj₁ vn)) → 1 ≤ occ i′ (cs (proj₁ vn)) → K.φOf d N vn i ≡ K.φOf d N vn i′ → i ≡ i′
    φ-inj d N vn i i′ o o′ = K.φ-inj d N vn i i′ (subst (1 ≤_) (sym (occ-ord vn i)) o) (subst (1 ≤_) (sym (occ-ord vn i′)) o′)
