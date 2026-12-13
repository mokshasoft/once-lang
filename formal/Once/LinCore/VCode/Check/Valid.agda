-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.Valid (was `VPvValid`, T4b) — plan 0.159, D743 item 4 (`pv`): ★ THE CHECKER'S
-- `validF` FROM FOUR STRUCTURAL FACTS. For ANY function `f` (`validF-of`):
--
--   the liveness rounds a fixpoint (`fixB`), the entry closed (`Closed`:
--   its live-in names its parameters), every block's parameters distinct,
--   every jump's target there with its arity (`targetsF`)
--     ⟹  `validF f ≡ true`.
--
-- The colouring never matters: where the allocator's colouring fails the
-- check, D539's fallback (a location per name, past the registers) passes
-- it, and so does the allocator's where it passes (D584's clamp is the
-- identity on the graph's names). Both rest on the graph's edges and its
-- names live across a call being among its names (`Names`: the rounds
-- never invent a name, `walk-ok`), and the conflicts' ends distinct
-- (`pairs` skips a name's pair with itself).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Check.Valid (fmt : TargetNum) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _⊓_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_)
open import Data.Nat.Properties using (<⇒<ᵇ; <ᵇ⇒<; ≤⇒≤ᵇ; ≡ᵇ⇒≡; m≤m+n; m<n⇒m<1+n; n<1+n; ≮⇒≥; <-≤-trans; m≤n⇒m≤1+n; +-monoʳ-<; ≤-trans; m⊓n≤n)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using (List; []; _∷_; _++_; foldr; map; length; concatMap)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; _⨾_; jmp; brt; ret; leave; vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vcall; vcallc)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; copyOf; pairs; module Walk; lookupL; paramsOf; livesF; blkG; namesC; graphOf; module Graph; allocF)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; checkF; fixB; maxN; fallback; allocV)
open import Once.LinCore.VCode.Check.Soundness fmt using (all-mem; uniqB; targetsF; module Sound; module Valid)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ; mem-unionʳ; minus-mem; refl-ᵇ; all-++)
open import Once.LinCore.VCode.Emit.Placed fmt using (BlockIn; bhere; bthere)
open import Once.LinCore.VCode.Check.LivenessRounds fmt using (stepL; rounds-ind)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Closed; definedL-of)
import Once.LinCore.VCode.Compile.Emit

----------------------------------------------------------------------
-- Bool, ℕ and list facts
----------------------------------------------------------------------

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

  ∨-i : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  ∨-i b refl = refl

  ∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r true  _ = refl
  ∨-r false e = e

  ∨-mono : ∀ a {b c} → (b ≡ true → c ≡ true) → a ∨ b ≡ true → a ∨ c ≡ true
  ∨-mono true  h _ = refl
  ∨-mono false h q = h q

  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

  tb : ∀ {b} → T b → b ≡ true
  tb {true} _ = refl

  bt : ∀ {b} → b ≡ true → T b
  bt refl = tt

  eqb : ∀ {a b} → (a ≡ᵇ b) ≡ true → a ≡ b
  eqb {a} {b} e = ≡ᵇ⇒≡ a b (bt e)

  here-mem : ∀ x xs → memN x (x ∷ xs) ≡ true
  here-mem x xs = ∨-i _ (refl-ᵇ x)

  -- a choice, each side from its test's value
  if-dep : ∀ {A : Set} (P : A → Set) b {x y : A} → (b ≡ true → P x) → (b ≡ false → P y) → P (if b then x else y)
  if-dep P true  t f = t refl
  if-dep P false t f = f refl

  ≡ᵇ-+ : ∀ k x y → (k + x ≡ᵇ k + y) ≡ (x ≡ᵇ y)
  ≡ᵇ-+ zero    x y = refl
  ≡ᵇ-+ (suc k) x y = ≡ᵇ-+ k x y

mem-union′ : ∀ n xs ys → memN n (unionN xs ys) ≡ true → (memN n xs ≡ true) ⊎ (memN n ys ≡ true)
mem-union′ n []       ys m = inj₂ m
mem-union′ n (x ∷ xs) ys m = go (memN x (unionN xs ys)) refl m
  where
    lift : (memN n xs ≡ true) ⊎ (memN n ys ≡ true) → (memN n (x ∷ xs) ≡ true) ⊎ (memN n ys ≡ true)
    lift (inj₁ q) = inj₁ (∨-r (n ≡ᵇ x) q)
    lift (inj₂ q) = inj₂ q
    hd : ∀ c → (n ≡ᵇ x) ≡ c → (n ≡ᵇ x) ∨ memN n (unionN xs ys) ≡ true → (memN n (x ∷ xs) ≡ true) ⊎ (memN n ys ≡ true)
    hd true  e _ = inj₁ (subst (λ z → z ∨ memN n xs ≡ true) (sym e) refl)
    hd false e q = lift (mem-union′ n xs ys (subst (λ z → z ∨ memN n (unionN xs ys) ≡ true) e q))
    go : ∀ b → memN x (unionN xs ys) ≡ b → memN n (if b then unionN xs ys else x ∷ unionN xs ys) ≡ true
       → (memN n (x ∷ xs) ≡ true) ⊎ (memN n ys ≡ true)
    go true  _ q = lift (mem-union′ n xs ys q)
    go false _ q = hd (n ≡ᵇ x) refl q

mem-++ˡ : ∀ n xs ys → memN n xs ≡ true → memN n (xs ++ ys) ≡ true
mem-++ˡ n []       ys ()
mem-++ˡ n (x ∷ xs) ys m = ∨-mono (n ≡ᵇ x) (mem-++ˡ n xs ys) m

mem-++ʳ : ∀ n xs ys → memN n ys ≡ true → memN n (xs ++ ys) ≡ true
mem-++ʳ n []       ys m = m
mem-++ʳ n (x ∷ xs) ys m = ∨-r (n ≡ᵇ x) (mem-++ʳ n xs ys m)

all-in : ∀ (q : ℕ → Bool) xs → (∀ n → memN n xs ≡ true → q n ≡ true) → all q xs ≡ true
all-in q []       h = refl
all-in q (x ∷ xs) h = ∧-i (h x (here-mem x xs)) (all-in q xs (λ n m → h n (∨-r (n ≡ᵇ x) m)))

-- ★ the fallback's colours: every name below its count
maxN-gt : ∀ n ns → memN n ns ≡ true → n < maxN ns
maxN-gt n []       ()
maxN-gt n (x ∷ xs) m = go (x <ᵇ maxN xs) refl
  where
    split : ∀ b → (n ≡ᵇ x) ≡ b → (n ≡ x) ⊎ (n < maxN xs)
    split true  e = inj₁ (eqb {n} {x} e)
    split false e = inj₂ (maxN-gt n xs (subst (λ z → z ∨ memN n xs ≡ true) e m))
    up : (n ≡ x) ⊎ (n < maxN xs) → x < maxN xs → n < maxN xs
    up (inj₁ eq) lt = subst (_< maxN xs) (sym eq) lt
    up (inj₂ lt)   _  = lt
    down : (n ≡ x) ⊎ (n < maxN xs) → maxN xs ≤ x → n < suc x
    down (inj₁ eq) _  = subst (_< suc x) (sym eq) (n<1+n x)
    down (inj₂ lt)   le = <-≤-trans lt (m≤n⇒m≤1+n le)
    go : ∀ b → (x <ᵇ maxN xs) ≡ b → n < (if b then maxN xs else suc x)
    go true  e = up (split (n ≡ᵇ x) refl) (<ᵇ⇒< x (maxN xs) (bt e))
    go false e = down (split (n ≡ᵇ x) refl) (≮⇒≥ (λ lt → t≢f (trans (sym (tb (<⇒<ᵇ lt))) e)))

----------------------------------------------------------------------
-- ★ THE GRAPH'S NAMES: every edge's ends, every name live across a call, among them
----------------------------------------------------------------------

module Names (f : VFun ℕ) where
  bs : List (VBlock ℕ)
  bs = VFun.blocks f

  P : ℕ → List ℕ
  P = paramsOf bs

  LI : ℕ → List ℕ
  LI = lookupL (livesF f)

  NS : List ℕ
  NS = Graph.names (graphOf f)

  In : List ℕ → Set
  In xs = ∀ n → memN n xs ≡ true → memN n NS ≡ true

  -- an edge's ends among the names, and apart
  ok : ℕ × ℕ → Bool
  ok e = (memN (proj₁ e) NS ∧ memN (proj₂ e) NS) ∧ not (proj₁ e ≡ᵇ proj₂ e)

  in-union : ∀ xs ys → In xs → In ys → In (unionN xs ys)
  in-union xs ys ix iy n m = side (mem-union′ n xs ys m)
    where
      side : (memN n xs ≡ true) ⊎ (memN n ys ≡ true) → memN n NS ≡ true
      side (inj₁ q) = ix n q
      side (inj₂ q) = iy n q

  in-minus : ∀ xs ys → In xs → In (minusN xs ys)
  in-minus xs ys ix n m = ix n (proj₁ (minus-mem n xs ys m))

  in-one : ∀ t → memN t NS ≡ true → In (t ∷ [])
  in-one t mt n m = go (n ≡ᵇ t) refl m
    where
      go : ∀ b → (n ≡ᵇ t) ≡ b → b ∨ false ≡ true → memN n NS ≡ true
      go true  e _ = subst (λ z → memN z NS ≡ true) (sym (eqb {n} {t} e)) mt
      go false e ()

  in-[] : In []
  in-[] n ()

  in-params : In (VFun.params f)
  in-params n m = mem-unionˡ n (VFun.params f) (unionN (namesC (VFun.entry f)) (proj₂ (proj₂ (blkG LI P 0 bs)))) m

  in-entry : In (namesC (VFun.entry f))
  in-entry n m = mem-unionʳ n (VFun.params f) (unionN (namesC (VFun.entry f)) (proj₂ (proj₂ (blkG LI P 0 bs))))
                   (mem-unionˡ n (namesC (VFun.entry f)) (proj₂ (proj₂ (blkG LI P 0 bs))) m)

  private
    blk-ns : ∀ l bs′ {b} → BlockIn b bs′ → ∀ n → (memN n (VBlock.params b) ≡ true) ⊎ (memN n (namesC (VBlock.body b)) ≡ true)
           → memN n (proj₂ (proj₂ (blkG LI P l bs′))) ≡ true
    blk-ns l (b ∷ bs′) bhere n (inj₁ m) =
      mem-unionˡ n (VBlock.params b) (unionN (namesC (VBlock.body b)) (proj₂ (proj₂ (blkG LI P (suc l) bs′)))) m
    blk-ns l (b ∷ bs′) bhere n (inj₂ m) =
      mem-unionʳ n (VBlock.params b) (unionN (namesC (VBlock.body b)) (proj₂ (proj₂ (blkG LI P (suc l) bs′))))
        (mem-unionˡ n (namesC (VBlock.body b)) (proj₂ (proj₂ (blkG LI P (suc l) bs′))) m)
    blk-ns l (b′ ∷ bs′) (bthere bi) n q =
      mem-unionʳ n (VBlock.params b′) (unionN (namesC (VBlock.body b′)) (proj₂ (proj₂ (blkG LI P (suc l) bs′))))
        (mem-unionʳ n (namesC (VBlock.body b′)) (proj₂ (proj₂ (blkG LI P (suc l) bs′))) (blk-ns (suc l) bs′ bi n q))

    in-ns : In (proj₂ (proj₂ (blkG LI P 0 bs)))
    in-ns n m = mem-unionʳ n (VFun.params f) (unionN (namesC (VFun.entry f)) (proj₂ (proj₂ (blkG LI P 0 bs))))
                  (mem-unionʳ n (namesC (VFun.entry f)) (proj₂ (proj₂ (blkG LI P 0 bs))) m)

  in-bparams : ∀ {b} → BlockIn b bs → In (VBlock.params b)
  in-bparams bi n m = in-ns n (blk-ns 0 bs bi n (inj₁ m))

  in-body : ∀ {b} → BlockIn b bs → In (namesC (VBlock.body b))
  in-body bi n m = in-ns n (blk-ns 0 bs bi n (inj₂ m))

  -- ★ a name's pairs with a list's: each edge ok
  row-ok : ∀ x ys → memN x NS ≡ true → In ys → all ok (concatMap (λ y → if x ≡ᵇ y then [] else (x , y) ∷ []) ys) ≡ true
  row-ok x []       mx iy = refl
  row-ok x (y ∷ ys) mx iy =
    trans (all-++ ok (if x ≡ᵇ y then [] else (x , y) ∷ []) (concatMap (λ y → if x ≡ᵇ y then [] else (x , y) ∷ []) ys))
      (∧-i (one (x ≡ᵇ y) refl) (row-ok x ys mx (λ n m → iy n (∨-r (n ≡ᵇ y) m))))
    where
      one : ∀ b → (x ≡ᵇ y) ≡ b → all ok (if b then [] else (x , y) ∷ []) ≡ true
      one true  _ = refl
      one false e = ∧-i (∧-i (∧-i mx (iy y (here-mem y ys))) (cong not e)) refl

  pairs-ok : ∀ xs ys → In xs → In ys → all ok (pairs xs ys) ≡ true
  pairs-ok []       ys ix iy = refl
  pairs-ok (x ∷ xs) ys ix iy =
    trans (all-++ ok (concatMap (λ y → if x ≡ᵇ y then [] else (x , y) ∷ []) ys) (pairs xs ys))
      (∧-i (row-ok x ys (ix x (here-mem x xs)) iy) (pairs-ok xs ys (λ n m → ix n (∨-r (n ≡ᵇ x) m)) iy))

  ----------------------------------------------------------------------
  -- ★ the walk, at live-in names among the names: its live names, edges, calls' names
  ----------------------------------------------------------------------

  module W (LI′ : ℕ → List ℕ) (inLI : ∀ l → In (LI′ l)) where
    open Walk LI′ P using (walk3; jlive; atCall; atSig)

    atCall-in : ∀ i out → In out → In (atCall i out)
    atCall-in (vmov d s) out io = in-[]
    atCall-in (vld d p j) out io = in-[]
    atCall-in (vst p j s) out io = in-[]
    atCall-in (vaddr d p j) out io = in-[]
    atCall-in (valloc d j) out io = in-[]
    atCall-in (vfree p j) out io = in-[]
    atCall-in (vfreec g l j) out io = in-[]
    atCall-in (vlit d v) out io = in-[]
    atCall-in (vtag d t) out io = in-[]
    atCall-in (vcode d ℓ) out io = in-[]
    atCall-in (vop s as rs) out io = in-[]
    atCall-in (vnz d s) out io = in-[]
    atCall-in (vcall g as rs) out io = in-minus out rs io
    atCall-in (vcallc x w as rs) out io = in-minus out rs io

    atSig-in : ∀ i out → In out → In (atSig i out)
    atSig-in (vmov d s) out io = in-[]
    atSig-in (vld d p j) out io = in-[]
    atSig-in (vst p j s) out io = in-[]
    atSig-in (vaddr d p j) out io = in-[]
    atSig-in (valloc d j) out io = in-[]
    atSig-in (vfree p j) out io = in-[]
    atSig-in (vfreec g l j) out io = in-[]
    atSig-in (vlit d v) out io = in-[]
    atSig-in (vtag d t) out io = in-[]
    atSig-in (vcode d ℓ) out io = in-[]
    atSig-in (vop s as rs) out io = in-minus out rs io
    atSig-in (vnz d s) out io = in-[]
    atSig-in (vcall g as rs) out io = in-[]
    atSig-in (vcallc x w as rs) out io = in-[]

    in-jl : ∀ l as → In as → In (jlive l as)
    in-jl l as ia = in-union as (minusN (LI′ l) (P l)) ia (in-minus (LI′ l) (P l) (inLI l))

    walk-ok : ∀ c → In (namesC c)
            → In (proj₁ (walk3 c)) × (all ok (proj₁ (proj₂ (walk3 c))) ≡ true) × In (proj₁ (proj₂ (proj₂ (walk3 c))))
              × In (proj₂ (proj₂ (proj₂ (walk3 c))))
    walk-ok (i ⨾ c) q =
      in-union (useI i) (minusN (proj₁ (walk3 c)) (defI i)) iU (in-minus (proj₁ (walk3 c)) (defI i) (proj₁ r))
      , trans (all-++ ok (pairs (defI i) (minusN (proj₁ (walk3 c)) (copyOf i))) (pairs (defI i) (defI i) ++ proj₁ (proj₂ (walk3 c))))
          (∧-i (pairs-ok (defI i) (minusN (proj₁ (walk3 c)) (copyOf i)) iD (in-minus (proj₁ (walk3 c)) (copyOf i) (proj₁ r)))
               (trans (all-++ ok (pairs (defI i) (defI i)) (proj₁ (proj₂ (walk3 c)))) (∧-i (pairs-ok (defI i) (defI i) iD iD) (proj₁ (proj₂ r)))))
      , in-union (atCall i (proj₁ (walk3 c))) (proj₁ (proj₂ (proj₂ (walk3 c)))) (atCall-in i (proj₁ (walk3 c)) (proj₁ r)) (proj₁ (proj₂ (proj₂ r)))
      , in-union (atSig i (proj₁ (walk3 c))) (proj₂ (proj₂ (proj₂ (walk3 c)))) (atSig-in i (proj₁ (walk3 c)) (proj₁ r)) (proj₂ (proj₂ (proj₂ r)))
      where
        iU : In (useI i)
        iU n m = q n (mem-unionˡ n (useI i) (unionN (defI i) (namesC c)) m)
        iD : In (defI i)
        iD n m = q n (mem-unionʳ n (useI i) (unionN (defI i) (namesC c)) (mem-unionˡ n (defI i) (namesC c) m))
        r = walk-ok c (λ n m → q n (mem-unionʳ n (useI i) (unionN (defI i) (namesC c)) (mem-unionʳ n (defI i) (namesC c) m)))
    walk-ok (jmp l as) q = in-jl l as q , refl , in-[] , in-[]
    walk-ok (brt t l₀ a₀ l₁ a₁) q =
      in-union (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (in-one t (q t (here-mem t (a₀ ++ a₁))))
        (in-union (jlive l₀ a₀) (jlive l₁ a₁) (in-jl l₀ a₀ ia₀) (in-jl l₁ a₁ ia₁)) , refl , in-[] , in-[]
      where
        ia₀ : In a₀
        ia₀ n m = q n (∨-r (n ≡ᵇ t) (mem-++ˡ n a₀ a₁ m))
        ia₁ : In a₁
        ia₁ n m = q n (∨-r (n ≡ᵇ t) (mem-++ʳ n a₀ a₁ m))
    walk-ok (ret xs) q = q , refl , in-[] , in-[]
    walk-ok leave    q = in-[] , refl , in-[] , in-[]

  -- ★ the rounds keep the live-in names among the names
  InL : List (List ℕ) → Set
  InL lis = ∀ l → In (lookupL lis l)

  in-map : ∀ (g : VBlock ℕ → List ℕ) bs′ → (∀ {b} → BlockIn b bs′ → In (g b)) → InL (map g bs′)
  in-map g []        q l       = in-[]
  in-map g (b ∷ bs′) q zero    = q bhere
  in-map g (b ∷ bs′) q (suc l) = in-map g bs′ (λ bi → q (bthere bi)) l

  keep : ∀ lis → InL lis → InL (stepL bs lis)
  keep lis il = in-map (λ b → proj₁ (Walk.walk (lookupL lis) P (VBlock.body b))) bs
                  (λ {b} bi → proj₁ (W.walk-ok (lookupL lis) il (VBlock.body b) (in-body bi)))

  LI-in : InL (livesF f)
  LI-in = rounds-ind bs InL keep (suc (suc (length bs + length bs))) (map (λ _ → []) bs) (in-map (λ _ → []) bs (λ _ → in-[]))

  -- ★ the graph's conflicts: each edge's ends names, apart
  confl-ok : all ok (Graph.confl (graphOf f)) ≡ true
  confl-ok =
    trans (all-++ ok (pairs (VFun.params f) lE) (pairs (VFun.params f) (VFun.params f) ++ eE ++ proj₁ (blkG LI P 0 bs)))
      (∧-i (pairs-ok (VFun.params f) lE in-params (proj₁ e))
           (trans (all-++ ok (pairs (VFun.params f) (VFun.params f)) (eE ++ proj₁ (blkG LI P 0 bs)))
             (∧-i (pairs-ok (VFun.params f) (VFun.params f) in-params in-params)
                  (trans (all-++ ok eE (proj₁ (blkG LI P 0 bs))) (∧-i (proj₁ (proj₂ e)) (blk-ok 0 bs (λ bi → bi)))))))
    where
      lE = proj₁ (Walk.walk LI P (VFun.entry f))
      eE = proj₂ (Walk.walk LI P (VFun.entry f))
      e = W.walk-ok LI LI-in (VFun.entry f) in-entry
      blk-ok : ∀ l bs′ → (∀ {b} → BlockIn b bs′ → BlockIn b bs) → all ok (proj₁ (blkG LI P l bs′)) ≡ true
      blk-ok l []        inj = refl
      blk-ok l (b ∷ bs′) inj =
        trans (all-++ ok (pairs pb (LI l)) (pairs pb pb ++ ew ++ proj₁ (blkG LI P (suc l) bs′)))
          (∧-i (pairs-ok pb (LI l) ipb (LI-in l))
               (trans (all-++ ok (pairs pb pb) (ew ++ proj₁ (blkG LI P (suc l) bs′)))
                 (∧-i (pairs-ok pb pb ipb ipb)
                      (trans (all-++ ok ew (proj₁ (blkG LI P (suc l) bs′)))
                        (∧-i (proj₁ (proj₂ (W.walk-ok LI LI-in (VBlock.body b) (in-body (inj bhere)))))
                             (blk-ok (suc l) bs′ (λ bi → inj (bthere bi))))))))
        where
          pb = VBlock.params b
          ipb = in-bparams (inj bhere)
          ew = proj₂ (Walk.walk LI P (VBlock.body b))

  -- ★ the names live across a call: names
  cross-in : In (Graph.cross (graphOf f))
  cross-in = crs bs (λ bi → bi)
    where
      crs : ∀ bs′ → (∀ {b} → BlockIn b bs′ → BlockIn b bs)
          → In (foldr (λ b acc → unionN (Walk.cross LI P (VBlock.body b)) acc) (Walk.cross LI P (VFun.entry f)) bs′)
      crs []        inj = proj₁ (proj₂ (proj₂ (W.walk-ok LI LI-in (VFun.entry f) in-entry)))
      crs (b ∷ bs′) inj = in-union (Walk.cross LI P (VBlock.body b)) (foldr (λ b acc → unionN (Walk.cross LI P (VBlock.body b)) acc) (Walk.cross LI P (VFun.entry f)) bs′)
                            (proj₁ (proj₂ (proj₂ (W.walk-ok LI LI-in (VBlock.body b) (in-body (inj bhere)))))) (crs bs′ (λ bi → inj (bthere bi)))

  -- ★ plan 0.166 (D785): the names live across a SigOp: names
  xcross-in : In (Graph.xcross (graphOf f))
  xcross-in = xcrs bs (λ bi → bi)
    where
      xcrs : ∀ bs′ → (∀ {b} → BlockIn b bs′ → BlockIn b bs)
           → In (foldr (λ b acc → unionN (Walk.xcross LI P (VBlock.body b)) acc) (Walk.xcross LI P (VFun.entry f)) bs′)
      xcrs []        inj = proj₂ (proj₂ (proj₂ (W.walk-ok LI LI-in (VFun.entry f) in-entry)))
      xcrs (b ∷ bs′) inj = in-union (Walk.xcross LI P (VBlock.body b)) (foldr (λ b acc → unionN (Walk.xcross LI P (VBlock.body b)) acc) (Walk.xcross LI P (VFun.entry f)) bs′)
                             (proj₂ (proj₂ (proj₂ (W.walk-ok LI LI-in (VBlock.body b) (in-body (inj bhere)))))) (xcrs bs′ (λ bi → inj (bthere bi)))

----------------------------------------------------------------------
-- ★★ THE VALIDATION, of any function with the four structural facts
----------------------------------------------------------------------

module Col (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (colA; colOf)
  open Valid ldConst k ro using (validF; mOf)

  -- D584's clamp: below the count plus one; the colour itself where below the count
  clamp-lt : ∀ (a : (ℕ → ℕ) × ℕ) n → (colA a n <ᵇ suc (proj₂ a)) ≡ true
  clamp-lt a n = go (proj₁ a n <ᵇ proj₂ a) refl
    where
      go : ∀ b → (proj₁ a n <ᵇ proj₂ a) ≡ b → ((if b then proj₁ a n else 0) <ᵇ suc (proj₂ a)) ≡ true
      go true  e = tb (<⇒<ᵇ (m<n⇒m<1+n (<ᵇ⇒< (proj₁ a n) (proj₂ a) (bt e))))
      go false _ = refl

  -- the fallback's slot colours (`k + n`) are above the SigOps' block: it is inside the registers
  cs : ℕ
  cs = RegOps.sig-clob ro

  sig-le-k : cs ⊓ k ≤ k
  sig-le-k = m⊓n≤n cs k

  clamp-in : ∀ (a : (ℕ → ℕ) × ℕ) n → (proj₁ a n <ᵇ proj₂ a) ≡ true → colA a n ≡ proj₁ a n
  clamp-in a n e = cong (λ b → if b then proj₁ a n else 0) e

  module V (f : VFun ℕ) where
    open Names f

    -- a colouring's apartness carried to one equal to it on the names
    apart-tr : ∀ (c₁ c₂ : ℕ → ℕ) → (∀ n → memN n NS ≡ true → c₂ n ≡ c₁ n) → ∀ es → all ok es ≡ true → apart c₁ es ≡ true
             → apart c₂ es ≡ true
    apart-tr c₁ c₂ eq []       o a = refl
    apart-tr c₁ c₂ eq (e ∷ es) o a =
      ∧-i (trans (cong₂ (λ u v → not (u ≡ᵇ v)) (eq (proj₁ e) mx) (eq (proj₂ e) my)) (∧-l {not (c₁ (proj₁ e) ≡ᵇ c₁ (proj₂ e))} a))
          (apart-tr c₁ c₂ eq es (∧-r {ok e} o) (∧-r {not (c₁ (proj₁ e) ≡ᵇ c₁ (proj₂ e))} a))
      where
        o₁ = ∧-l {ok e} o
        mx = ∧-l {memN (proj₁ e) NS} (∧-l {memN (proj₁ e) NS ∧ memN (proj₂ e) NS} o₁)
        my = ∧-r {memN (proj₁ e) NS} (∧-l {memN (proj₁ e) NS ∧ memN (proj₂ e) NS} o₁)

    -- the fallback's colours (`k + n`) apart on ok edges
    apart-plus : ∀ es → all ok es ≡ true → apart (λ n → k + n) es ≡ true
    apart-plus []       o = refl
    apart-plus (e ∷ es) o =
      ∧-i (trans (cong not (≡ᵇ-+ k (proj₁ e) (proj₂ e))) (∧-r {memN (proj₁ e) NS ∧ memN (proj₂ e) NS} (∧-l {ok e} o)))
          (apart-plus es (∧-r {ok e} o))

    private
      a₀ = allocF k cs f
      fb = fallback k f

    -- (the conflicts apart and the calls' names out of the registers, at the colouring used)
    Good : (ℕ → ℕ) × ℕ → Set
    Good a = (apart (colA a) (Graph.confl (graphOf f)) ≡ true) × (all (λ n → k ≤ᵇ colA a n) (Graph.cross (graphOf f)) ≡ true)
             × (all (λ n → (cs ⊓ k) ≤ᵇ colA a n) (Graph.xcross (graphOf f)) ≡ true)

    private
      goodA : checkF k cs f (proj₁ a₀) (proj₂ a₀) ≡ true → Good a₀
      goodA e =
        apart-tr (proj₁ a₀) (colA a₀) eqc (Graph.confl (graphOf f)) confl-ok S.apart-ok
        , all-in (λ n → k ≤ᵇ colA a₀ n) (Graph.cross (graphOf f))
            (λ n m → subst (λ z → (k ≤ᵇ z) ≡ true) (sym (eqc n (cross-in n m)))
                       (all-mem (λ x → k ≤ᵇ proj₁ a₀ x) (Graph.cross (graphOf f)) n S.cross-ok m))
        , all-in (λ n → (cs ⊓ k) ≤ᵇ colA a₀ n) (Graph.xcross (graphOf f))
            (λ n m → subst (λ z → ((cs ⊓ k) ≤ᵇ z) ≡ true) (sym (eqc n (xcross-in n m)))
                       (all-mem (λ x → (cs ⊓ k) ≤ᵇ proj₁ a₀ x) (Graph.xcross (graphOf f)) n S.xcross-ok m))
        where
          module S = Sound k cs f (proj₁ a₀) (proj₂ a₀) e
          eqc : ∀ n → memN n NS ≡ true → colA a₀ n ≡ proj₁ a₀ n
          eqc n m = clamp-in a₀ n (all-mem (λ x → proj₁ a₀ x <ᵇ proj₂ a₀) NS n S.names-ok m)

      eqf : ∀ n → memN n NS ≡ true → colA fb n ≡ k + n
      eqf n m = clamp-in fb n (tb (<⇒<ᵇ (+-monoʳ-< k (maxN-gt n NS m))))

      goodF : Good fb
      goodF =
        apart-tr (λ n → k + n) (colA fb) eqf (Graph.confl (graphOf f)) confl-ok (apart-plus (Graph.confl (graphOf f)) confl-ok)
        , all-in (λ n → k ≤ᵇ colA fb n) (Graph.cross (graphOf f))
            (λ n m → subst (λ z → (k ≤ᵇ z) ≡ true) (sym (eqf n (cross-in n m))) (tb (≤⇒≤ᵇ (m≤m+n k n))))
        , all-in (λ n → (cs ⊓ k) ≤ᵇ colA fb n) (Graph.xcross (graphOf f))
            (λ n m → subst (λ z → ((cs ⊓ k) ≤ᵇ z) ≡ true) (sym (eqf n (xcross-in n m)))
                       (tb (≤⇒≤ᵇ (≤-trans sig-le-k (m≤m+n k n)))))

    -- ★ the colouring used passes: the allocator's where it checks, the fallback where not
    good : Good (allocV k cs f)
    good = if-dep Good (checkF k cs f (proj₁ a₀) (proj₂ a₀)) goodA (λ _ → goodF)

    -- ★★ `validF` from the four structural facts
    validF-of : fixB LI P 0 bs ≡ true → Closed LI f → all (λ b → uniqB (VBlock.params b)) bs ≡ true → targetsF f ≡ true
              → validF f ≡ true
    validF-of fx cl uq tg =
      ∧-i (∧-i fx (∧-i (proj₁ good) (∧-i (proj₁ (proj₂ good)) (∧-i (proj₂ (proj₂ good))
            (∧-i (all-in (λ n → colOf f n <ᵇ mOf f) NS (λ n _ → clamp-lt (allocV k cs f) n)) (definedL-of f LI fx cl))))))
          (∧-i uq tg)
