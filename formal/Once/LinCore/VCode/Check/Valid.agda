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

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; _⊓_; _⊔_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_)
open import Data.Nat.Properties using (<⇒<ᵇ; <ᵇ⇒<; ≤⇒≤ᵇ; ≡ᵇ⇒≡; m≤m+n; m<n⇒m<1+n; n<1+n; ≮⇒≥; <-≤-trans; m≤n⇒m≤1+n; +-monoʳ-<; ≤-trans; m⊓n≤n; ⊓-monoˡ-≤; ⊔-mono-≤)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using (List; []; _∷_; _++_; foldr; map; length; concatMap)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VCode; _⨾_; jmp; brt; ret; leave; vop)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; copyOf; pairs; Writes; none; module Walk; both; lookupL; paramsOf; livesF; blkG; namesC; graphOf; Edges; module Graph)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; checkF; fixB; maxN; fallback; allocV)
open import Once.LinCore.VCode.Compile.SkipRegister using (module Embed; Embed; same; skips)
open import Once.LinCore.VCode.Check.Soundness fmt using (all-mem; uniqB; targetsF; module Sound; module Valid)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ; mem-unionʳ; minus-mem; refl-ᵇ; all-++)
open import Once.LinCore.VCode.Emit.Placed fmt using (BlockIn; bhere; bthere)
open import Once.LinCore.VCode.Check.LivenessRounds fmt using (stepL; rounds-ind)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Closed; definedL-of)
open import Once.LinCore.VCode.Check.QuietOps fmt using (Le; crossW; cross-mono; module Regs)
open import Once.LinCore.VCode.Check.Bounds fmt using (on; bnd; bnd-walk; bnd-both; module Holds)
import Once.LinCore.VCode.Compile.Alloc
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
  NS = Graph.names (graphOf none f)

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

  -- (`Q`: what the instructions write; `w`: what the first one does)
  module W (Q : Writes) (LI′ : ℕ → List ℕ) (inLI : ∀ l → In (LI′ l)) where
    open Walk Q LI′ P using (walkQ; jlive)

    in-jl : ∀ l as → In as → In (jlive l as)
    in-jl l as ia = in-union as (minusN (LI′ l) (P l)) ia (in-minus (LI′ l) (P l) (inLI l))

    walk-ok : ∀ q c → In (namesC c)
            → In (proj₁ (walkQ q c)) × (all ok (proj₁ (proj₂ (walkQ q c))) ≡ true)
    walk-ok q₀ (i ⨾ c) q =
      in-union (useI i) (minusN (proj₁ (walkQ q′ c)) (defI i)) iU (in-minus (proj₁ (walkQ q′ c)) (defI i) (proj₁ r))
      , trans (all-++ ok (pairs (defI i) (minusN (proj₁ (walkQ q′ c)) (copyOf i))) (pairs (defI i) (defI i) ++ proj₁ (proj₂ (walkQ q′ c))))
          (∧-i (pairs-ok (defI i) (minusN (proj₁ (walkQ q′ c)) (copyOf i)) iD (in-minus (proj₁ (walkQ q′ c)) (copyOf i) (proj₁ r)))
               (trans (all-++ ok (pairs (defI i) (defI i)) (proj₁ (proj₂ (walkQ q′ c)))) (∧-i (pairs-ok (defI i) (defI i) iD iD) (proj₂ r))))
      where
        iU : In (useI i)
        iU n m = q n (mem-unionˡ n (useI i) (unionN (defI i) (namesC c)) m)
        iD : In (defI i)
        iD n m = q n (mem-unionʳ n (useI i) (unionN (defI i) (namesC c)) (mem-unionˡ n (defI i) (namesC c) m))
        q′ = Q (just i) c
        r = walk-ok q′ c (λ n m → q n (mem-unionʳ n (useI i) (unionN (defI i) (namesC c)) (mem-unionʳ n (defI i) (namesC c) m)))
    walk-ok q₀ (jmp l as) q = in-jl l as q , refl
    walk-ok q₀ (brt t l₀ a₀ l₁ a₁) q =
      in-union (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) (in-one t (q t (here-mem t (a₀ ++ a₁))))
        (in-union (jlive l₀ a₀) (jlive l₁ a₁) (in-jl l₀ a₀ ia₀) (in-jl l₁ a₁ ia₁)) , refl
      where
        ia₀ : In a₀
        ia₀ n m = q n (∨-r (n ≡ᵇ t) (mem-++ˡ n a₀ a₁ m))
        ia₁ : In a₁
        ia₁ n m = q n (∨-r (n ≡ᵇ t) (mem-++ʳ n a₀ a₁ m))
    walk-ok q₀ (ret xs) q = q , refl
    walk-ok q₀ leave    q = in-[] , refl

  -- ★ the rounds keep the live-in names among the names
  InL : List (List ℕ) → Set
  InL lis = ∀ l → In (lookupL lis l)

  in-map : ∀ (g : VBlock ℕ → List ℕ) bs′ → (∀ {b} → BlockIn b bs′ → In (g b)) → InL (map g bs′)
  in-map g []        q l       = in-[]
  in-map g (b ∷ bs′) q zero    = q bhere
  in-map g (b ∷ bs′) q (suc l) = in-map g bs′ (λ bi → q (bthere bi)) l

  keep : ∀ lis → InL lis → InL (stepL bs lis)
  keep lis il = in-map (λ b → proj₁ (Walk.walk none (lookupL lis) P (VBlock.body b))) bs
                  (λ {b} bi → proj₁ (W.walk-ok none (lookupL lis) il 0 (VBlock.body b) (in-body bi)))

  LI-in : InL (livesF f)
  LI-in = rounds-ind bs InL keep (suc (suc (length bs + length bs))) (map (λ _ → []) bs) (in-map (λ _ → []) bs (λ _ → in-[]))

  -- ★ the graph's conflicts: each edge's ends names, apart
  confl-ok : all ok (Graph.confl (graphOf none f)) ≡ true
  confl-ok =
    trans (all-++ ok (pairs (VFun.params f) lE) (pairs (VFun.params f) (VFun.params f) ++ eE ++ proj₁ (blkG LI P 0 bs)))
      (∧-i (pairs-ok (VFun.params f) lE in-params (proj₁ e))
           (trans (all-++ ok (pairs (VFun.params f) (VFun.params f)) (eE ++ proj₁ (blkG LI P 0 bs)))
             (∧-i (pairs-ok (VFun.params f) (VFun.params f) in-params in-params)
                  (trans (all-++ ok eE (proj₁ (blkG LI P 0 bs))) (∧-i (proj₂ e) (blk-ok 0 bs (λ bi → bi)))))))
    where
      lE = proj₁ (Walk.walk none LI P (VFun.entry f))
      eE = proj₂ (Walk.walk none LI P (VFun.entry f))
      e = W.walk-ok none LI LI-in 0 (VFun.entry f) in-entry
      blk-ok : ∀ l bs′ → (∀ {b} → BlockIn b bs′ → BlockIn b bs) → all ok (proj₁ (blkG LI P l bs′)) ≡ true
      blk-ok l []        inj = refl
      blk-ok l (b ∷ bs′) inj =
        trans (all-++ ok (pairs pb (LI l)) (pairs pb pb ++ ew ++ proj₁ (blkG LI P (suc l) bs′)))
          (∧-i (pairs-ok pb (LI l) ipb (LI-in l))
               (trans (all-++ ok (pairs pb pb) (ew ++ proj₁ (blkG LI P (suc l) bs′)))
                 (∧-i (pairs-ok pb pb ipb ipb)
                      (trans (all-++ ok ew (proj₁ (blkG LI P (suc l) bs′)))
                        (∧-i (proj₂ (W.walk-ok none LI LI-in 0 (VBlock.body b) (in-body (inj bhere))))
                             (blk-ok (suc l) bs′ (λ bi → inj (bthere bi))))))))
        where
          pb = VBlock.params b
          ipb = in-bparams (inj bhere)
          ew = proj₂ (Walk.walk none LI P (VBlock.body b))

  -- ★ plan 0.159 C12.4: what is recorded of the names live across the instructions that write (`Q`): names alone
  private
    X : Writes → VCode ℕ → Edges
    X Q c = crossW Q LI P (Q nothing c) c

    Xf : Writes → List (VBlock ℕ) → Edges
    Xf Q = foldr (λ b acc → both (X Q (VBlock.body b)) acc) (X Q (VFun.entry f))

    -- a property of a bound that a join keeps, of every block's and the entry's: of the function's
    blocks-ind : ∀ {Q Q′ n} (R : ℕ → ℕ → Set) → (∀ {a b c d} → R a b → R c d → R (a ⊔ c) (b ⊔ d))
               → (∀ c → In (namesC c) → R (bnd n (X Q c)) (bnd n (X Q′ c)))
               → R (bnd n (Graph.cross (graphOf Q f))) (bnd n (Graph.cross (graphOf Q′ f)))
    blocks-ind {Q} {Q′} {n} R join at = go bs (λ bi → bi)
      where
        go : ∀ bs′ → (∀ {b} → BlockIn b bs′ → BlockIn b bs) → R (bnd n (Xf Q bs′)) (bnd n (Xf Q′ bs′))
        go []        inj = at (VFun.entry f) in-entry
        go (b ∷ bs′) inj =
          subst₂ R (sym (bnd-both n (X Q (VBlock.body b)) (Xf Q bs′))) (sym (bnd-both n (X Q′ (VBlock.body b)) (Xf Q′ bs′)))
            (join (at (VBlock.body b) (in-body (inj bhere))) (go bs′ (λ bi → inj (bthere bi))))

    walk-out : ∀ Q n → memN n NS ≡ false → ∀ w c → In (namesC c) → bnd n (crossW Q LI P w c) ≡ 0
    walk-out Q n no w (i ⨾ c) q =
      trans (bnd-walk Q LI P n w i c)
        (cong₂ _⊔_ (cong (λ t → on t w) (not-in (minusN (proj₁ (Walk.walkQ Q LI P w′ c)) (defI i)) (in-minus (proj₁ (Walk.walkQ Q LI P w′ c)) (defI i) (proj₁ (W.walk-ok Q LI LI-in w′ c qc)))))
                   (walk-out Q n no w′ c qc))
      where
        w′ = Q (just i) c
        qc : In (namesC c)
        qc n m = q n (mem-unionʳ n (useI i) (unionN (defI i) (namesC c)) (mem-unionʳ n (defI i) (namesC c) m))
        not-in : ∀ xs → In xs → memN n xs ≡ false
        not-in xs ix = go (memN n xs) refl
          where
            go : ∀ b → memN n xs ≡ b → memN n xs ≡ false
            go true  e = t≢f (trans (sym (ix n e)) no)
            go false e = e
    walk-out Q n no w (jmp l as) q = refl
    walk-out Q n no w (brt t l₀ a₀ l₁ a₁) q = refl
    walk-out Q n no w (ret xs) q = refl
    walk-out Q n no w leave q = refl

  cross-out : ∀ Q n → memN n NS ≡ false → bnd n (Graph.cross (graphOf Q f)) ≡ 0
  cross-out Q n no = blocks-ind {Q} {Q} {n} (λ a _ → a ≡ 0) (λ { refl refl → refl }) (λ c q → walk-out Q n no (Q nothing c) c q)

  Over : VCode ℕ → Set
  Over c = In (namesC c)

  over-tail : ∀ i c → Over (i ⨾ c) → Over c
  over-tail i c q n m = q n (mem-unionʳ n (useI i) (unionN (defI i) (namesC c)) (mem-unionʳ n (defI i) (namesC c) m))

  over-op : ∀ s as rs c → Over (vop s as rs ⨾ c) → In as
  over-op s as rs c q n m = q n (mem-unionˡ n as (unionN rs (namesC c)) m)

  -- ★ plan 0.159 C6: the less the instructions write (at codes over the function's names), the less is recorded
  graph-mono : ∀ {Q Q′} → Le Over Q Q′ → ∀ n → bnd n (Graph.cross (graphOf Q′ f)) ≤ bnd n (Graph.cross (graphOf Q f))
  graph-mono {Q} {Q′} le n =
    blocks-ind {Q′} {Q} {n} _≤_ ⊔-mono-≤ (λ c o → cross-mono {Over} over-tail le LI P n (Q nothing c) (Q′ nothing c) c (le nothing c o) o)

----------------------------------------------------------------------
-- ★★ THE VALIDATION, of any function with the four structural facts
----------------------------------------------------------------------

module Col (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (colA; quiet; usesF)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; allocOf; allocB; allocF; regFramed; writesAt)
  open Valid ldConst k ro H using (validF; mOf)
  open Regs ldConst k ro H using (writes-mono; writes-most)

  -- D584's clamp: below the count plus one; the colour itself where below the count
  clamp-lt : ∀ (a : (ℕ → ℕ) × ℕ) n → (colA a n <ᵇ suc (proj₂ a)) ≡ true
  clamp-lt a n = go (proj₁ a n <ᵇ proj₂ a) refl
    where
      go : ∀ b → (proj₁ a n <ᵇ proj₂ a) ≡ b → ((if b then proj₁ a n else 0) <ᵇ suc (proj₂ a)) ≡ true
      go true  e = tb (<⇒<ᵇ (m<n⇒m<1+n (<ᵇ⇒< (proj₁ a n) (proj₂ a) (bt e))))
      go false _ = refl

  clamp-in : ∀ (a : (ℕ → ℕ) × ℕ) n → (proj₁ a n <ᵇ proj₂ a) ≡ true → colA a n ≡ proj₁ a n
  clamp-in a n e = cong (λ b → if b then proj₁ a n else 0) e

  module V (f : VFun ℕ) where
    open Names f

    -- a colouring's apartness carried to one that is it, moved, on the names
    apart-tr : ∀ (g c₁ c₂ : ℕ → ℕ) → (∀ x y → g x ≡ g y → x ≡ y) → (∀ n → memN n NS ≡ true → c₂ n ≡ g (c₁ n)) → ∀ es → all ok es ≡ true → apart c₁ es ≡ true
             → apart c₂ es ≡ true
    apart-tr g c₁ c₂ gi eq []       o a = refl
    apart-tr g c₁ c₂ gi eq (e ∷ es) o a =
      ∧-i (trans (cong₂ (λ u v → not (u ≡ᵇ v)) (eq (proj₁ e) mx) (eq (proj₂ e) my)) (moved (c₁ (proj₁ e)) (c₁ (proj₂ e)) (∧-l {not (c₁ (proj₁ e) ≡ᵇ c₁ (proj₂ e))} a)))
          (apart-tr g c₁ c₂ gi eq es (∧-r {ok e} o) (∧-r {not (c₁ (proj₁ e) ≡ᵇ c₁ (proj₂ e))} a))
      where
        o₁ = ∧-l {ok e} o
        mx = ∧-l {memN (proj₁ e) NS} (∧-l {memN (proj₁ e) NS ∧ memN (proj₂ e) NS} o₁)
        my = ∧-r {memN (proj₁ e) NS} (∧-l {memN (proj₁ e) NS ∧ memN (proj₂ e) NS} o₁)
        moved : ∀ x y → not (x ≡ᵇ y) ≡ true → not (g x ≡ᵇ g y) ≡ true
        moved x y q = at (g x ≡ᵇ g y) refl
          where
            f≢t : false ≡ true → not true ≡ true
            f≢t ()
            at : ∀ b → (g x ≡ᵇ g y) ≡ b → not b ≡ true
            at false r = refl
            at true  r = f≢t (trans (sym (cong not (subst (λ z → (x ≡ᵇ z) ≡ true) (gi x y (≡ᵇ⇒≡ (g x) (g y) (bt r))) (refl-ᵇ x)))) q)

    -- the fallback's colours (`k + n`) apart on ok edges
    apart-plus : ∀ k₀ es → all ok es ≡ true → apart (λ n → k₀ + n) es ≡ true
    apart-plus k₀ []       o = refl
    apart-plus k₀ (e ∷ es) o =
      ∧-i (trans (cong not (≡ᵇ-+ k₀ (proj₁ e) (proj₂ e))) (∧-r {memN (proj₁ e) NS ∧ memN (proj₂ e) NS} (∧-l {ok e} o)))
          (apart-plus k₀ es (∧-r {ok e} o))

    private
      -- what is written where the names in registers are `reg`; with every op taken for a call
      Ql : (ℕ → Bool) → Writes
      Ql reg = writesAt (quiet (usesF f) reg)
      L : Writes
      L = writesAt (λ _ _ → false)

      Bounded : Writes → (ℕ → ℕ) → Set
      Bounded Q col = ∀ n → bnd n (Graph.cross (graphOf Q f)) ⊓ k ≤ col n

      -- from the names to every `n`: nothing is recorded of another
      on-names : ∀ Q col → (∀ n → memN n NS ≡ true → bnd n (Graph.cross (graphOf Q f)) ⊓ k ≤ col n) → Bounded Q col
      on-names Q col h n = go (memN n NS) refl
        where
          go : ∀ b → memN n NS ≡ b → bnd n (Graph.cross (graphOf Q f)) ⊓ k ≤ col n
          go true  e = h n e
          go false e = subst (λ z → z ⊓ k ≤ col n) (sym (cross-out Q n e)) z≤n

    -- (the conflicts apart, and each name above what is written across it, at the colouring used)
    Good : (ℕ → ℕ) × ℕ → Set
    Good a = (apart (colA a) (Graph.confl (graphOf none f)) ≡ true) × Bounded (Ql (λ n → colA a n <ᵇ k)) (colA a)

    -- ★ an allocation at `k₀` registers, its colours moved to `k` (`SkipRegister.Embed`: by none, or past the register left free)
    module Moved {k₀ : ℕ} {g g# : ℕ → ℕ} (E : Embed k k₀ g g#) where
      open Embed E

      via : (ℕ → ℕ) × ℕ → (ℕ → ℕ) × ℕ
      via a = (λ n → g (proj₁ a n)) , g# (proj₂ a)

      private
        -- an allocation the check passes, what is written as emitted no more than what it was checked at
        goodC : ∀ a Q → checkF k₀ Q f (proj₁ a) (proj₂ a) ≡ true
              → ((∀ n → memN n NS ≡ true → colA (via a) n ≡ g (proj₁ a n)) → Le Over Q (Ql (λ n → colA (via a) n <ᵇ k))) → Good (via a)
        goodC a Q e le =
          apart-tr g (proj₁ a) (colA (via a)) inj eqc (Graph.confl (graphOf none f)) confl-ok S.apart-ok
          , on-names Qe (colA (via a)) (λ n m → subst (bnd n (Graph.cross (graphOf Qe f)) ⊓ k ≤_) (sym (eqc n m))
              (bound (bnd n (Graph.cross (graphOf Qe f))) (proj₁ a n)
                (≤-trans (⊓-monoˡ-≤ k₀ (graph-mono {Q} {Qe} (le eqc) n)) (Holds.held k₀ (proj₁ a) (Graph.cross (graphOf Q f)) S.cross-ok n))))
          where
            module S = Sound k₀ Q f (proj₁ a) (proj₂ a) e
            Qe : Writes
            Qe = Ql (λ n → colA (via a) n <ᵇ k)
            eqc : ∀ n → memN n NS ≡ true → colA (via a) n ≡ g (proj₁ a n)
            eqc n m = clamp-in (via a) n (tb (<⇒<ᵇ (inside (proj₁ a n) (proj₂ a)
                        (<ᵇ⇒< (proj₁ a n) (proj₂ a) (bt (all-mem (λ x → proj₁ a x <ᵇ proj₂ a) NS n S.names-ok m))))))

        -- the allocator's, with the ops in line; with none
        goodQ : ∀ a → checkF k₀ (Ql (λ n → proj₁ a n <ᵇ k₀)) f (proj₁ a) (proj₂ a) ≡ true → Good (via a)
        goodQ a e = goodC a (Ql (λ n → proj₁ a n <ᵇ k₀)) e
                      (λ eqc → writes-mono (usesF f) (λ n → proj₁ a n <ᵇ k₀) (λ n → colA (via a) n <ᵇ k) Over
                                 (λ s as rs c o n m q → trans (cong (_<ᵇ k) (eqc n (over-op s as rs c o n m))) (trans (reg (proj₁ a n)) q)))

        goodL : ∀ a → checkF k₀ L f (proj₁ a) (proj₂ a) ≡ true → Good (via a)
        goodL a e = goodC a L e (λ _ → writes-most (quiet (usesF f) (λ n → colA (via a) n <ᵇ k)) Over)

        fb = fallback k₀ f

        eqf : ∀ n → memN n NS ≡ true → colA (via fb) n ≡ g (k₀ + n)
        eqf n m = clamp-in (via fb) n (tb (<⇒<ᵇ (inside (k₀ + n) (proj₂ fb) (+-monoʳ-< k₀ (maxN-gt n NS m)))))

        -- the fallback's are slots, past the registers
        goodF : Good (via fb)
        goodF =
          apart-tr g (λ n → k₀ + n) (colA (via fb)) inj eqf (Graph.confl (graphOf none f)) confl-ok (apart-plus k₀ (Graph.confl (graphOf none f)) confl-ok)
          , on-names (Ql (λ n → colA (via fb) n <ᵇ k)) (colA (via fb)) (λ n m → subst (B n ⊓ k ≤_) (sym (eqf n m))
              (bound (B n) (k₀ + n) (≤-trans (m⊓n≤n (B n) k₀) (m≤m+n k₀ n))))
          where
            B : ℕ → ℕ
            B n = bnd n (Graph.cross (graphOf (Ql (λ n → colA (via fb) n <ᵇ k)) f))

      -- ★ the allocator's where it checks, the fallback where not
      good : Good (via (allocV k₀ L Ql f))
      good = if-dep (λ a → Good (via a)) (checkF k₀ (Ql (λ n → proj₁ a₀ n <ᵇ k₀)) f (proj₁ a₀) (proj₂ a₀)) (goodQ a₀)
               (λ _ → if-dep (λ a → Good (via a)) (checkF k₀ L f (proj₁ a₁) (proj₂ a₁)) (goodL a₁) (λ _ → goodF))
        where
          a₀ a₁ : (ℕ → ℕ) × ℕ
          a₀ = Once.LinCore.VCode.Compile.Alloc.allocF fmt k₀ (Ql (λ _ → true)) f
          a₁ = Once.LinCore.VCode.Compile.Alloc.allocF fmt k₀ L f

    -- ★ the colouring used passes
    opaque
      unfolding allocOf allocB allocF
      good : Good (allocOf f)
      good = if-dep Good (regFramed f) (λ _ → Moved.good (skips k)) (λ _ → Moved.good (same k))

    -- ★★ `validF` from the four structural facts
    validF-of : fixB LI P 0 bs ≡ true → Closed LI f → all (λ b → uniqB (VBlock.params b)) bs ≡ true → targetsF f ≡ true
              → validF f ≡ true
    validF-of fx cl uq tg =
      ∧-i (∧-i fx (∧-i (proj₁ good) (∧-i (Holds.holds k (colOf f) (Graph.cross (graphOf (Ql (λ n → colOf f n <ᵇ k)) f)) (proj₂ good))
            (∧-i (all-in (λ n → colOf f n <ᵇ mOf f) NS (λ n _ → clamp-lt (allocOf f) n)) (definedL-of f LI fx cl)))))
          (∧-i uq tg)
