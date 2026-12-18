-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Order — plan 0.159 P1, the pass layer: ★ THE BLOCK ORDER (`Compile.Order`) ONLY RELABELS.
--
-- `orderF f = orderIf f (orderOf f)`: the walk's order `os` is applied where `permOK` accepts it (every position a
-- block's, as many as the blocks, every block placed), else the function is kept. Accepted, the block at `posOf os 0 l`
-- is block `l`'s relabelled (`perm-block`: `posOf` finds `l`'s position, `blocksIn` puts block `os[i]` at `i`), and the
-- returns are kept (`ord-rets`). So `orderF` is a `Relabels` (`order-relabels`), and `map orderF P` runs as `P`, step
-- for step (`order-sim`, by `VCode.Passes.Relabel`). The walk itself is not proved: only the check is read.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_; _≡ᵇ_)
open import Data.Nat.Properties using (+-identityʳ; +-suc; ≡ᵇ⇒≡)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; T)
open import Data.Bool.ListAction using (all; any)
open import Data.List.Base using (List; []; _∷_; map; length; upTo; applyUpTo)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Passes.Order (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; vblock; VCode; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Compile.Simplify fmt using (relK; bodyAt)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
open import Once.LinCore.VCode.Compile.Order fmt using (orderF; orderIf; orderOf; orderWith; permOK; posOf; blocksIn)
open import Once.LinCore.VCode.Check.Soundness fmt using (retF; retC)
open import Once.LinCore.VCode.Passes.Relabel fmt ans bw using (Relabels; relB; module Sim)
import Once.LinCore.VCode.Passes.Follow

------------------------------------------------------------------------
-- small facts
------------------------------------------------------------------------

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true}  _ = refl
  ∧-l {false} ()

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true}  e = e
  ∧-r {false} ()

  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

  ∨-r : ∀ {a b} → a ≡ false → a ∨ b ≡ true → b ≡ true
  ∨-r refl e = e

  ∨-lf : ∀ {a b} → a ∨ b ≡ false → a ≡ false
  ∨-lf {true}  ()
  ∨-lf {false} _ = refl

  ∨-rf : ∀ {a b} → a ∨ b ≡ false → b ≡ false
  ∨-rf {true}  ()
  ∨-rf {false} e = e

  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

  ≡ᵇ-sym : ∀ m n → (m ≡ᵇ n) ≡ (n ≡ᵇ m)
  ≡ᵇ-sym zero    zero    = refl
  ≡ᵇ-sym zero    (suc n) = refl
  ≡ᵇ-sym (suc m) zero    = refl
  ≡ᵇ-sym (suc m) (suc n) = ≡ᵇ-sym m n

  ≡ᵇ-eq : ∀ m n → (m ≡ᵇ n) ≡ true → m ≡ n
  ≡ᵇ-eq m n e = ≡ᵇ⇒≡ m n (subst T (sym e) tt)

-- a list's `i`th element
nth : List ℕ → ℕ → Maybe ℕ
nth []       i       = nothing
nth (o ∷ os) zero    = just o
nth (o ∷ os) (suc i) = nth os i

------------------------------------------------------------------------
-- the identity relabelling, and returns under a relabelling
------------------------------------------------------------------------

relK-id : ∀ c → relK (λ l → l) c ≡ c
relK-id (i ⨾ c)             = cong (i ⨾_) (relK-id c)
relK-id (jmp l as)          = refl
relK-id (brt t l₀ a₀ l₁ a₁) = refl
relK-id (ret xs)            = refl
relK-id leave               = refl

map-relB-id : ∀ mb → Data.Maybe.Base.map (relB (λ l → l)) mb ≡ mb
map-relB-id nothing  = refl
map-relB-id (just b) = cong just (cong (vblock (VBlock.params b)) (relK-id (VBlock.body b)))

retC-rel : ∀ ρ mn c → retC mn (relK ρ c) ≡ retC mn c
retC-rel ρ mn (i ⨾ c)             = retC-rel ρ mn c
retC-rel ρ mn (jmp l as)          = refl
retC-rel ρ mn (brt t l₀ a₀ l₁ a₁) = refl
retC-rel ρ mn (ret xs)            = refl
retC-rel ρ mn leave               = refl

------------------------------------------------------------------------
-- blocks found
------------------------------------------------------------------------

bodyAt-lt : ∀ bs o → (o <ᵇ length bs) ≡ true → Σ (VBlock ℕ) λ b → bodyAt bs o ≡ just b
bodyAt-lt []       o       ()
bodyAt-lt (b ∷ bs) zero    _ = b , refl
bodyAt-lt (b ∷ bs) (suc o) e = bodyAt-lt bs o e

bodyAt-ge : ∀ bs l → (l <ᵇ length bs) ≡ false → bodyAt bs l ≡ nothing
bodyAt-ge []       l       _ = refl
bodyAt-ge (b ∷ bs) zero    ()
bodyAt-ge (b ∷ bs) (suc l) e = bodyAt-ge bs l e

nth-ge : ∀ os i → (i <ᵇ length os) ≡ false → nth os i ≡ nothing
nth-ge []       i       _ = refl
nth-ge (o ∷ os) zero    ()
nth-ge (o ∷ os) (suc i) e = nth-ge os i e

all-at : ∀ (p : VBlock ℕ → Bool) bs o {b} → all p bs ≡ true → bodyAt bs o ≡ just b → p b ≡ true
all-at p []       o       _ ()
all-at p (b ∷ bs) zero    e refl = ∧-l e
all-at p (b ∷ bs) (suc o) e q    = all-at p bs o (∧-r {p b} e) q

all-upTo : ∀ (p : ℕ → Bool) n (f : ℕ → ℕ) → all p (applyUpTo f n) ≡ true → ∀ l → (l <ᵇ n) ≡ true → p (f l) ≡ true
all-upTo p zero    f e l       ()
all-upTo p (suc n) f e zero    _  = ∧-l e
all-upTo p (suc n) f e (suc l) lt = all-upTo p n (λ x → f (suc x)) (∧-r {p (f zero)} e) l lt

------------------------------------------------------------------------
-- ★ the order's blocks: block `os[i]` at `i`
------------------------------------------------------------------------

module _ (ρ : ℕ → ℕ) (bs : List (VBlock ℕ)) where
  private
    cons-eq : ∀ o os {b} → bodyAt bs o ≡ just b → blocksIn ρ bs (o ∷ os) ≡ relB ρ b ∷ blocksIn ρ bs os
    cons-eq o os e = cong (maybe′ (λ b → relB ρ b ∷ blocksIn ρ bs os) (blocksIn ρ bs os)) e

  blocksIn-nth : ∀ os → all (λ o → o <ᵇ length bs) os ≡ true
               → ∀ i → bodyAt (blocksIn ρ bs os) i ≡ maybe′ (λ o → Data.Maybe.Base.map (relB ρ) (bodyAt bs o)) nothing (nth os i)
  blocksIn-nth []       _ i = refl
  blocksIn-nth (o ∷ os) A i = at i
    where
      B = bodyAt-lt bs o (∧-l A)
      b = Σ.proj₁ B
      e = Σ.proj₂ B
      at : ∀ i → bodyAt (blocksIn ρ bs (o ∷ os)) i ≡ maybe′ (λ o → Data.Maybe.Base.map (relB ρ) (bodyAt bs o)) nothing (nth (o ∷ os) i)
      at zero    = trans (cong (λ xs → bodyAt xs zero) (cons-eq o os e)) (sym (cong (Data.Maybe.Base.map (relB ρ)) e))
      at (suc i) = trans (cong (λ xs → bodyAt xs (suc i)) (cons-eq o os e)) (blocksIn-nth os (∧-r {o <ᵇ length bs} A) i)

  -- its blocks' returns are the old ones'
  all-blocksIn : ∀ mn os → all (λ o → o <ᵇ length bs) os ≡ true → all (λ b → retC mn (VBlock.body b)) bs ≡ true
               → all (λ b → retC mn (VBlock.body b)) (blocksIn ρ bs os) ≡ true
  all-blocksIn mn []       _ _ = refl
  all-blocksIn mn (o ∷ os) A R =
    subst (λ xs → all (λ b → retC mn (VBlock.body b)) xs ≡ true) (sym (cons-eq o os e))
          (∧-i (trans (retC-rel ρ mn (VBlock.body b)) (all-at (λ b → retC mn (VBlock.body b)) bs o R e))
               (all-blocksIn mn os (∧-r {o <ᵇ length bs} A) R))
    where
      B = bodyAt-lt bs o (∧-l A)
      b = Σ.proj₁ B
      e = Σ.proj₂ B

------------------------------------------------------------------------
-- ★ a label's position
------------------------------------------------------------------------

pos-in : ∀ os k l → memN l os ≡ true → Σ ℕ λ i → posOf os k l ≡ k + i × nth os i ≡ just l
pos-in []       k l ()
pos-in (o ∷ os) k l m = go (o ≡ᵇ l) refl
  where
    go : ∀ b → (o ≡ᵇ l) ≡ b → Σ ℕ λ i → posOf (o ∷ os) k l ≡ k + i × nth (o ∷ os) i ≡ just l
    go true  q = 0 , trans (cong (λ b → if b then k else posOf os (suc k) l) q) (sym (+-identityʳ k)) , cong just (≡ᵇ-eq o l q)
    go false q =
      let (i , p , n) = pos-in os (suc k) l (∨-r (trans (≡ᵇ-sym l o) q) m)
      in suc i , trans (cong (λ b → if b then k else posOf os (suc k) l) q) (trans p (sym (+-suc k i))) , n

pos-out : ∀ os k l → memN l os ≡ false → posOf os k l ≡ l
pos-out []       k l _ = refl
pos-out (o ∷ os) k l m =
  trans (cong (λ b → if b then k else posOf os (suc k) l) (trans (≡ᵇ-sym o l) (∨-lf m))) (pos-out os (suc k) l (∨-rf {l ≡ᵇ o} m))

memN-lt : ∀ n os l → all (λ o → o <ᵇ n) os ≡ true → memN l os ≡ true → (l <ᵇ n) ≡ true
memN-lt n []       l _ ()
memN-lt n (o ∷ os) l A m = go (l ≡ᵇ o) refl
  where
    go : ∀ b → (l ≡ᵇ o) ≡ b → (l <ᵇ n) ≡ true
    go true  q = subst (λ x → (x <ᵇ n) ≡ true) (sym (≡ᵇ-eq l o q)) (∧-l A)
    go false q = memN-lt n os l (∧-r {o <ᵇ n} A) (∨-r q m)

------------------------------------------------------------------------
-- ★★ an accepted order: the block at `posOf os 0 l` is block `l`'s, relabelled
------------------------------------------------------------------------

perm-block : ∀ bs os → permOK (length bs) os ≡ true
           → ∀ l → bodyAt (blocksIn (posOf os 0) bs os) (posOf os 0 l) ≡ Data.Maybe.Base.map (relB (posOf os 0)) (bodyAt bs l)
perm-block bs os ok l = split (l <ᵇ n) refl
  where
    n = length bs
    ρ = posOf os 0
    A = ∧-l ok
    Ln = ≡ᵇ-eq (length os) n (∧-l (∧-r {all (λ o → o <ᵇ n) os} ok))
    C = ∧-r {length os ≡ᵇ n} (∧-r {all (λ o → o <ᵇ n) os} ok)

    out : memN l os ≡ false → (l <ᵇ n) ≡ false
        → bodyAt (blocksIn ρ bs os) (ρ l) ≡ Data.Maybe.Base.map (relB ρ) (bodyAt bs l)
    out m lt =
      trans (cong (bodyAt (blocksIn ρ bs os)) (pos-out os 0 l m))
        (trans (blocksIn-nth ρ bs os A l)
          (trans (cong (maybe′ (λ o → Data.Maybe.Base.map (relB ρ) (bodyAt bs o)) nothing)
                       (nth-ge os l (subst (λ x → (l <ᵇ x) ≡ false) (sym Ln) lt)))
                 (sym (cong (Data.Maybe.Base.map (relB ρ)) (bodyAt-ge bs l lt)))))

    absent : ∀ b → memN l os ≡ b → (l <ᵇ n) ≡ false
           → bodyAt (blocksIn ρ bs os) (ρ l) ≡ Data.Maybe.Base.map (relB ρ) (bodyAt bs l)
    absent true  m lt = t≢f (trans (sym (memN-lt n os l A m)) lt)
    absent false m lt = out m lt

    split : ∀ b → (l <ᵇ n) ≡ b → bodyAt (blocksIn ρ bs os) (ρ l) ≡ Data.Maybe.Base.map (relB ρ) (bodyAt bs l)
    split true  lt =
      let (i , p , q) = pos-in os 0 l (all-upTo (λ x → memN x os) n (λ x → x) C l lt)
      in trans (cong (bodyAt (blocksIn ρ bs os)) p)
           (trans (blocksIn-nth ρ bs os A i) (cong (maybe′ (λ o → Data.Maybe.Base.map (relB ρ) (bodyAt bs o)) nothing) q))
    split false lt = absent (memN l os) refl lt

-- ★ and the returns are kept
ord-rets : ∀ f os → all (λ o → o <ᵇ length (VFun.blocks f)) os ≡ true → ∀ mn → retF mn f ≡ true → retF mn (orderWith f os) ≡ true
ord-rets f os A mn r =
  ∧-i (trans (retC-rel (posOf os 0) mn (VFun.entry f)) (∧-l r))
      (all-blocksIn (posOf os 0) (VFun.blocks f) mn os A (∧-r {retC mn (VFun.entry f)} r))

------------------------------------------------------------------------
-- ★★ the pass relabels
------------------------------------------------------------------------

module _ (f : VFun ℕ) (os : List ℕ) where
  private
    n = length (VFun.blocks f)

  ρIf : ℕ → ℕ
  ρIf = if permOK n os then posOf os 0 else (λ l → l)

  private
    name-if : ∀ b → VFun.name (if b then orderWith f os else f) ≡ VFun.name f
    name-if true  = refl
    name-if false = refl

    params-if : ∀ b → VFun.params (if b then orderWith f os else f) ≡ VFun.params f
    params-if true  = refl
    params-if false = refl

    frame-if : ∀ b → VFun.frame (if b then orderWith f os else f) ≡ VFun.frame f
    frame-if true  = refl
    frame-if false = refl

    entry-if : ∀ b → VFun.entry (if b then orderWith f os else f) ≡ relK (if b then posOf os 0 else (λ l → l)) (VFun.entry f)
    entry-if true  = refl
    entry-if false = sym (relK-id (VFun.entry f))

    block-if : ∀ b → permOK n os ≡ b → ∀ l
             → bodyAt (VFun.blocks (if b then orderWith f os else f)) ((if b then posOf os 0 else (λ l → l)) l)
               ≡ Data.Maybe.Base.map (relB (if b then posOf os 0 else (λ l → l))) (bodyAt (VFun.blocks f) l)
    block-if true  e l = perm-block (VFun.blocks f) os e l
    block-if false e l = sym (map-relB-id (bodyAt (VFun.blocks f) l))

    rets-if : ∀ b → permOK n os ≡ b → ∀ mn → retF mn f ≡ true → retF mn (if b then orderWith f os else f) ≡ true
    rets-if true  e mn r = ord-rets f os (∧-l e) mn r
    rets-if false e mn r = r

  name-of   = name-if (permOK n os)
  params-of = params-if (permOK n os)
  frame-of  = frame-if (permOK n os)
  entry-of  = entry-if (permOK n os)
  block-of  = block-if (permOK n os) refl
  rets-of   = rets-if (permOK n os) refl

order-relabels : Relabels orderF
order-relabels = record
  { ρ      = λ g → ρIf g (orderOf g)
  ; name   = λ g → name-of g (orderOf g)
  ; params = λ g → params-of g (orderOf g)
  ; entry  = λ g → entry-of g (orderOf g)
  ; block  = λ g → block-of g (orderOf g)
  ; rets   = λ mn g → rets-of g (orderOf g) mn
  }

-- the frame is kept
order-frame : ∀ g → VFun.frame (orderF g) ≡ VFun.frame g
order-frame g = frame-of g (orderOf g)

-- ★★ THE PASS'S SIMULATION: `map orderF P` runs as `P`, step for step, at any sizing that reads the frame alone
module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (fr-eq : ∀ g → fr (orderF g) ≡ fr g)
         (P : List (VFun ℕ)) where
  order-sim : ∀ {σ σ′} → Sim.StR {FS} ldConst fr order-relabels fr-eq P σ σ′
            → Once.LinCore.VCode.Passes.Follow.PassSim fmt ans bw {FS} ldConst fr fr P (map orderF P) σ σ′
  order-sim = Sim.relabel-sim {FS} ldConst fr order-relabels fr-eq P
