-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.NoCellPart (was `NoCell`, T4b) — plan 0.146 B1.4b (D441): ★ A ROOT'S CODE HAS NO
-- TRAMPOLINE CELL PART.
--
-- A trampoline's cell part (`open1 openω nopen copen reclose fopen`, D436)
-- occurs only in a trampoline's block, whose flat code is `tramp`, never a
-- lowering of that block. The roots the word layer lowers — the start's
-- code and the blocks of the universe's keys — are compiled terms, a fold's
-- traversal, a copy or a free: none has a cell part, and every path into
-- them keeps that (`sub-nc`). So a cell part at a root's path is absurd. Nor
-- has one the image's `halted` (B1.5): it is where a run ends, never code.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-map⁻)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Image.NoCellPart
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.IR.Semantics.Trace using (T)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (AKey; _⊹_; ks; lentsOf; lks-All; tmGot; defsGot; allK; univ; kc; kf; ∈-cmap⁻; module Univ)
open Univ using (keys; tys; nus; obs; lct)
open import Once.LinCore.Image.ProgramPoints fmt ans bw using (Sub; whole; next; left; right; eleft; eright; body)

------------------------------------------------------------------------
-- 1. NO CELL PART, by the code.
------------------------------------------------------------------------

NoCellI : ∀ {sh sh′} → Insᴵ sh sh′ → Set
NoCellC : ∀ {sh U} → Codeᴵ sh U → Set

NoCellI open1    = ⊥
NoCellI openω    = ⊥
NoCellI nopen    = ⊥
NoCellI copen    = ⊥
NoCellI reclose  = ⊥
NoCellI fopen    = ⊥
NoCellI (loop c) = NoCellC c
{-# CATCHALL #-}
NoCellI _        = ⊤

NoCellC (i ⨾ k)       = NoCellI i × NoCellC k
NoCellC (case c₁ c₂)  = NoCellC c₁ × NoCellC c₂
NoCellC (ecase c₁ c₂) = NoCellC c₁ × NoCellC c₂
NoCellC end           = ⊤
NoCellC halted        = ⊥

-- ★ a path into a code without a cell part reaches one without

------------------------------------------------------------------------
-- 2. ★ COMPILED CODE HAS NONE: a term, a fold's traversal, a copy, a free.
------------------------------------------------------------------------

-- (D484: the right factor of a `⊗l`)
right-nc : ∀ {Γ} (ds : Defs Γ) {E B B′} (g : Tm Γ E B B′) (m : Maybe (IsLid g)) {Es A S T}
           {k : Codeᴵ (E ∷ Es ∣ A ∷ B′ ∷ S) T} → NoCellC k → NoCellC (rightᴵ ds g m k)

-- (a case: Bool's braiding is one prim)
case-nc : ∀ {Γ} (ds : Defs Γ) {E A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) {Es S T} {k : Codeᴵ (E ∷ Es ∣ C ∷ S) T}
        → NoCellC k → (s : SwapV f g) → NoCellC (caseᴵ ds f g k s)

comp-nc : ∀ {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) {Es S T} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
        → NoCellC k → NoCellC (compᴵ ds t k)
comp-nc ds lid           n = n
comp-nc ds (f ∘l g)      n = comp-nc ds g (comp-nc ds f n)
comp-nc ds (f ⊗l g)      n = tt , comp-nc ds f (right-nc ds g (isLid? g) (tt , n))
comp-nc ds (lcase f g)   n = case-nc ds f g n (swapV f g)
comp-nc ds (lcata F owns alg) n = tt , n
comp-nc ds (lcata F (borrows p) alg) n = tt , n
comp-nc ds (liter f φ)   n = comp-nc ds f tt , n
comp-nc ds (lapp p)      n = tt , tt , n
comp-nc ds (lend b)      n = tt , comp-nc ds b (tt , n)
comp-nc ds (blift f)     n = tt , comp-nc ds f (tt , n)
comp-nc ds (bfst f)      n = tt , comp-nc ds f (tt , n)
comp-nc ds (bsnd f)      n = tt , comp-nc ds f (tt , n)
comp-nc ds (bcaseE f g)  n = comp-nc ds f (tt , n) , comp-nc ds g (tt , n)
comp-nc ds (bout f)      n = tt , comp-nc ds f (tt , n)
comp-nc ds bcopy         n = tt , n
comp-nc ds (bapp p)      n = tt , tt , tt , n
comp-nc ds ρl            n = tt , n
comp-nc ds ρl⁻           n = tt , n
comp-nc ds lul           n = tt , n
comp-nc ds lul⁻          n = tt , n
comp-nc ds lassoc        n = tt , n
comp-nc ds lassoc⁻       n = tt , n
comp-nc ds lswap         n = tt , n
comp-nc ds ldist         n = tt , n
comp-nc ds dup           n = tt , tt , tt , tt , tt , tt , tt , tt , n
comp-nc ds drop          n = tt , n
comp-nc ds linl          n = tt , n
comp-nc ds linr          n = tt , n
comp-nc ds lIn           n = tt , n
comp-nc ds lOutμ         n = tt , n
comp-nc ds (lclo F p)    n = tt , n
comp-nc ds (lconst v)    n = tt , n
comp-nc ds (lop s)       n = tt , n
comp-nc ds lzero         n = tt , n
comp-nc ds (llam b γ)    n = tt , n
comp-nc ds (llamω b γ)   n = tt , n
comp-nc ds lev           n = tt , n
comp-nc ds bev           n = tt , n
comp-nc ds (llamωᶜ b₀ γ) n = tt , n
comp-nc ds levω          n = tt , (tt , n)
comp-nc ds lunf          n = tt , n
comp-nc ds lout          n = tt , n

case-nc ds f g n (sw _ _) = tt , n
case-nc ds f g n nsw      = comp-nc ds f n , comp-nc ds g n

right-nc ds g (just is-lid) n = n
right-nc ds g nothing       n = tt , comp-nc ds g (tt , n)

trav-nc : ∀ {Γ} (ds : Defs Γ) F {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ F A) A) G {Es S T} {k : Codeᴵ (E ∷ Es ∣ LF∙ G A ∷ S) T}
        → NoCellC k → NoCellC (travᴵ ds F pa alg G k)
trav-nc ds F alg Idf      n = tt , n
trav-nc ds F alg Kone     n = n
trav-nc ds F alg Kzero    n = n
trav-nc ds F alg (Kb _)   n = n
trav-nc ds F alg (Kμ _)   n = n
trav-nc ds F alg (G ⊕f H) n = trav-nc ds F alg G (tt , n) , trav-nc ds F alg H (tt , n)
trav-nc ds F alg (G ⊗f H) n = tt , trav-nc ds F alg G (tt , trav-nc ds F alg H (tt , tt , n))

-- a copy and a free inline, by the type, around what follows
cpyK-nc : ∀ A {Es S T} {k : Codeᴵ (A ∷ Es ∣ A ∷ S) T} → NoCellC k → NoCellC (cpyK A k)
cpyK-nc One          n = n
cpyK-nc Zero         n = tt , n
cpyK-nc (A ⊗t B)     n = tt , cpyK-nc A (tt , tt , tt , cpyK-nc B (tt , tt , tt , n))
cpyK-nc (A ⊕t B)     n = cpyK-nc A (tt , tt , n) , cpyK-nc B (tt , tt , n)
cpyK-nc (Bt b)       n = tt , n
cpyK-nc (μt F)       n = tt , n
cpyK-nc (Ct l X)     n = tt , n
cpyK-nc (Fn k g A B) n = tt , n
cpyK-nc (Nu F)       n = tt , n

frK-nc : ∀ A {Es S T} {k : Codeᴵ (Es ∣ One ∷ S) T} → NoCellC k → NoCellC (frK A k)
frK-nc One          n = n
frK-nc Zero         n = tt , n
frK-nc (A ⊗t B)     n = tt , frK-nc A (tt , frK-nc B (tt , tt , n))
frK-nc (A ⊕t B)     n = frK-nc A n , frK-nc B n
frK-nc (Bt b)       n = tt , n
frK-nc (μt F)       n = tt , n
frK-nc (Ct l X)     n = tt , n
frK-nc (Fn k g A B) n = tt , n
frK-nc (Nu F)       n = tt , n

copy-nc : ∀ A → NoCellC (copyᴵ A)
copy-nc One          = tt
copy-nc Zero         = tt , tt
copy-nc (A ⊗t B)     = tt , tt , tt , tt , tt , tt , tt , tt , tt , tt
copy-nc (A ⊕t B)     = (tt , tt , tt , tt) , (tt , tt , tt , tt)
copy-nc (Bt b)       = tt , tt
copy-nc (μt F)       = copyμ-nc (copyPick F)
  where
    -- (D513: a list's one step, or the layer copied and a node built)
    copyμ-nc : ∀ mp → NoCellC (copyμ F mp)
    copyμ-nc (just l) = tt , tt
    copyμ-nc nothing  = tt , cpyK-nc (LF∙ F (μt F)) (tt , tt , tt)
copy-nc (Ct l X)     = tt , tt , tt , tt , tt
copy-nc (Fn k g A B) = tt , tt
copy-nc (Nu F)       = tt , tt

-- (D503: a μ's free loop — its rounds have no cell part either)
peel-nc : ∀ {F} G (t : Tail G) {Es S U} {k : Codeᴵ (Es ∣ (One ⊕t μt F) ∷ S) U} → NoCellC k → NoCellC (peel G t k)
peel-nc Idf      t-id         ck = tt , ck
peel-nc Kone     t-one        ck = tt , ck
peel-nc Kzero    t-zero       ck = tt , ck
peel-nc (Kb b)   t-b          ck = tt , tt , ck
peel-nc (Kμ G)   t-μ          ck = tt , tt , ck
peel-nc (G ⊗f H) (t-pair n t) ck = tt , tt , tt , tt , peel-nc H t ck
peel-nc (G ⊕f H) (t-sum a b)  ck = peel-nc G a ck , peel-nc H b ck

freeμ-nc : ∀ F (t : Data.Maybe.Maybe (Tail F)) → NoCellC (freeμ F t)
freeμ-nc F (Data.Maybe.just t) = tt , (tt , peel-nc F t tt) , tt , tt
freeμ-nc F Data.Maybe.nothing  = tt , frK-nc (LF∙ F (μt F)) tt

free-nc : ∀ A → NoCellC (freeᴵ A)
free-nc One          = tt
free-nc Zero         = tt , tt
free-nc (A ⊗t B)     = tt , tt , tt , tt , tt , tt , tt
free-nc (A ⊕t B)     = (tt , tt) , (tt , tt)
free-nc (Bt b)       = tt , tt
free-nc (μt F)       = freeμ-nc F (tail? F)
free-nc (Ct l X)     = tt , tt , tt
free-nc (Fn k g A B) = tt , tt
free-nc (Nu F)       = tt , tt

------------------------------------------------------------------------
-- 3. ★ THE BLOCKS OF THE UNIVERSE: no trampoline's among them.
------------------------------------------------------------------------

-- a key that names a block, not a trampoline
NT : ∀ {σ} → Key σ → Set
NT (ktr1 _ _ _) = ⊥
NT (ktrω _ _ _) = ⊥
NT (ktro _ _ _) = ⊥
NT (ktrc _ _)   = ⊥
NT (ktrf _ _)   = ⊥
{-# CATCHALL #-}
NT _            = ⊤

-- ★ D507: a fold's block, the loop or a call per child
fold-nc : ∀ {Γ} (ds : Defs Γ) F {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ F A) A) (m : Maybe (LoopL F)) → NoCellC (foldᴵ ds F pa alg m)
fold-nc ds F alg nothing        = tt , trav-nc ds F alg F (comp-nc ds alg tt)
fold-nc ds _ alg (just l-list) = _ , _ , _ , _ , _ , _ , _ , comp-nc ds alg (_ , _ , _ , _ , back , _)
  where back = _ , _ , _ , (_ , _ , _ , _ , _ , _ , _ , _ , comp-nc ds alg _)
fold-nc ds _ alg (just l-nat) = _ , _ , _ , _ , _ , _ , _ , comp-nc ds alg (_ , _ , _ , _ , back , _)
  where back = _ , _ , _ , (_ , _ , comp-nc ds alg _)

-- ★ D520: the lent fold's block: views, its own calls, the algebra
travB-nc : ∀ {Γ} (ds : Defs Γ) F {E A p} {pa : SrcPath} (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) G {Es S T}
           (q : (μt F ⊗t E) ∈ Es) {k : Codeᴵ (LF∙ G (μt F) ∷ Es ∣ LF∙ (shapeF G) A ∷ S) T}
         → NoCellC k → NoCellC (travBᴵ ds F pa p alg G q k)
travB-nc ds F alg Idf      q n = tt , tt , tt , tt , n
travB-nc ds F alg Kone     q n = tt , n
travB-nc ds F alg Kzero    q n = tt , n
travB-nc ds F alg (Kb _)   q n = tt , tt , n
travB-nc ds F alg (Kμ _)   q n = tt , n
travB-nc ds F alg (G ⊕f H) q n = travB-nc ds F alg G _ (tt , tt , n) , travB-nc ds F alg H _ (tt , tt , n)
travB-nc ds F alg (G ⊗f H) q n = tt , travB-nc ds F alg G _ (tt , tt , travB-nc ds F alg H _ (tt , tt , tt , n))

block-nc : ∀ {σ} (κ : Key σ) → NT κ → NoCellC (blockᴵ κ)
block-nc (kbody1 ds b γ)  _ = tt , comp-nc ds b (tt , tt)
block-nc (kbodyω ds b γ)  _ = comp-nc ds b tt
block-nc (kfold ds F alg) _ = fold-nc ds F alg (foldPick F)
block-nc (kbfold ds F p alg) _ = tt , tt , travB-nc ds F alg F _ (tt , comp-nc ds alg (tt , tt , tt , tt , tt , tt))
block-nc (kobs ds F S)    _ = tt , comp-nc ds (obsT F S) (tt , tt)
block-nc (kcopy A)        _ = copy-nc A
block-nc (kfree A)        _ = free-nc A
block-nc (ktr1 _ _ _)     ()
block-nc (ktrω _ _ _)     ()
block-nc (ktro _ _ _)     ()
block-nc (ktrc _ _)       ()
block-nc (ktrf _ _)       ()

-- ★ D498: a term's lent entries (each a body's key)

-- ★ every key of a program's universe names a block
