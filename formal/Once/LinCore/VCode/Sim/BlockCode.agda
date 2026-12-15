-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.BlockCode (was `VHFree`, T4b) — plan 0.159 R2b (D714): ★ COMPILED CODE IS BLOCK
-- CODE (`VCode.Sim.Base.Relation.HFree`: no `halted`, no trampoline cell part). The
-- compiler (`Image.Machine.compᴵ`) and every block builder emit neither; a
-- trampoline key's block (`ktr*`) is the only one with a cell part, and it
-- is no universe block. By structure, clause for clause.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Base using ([]; _∷_)
import Data.Bool
import Data.List.Relation.Unary.Any as Any
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Sim.BlockCode
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (HFree; NotTr)

-- (D724) a definition's key is a body's, never a trampoline
nt-key1 : ∀ {Γ l g X A B} (ds : Defs Γ) (p : Γ ∋[ l ] sg once g X A B) → NotTr (key1 ds p)
nt-key1 (ds ▸ _)      (there p) = nt-key1 ds p
nt-key1 (ds ▸ b1 b γ) here      = tt

nt-keyω : ∀ {Γ l g X A B} (ds : Defs Γ) (p : Γ ∋[ l ] sg many g X A B) → NotTr (keyω ds p)
nt-keyω (ds ▸ _)      (there p) = nt-keyω ds p
nt-keyω (ds ▸ bω b γ) here      = tt

mutual
  hf-comp : ∀ {Γ} (ds : Defs Γ) {E A B} (t : Tm Γ E A B) {Es S T} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
          → HFree k → HFree (compᴵ ds t k)
  hf-comp ds lid h = h
  hf-comp ds (f ∘l g) h = hf-comp ds g (hf-comp ds f h)
  hf-comp ds (f ⊗l g) h = tt , hf-comp ds f (hf-right ds g (isLid? g) (tt , h))
  hf-comp ds (lcase f g) h = hf-case ds f g (swapV f g) h
  hf-comp ds (lcata F owns alg) h = tt , h
  hf-comp ds (lcata F (borrows p) alg) h = tt , h
  hf-comp ds (liter f φ) h = hf-comp ds f tt , h
  hf-comp ds (lapp p) h = tt , nt-key1 ds p , h
  hf-comp ds (lend b) h = tt , hf-comp ds b (tt , h)
  hf-comp ds (blift f) h = tt , hf-comp ds f (tt , h)
  hf-comp ds (bfst f) h = tt , hf-comp ds f (tt , h)
  hf-comp ds (bsnd f) h = tt , hf-comp ds f (tt , h)
  hf-comp ds (bcaseE f g) h = hf-comp ds f (tt , h) , hf-comp ds g (tt , h)
  hf-comp ds (bout f) h = tt , hf-comp ds f (tt , h)
  hf-comp ds bcopy h = tt , h
  hf-comp ds (bapp p) h = tt , nt-keyω ds p , tt , h
  hf-comp ds ρl h = tt , h
  hf-comp ds ρl⁻ h = tt , h
  hf-comp ds lul h = tt , h
  hf-comp ds lul⁻ h = tt , h
  hf-comp ds lassoc h = tt , h
  hf-comp ds lassoc⁻ h = tt , h
  hf-comp ds lswap h = tt , h
  hf-comp ds dup h = tt , tt , tt , tt , tt , tt , tt , tt , h
  hf-comp ds drop h = tt , h
  hf-comp ds linl h = tt , h
  hf-comp ds ldist h = tt , h
  hf-comp ds linr h = tt , h
  hf-comp ds lIn h = tt , h
  hf-comp ds lOutμ h = tt , h
  hf-comp ds (lclo F p) h = tt , h
  hf-comp ds (lconst v) h = tt , h
  hf-comp ds (lop s) h = tt , h
  hf-comp ds lzero h = tt , h
  hf-comp ds (llam b γ) h = tt , h
  hf-comp ds (llamω b γ) h = tt , h
  hf-comp ds lev h = tt , h
  hf-comp ds bev h = tt , h
  hf-comp ds (llamωᶜ b₀ γ) h = tt , h
  hf-comp ds levω h = tt , tt , h
  hf-comp ds lunf h = tt , h
  hf-comp ds lout h = tt , h

  -- (a Bool's swap is one prim, else the two arms)
  hf-case : ∀ {Γ} (ds : Defs Γ) {E A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (v : SwapV f g) {Es S T} {k : Codeᴵ (E ∷ Es ∣ C ∷ S) T}
          → HFree k → HFree (caseᴵ ds f g k v)
  hf-case ds _ _ (sw _ _) h = tt , h
  hf-case ds f g nsw      h = hf-comp ds f h , hf-comp ds g h

  hf-right : ∀ {Γ} (ds : Defs Γ) {E B B′} (g : Tm Γ E B B′) (m : Maybe (IsLid g)) {Es A S T} {k : Codeᴵ (E ∷ Es ∣ A ∷ B′ ∷ S) T}
           → HFree k → HFree (rightᴵ ds g m k)
  hf-right ds g (just is-lid) h = h
  hf-right ds g nothing       h = tt , hf-comp ds g (tt , h)

hf-trav : ∀ {Γ} (ds : Defs Γ) F {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ F A) A) G {Es S T} {k : Codeᴵ (E ∷ Es ∣ LF∙ G A ∷ S) T}
        → HFree k → HFree (travᴵ ds F pa alg G k)
hf-trav ds F alg Idf      h = tt , h
hf-trav ds F alg Kone     h = h
hf-trav ds F alg Kzero    h = h
hf-trav ds F alg (Kb _)   h = h
hf-trav ds F alg (Kμ _)   h = h
hf-trav ds F alg (G ⊕f H) h = hf-trav ds F alg G (tt , h) , hf-trav ds F alg H (tt , h)
hf-trav ds F alg (G ⊗f H) h = tt , hf-trav ds F alg G (tt , hf-trav ds F alg H (tt , tt , h))

hf-travB : ∀ {Γ} (ds : Defs Γ) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.true) (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) G
           {Es S T} (q : (μt F ⊗t E) ∈ Es) {k : Codeᴵ (LF∙ G (μt F) ∷ Es ∣ LF∙ (shapeF G) A ∷ S) T}
         → HFree k → HFree (travBᴵ ds F pa p alg G q k)
hf-travB ds F p alg Idf      q h = tt , tt , tt , tt , h
hf-travB ds F p alg Kone     q h = tt , h
hf-travB ds F p alg Kzero    q h = tt , h
hf-travB ds F p alg (Kb _)   q h = tt , tt , h
hf-travB ds F p alg (Kμ _)   q h = tt , h
hf-travB ds F p alg (G ⊕f H) q h =
  hf-travB ds F p alg G (Any.there q) (tt , tt , h) , hf-travB ds F p alg H (Any.there q) (tt , tt , h)
hf-travB ds F p alg (G ⊗f H) q h =
  tt , hf-travB ds F p alg G (Any.there q) (tt , tt , hf-travB ds F p alg H (Any.there q) (tt , tt , tt , h))

hf-bfold : ∀ {Γ} (ds : Defs Γ) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.true) (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
         → HFree (bfoldᴵ ds F pa p alg)
hf-bfold ds F p alg = tt , tt , hf-travB ds F p alg F _ (tt , hf-comp ds alg (tt , tt , tt , tt , tt , tt))

-- (a layer's copy inlined, `cpyK`: halted-free when what follows is)
hf-cpyK : ∀ A {Es S T} {k : Codeᴵ (A ∷ Es ∣ A ∷ S) T} → HFree k → HFree (cpyK A k)
hf-cpyK One          h = h
hf-cpyK Zero         h = tt , h
hf-cpyK (A ⊗t B)     h = tt , hf-cpyK A (tt , tt , tt , hf-cpyK B (tt , tt , tt , h))
hf-cpyK (A ⊕t B)     h = hf-cpyK A (tt , tt , h) , hf-cpyK B (tt , tt , h)
hf-cpyK (Bt b)       h = tt , h
hf-cpyK (μt F)       h = tt , h
hf-cpyK (Ct l X)     h = tt , h
hf-cpyK (Fn k′ g A B) h = tt , h
hf-cpyK (Nu F)       h = tt , h

hf-copyμ : ∀ F (m : Maybe (LoopL F)) → HFree (copyμ F m)
hf-copyμ F (just l) = tt , tt
hf-copyμ F nothing  = tt , hf-cpyK (LF∙ F (μt F)) (tt , tt , tt)

hf-copy : ∀ A → HFree (copyᴵ A)
hf-copy One          = tt
hf-copy Zero         = tt , tt
hf-copy (A ⊗t B)     = tt , tt , tt , tt , tt , tt , tt , tt , tt , tt
hf-copy (A ⊕t B)     = (tt , tt , tt , tt) , (tt , tt , tt , tt)
hf-copy (Bt b)       = tt , tt
hf-copy (μt F)       = hf-copyμ F (copyPick F)
hf-copy (Ct l X)     = tt , tt , tt , tt , tt
hf-copy (Fn k g A B) = tt , tt
hf-copy (Nu F)       = tt , tt

hf-peel : ∀ {F} G (t : Tail G) {Es S U} {k : Codeᴵ (Es ∣ (One ⊕t μt F) ∷ S) U} → HFree k → HFree (peel G t k)
hf-peel Idf      t-id         h = tt , h
hf-peel Kone     t-one        h = tt , h
hf-peel Kzero    t-zero       h = tt , h
hf-peel (Kb b)   t-b          h = tt , tt , h
hf-peel (Kμ G)   t-μ          h = tt , tt , h
hf-peel (G ⊗f H) (t-pair n t) h = tt , tt , tt , tt , hf-peel H t h
hf-peel (G ⊕f H) (t-sum a b)  h = hf-peel G a h , hf-peel H b h

-- (a layer's free inlined, `frK`)
hf-frK : ∀ A {Es S T} {k : Codeᴵ (Es ∣ One ∷ S) T} → HFree k → HFree (frK A k)
hf-frK One          h = h
hf-frK Zero         h = tt , h
hf-frK (A ⊗t B)     h = tt , hf-frK A (tt , hf-frK B (tt , tt , h))
hf-frK (A ⊕t B)     h = hf-frK A h , hf-frK B h
hf-frK (Bt b)       h = tt , h
hf-frK (μt F)       h = tt , h
hf-frK (Ct l X)     h = tt , h
hf-frK (Fn k′ g A B) h = tt , h
hf-frK (Nu F)       h = tt , h

hf-freeμ : ∀ F (m : Maybe (Tail F)) → HFree (freeμ F m)
hf-freeμ F (just t) = tt , (tt , hf-peel F t tt) , tt , tt
hf-freeμ F nothing  = tt , hf-frK (LF∙ F (μt F)) tt

hf-free : ∀ A → HFree (freeᴵ A)
hf-free One          = tt
hf-free Zero         = tt , tt
hf-free (A ⊗t B)     = tt , tt , tt , tt , tt , tt , tt
hf-free (A ⊕t B)     = (tt , tt) , (tt , tt)
hf-free (Bt b)       = tt , tt
hf-free (μt F)       = hf-freeμ F (tail? F)
hf-free (Ct l X)     = tt , tt , tt
hf-free (Fn k g A B) = tt , tt
hf-free (Nu F)       = tt , tt

-- the list fold's loop
module _ {G : LF} where
  hf-backK : ∀ {Γ} (ds : Defs Γ) {E A} → HFree (backKᴵ {G = G} ds {E} {A})
  hf-backK ds = tt , tt , tt , tt , tt , tt

  hf-downInr : ∀ {E} (l : LoopL (Kone ⊕f G)) → HFree (downInrᴵ {G = G} {E} l)
  hf-downInr l-list = tt , tt , tt , tt , tt , tt , tt , tt , tt , tt , tt , tt
  hf-downInr l-nat  = tt , tt , tt , tt , tt , tt

  hf-backInr : ∀ {Γ} (l : LoopL (Kone ⊕f G)) (ds : Defs Γ) {E A} (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
             → HFree (backInrᴵ l ds alg)
  hf-backInr l-list ds {E} {A} alg = tt , tt , tt , tt , tt , tt , tt , tt , hf-comp ds alg {k = backKᴵ {G = G} ds {E} {A}} (hf-backK ds {E} {A})
  hf-backInr l-nat  ds {E} {A} alg = tt , tt , hf-comp ds alg {k = backKᴵ {G = G} ds {E} {A}} (hf-backK ds {E} {A})

  hf-down : ∀ {E} (l : LoopL (Kone ⊕f G)) → HFree (downᴵ {G = G} {E} l)
  hf-down l = tt , tt , tt , (tt , tt , tt , tt) , hf-downInr l

  hf-back : ∀ {Γ} (l : LoopL (Kone ⊕f G)) (ds : Defs Γ) {E A} (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
          → HFree (backᴵ l ds alg)
  hf-back l ds alg = tt , tt , (tt , tt , tt , tt) , hf-backInr l ds alg

  hf-baseK : ∀ {Γ} (l : LoopL (Kone ⊕f G)) (ds : Defs Γ) {E A} (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
           → HFree (baseKᴵ l ds alg)
  hf-baseK l ds alg = tt , tt , tt , tt , hf-back l ds alg , tt

  hf-base : ∀ {Γ} (l : LoopL (Kone ⊕f G)) (ds : Defs Γ) {E A} (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
          → HFree (baseᴵ l ds alg)
  hf-base l ds alg = tt , tt , hf-comp ds alg (hf-baseK l ds alg)

  hf-loop : ∀ {Γ} (l : LoopL (Kone ⊕f G)) (ds : Defs Γ) {E A} (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
          → HFree (loopᴵ l ds alg)
  hf-loop l ds alg = tt , tt , tt , tt , hf-down l , hf-base l ds alg

hf-fold : ∀ {Γ} (ds : Defs Γ) F {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ F A) A) (m : Maybe (LoopL F)) → HFree (foldᴵ ds F pa alg m)
hf-fold ds F alg nothing         = tt , hf-trav ds F alg F (hf-comp ds alg tt)
hf-fold ds _ alg (just l@l-list) = hf-loop l ds alg
hf-fold ds _ alg (just l@l-nat)  = hf-loop l ds alg

-- ★★ a block is block code
hf-block : ∀ {σ} (κ : Key σ) → NotTr κ → HFree (blockᴵ κ)
hf-block (kbody1 ds b γ)     _ = tt , hf-comp ds b (tt , tt)
hf-block (kbodyω ds b γ)     _ = hf-comp ds b tt
hf-block (kfold ds F alg)    _ = hf-fold ds F alg (foldPick F)
hf-block (kbfold ds F p alg) _ = hf-bfold ds F p alg
hf-block (kobs ds F S)       _ = tt , hf-comp ds (obsT F S) (tt , tt)
hf-block (kcopy A)           _ = hf-copy A
hf-block (kfree A)           _ = hf-free A
hf-block (ktr1 _ _ _)        ()
hf-block (ktrω _ _ _)        ()
hf-block (ktro _ _ _)        ()
hf-block (ktrc _ _)          ()
hf-block (ktrf _ _)          ()

-- ★ main is block code
hf-main : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One) → HFree (compᴵ ds f {[]} {[]} end)
hf-main ds f = hf-comp ds f tt
