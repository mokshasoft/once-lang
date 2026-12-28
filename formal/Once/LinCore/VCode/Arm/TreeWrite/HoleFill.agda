-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.HoleFill — plan 0.159, the other tree walks, prune B P3c: the holes a node pushes
-- (`HoleWaits.HW.Wait.pushH`, the lent copy's and the owned prune's), read against its waiting children: each a child
-- field of the node (`holes-pushH`), apart (`uniq-pushH`), holding the walked child (`hc-pushH`); and back: the node's
-- child fields the children's answer words once each pushed hole is filled and the nil children's fields kept (`upd`,
-- any answer word `wd` that is the tree's at a nil: the copy's the copy's word, the prune's a kept node's own or null);
-- the pushed children the ones `pushK` pushes (`fst-pushH`). Lifted from `CopyHoles` at the prune, its second instance.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
import Data.Bool.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.AllPairs
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
import Data.Empty

module Once.LinCore.VCode.Arm.TreeWrite.HoleFill (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits

-- (a cell's offsets apart)
off-inj : ∀ {U : Univ} {ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U} wC a b
        → Lowering.cellOff U ncty wC a ≡ Lowering.cellOff U ncty wC b → a ≡ b
off-inj wC a b q = by (suc a ≡ᵇ wC) (suc b ≡ᵇ wC) refl refl q
  where
    by : ∀ u v → (suc a ≡ᵇ wC) ≡ u → (suc b ≡ᵇ wC) ≡ v → (if u then 0 else suc a) ≡ (if v then 0 else suc b) → a ≡ b
    by true  true  ea eb _ = Data.Nat.Properties.suc-injective
                               (trans (Data.Nat.Properties.≡ᵇ⇒≡ (suc a) wC (subst Data.Bool.Base.T (sym ea) _))
                                      (sym (Data.Nat.Properties.≡ᵇ⇒≡ (suc b) wC (subst Data.Bool.Base.T (sym eb) _))))
    by true  false ea eb ()
    by false true  ea eb ()
    by false false ea eb e = Data.Nat.Properties.suc-injective e

module HF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; pushK; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; Pend)
  open Lowering U ncty using (cellOff)

  holes : List Pend → List HeapLocation
  holes = map proj₂

  -- the hole holds the word `wd` gives its tree
  HCw : (MV T × ℕ → W) → Heap → Pend → Set
  HCw wd h pd = h (proj₂ pd) ≡ just (wd (proj₁ pd))

  -- ★ the node's child fields `qs` holding the words `wd` gives its children `ks`
  data KidsW (hp : Heap) (ci : Id) (wC : ℕ) (wd : MV T × ℕ → W) : List ℕ → List (MV T × ℕ) → Set where
    kw[] : KidsW hp ci wC wd [] []
    kw∷  : ∀ {q qs kv ks} → hp (cellLoc ci (cellOff wC q)) ≡ just (wd kv) → KidsW hp ci wC wd qs ks → KidsW hp ci wC wd (q ∷ qs) (kv ∷ ks)

  -- (at the tree's word at `φ`: `KidsAt`)
  kw-at : ∀ {hp ci wC} φ {qs ks} → KidsW hp ci wC (λ kv → treeW φ (proj₁ kv)) qs ks → KidsAt hp ci φ wC qs ks
  kw-at φ kw[]      = ka[]
  kw-at φ (kw∷ e K) = ka∷ e (kw-at φ K)

  module H (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x m u t wC : ℕ) (K : VCode ℕ) (ld : ℕ → VCode ℕ → VCode ℕ) (c : Id) where
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW.Wait fmt ans bw {FS} U ncty wordOf ldConst fr P {G} frm bl st x m u t wC K ld using (pushH)

    -- a hole none of the node's fields `qs`
    NotAt : List ℕ → Pend → Set
    NotAt qs pd = ∀ {q} → q ∈ qs → ¬ proj₂ pd ≡ cellLoc c (cellOff wC q)

    private
      loc≢ : ∀ {a b} → ¬ a ≡ b → ¬ cellLoc c (cellOff wC a) ≡ cellLoc c (cellOff wC b)
      loc≢ {a} {b} ne e = ne (off-inj {U} {ncty} wC a b (cong HeapLocation.heap-offset e))

      notin : ∀ {q : ℕ} {qs} → Unique (q ∷ qs) → ¬ q ∈ qs
      notin (px Data.List.Relation.Unary.AllPairs.∷ _) mm = Data.List.Relation.Unary.All.lookup px mm refl

      utl : ∀ {q : ℕ} {qs} → Unique (q ∷ qs) → Unique qs
      utl (_ Data.List.Relation.Unary.AllPairs.∷ un) = un

      ne-of : ∀ {q q′ : ℕ} {qs} → Unique (q ∷ qs) → q′ ∈ qs → ¬ q ≡ q′
      ne-of un mm e = notin un (subst (_∈ _) (sym e) mm)

      na-tl : ∀ {q qs} pend → All (NotAt (q ∷ qs)) pend → All (NotAt qs) pend
      na-tl pend na = Data.List.Relation.Unary.All.map (λ f {q′} qm → f (there qm)) na

      -- (a field not among the earlier holes)
      off-old : ∀ {q qs} ps → All (NotAt (q ∷ qs)) ps → ¬ cellLoc c (cellOff wC q) ∈ holes ps
      off-old (pd ∷ ps) (f ∷ fs′) (here e)  = f (here refl) (sym e)
      off-old (pd ∷ ps) (f ∷ fs′) (there y) = off-old ps fs′ y

    -- ★ each pushed hole a field of the node, or one pushed before
    holes-pushH : ∀ qs ks pend {l} → l ∈ holes (pushH c qs ks pend) → (Σ ℕ λ q → q ∈ qs × (l ≡ cellLoc c (cellOff wC q))) ⊎ (l ∈ holes pend)
    holes-pushH []       ks                             pend mm = inj₂ mm
    holes-pushH (q ∷ qs) []                             pend mm = inj₂ mm
    holes-pushH (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)    pend mm = by (holes-pushH qs ks pend mm)
      where
        by : _ → _
        by (inj₁ (q′ , qm , e)) = inj₁ (q′ , there qm , e)
        by (inj₂ y)             = inj₂ y
    holes-pushH (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks)   pend mm = by (holes-pushH qs ks _ mm)
      where
        by : _ → _
        by (inj₁ (q′ , qm , e)) = inj₁ (q′ , there qm , e)
        by (inj₂ (here e))      = inj₁ (q , here refl , e)
        by (inj₂ (there y))     = inj₂ y

    -- ★ the pushed holes apart
    uniq-pushH : ∀ qs ks pend → Unique qs → All (NotAt qs) pend → Unique (holes pend) → Unique (holes (pushH c qs ks pend))
    uniq-pushH []       ks                           pend un na up = up
    uniq-pushH (q ∷ qs) []                           pend un na up = up
    uniq-pushH (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)  pend un na up = uniq-pushH qs ks pend (utl un) (na-tl pend na) up
    uniq-pushH (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks) pend un na up =
      uniq-pushH qs ks _ (utl un)
        ((λ {q′} qm e → loc≢ (ne-of un qm) e) ∷ na-tl pend na)
        (Data.List.Relation.Unary.All.tabulate (λ {l} lm e → off-old pend na (subst (_∈ holes pend) (sym e) lm)) Data.List.Relation.Unary.AllPairs.∷ up)

    -- ★ the pushed holes hold the walked children
    hc-pushH : ∀ θ {h : Heap} qs ks pend → KidsAt h c θ wC qs ks → All (HCw (λ kv → treeW θ (proj₁ kv)) h) pend
             → All (HCw (λ kv → treeW θ (proj₁ kv)) h) (pushH c qs ks pend)
    hc-pushH θ []       []                          pend ka[]       a = a
    hc-pushH θ (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)  pend (ka∷ e K) a = hc-pushH θ qs ks pend K a
    hc-pushH θ (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks) pend (ka∷ e K) a = hc-pushH θ qs ks _ K (e ∷ a)

    -- ★★ back: the node's fields the children's answer words, each pushed hole filled, the others kept (a nil's word the
    -- tree's)
    upd : ∀ θ (wd : MV T × ℕ → W) → (∀ j o n → wd (mmu j (minl o) , n) ≡ treeW θ (mmu j (minl o))) → ∀ {h₁ h₃ : Heap} qs ks pend
        → Unique qs → All (NotAt qs) pend → KidsAt h₁ c θ wC qs ks
        → (∀ {q} → q ∈ qs → ¬ cellLoc c (cellOff wC q) ∈ holes (pushH c qs ks pend) → h₃ (cellLoc c (cellOff wC q)) ≡ h₁ (cellLoc c (cellOff wC q)))
        → All (HCw wd h₃) (pushH c qs ks pend) → KidsW h₃ c wC wd qs ks × All (HCw wd h₃) pend
    upd θ wd wn []       []                          pend un na ka[]       kp a = kw[] , a
    upd θ wd wn (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)  pend un na (ka∷ e K) kp a =
      let (K′ , a′) = upd θ wd wn qs ks pend (utl un) (na-tl pend na) K (λ qm nm → kp (there qm) nm) a
      in kw∷ (trans (kp (here refl) not-hole) (trans e (cong just (sym (wn j o n))))) K′ , a′
      where
        not-hole : ¬ cellLoc c (cellOff wC q) ∈ holes (pushH c qs ks pend)
        not-hole lm = by (holes-pushH qs ks pend lm)
          where
            by : _ → Data.Empty.⊥
            by (inj₁ (q′ , qm , e′)) = loc≢ (ne-of un qm) e′
            by (inj₂ y)              = off-old pend na y
    upd θ wd wn (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks) pend un na (ka∷ e K) kp a =
      let (K′ , a′) = upd θ wd wn qs ks _ (utl un) ((λ {q′} qm e′ → loc≢ (ne-of un qm) e′) ∷ na-tl pend na) K (λ qm nm → kp (there qm) nm) a
      in kw∷ (Data.List.Relation.Unary.All.head a′) K′ , Data.List.Relation.Unary.All.tail a′

    -- ★ the pushed children: `pushK`'s
    fst-pushH : ∀ qs ks pend → length qs ≡ length ks → map proj₁ (pushH c qs ks pend) ≡ pushK ks (map proj₁ pend)
    fst-pushH []       []                          pend l = refl
    fst-pushH (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)  pend l = fst-pushH qs ks pend (Data.Nat.Properties.suc-injective l)
    fst-pushH (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks) pend l = fst-pushH qs ks _ (Data.Nat.Properties.suc-injective l)
