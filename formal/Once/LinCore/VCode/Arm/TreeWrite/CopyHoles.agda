-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyHoles — plan 0.159, the other tree walks, map B34: the holes a copy's node
-- pushes (`CopyWaits.CW.Wait.pushH`), read against its waiting children: each a child field of the copy
-- (`holes-pushH`), apart (`uniq-pushH`), holding the walked child where the waits wrote it (`ka-wrQ`, `hc-pushH`); and
-- back: the copy's child fields the children's copies once each pushed hole is filled and the nil children's fields kept
-- (`upd`); the pushed children the ones `pushK` pushes (`fst-pushH`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Bool.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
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
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; module MemOps)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.CopyHoles (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.CopyWaits
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Data.Empty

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

module CH {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc)
  open MemOps {FS} using (writeHeapMem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (wh-hit; wh-miss)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; pushK; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; Pend)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (module Wait)
  open Lowering U ncty using (cellOff)

  holes : List Pend → List HeapLocation
  holes = map proj₂

  module H (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x m t wC : ℕ) (K : VCode ℕ) (sr : ℕ → ℕ) (c : Id) where
    open Wait frm bl st x m t wC K sr using (pushH; wrQ)

    -- the hole holds the tree's word at `θ`
    HC : (Id → ℕ) → Heap → Pend → Set
    HC θ h pd = h (proj₂ pd) ≡ just (treeW θ (proj₁ (proj₁ pd)))

    -- a hole none of the copy's fields `qs`
    NotAt : List ℕ → Pend → Set
    NotAt qs pd = ∀ {q} → q ∈ qs → ¬ proj₂ pd ≡ cellLoc c (cellOff wC q)

    private
      loc≢ : ∀ {a b} → ¬ a ≡ b → ¬ cellLoc c (cellOff wC a) ≡ cellLoc c (cellOff wC b)
      loc≢ {a} {b} ne e = ne (off-inj {U} {ncty} wC a b (cong HeapLocation.heap-offset e))

      notin : ∀ {q : ℕ} {qs} → Unique (q ∷ qs) → ¬ q ∈ qs
      notin (px Data.List.Relation.Unary.AllPairs.∷ _) m = Data.List.Relation.Unary.All.lookup px m refl

      utl : ∀ {q : ℕ} {qs} → Unique (q ∷ qs) → Unique qs
      utl (_ Data.List.Relation.Unary.AllPairs.∷ u) = u

      ne-of : ∀ {q q′ : ℕ} {qs} → Unique (q ∷ qs) → q′ ∈ qs → ¬ q ≡ q′
      ne-of u m e = notin u (subst (_∈ _) (sym e) m)

    -- ★ each pushed hole a field of the copy, or one pushed before
    holes-pushH : ∀ qs ks pend {l} → l ∈ holes (pushH c qs ks pend) → (Σ ℕ λ q → q ∈ qs × (l ≡ cellLoc c (cellOff wC q))) ⊎ (l ∈ holes pend)
    holes-pushH []       ks                             pend m = inj₂ m
    holes-pushH (q ∷ qs) []                             pend m = inj₂ m
    holes-pushH (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)    pend m = by (holes-pushH qs ks pend m)
      where
        by : _ → _
        by (inj₁ (q′ , qm , e)) = inj₁ (q′ , there qm , e)
        by (inj₂ y)             = inj₂ y
    holes-pushH (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks)   pend m = by (holes-pushH qs ks _ m)
      where
        by : _ → _
        by (inj₁ (q′ , qm , e)) = inj₁ (q′ , there qm , e)
        by (inj₂ (here e))      = inj₁ (q , here refl , e)
        by (inj₂ (there y))     = inj₂ y

    -- ★ the pushed holes apart
    uniq-pushH : ∀ qs ks pend → Unique qs → All (NotAt qs) pend → Unique (holes pend) → Unique (holes (pushH c qs ks pend))
    uniq-pushH []       ks                           pend u na up = up
    uniq-pushH (q ∷ qs) []                           pend u na up = up
    uniq-pushH (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)  pend u na up =
      uniq-pushH qs ks pend (utl u) (Data.List.Relation.Unary.All.map (λ f {q′} qm → f (there qm)) na) up
    uniq-pushH (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks) pend u na up =
      uniq-pushH qs ks _ (utl u)
        ((λ {q′} qm e → loc≢ (ne-of u qm) e) ∷ Data.List.Relation.Unary.All.map (λ f {q′} qm → f (there qm)) na)
        (Data.List.Relation.Unary.All.tabulate (λ {l} lm e → hole-new lm (sym e)) Data.List.Relation.Unary.AllPairs.∷ up)
      where
        hole-new : ∀ {l} → l ∈ holes pend → ¬ l ≡ cellLoc c (cellOff wC q)
        hole-new {l} lm e = go pend na lm
          where
            go : ∀ ps → All (NotAt (q ∷ qs)) ps → l ∈ holes ps → Data.Empty.⊥
            go (pd ∷ ps) (f ∷ fs′) (here e′) = f (here refl) (trans (sym e′) e)
            go (pd ∷ ps) (f ∷ fs′) (there y) = go ps fs′ y
    -- (Data.Empty for the above)

    -- the waits' writes miss every other word
    wrQ-missL : ∀ θ qs ks (h : Heap) l → (∀ {q} → q ∈ qs → ¬ cellLoc c (cellOff wC q) ≡ l) → wrQ c θ qs ks h l ≡ h l
    wrQ-missL θ []       ks             h l d = refl
    wrQ-missL θ (q ∷ qs) []             h l d = refl
    wrQ-missL θ (q ∷ qs) ((v , n) ∷ ks) h l d =
      trans (wrQ-missL θ qs ks _ l (λ qm → d (there qm))) (wh-miss h (cellLoc c (cellOff wC q)) (treeW θ v) l (d (here refl)))

    wrQ-missR : ∀ θ qs ks (h : Heap) l → ¬ ref-of {FS} l ≡ serial c → wrQ c θ qs ks h l ≡ h l
    wrQ-missR θ qs ks h l ne = wrQ-missL θ qs ks h l (λ _ e → ne (cong (ref-of {FS}) (sym e)))

    -- ★ the waits' writes: the walked children in the copy's fields
    ka-wrQ : ∀ θ qs ks (h : Heap) → Unique qs → length qs ≡ length ks → KidsAt (wrQ c θ qs ks h) c θ wC qs ks
    ka-wrQ θ []       []             h u l = ka[]
    ka-wrQ θ (q ∷ qs) ((v , n) ∷ ks) h u l =
      ka∷ (trans (wrQ-missL θ qs ks _ (cellLoc c (cellOff wC q)) (λ qm e → loc≢ (ne-of u qm) (sym e))) (wh-hit h (cellLoc c (cellOff wC q)) (treeW θ v)))
          (ka-wrQ θ qs ks _ (utl u) (Data.Nat.Properties.suc-injective l))

    -- ★ the pushed holes hold the walked children
    hc-pushH : ∀ θ {h : Heap} qs ks pend → KidsAt h c θ wC qs ks → All (HC θ h) pend → All (HC θ h) (pushH c qs ks pend)
    hc-pushH θ []       []                          pend ka[]       a = a
    hc-pushH θ (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)  pend (ka∷ e K) a = hc-pushH θ qs ks pend K a
    hc-pushH θ (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks) pend (ka∷ e K) a = hc-pushH θ qs ks _ K (e ∷ a)

    -- ★★ back: the copy's fields the children's copies, each pushed hole filled, the others kept
    upd : ∀ θ φ {h₁ h₃ : Heap} qs ks pend → Unique qs → All (NotAt qs) pend → KidsAt h₁ c θ wC qs ks
        → (∀ {q} → q ∈ qs → ¬ cellLoc c (cellOff wC q) ∈ holes (pushH c qs ks pend) → h₃ (cellLoc c (cellOff wC q)) ≡ h₁ (cellLoc c (cellOff wC q)))
        → All (HC φ h₃) (pushH c qs ks pend) → KidsAt h₃ c φ wC qs ks × All (HC φ h₃) pend
    upd θ φ []       []                          pend u na ka[]       kp a = ka[] , a
    upd θ φ (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)  pend u na (ka∷ e K) kp a =
      let (K′ , a′) = upd θ φ qs ks pend (utl u) (Data.List.Relation.Unary.All.map (λ f {q′} qm → f (there qm)) na) K (λ qm nm → kp (there qm) nm) a
      in ka∷ (trans (kp (here refl) not-hole) e) K′ , a′
      where
        not-hole : ¬ cellLoc c (cellOff wC q) ∈ holes (pushH c qs ks pend)
        not-hole lm = by (holes-pushH qs ks pend lm)
          where
            by : _ → Data.Empty.⊥
            by (inj₁ (q′ , qm , e′)) = loc≢ (ne-of u qm) e′
            by (inj₂ y) = go pend na y
              where
                go : ∀ ps → All (NotAt (q ∷ qs)) ps → cellLoc c (cellOff wC q) ∈ holes ps → Data.Empty.⊥
                go (pd ∷ ps) (f ∷ fs′) (here e″) = f (here refl) (sym e″)
                go (pd ∷ ps) (f ∷ fs′) (there y′) = go ps fs′ y′
    upd θ φ (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks) pend u na (ka∷ e K) kp a =
      let (K′ , a′) = upd θ φ qs ks _ (utl u) ((λ {q′} qm e′ → loc≢ (ne-of u qm) e′) ∷ Data.List.Relation.Unary.All.map (λ f {q′} qm → f (there qm)) na) K (λ qm nm → kp (there qm) nm) a
      in ka∷ (Data.List.Relation.Unary.All.head a′) K′ , Data.List.Relation.Unary.All.tail a′

    -- ★ the pushed children: `pushK`'s
    fst-pushH : ∀ qs ks pend → length qs ≡ length ks → map proj₁ (pushH c qs ks pend) ≡ pushK ks (map proj₁ pend)
    fst-pushH []       []                          pend l = refl
    fst-pushH (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)  pend l = fst-pushH qs ks pend (Data.Nat.Properties.suc-injective l)
    fst-pushH (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks) pend l = fst-pushH qs ks _ (Data.Nat.Properties.suc-injective l)
