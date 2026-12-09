-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.ListCopy.Layer (was `VCopyPay`, T4b) — plan 0.159 R2b (D740): ★ A LIST'S LAYER, AS THE
-- COPY LOOP SEES IT. The two loops `copyPick` picks (`l-list`: the payload
-- a base and the tail; `l-nat`: the payload the tail alone) share one
-- shape: a cons node's payload has a tail, the copy of the payload is the
-- payload with the tail's copy put back, and in the cell's order the tail's
-- word is first (the link), the rest after it. The copy's counter only
-- grows; its trace is allocations only, so playing it on a heap with more
-- held adds through.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue)

module Once.LinCore.VCode.Sim.ListCopy.Layer
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (LF; LTy; μt; Kone; Idf; Kb; _⊕f_; _⊗f_; LF∙)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; copy; Id; Ev; alloc; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (play; step; δ; Heap; play-++)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)

μF : LF → LTy
μF G = μt (Kone ⊕f G)

LG : LF → LTy
LG G = LF∙ G (μF G)

-- a list value's spine, through a payload's tail
data Spine {G : LF} (tl : MV (LG G) → MV (μF G)) : MV (μF G) → Set where
  snil  : ∀ {i} → Spine tl (mmu i (minl mone))
  scons : ∀ {i pl} → Spine tl (tl pl) → Spine tl (mmu i (minr pl))

-- ★ a layer's payload: its tail, the copy putting the tail's copy back
record PayV (G : LF) : Set where
  field
    tl    : MV (LG G) → MV (μF G)
    put   : MV (LG G) → MV (μF G) → MV (LG G)
    cpv   : ∀ pl n → proj₁ (copy pl n) ≡ put pl (proj₁ (copy (tl pl) n))
    cpn   : ∀ pl n → proj₁ (proj₂ (copy pl n)) ≡ proj₁ (proj₂ (copy (tl pl) n))
    cpt   : ∀ pl n → proj₂ (proj₂ (copy pl n)) ≡ proj₂ (proj₂ (copy (tl pl) n))
    spine : ∀ t → Spine tl t

private
  tlL : ∀ {b} → MV (LG (Kb b ⊗f Idf)) → MV (μF (Kb b ⊗f Idf))
  tlL (mpair a t) = t

  putL : ∀ {b} → MV (LG (Kb b ⊗f Idf)) → MV (μF (Kb b ⊗f Idf)) → MV (LG (Kb b ⊗f Idf))
  putL (mpair a t) t′ = mpair a t′

  spL : ∀ {b} (t : MV (μF (Kb b ⊗f Idf))) → Spine tlL t
  spL (mmu i (minl mone))          = snil
  spL (mmu i (minr (mpair a t)))   = scons (spL t)

  cpvL : ∀ {b} (pl : MV (LG (Kb b ⊗f Idf))) n → proj₁ (copy pl n) ≡ putL pl (proj₁ (copy (tlL pl) n))
  cpvL (mpair (mbase x) t) n = refl

  cpnL : ∀ {b} (pl : MV (LG (Kb b ⊗f Idf))) n → proj₁ (proj₂ (copy pl n)) ≡ proj₁ (proj₂ (copy (tlL pl) n))
  cpnL (mpair (mbase x) t) n = refl

  cptL : ∀ {b} (pl : MV (LG (Kb b ⊗f Idf))) n → proj₂ (proj₂ (copy pl n)) ≡ proj₂ (proj₂ (copy (tlL pl) n))
  cptL (mpair (mbase x) t) n = refl

  spN : (t : MV (μF Idf)) → Spine {Idf} (λ p → p) t
  spN (mmu i (minl mone)) = snil
  spN (mmu i (minr t))    = scons (spN t)

pv-list : ∀ {b} → PayV (Kb b ⊗f Idf)
pv-list = record { tl = tlL ; put = putL ; cpv = cpvL ; cpn = cpnL ; cpt = cptL ; spine = spL }

pv-nat : PayV Idf
pv-nat = record { tl = λ p → p ; put = λ _ t′ → t′ ; cpv = λ _ _ → refl ; cpn = λ _ _ → refl ; cpt = λ _ _ → refl ; spine = spN }

------------------------------------------------------------------------
-- the trace: allocations, played through added holdings
------------------------------------------------------------------------

AllA : List Ev → Set
AllA tr = All (λ e → Σ Id λ j → e ≡ alloc j) tr

play-cong : ∀ tr (g g′ : Heap) → AllA tr → (∀ i → g i ≡ g′ i) → ∀ i → play tr g i ≡ play tr g′ i
play-cong []       g g′ []               eq i = eq i
play-cong (e ∷ tr) g g′ ((a , refl) ∷ al) eq i =
  play-cong tr (step (alloc a) g) (step (alloc a) g′) al (λ k → cong (_+ δ a k) (eq k)) i

play-+ : ∀ tr (g d : Heap) → AllA tr → ∀ i → play tr (λ k → g k + d k) i ≡ play tr g i + d i
play-+ []       g d []               i = refl
play-+ (e ∷ tr) g d ((a , refl) ∷ al) i =
  trans (play-cong tr (step (alloc a) (λ k → g k + d k)) (λ k → step (alloc a) g k + d k) al (λ k → sw (g k) (d k) (δ a k)) i)
        (play-+ tr (step (alloc a) g) d al i)
  where
    sw : ∀ x y z → (x + y) + z ≡ (x + z) + y
    sw x y z = trans (Data.Nat.Properties.+-assoc x y z)
                 (trans (cong (x +_) (Data.Nat.Properties.+-comm y z)) (sym (Data.Nat.Properties.+-assoc x z y)))

-- the copy at a cons node, its trace's end: the node's own allocation
play-snoc : ∀ tr j (h : Heap) i → play (tr ++ alloc j ∷ []) h i ≡ play tr h i + δ j i
play-snoc tr j h i = cong (λ g → g i) (play-++ tr (alloc j ∷ []) h)

------------------------------------------------------------------------
-- ★ the copy along a spine: the counter grows, the trace allocates
------------------------------------------------------------------------

module PV {G : LF} (py : PayV G) where
  open PayV py

  nout : MV (μF G) → ℕ → ℕ
  nout t n = proj₁ (proj₂ (copy t n))

  trc : MV (μF G) → ℕ → List Ev
  trc t n = proj₂ (proj₂ (copy t n))

  mono : ∀ {t} → Spine tl t → ∀ n → n ≤ nout t n
  mono snil                n = Data.Nat.Properties.n≤1+n n
  mono (scons {pl = pl} sp) n =
    Data.Nat.Properties.≤-trans (mono sp n)
      (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym (cpn pl n))) (Data.Nat.Properties.n≤1+n _))

  allA : ∀ {t} → Spine tl t → ∀ n → AllA (trc t n)
  allA snil                 n = (_ , refl) ∷ []
  allA (scons {pl = pl} sp) n =
    Data.List.Relation.Unary.All.Properties.++⁺ (subst AllA (sym (cpt pl n)) (allA sp n)) ((_ , refl) ∷ [])

------------------------------------------------------------------------
-- ★ the payload's words: the tail's first in the cell's order
------------------------------------------------------------------------

module PW {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; vpair; vbase; vmuC; vnil; vcons)

  -- a list node's words: one
  one : ∀ {rd F} {t : MV (μt F)} {w} → VV rd t w → Σ W λ wt → w ≡ wt ∷ []
  one (vmuC _ _ _ _) = _ , refl
  one (vnil _)       = _ , refl
  one (vcons _ _ _)  = _ , refl

  record PayW {G : LF} (py : PayV G) : Set where
    field
      wv : ∀ {rd pl wp} → VV rd pl wp
         → Σ W λ wt → Σ (List W) λ rest
           → VV rd (PayV.tl py pl) (wt ∷ []) × ordW wp ≡ wt ∷ rest × length (wt ∷ rest) ≡ wsz (LG G)
             × (∀ {rd′} {t′ : MV (μF G)} {wt′} → VV rd′ t′ (wt′ ∷ []) → Σ (List W) λ wp′ → VV rd′ (PayV.put py pl t′) wp′ × ordW wp′ ≡ wt′ ∷ rest)

  private
    wvL₁ : ∀ {b} {rd} {x : ⟦ b ⟧b} {t : MV (μF (Kb b ⊗f Idf))} {wb} → VV rd t wb → (Σ W λ wt → wb ≡ wt ∷ [])
         → Σ W λ wt → Σ (List W) λ rest
           → VV rd t (wt ∷ []) × ordW (wordOf x ∷ wb) ≡ wt ∷ rest × length (wt ∷ rest) ≡ 2
             × (∀ {rd′} {t′ : MV (μF (Kb b ⊗f Idf))} {wt′} → VV rd′ t′ (wt′ ∷ []) → Σ (List W) λ wp′ → VV rd′ (mpair (mbase x) t′) wp′ × ordW wp′ ≡ wt′ ∷ rest)
    wvL₁ {x = x} q (wt , refl) = wt , wordOf x ∷ [] , q , refl , refl , λ {_} {_} {wt′} q′ → wordOf x ∷ wt′ ∷ [] , vpair vbase q′ , refl

    wvL : ∀ {b} {rd} {pl : MV (LG (Kb b ⊗f Idf))} {wp} → VV rd pl wp
        → Σ W λ wt → Σ (List W) λ rest
          → VV rd (PayV.tl pv-list pl) (wt ∷ []) × ordW wp ≡ wt ∷ rest × length (wt ∷ rest) ≡ wsz (LG (Kb b ⊗f Idf))
            × (∀ {rd′} {t′ : MV (μF (Kb b ⊗f Idf))} {wt′} → VV rd′ t′ (wt′ ∷ []) → Σ (List W) λ wp′ → VV rd′ (PayV.put pv-list pl t′) wp′ × ordW wp′ ≡ wt′ ∷ rest)
    wvL (vpair vbase q) = wvL₁ q (one q)

    wvN₁ : ∀ {rd} {t : MV (μF Idf)} {wb} → VV rd t wb → (Σ W λ wt → wb ≡ wt ∷ [])
         → Σ W λ wt → Σ (List W) λ rest
           → VV rd t (wt ∷ []) × ordW wb ≡ wt ∷ rest × length (wt ∷ rest) ≡ 1
             × (∀ {rd′} {t′ : MV (μF Idf)} {wt′} → VV rd′ t′ (wt′ ∷ []) → Σ (List W) λ wp′ → VV rd′ t′ wp′ × ordW wp′ ≡ wt′ ∷ rest)
    wvN₁ q (wt , refl) = wt , [] , q , refl , refl , λ {_} {_} {wt′} q′ → wt′ ∷ [] , q′ , refl

  pw-list : ∀ {b} → PayW (pv-list {b})
  pw-list = record { wv = wvL }

  pw-nat : PayW pv-nat
  pw-nat = record { wv = λ q → wvN₁ q (one q) }
