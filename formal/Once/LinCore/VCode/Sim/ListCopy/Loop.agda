-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.ListCopy.Loop (was `VCopyLoop`, T4b) — plan 0.159 R2b (D740): ★ THE COPY LOOP, ITS
-- WHOLE RUN. From the loop's head over an old list's tail (`s` its word,
-- `pv` the last new cell, its link still the old word), the run reaches
-- the exit `X` with the first new cell's word in `x`, and the copy
-- (`Core.Values.copy`, post-order: the tail's ids first, the head's last) is
-- related at the end: its cells the fresh blocks the rounds allocated, in
-- order (the head's first), each holding the old cell's words with the
-- link set to the next copy's word. The placement grows only at the copy's
-- new ids, one-to-one on what the copy's trace leaves held; the heap moves
-- only at the new blocks and the last new cell's link; the allocator is
-- the start one bumped once per cell.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; <⇒≤; <⇒≢; n<1+n; n≤1+n; <-≤-trans; m≤n⊔m; m≤m⊔n; +-suc; m≤n+m)
import Data.Nat.Properties
open import Data.Bool.Base using (false)
open import Data.List.Base using (List; []; _∷_; length; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; SV-Tag)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Sim.ListCopy.Loop
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (LF; Kone; _⊕f_; LF∙)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mone; copy; Id; serial; szμ; _≟ᵢ_; wsz; alloc; Ev)
open import Once.LinCore.Events.Semantics fmt ans bw using (play; δ; δ-≢; Heap)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; jmp; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; lay-null; cellW)
open import Once.LinCore.VCode.Sim.ListCopy.Placement fmt ans bw using (InjC; extC; extC-yes; extC-no; extC-inj; extC-inj0; sizeC-self; sizeC-miss)
open import Once.LinCore.VCode.Sim.ListCopy.Layer fmt ans bw using (μF; LG; Spine; snil; scons; PayV; module PayV; module PV; module PW; AllA; play-+; play-snoc)
import Once.LinCore.VCode.Sim.ListCopy.Round
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.StraightCopy

module CL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ))
          {G : LF} (py : PayV G) (pyw : PW.PayW {FS} U wordOf py) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.ListCopy.Round.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (heapOf; nxOf; logOf; haltOf; alA; module R)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-+)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open Once.LinCore.VCode.Trace.StraightCopy.TS fmt bw {FS} ldConst fr P using (tr-run)
  open PayV py using (tl; put; cpv; cpn; cpt)
  open PV py using (nout; trc; mono; allA)

  -- the cell's words: the layer's past its tag
  cw : ℕ
  cw = cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μF G)))

  ----------------------------------------------------------------------
  -- the allocator, bumped once per cell
  ----------------------------------------------------------------------

  alN : ℕ → AllocState {FS} → AllocState {FS}
  alN zero    a = a
  alN (suc k) a = alN k (alA cw a)

  nx-alN : ∀ k a → AllocState.next-heap-ref (alN k a) ≡ k + AllocState.next-heap-ref a
  nx-alN zero    a = refl
  nx-alN (suc k) a = trans (nx-alN k (alA cw a)) (+-suc k (AllocState.next-heap-ref a))

  fr-alN : ∀ k a y → AllocState.freed (alN k a) y ≡ AllocState.freed a y
  fr-alN zero    a y = refl
  fr-alN (suc k) a y = fr-alN k (alA cw a) y

  sz-alN : ∀ k a y → y < AllocState.next-heap-ref a → AllocState.block-size (alN k a) y ≡ AllocState.block-size a y
  sz-alN zero    a y lt = refl
  sz-alN (suc k) a y lt =
    trans (sz-alN k (alA cw a) y (Data.Nat.Properties.m≤n⇒m≤1+n lt))
          (sizeC-miss cw (AllocState.next-heap-ref a) (AllocState.block-size a) y (<⇒≢ lt))

  sl-alN : ∀ k a → AllocState.frame-slots (alN k a) ≡ AllocState.frame-slots a
  sl-alN zero    a = refl
  sl-alN (suc k) a = sl-alN k (alA cw a)

  sv-alN : ∀ k a → savedOf (alN k a) ≡ savedOf a
  sv-alN zero    a = refl
  sv-alN (suc k) a = sv-alN k (alA cw a)

  Ctr : AllocState {FS} → Set
  Ctr al = (1 ≤ AllocState.next-heap-ref al) × (∀ y → AllocState.next-heap-ref al ≤ y → AllocState.freed al y ≡ false)

  ctrA : ∀ a → Ctr a → Ctr (alA cw a)
  ctrA a c = s≤s z≤n , λ y le → proj₂ c y (≤-trans (n≤1+n _) le)

  ctr-alN : ∀ k a → Ctr a → Ctr (alN k a)
  ctr-alN zero    a c = c
  ctr-alN (suc k) a c = ctr-alN k (alA cw a) (ctrA a c)

  ----------------------------------------------------------------------
  -- small facts
  ----------------------------------------------------------------------

  -- words at a cell's offsets from `o` on, where two heaps agree there
  at-up : ∀ (H H′ : HeapLocation → Maybe W) i o ws → (∀ k → o ≤ k → H′ (cellLoc i k) ≡ H (cellLoc i k)) → At H i o ws → At H′ i o ws
  at-up H H′ i o []       eq _        = _
  at-up H H′ i o (w ∷ ws) eq (hw , a) = trans (eq o ≤-refl) hw , at-up H H′ i (suc o) ws (λ k le → eq k (<⇒≤ le)) a

  off-ne : ∀ i k → 1 ≤ k → ¬ cellLoc i k ≡ cellLoc i 0
  off-ne i k le e = <⇒≢ le (sym (cong HeapLocation.heap-offset e))

  ref-ne : ∀ hl {b} → ¬ ref-of {FS} hl ≡ b → ¬ hl ≡ cellLoc (0 , b) 0
  ref-ne hl ne e = ne (cong (ref-of {FS}) e)

  inj-pw : ∀ {θ : Id → ℕ} {h h′ : Heap} → (∀ i → h′ i ≡ h i) → InjC θ h → InjC θ h′
  inj-pw eq inj a b ha hb pa e = inj a b (subst (1 ≤_) (eq a) ha) (subst (1 ≤_) (eq b) hb) pa e

  ser-ne : ∀ {i j : Id} → ¬ serial i ≡ serial j → ¬ i ≡ j
  ser-ne ne e = ne (cong serial e)

  FreshP : (Id → ℕ) → ℕ → Heap → Set
  FreshP θ nx c = ∀ i → 1 ≤ c i → 1 ≤ θ i → θ i < nx

  ----------------------------------------------------------------------
  -- ★ the loop, at its code
  ----------------------------------------------------------------------

  module L (frm : ℕ) (bl : List (VBlock ℕ)) (sk : List Susp)
           (lL lS lE lX : ℕ) (f pv s f′ pv′ s′ c′ f″ x : ℕ) (ys : Nm) (cX : VCode ℕ) where
    open R frm bl sk lL lS lE lX f pv s f′ pv′ s′ c′ f″ x ys cw cX using (atL; atX; rN; module H)
      -- (D744: the run's trace, `Out.tr`, by the loop's own induction: the exit's, a round's then the rest's)

    module M (bL : blockAt bl lL ≡ just (vblock (f ∷ pv ∷ s ∷ []) (R.bodyL frm bl sk lL lS lE lX f pv s f′ pv′ s′ c′ f″ x ys cw cX)))
             (bS : blockAt bl lS ≡ just (vblock (f′ ∷ pv′ ∷ s′ ∷ []) (R.bodyS frm bl sk lL lS lE lX f pv s f′ pv′ s′ c′ f″ x ys cw cX)))
             (bE : blockAt bl lE ≡ just (vblock (f″ ∷ []) (jmp lX (f″ ∷ []))))
             (bX : blockAt bl lX ≡ just (vblock (x ∷ []) cX))
             (d-fpv : ¬ f ≡ pv) (d-fs : ¬ f ≡ s) (d-pvs : ¬ pv ≡ s)
             (d-f′pv′ : ¬ f′ ≡ pv′) (d-f′s′ : ¬ f′ ≡ s′) (d-pv′s′ : ¬ pv′ ≡ s′) (d-c′pv′ : ¬ c′ ≡ pv′) (d-c′f′ : ¬ c′ ≡ f′)
             (s′ys : All (λ y → ¬ s′ ≡ y) ys) (c′ys : All (λ y → ¬ c′ ≡ y) ys)
             (pv′ys : All (λ y → ¬ pv′ ≡ y) ys) (f′ys : All (λ y → ¬ f′ ≡ y) ys)
             (rdY : ∀ e ws → length ws ≡ length ys → Step.gets {FS} {ℕ} Data.Nat._≟_ ldConst (Step.sets {FS} {ℕ} Data.Nat._≟_ ldConst e ys ws) ys ≡ just ws)
             (cL : ℕ) (ge : All (cL ≤_) (f ∷ pv ∷ s ∷ f′ ∷ pv′ ∷ s′ ∷ c′ ∷ f″ ∷ x ∷ [])) (geY : All (cL ≤_) ys)
             (lenY : length ys ≡ wsz (LG G))
             -- the start: the old placement, heap and allocator; the counter; the first new cell's word
             (θ₀ : Id → ℕ) (H₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) (n₀ : ℕ) (wF : W) where
      open H bL bS bE bX d-fpv d-fs d-pvs d-f′pv′ d-f′s′ d-pv′s′ d-c′pv′ d-c′f′ s′ys c′ys pv′ys f′ys rdY cL ge geY
             (subst (_≤ cw) (sym lenY) (m≤n⊔m 1 (wsz (LG G)))) (m≤m⊔n 1 (wsz (LG G)))
        using (endEnv; endL; endL-tr; endEnv-x; endEnv-keep; Round; module Round; round)

      nx₀ : ℕ
      nx₀ = AllocState.next-heap-ref al₀

      sz : ℕ
      sz = szμ (Kone ⊕f G)

      OldH : Mem → Set
      OldH m = ∀ hl → ref-of {FS} hl < nx₀ → heapOf m hl ≡ H₀ hl

      Unh : MV (μF G) → Heap → Set
      Unh t hh = ∀ i → n₀ ≤ serial i → serial i < nout t n₀ → hh i ≡ 0

      -- ★ what a run from the head gives: the exit, the copy related, the machine moved only so
      record Out (t : MV (μF G)) (e : Env) (m : Mem) (θ : Id → ℕ) (hh : Heap) : Set where
        field
          N    : ℕ
          e′   : Env
          m′   : Mem
          run  : stepsS P N (atL e m) ≡ atX e′ m′
          ex   : e′ x ≡ just wF
          keep : ∀ k → k < cL → e′ k ≡ e k
          θ′   : Id → ℕ
          wt′  : W
          vv   : VV (θ′ , heapOf m′ , Mem.alloc m′) (proj₁ (copy t n₀)) (wt′ ∷ [])
          hi   : ∀ hl → nxOf m′ ≤ ref-of {FS} hl → heapOf m′ hl ≡ heapOf m hl
          k    : ℕ
          alk  : Mem.alloc m′ ≡ alN k (Mem.alloc m)
          hal  : haltOf m′ ≡ false
          lg   : logOf m′ ≡ logOf m
          agθ  : ∀ i → (serial i < n₀ ⊎ nout t n₀ ≤ serial i) → θ′ i ≡ θ i
          inj′ : InjC θ′ (play (trc t n₀) hh)
          -- ★ (D744) the run's trace
          tr   : Tr N (atL e m)

      PutF : MV (LG G) → List W → Set
      PutF pl rest = ∀ {rd′} {t′ : MV (μF G)} {wt′} → VV rd′ t′ (wt′ ∷ [])
                   → Σ (List W) λ wp′ → VV rd′ (put pl t′) wp′ × ordW wp′ ≡ wt′ ∷ rest

      -- the next counter at a node: its own allocation's
      nxA : ∀ k (m m′ : Mem) → Mem.alloc m′ ≡ alN k (Mem.alloc m) → nxOf m′ ≡ k + nxOf m
      nxA k m m′ al = trans (cong AllocState.next-heap-ref al) (nx-alN k (Mem.alloc m))

      -- what a run from the head over `t` gives
      QT : MV (μF G) → Set
      QT t = ∀ {ws} → VV (θ₀ , H₀ , al₀) t (ws ∷ []) → ∀ e m p θ hh
        → e f ≡ just wF → e pv ≡ just (cellPtr (0 , p)) → e s ≡ just ws
        → heapOf m (cellLoc (0 , p) 0) ≡ just ws
        → AllocState.freed (Mem.alloc m) p ≡ false → AllocState.block-size (Mem.alloc m) p ≡ cw → p < nxOf m → nx₀ ≤ p
        → Ctr (Mem.alloc m) → OldH m → haltOf m ≡ false
        → InjC θ hh → FreshP θ (nxOf m) hh → Unh t hh
        → Σ (Out t e m θ hh) λ o → heapOf (Out.m′ o) (cellLoc (0 , p) 0) ≡ just (Out.wt′ o)
          × (∀ hl → ref-of {FS} hl < nxOf m → ¬ hl ≡ cellLoc (0 , p) 0 → heapOf (Out.m′ o) hl ≡ heapOf m hl)

      -- what a new cell's rest gives (the cell just filled with an old cons cell's words)
      CT : Id → MV (LG G) → Set
      CT i pl = ∀ {w₀ rest} → VV (θ₀ , H₀ , al₀) (tl pl) (w₀ ∷ []) → PutF pl rest → ∀ e m nx θ hh
           → e f ≡ just wF → e pv ≡ just (cellPtr (0 , nx)) → e s ≡ just w₀
           → At (heapOf m) (0 , nx) 0 (w₀ ∷ rest)
           → AllocState.freed (Mem.alloc m) nx ≡ false → AllocState.block-size (Mem.alloc m) nx ≡ cw → nxOf m ≡ suc nx
           → nx₀ ≤ nx → 1 ≤ nx
           → Ctr (Mem.alloc m) → OldH m → haltOf m ≡ false
           → InjC θ hh → FreshP θ nx hh → Unh (mmu i (minr pl)) hh
           → Σ (Out (mmu i (minr pl)) e m θ hh) λ o → Out.wt′ o ≡ cellPtr (0 , nx)
             × (∀ hl → ref-of {FS} hl < nx → heapOf (Out.m′ o) hl ≡ heapOf m hl)

      q-nil : ∀ {i} → QT (mmu i (minl mone))
      q-cons : ∀ {i pl} → CT i pl → QT (mmu i (minr pl))
      cell : ∀ {i pl} → Spine tl (tl pl) → QT (tl pl) → CT i pl

      -- the end: the null word
      q-nil (vmuC () _ _ _)
      q-nil (vnil z) e m p θ hh ef epv es hp frp szp pnx le ctr old h inj fp unh =
        record { N = 2 ; e′ = endEnv e wF ; m′ = m ; run = endL e m wF ef es h ; ex = endEnv-x e wF ; keep = endEnv-keep e wF
               ; θ′ = extC θ j₀ 0 ; wt′ = SV-Tag 0 ; vv = vnil (extC-yes θ j₀ 0) ; hi = λ _ _ → refl ; k = 0 ; alk = refl
               ; hal = h ; lg = refl ; agθ = AG ; inj′ = extC-inj0 j₀ inj ; tr = endL-tr e m wF ef es h }
        , hp , λ _ _ _ → refl
        where
          j₀ : Id
          j₀ = sz , n₀
          AG : ∀ y → (serial y < n₀ ⊎ suc n₀ ≤ serial y) → extC θ j₀ 0 y ≡ θ y
          AG y (inj₁ lt) = extC-no θ j₀ 0 y (ser-ne (<⇒≢ lt))
          AG y (inj₂ le) = extC-no θ j₀ 0 y (ser-ne (λ e → <⇒≢ le (sym e)))
      -- a cons: a round, then the new cell's rest
      q-cons CT′ (vmuC () _ _ _)
      q-cons {i} {pl} CT′ (vcons {wp = wp} q at lb) e m p θ hh ef epv es hp frp szp pnx le ctr old h inj fp unh =
        o , HP , LO
        where
          WV  = PW.PayW.wv pyw q
          w₀ : W
          w₀  = proj₁ WV
          rest : List W
          rest = proj₁ (proj₂ WV)
          vq  : VV (θ₀ , H₀ , al₀) (tl pl) (w₀ ∷ [])
          vq  = proj₁ (proj₂ (proj₂ WV))
          ord : ordW wp ≡ w₀ ∷ rest
          ord = proj₁ (proj₂ (proj₂ (proj₂ WV)))
          len : length (w₀ ∷ rest) ≡ wsz (LG G)
          len = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ WV))))
          putf : PutF pl rest
          putf = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ WV))))
          b : ℕ
          b   = θ₀ i
          b<  : b < nx₀
          b<  = proj₁ (proj₂ (proj₂ lb))
          atm : At (heapOf m) (0 , b) 0 (w₀ ∷ rest)
          atm = at-up H₀ (heapOf m) (0 , b) 0 (w₀ ∷ rest) (λ k _ → old (cellLoc (0 , b) k) b<) (subst (At H₀ (0 , b) 0) ord at)
          nx : ℕ
          nx  = nxOf m
          RD : Round e m wF p w₀ rest
          RD = round e m wF p b w₀ rest ef epv es atm (trans len (sym lenY)) frp szp pnx (proj₂ ctr nx ≤-refl) h
          m₅ : Mem
          m₅  = Round.m₅ RD
          al₅ : Mem.alloc m₅ ≡ alA cw (Mem.alloc m)
          al₅ = Round.al RD
          p<nx : p < nx
          p<nx = pnx
          old₅ : OldH m₅
          old₅ hl lt = trans (Round.hot RD hl (λ e′ → <⇒≢ (<-≤-trans lt (≤-trans le (<⇒≤ pnx))) e′)
                                              (ref-ne hl (λ e′ → <⇒≢ (<-≤-trans lt le) e′)))
                             (old hl lt)
          CR = CT′ vq putf (Round.e₆ RD) m₅ nx θ hh (Round.ef RD) (Round.epv RD) (Round.es RD) (Round.hnx RD)
                    (trans (cong (λ a → AllocState.freed a nx) al₅) (proj₂ ctr nx ≤-refl))
                    (trans (cong (λ a → AllocState.block-size a nx) al₅) (sizeC-self cw nx (AllocState.block-size (Mem.alloc m))))
                    (cong AllocState.next-heap-ref al₅)
                    (≤-trans le (<⇒≤ pnx)) (proj₁ ctr)
                    (subst Ctr (sym al₅) (ctrA (Mem.alloc m) ctr)) old₅ (Round.hal RD) inj fp unh
          o₂ : Out (mmu i (minr pl)) (Round.e₆ RD) m₅ θ hh
          o₂  = proj₁ CR
          lo₂ : ∀ hl → ref-of {FS} hl < nx → heapOf (Out.m′ o₂) hl ≡ heapOf m₅ hl
          lo₂ = proj₂ (proj₂ CR)
          nx′ : nxOf (Out.m′ o₂) ≡ Out.k o₂ + suc nx
          nx′ = trans (nxA (Out.k o₂) m₅ (Out.m′ o₂) (Out.alk o₂)) (cong (Out.k o₂ +_) (cong AllocState.next-heap-ref al₅))
          past : ∀ hl → nxOf (Out.m′ o₂) ≤ ref-of {FS} hl → suc nx ≤ ref-of {FS} hl
          past hl ge = ≤-trans (≤-trans (m≤n+m (suc nx) (Out.k o₂)) (≤-reflexive (sym nx′))) ge
          o : Out (mmu i (minr pl)) e m θ hh
          o = record
            { N = rN + Out.N o₂ ; e′ = Out.e′ o₂ ; m′ = Out.m′ o₂
            ; run = trans (steps-+ rN (Out.N o₂) (atL e m)) (trans (cong (stepsS P (Out.N o₂)) (Round.run RD)) (Out.run o₂))
            ; ex = Out.ex o₂
            ; keep = λ k kc → trans (Out.keep o₂ k kc) (Round.keep RD k kc)
            ; θ′ = Out.θ′ o₂ ; wt′ = Out.wt′ o₂ ; vv = Out.vv o₂
            ; hi = λ hl ge → trans (Out.hi o₂ hl ge)
                     (Round.hot RD hl (λ e′ → <⇒≢ (past hl ge) (sym e′))
                                      (ref-ne hl (λ e′ → <⇒≢ (<-≤-trans (Data.Nat.Properties.<-trans pnx (n<1+n nx)) (past hl ge)) (sym e′))))
            ; k = suc (Out.k o₂)
            ; alk = trans (Out.alk o₂) (cong (alN (Out.k o₂)) al₅)
            ; hal = Out.hal o₂
            ; lg = trans (Out.lg o₂) (Round.lg RD)
            ; agθ = Out.agθ o₂
            ; inj′ = Out.inj′ o₂
            ; tr = tr-run (Round.tr RD) (Round.run RD) (Out.tr o₂) }
          HP : heapOf (Out.m′ o₂) (cellLoc (0 , p) 0) ≡ just (Out.wt′ o₂)
          HP = trans (lo₂ (cellLoc (0 , p) 0) pnx) (trans (Round.hp RD) (cong just (sym (proj₁ (proj₂ CR)))))
          LO : ∀ hl → ref-of {FS} hl < nxOf m → ¬ hl ≡ cellLoc (0 , p) 0 → heapOf (Out.m′ o₂) hl ≡ heapOf m hl
          LO hl lt ne = trans (lo₂ hl lt) (Round.hot RD hl (<⇒≢ lt) ne)

      -- ★ a new cell's rest: its id placed at its block, the tail's copy, the link set
      cell {i} {pl} sp QI {w₀} {rest} vq putf e m nx θ hh ef epv es atn frn szn nxm le₀ nx1 ctr old h inj fp unh =
        o , refl , LO
        where
          n₁ : ℕ
          n₁ = proj₁ (proj₂ (copy pl n₀))
          j : Id
          j = sz , n₁
          θ₁ : Id → ℕ
          θ₁ = extC θ j nx
          hh₁ : Heap
          hh₁ y = hh y + δ j y
          n₁≡ : n₁ ≡ nout (tl pl) n₀
          n₁≡ = cpn pl n₀
          ge₁ : n₀ ≤ n₁
          ge₁ = subst (n₀ ≤_) (sym n₁≡) (mono sp n₀)
          ij₁ : InjC θ₁ hh₁
          ij₁ = extC-inj {θ} {hh} j nx inj fp
          fpD : ∀ y → Dec (y ≡ j) → 1 ≤ hh₁ y → 1 ≤ θ₁ y → θ₁ y < nxOf m
          fpD y (yes refl) _ _ = subst (_< nxOf m) (sym (extC-yes θ j nx)) (subst (nx <_) (sym nxm) (n<1+n nx))
          fpD y (no ne) hy py =
            subst (_< nxOf m) (sym (extC-no θ j nx y ne))
              (subst (θ y <_) (sym nxm)
                (Data.Nat.Properties.m≤n⇒m≤1+n
                  (fp y (subst (1 ≤_) (trans (cong (hh y +_) (δ-≢ (λ e → ne (sym e)))) (Data.Nat.Properties.+-identityʳ (hh y))) hy)
                        (subst (1 ≤_) (extC-no θ j nx y ne) py))))
          fp₁ : FreshP θ₁ (nxOf m) hh₁
          fp₁ y = fpD y (y ≟ᵢ j)
          unh₁ : Unh (tl pl) hh₁
          unh₁ y le lt =
            trans (cong₂ _+_ (unh y le (Data.Nat.Properties.m≤n⇒m≤1+n (subst (serial y <_) (sym n₁≡) lt)))
                             (δ-≢ (ser-ne (λ e → <⇒≢ (subst (serial y <_) (sym n₁≡) lt) (sym e)))))
                  refl
          QR = QI vq e m nx θ₁ hh₁ ef epv es (proj₁ atn) frn szn (subst (nx <_) (sym nxm) (n<1+n nx)) le₀ ctr old h ij₁ fp₁ unh₁
          o₁ : Out (tl pl) e m θ₁ hh₁
          o₁  = proj₁ QR
          m′ : Mem
          m′  = Out.m′ o₁
          θ′ : Id → ℕ
          θ′  = Out.θ′ o₁
          al′ : AllocState {FS}
          al′ = Mem.alloc m′
          rd′ = (θ′ , heapOf m′ , al′)
          lo₁ : ∀ hl → ref-of {FS} hl < nxOf m → ¬ hl ≡ cellLoc (0 , nx) 0 → heapOf m′ hl ≡ heapOf m hl
          lo₁ = proj₂ (proj₂ QR)
          θ′j : θ′ j ≡ nx
          θ′j = trans (Out.agθ o₁ j (inj₂ (≤-reflexive (sym n₁≡)))) (extC-yes θ j nx)
          PWr = putf (Out.vv o₁)
          wp′ : List W
          wp′ = proj₁ PWr
          qq : VV rd′ (proj₁ (copy pl n₀)) wp′
          qq = subst (λ z → VV rd′ z wp′) (sym (cpv pl n₀)) (proj₁ (proj₂ PWr))
          nx<m : nx < nxOf m
          nx<m = subst (nx <_) (sym nxm) (n<1+n nx)
          atr : At (heapOf m′) (0 , nx) 1 rest
          atr = at-up (heapOf m) (heapOf m′) (0 , nx) 1 rest (λ k le → lo₁ (cellLoc (0 , nx) k) nx<m (off-ne (0 , nx) k le)) (proj₂ atn)
          atq : At (heapOf m′) (0 , θ′ j) 0 (ordW wp′)
          atq = subst (At (heapOf m′) (0 , θ′ j) 0) (sym (proj₂ (proj₂ PWr)))
                  (subst (λ z → At (heapOf m′) (0 , z) 0 (Out.wt′ o₁ ∷ rest)) (sym θ′j) (proj₁ (proj₂ QR) , atr))
          ltq : nx < AllocState.next-heap-ref al′
          ltq = subst (nx <_) (sym (nxA (Out.k o₁) m m′ (Out.alk o₁)))
                  (<-≤-trans nx<m (m≤n+m (nxOf m) (Out.k o₁)))
          lbn : LiveB al′ nx cw
          lbn = trans (cong (λ a → AllocState.freed a nx) (Out.alk o₁)) (trans (fr-alN (Out.k o₁) (Mem.alloc m) nx) frn)
              , trans (cong (λ a → AllocState.block-size a nx) (Out.alk o₁)) (trans (sz-alN (Out.k o₁) (Mem.alloc m) nx nx<m) szn)
              , ltq , nx1
          vvn : VV rd′ (mmu j (minr (proj₁ (copy pl n₀)))) (cellPtr (0 , nx) ∷ [])
          vvn = subst (λ z → VV rd′ (mmu j (minr (proj₁ (copy pl n₀)))) (cellPtr (0 , z) ∷ [])) θ′j
                  (vcons qq atq (subst (λ z → LiveB al′ z cw) (sym θ′j) lbn))
          AG : ∀ y → (serial y < n₀ ⊎ suc n₁ ≤ serial y) → θ′ y ≡ θ y
          AG y (inj₁ lt) = trans (Out.agθ o₁ y (inj₁ lt)) (extC-no θ j nx y (ser-ne (λ e → <⇒≢ (<-≤-trans lt ge₁) e)))
          AG y (inj₂ le) = trans (Out.agθ o₁ y (inj₂ (≤-trans (≤-reflexive (sym n₁≡)) (<⇒≤ le))))
                                 (extC-no θ j nx y (ser-ne (λ e → <⇒≢ le (sym e))))
          tr : List Ev
          tr = proj₂ (proj₂ (copy pl n₀))
          aA : AllA tr
          aA = subst AllA (sym (cpt pl n₀)) (allA sp n₀)
          PL : ∀ y → play (_++_ tr (alloc j ∷ [])) hh y ≡ play (trc (tl pl) n₀) hh₁ y
          PL y = trans (play-snoc tr j hh y)
                   (trans (sym (play-+ tr hh (δ j) aA y)) (cong (λ t → play t hh₁ y) (cpt pl n₀)))
          o : Out (mmu i (minr pl)) e m θ hh
          o = record
            { N = Out.N o₁ ; e′ = Out.e′ o₁ ; m′ = m′ ; run = Out.run o₁ ; ex = Out.ex o₁ ; keep = Out.keep o₁
            ; θ′ = θ′ ; wt′ = cellPtr (0 , nx) ; vv = vvn ; hi = Out.hi o₁ ; k = Out.k o₁ ; alk = Out.alk o₁
            ; hal = Out.hal o₁ ; lg = Out.lg o₁ ; agθ = AG ; inj′ = inj-pw PL (Out.inj′ o₁) ; tr = Out.tr o₁ }
          LO : ∀ hl → ref-of {FS} hl < nx → heapOf m′ hl ≡ heapOf m hl
          LO hl lt = lo₁ hl (Data.Nat.Properties.<-trans lt nx<m) (ref-ne hl (<⇒≢ lt))

      -- ★ the loop: along the old list's spine
      Q : ∀ {t} → Spine tl t → QT t
      Q snil       = q-nil
      Q (scons sp) = q-cons (cell sp (Q sp))

      -- sealed: where they are used, the run's end stays names
      opaque
        cellO : ∀ {i pl} → Spine tl (tl pl) → QT (tl pl) → CT i pl
        cellO = cell

        QO : ∀ {t} → Spine tl t → QT t
        QO = Q
