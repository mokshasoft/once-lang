-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.WalkSite — plan 0.159 arm 3 (foldl) B: ★★ THE ACCUMULATOR SITE'S CALL, ON THE MACHINE
-- (`Arm.Recursion.Call.rec-call`'s form): at a related site of a list fold with an entry (`Sim.Step.SitePoint.at-site`),
-- the machine runs the entry to the site's end, related there with the core's run's value (`SiteOwed.o-run`'s) at the
-- result's name (`AtSite.after`): what `Sim.Base.AccSite.SiteOwed.o-call` owes.
--
-- The entry's run is `WalkFnRun` (the walk's function, `Arm.Walk.Call.callRun` over the step): called with the view's
-- words, the list's word and the accumulator's, it returns the run's value's word, the list's cells freed, every other
-- word kept. Here: the arguments (`at-site`), the cells (`Arm.Monoid.Segment.cells-of`, from the image's invariant and
-- the placement's injectivity), every other value off them (`Sim.TopOperandOwned.off-top`, at the pair).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length)
open import Data.List.Relation.Unary.All using (All; tabulate)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just; is-just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Sim.Step.WalkSite (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Fn; many; owns; borrows; lentOn; shapeF; _⊗t_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; mone; Id; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.Lower fmt bw using (nameA; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (WalkOut; module WalkOut; site)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (IL; ids)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.SitePoint
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.Base.AccSite
import Once.LinCore.VCode.Trace.Residue

module WS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (accFn₀)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; fk; InK)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; module Cells; serials)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-frm; cells-of; ids-cnt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺)
  open Once.LinCore.VCode.Sim.Step.SitePoint.SS fmt ans bw {FS} ds f ldConst fr wordOf using (AtSite; module AtSite; at-site; sw-one)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (OneW)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place; vbase; vpair)
  open Once.LinCore.VCode.Sim.Base.AccSite.SA fmt ans bw {FS} ds f ldConst fr wordOf Pv using (WalkCallK)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- the list's cell width
  wL : Base → ℕ
  wL b₁ = cellW lay-null (wsz (LF∙ (LIST b₁) (IL b₁)))

  -- ★ THE OWNED WALK'S RUN at the name `g`: called with the view's words, the list's word and the accumulator's, it
  -- returns the core's run's value's word, the list's cells freed, every other word kept
  WalkFnRun : ∀ {Γ′} (ds′ : Defs Γ′) {b₁ b E g} (pa : SrcPath)
                (alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b)))
            → (∀ e v a n → WalkOut ds′ pa owns alg e v a n) → CanonicalName → Set
  WalkFnRun ds′ {b₁} {b} {E} pa alg orun g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsE xw wa (θ : Id → ℕ) (e : MV E) (v : MV (μt (LIST b₁))) (a : MV (Bt b)) n
    → gets e₀ as ≡ just (wsE ++ xw ∷ wa ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) e wsE
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) a (wa ∷ [])
    → Cells (wL b₁) (Mem.alloc m₀) (map (place θ) (ids v))
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c (wordOf {b} (er (WalkOut.w (orun e v a n))))) m′ st₀
         × Freed m₀ m′ (map (place θ) (ids v))
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  private
    serials-place : ∀ (θ : Id → ℕ) js → serials (map (place θ) js) ≡ map θ js
    serials-place θ []       = refl
    serials-place θ (j ∷ js) = cong (θ j ∷_) (serials-place θ js)

    one-word : ∀ {ws : List W} → length ws ≡ 1 → Σ W λ xw → ws ≡ xw ∷ []
    one-word {xw ∷ []} e = xw , refl

    -- a base value's words, at any read
    vb : ∀ {b} (w : MV (Bt b)) → ∀ {R} → VV R w (wordOf {b} (er w) ∷ [])
    vb (mbase x) = vbase

    -- a pair's words, split
    vv-split : ∀ {R A B} {x : MV A} {y : MV B} {ws} → VV R (mpair x y) ws
             → Σ (List W) λ wx → Σ (List W) λ wy → (ws ≡ wx ++ wy) × VV R x wx × VV R y wy
    vv-split (vpair p q) = _ , _ , refl , p , q

  -- ★★ THE OWNED SITE'S CALL: from the related site to the related next point, the core's run's value bound
  walk-call : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E Es S U′ g} {pa : SrcPath}
                {alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b))}
                {c : Codeᴵ (E ∷ Es ∣ Bt b ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E ∷ Es)} {v : MV (μt (LIST b₁))} {a : MV (Bt b)} {os : Stk S} {n σ hh}
            → OneW (Bt b) → (orun : ∀ e v a n → WalkOut ds′ pa owns alg e v a n)
            → (∀ (p : (bsig (just E) (μt (LIST b₁)) (Fn many g (Bt b) (Bt b)) , kfold {at = pa} ds′ (LIST b₁) alg) ∈ allK U)
               → WalkFnRun ds′ pa alg orun (nameA (idx p)))
            → is-just (accFn₀ (kfold {at = pa} ds′ (LIST b₁) alg)) ≡ true
            → (V : VRelated (compᴵ ds′ (site pa owns alg) c) r (es ∥ mpair v a ∷ˢ os) n σ)
            → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → InK (VRelated.v-pt V)
            → WalkCallK V c r es os (WalkOut.w (orun (see es) v a n))
  walk-call {ds′ = ds′} {b₁ = b₁} {b = b} {pa = pa} {alg = alg} {c = k} {r = r} {es = es} {v = v} {a = a} {os = os} {n = n} {σ = σ} {hh = hh}
            ow orun fn ej V inv inj kin n″ =
    case CR of λ where
      (N , m′ , RUN , FD , T) → N , σ′ m′
                          , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code) RUN
                          , (REL m′ FD , REL-θ m′ FD) , Freed.f-log FD
                          , fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong savedOf (Freed.f-al FD)) refl refl (cong AllocState.next-heap-ref (Freed.f-al FD)) (KFREE m′ FD)
                          , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
    where
      θ = VRelated.v-θ V
      AS = at-site (sw-one ow) ej V kin
      open AtSite AS renaming (c to cc)
      open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS)
      open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR)
      OffE′ = λ L → OffE θ L es
      OffS′ = λ L → OffS θ L os
      OffR′ = λ L → OffR θ L r
      w = WalkOut.w (orun (see es) v a n)
      -- the arguments: the view's words, the list's one word, the accumulator's
      wsE = proj₁ argE
      SPL = vv-split (proj₂ (proj₂ argV))
      XW = one-word (vv-len (proj₁ (proj₂ (proj₂ (proj₂ SPL)))))
      AW = one-word (vv-len (proj₂ (proj₂ (proj₂ (proj₂ SPL)))))
      xw = proj₁ XW
      wa = proj₁ AW
      vvV : VV (θ , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) v (xw ∷ [])
      vvV = subst (VV _ v) (proj₂ XW) (proj₁ (proj₂ (proj₂ (proj₂ SPL))))
      vvA : VV (θ , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) a (wa ∷ [])
      vvA = subst (VV _ a) (proj₂ AW) (proj₂ (proj₂ (proj₂ (proj₂ SPL))))
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (wsE ++ xw ∷ wa ∷ [])
      gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE))
             (trans (proj₁ (proj₂ argV)) (cong just (trans (proj₁ (proj₂ (proj₂ SPL))) (cong₂ _++_ (proj₂ XW) (proj₂ AW)))))
      is = map (place θ) (ids v)
      CL = cells-of hh inj (λ i → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (cnt v i) (cnt a i)) (top-le es (mpair v a) os r inv i))
             (InvH.i-le1 inv) vvV
      CR = fn κ∈ (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
             wsE xw wa θ (see es) v a n gA (proj₂ (proj₂ argE)) vvV vvA CL (VRelated.v-run V)
      -- (D730) the frees mark only the cells, all below the counter
      KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
            → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
      KFREE m′ FD x le =
        trans (cong (λ al → AllocState.freed al x) (Freed.f-al FD))
              (Freed.f-M-miss FD x (Data.List.Relation.Unary.All.map
                 (λ lt e → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt le) (sym e)) (Cells.c-below CL)))
      SP = serials-place θ (ids v)
      OFF = off-top θ es (mpair v a) os r inv inj (ids v)
              (tabulate (λ m → Data.Nat.Properties.≤-trans (ids-cnt v m) (Data.Nat.Properties.m≤m+n _ (cnt a _))))
      σ′ : Mem → VState
      σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (wordOf {b} (er w))) m′ (VState.stack σ)
      REL : ∀ m′ → Freed (VState.vmem σ) m′ is → VRelated k r (es ∥ w ∷ˢ os) n″ (σ′ m′)
      REL m′ FD = after w (wordOf {b} (er w)) (vb w) m′ n″ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                    (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)
      REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → VRelated.v-θ (REL m′ FD) ≡ θ
      REL-θ m′ FD = after-θ w (wordOf {b} (er w)) (vb w) m′ n″ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                      (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)

  -- ★ THE LENT WALK'S RUN at the name `g`: called with the list's word, the view's words and the accumulator's, it returns
  -- the core's run's value's word, nothing freed
  WalkFnRunB : ∀ {Γ′} (ds′ : Defs Γ′) {b₁ b E g} (pa : SrcPath) (p : lentOn ≡ true)
                 (alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (shapeF (LIST b₁)) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b)))
             → (∀ e v a n → WalkOut ds′ pa (borrows p) alg e v a n) → CanonicalName → Set
  WalkFnRunB ds′ {b₁} {b} {E} pa p alg orun g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsv wa (θ : Id → ℕ) (ev : MV (μt (LIST b₁) ⊗t E)) (a : MV (Bt b)) n
    → gets e₀ as ≡ just (wsv ++ wa ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) ev wsv
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) a (wa ∷ [])
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c (wordOf {b} (er (WalkOut.w (orun ev mone a n))))) m′ st₀
         × Freed m₀ m′ []
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  -- ★★ THE LENT SITE'S CALL
  walk-callB : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E Es S U′ g} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (shapeF (LIST b₁)) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b))}
                 {c : Codeᴵ ((μt (LIST b₁) ⊗t E) ∷ Es ∣ Bt b ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots ((μt (LIST b₁) ⊗t E) ∷ Es)} {v : MV One} {a : MV (Bt b)} {os : Stk S} {n σ hh}
             → OneW (Bt b) → (orun : ∀ e v a n → WalkOut ds′ pa (borrows p) alg e v a n)
             → (∀ (q : (bsig (just (μt (LIST b₁) ⊗t E)) One (Fn many g (Bt b) (Bt b)) , kbfold {at = pa} ds′ (LIST b₁) p alg) ∈ allK U)
                → WalkFnRunB ds′ pa p alg orun (nameA (idx q)))
             → is-just (accFn₀ (kbfold {at = pa} ds′ (LIST b₁) p alg)) ≡ true
             → (V : VRelated (compᴵ ds′ (site pa (borrows p) alg) c) r (es ∥ mpair v a ∷ˢ os) n σ)
             → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → InK (VRelated.v-pt V)
             → WalkCallK V c r es os (WalkOut.w (orun (see es) v a n))
  walk-callB {b = b} {c = k} {r = r} {es = es} {v = mone} {a = a} {os = os} {n = n} {σ = σ} {hh = hh}
             ow orun fn ej V inv inj kin n″ =
    case CR of λ where
      (N , m′ , RUN , FD , T) → N , σ′ m′
                          , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code) RUN
                          , (REL m′ FD , REL-θ m′ FD) , Freed.f-log FD
                          , fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong savedOf (Freed.f-al FD)) refl refl (cong AllocState.next-heap-ref (Freed.f-al FD))
                               (λ x _ → trans (cong (λ al → AllocState.freed al x) (Freed.f-al FD)) (Freed.f-M-miss FD x Data.List.Relation.Unary.All.[]))
                          , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
    where
      θ = VRelated.v-θ V
      AS = at-site (sw-one ow) ej V kin
      open AtSite AS renaming (c to cc)
      w = WalkOut.w (orun (see es) mone a n)
      -- the arguments: the entry's words (the list's, then the view's), the accumulator's (the operand, after no word)
      SPV = vv-split (proj₂ (proj₂ argV))
      AW = one-word (vv-len (proj₂ (proj₂ (proj₂ (proj₂ SPV)))))
      wa = proj₁ AW
      vvA = subst (VV _ a) (proj₂ AW) (proj₂ (proj₂ (proj₂ (proj₂ SPV))))
      none : ∀ {R ws} → VV R mone ws → ws ≡ []
      none Once.LinCore.VCode.Sim.Words.VRelW.vone = refl
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (proj₁ argE ++ wa ∷ [])
      gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE))
             (trans (proj₁ (proj₂ argV)) (cong just (trans (proj₁ (proj₂ (proj₂ SPV)))
                (cong₂ _++_ (none (proj₁ (proj₂ (proj₂ (proj₂ SPV))))) (proj₂ AW)))))
      CR = fn κ∈ (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
             (proj₁ argE) wa θ (see es) a n gA (proj₂ (proj₂ argE)) vvA (VRelated.v-run V)
      OFF = off-top θ es (mpair mone a) os r inv inj [] Data.List.Relation.Unary.All.[]
      σ′ : Mem → VState
      σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (wordOf {b} (er w))) m′ (VState.stack σ)
      REL : ∀ m′ → Freed (VState.vmem σ) m′ [] → VRelated k r (es ∥ w ∷ˢ os) n″ (σ′ m′)
      REL m′ FD = after w (wordOf {b} (er w)) (vb w) m′ n″ (freed-frm FD) (proj₁ OFF) (proj₁ (proj₂ OFF)) (proj₂ (proj₂ OFF)) (Freed.f-hlt FD)
      REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → VRelated.v-θ (REL m′ FD) ≡ θ
      REL-θ m′ FD = after-θ w (wordOf {b} (er w)) (vb w) m′ n″ (freed-frm FD) (proj₁ OFF) (proj₁ (proj₂ OFF)) (proj₂ (proj₂ OFF)) (Freed.f-hlt FD)
