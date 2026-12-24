-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Call — plan 0.159 arm 2 B (R4a): ★★ THE TREE RECURSION'S CALL, ON THE MACHINE.
-- `Sim.Step.FoldCall.own-call`'s form: at a related call of a fold the recursion takes, its answer one word
-- (`Sim.Step.CallPoint.OneW`), the machine runs the fold's function to the caller's next point, related there with the
-- core's run's value (R3's, `Arm.Recursion.CoreRun.rec-run`) at the result's name (`AtCall.after`).
--
-- The function's run is `FnRun` (R4b's): entered with the environment's words and the tree's word, it returns the
-- run's value's word, the tree's cells freed (`Arm.Recursion.Cells.tids`), every other word kept. Here: the arguments
-- (`at-call`), the cells (`tcells-of`, from the image's invariant and the placement's injectivity), every other value
-- off them (`Sim.TopOperandOwned.off-top`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Integer.Base using (ℤ)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; tabulate)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (false)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.Recursion.Call (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rec-run)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Trace.Residue

module RC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; fk)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; module Cells; serials)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-frm)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (AtCall; module AtCall; at-call; ow-int)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place; vbase)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ (R4b's) THE FOLD FUNCTION'S RUN at the name `g`: called with the environment's words and the tree's word, it returns
  -- R3's run's value's word, the tree's cells freed, every other word kept
  -- (the other tree walks W6) at any run of the fold in the core (`run`): the recursion's (`FnRun`, below), a tree walk's
  FnRunAt : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (fG : Flat G) (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
          → (∀ e v n → RecOut ds′ pa alg e v n) → CanonicalName → Set
  FnRunAt ds′ {G} {E} fG pa alg run g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsE xw (θ : Id → ℕ) (e : MV E) (v : MV (μt (Kone ⊕f G))) n
    → Worded v
    → gets e₀ as ≡ just (wsE ++ xw ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) e wsE
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
    → Cells (TC.wC {FS} U ncty wordOf ldConst fr Pv fG) (Mem.alloc m₀) (map (place θ) (TC.tids {FS} U ncty wordOf ldConst fr Pv fG v))
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c (wordOf {int} (er (RecOut.w (run e v n))))) m′ st₀
         × Freed m₀ m′ (map (place θ) (TC.tids {FS} U ncty wordOf ldConst fr Pv fG v))
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  FnRun : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (fG : Flat G) (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
        → RecInv ds′ (Kone ⊕f G) alg → CanonicalName → Set
  FnRun ds′ fG pa alg I g = FnRunAt ds′ fG pa alg (rec-run ds′ pa alg I) g

  private
    serials-place : ∀ (θ : Id → ℕ) js → serials (map (place θ) js) ≡ map θ js
    serials-place θ []       = refl
    serials-place θ (j ∷ js) = cong (θ j ∷_) (serials-place θ js)

    one-word : ∀ {ws : List W} → Data.List.length ws ≡ 1 → Σ W λ xw → ws ≡ xw ∷ []
    one-word {xw ∷ []} e = xw , refl

    -- an `Int`'s words, at any read
    vb : (w : MV (Bt int)) → ∀ {R} → VV R w (wordOf {int} (er w) ∷ [])
    vb (mbase x) = vbase

  -- ★★ THE CALL, at any run: from the related call point to the related next point, the run's value bound
  -- (the other tree walks W6) at any run of the fold in the core (`run`): the recursion's (`rec-call`, below), a tree walk's
  rec-callAt : ∀ {Γ′} {ds′ : Defs Γ′} {G E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt (Kone ⊕f G))} {os : Stk S} {n σ h}
             → (fG : Flat G) (run : ∀ e v n → RecOut ds′ pa alg e v n)
             → (∀ (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → FnRunAt ds′ fG pa alg run (nameOf (idx p)))
             → (V : VRelated (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h → Worded v
             → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                 × Σ (VRelated k r (es ∥ RecOut.w (run (see es) v n) ∷ˢ os) n″ σ′) (λ W′ → VRelated.v-θ W′ ≡ VRelated.v-θ V)
                 × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                 × FrameKeep σ σ′
                 × Tr N σ
  rec-callAt {ds′ = ds′} {G = G} {pa = pa} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} {σ = σ} {h = h}
             fG run fn V inv inj wv n″ =
    case CR of λ where
      (N , m′ , RUN , FD , T) → N , σ′ m′
                          , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code) RUN
                          , (REL m′ FD , REL-θ m′ FD) , Freed.f-log FD
                          , fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong savedOf (Freed.f-al FD)) refl refl (cong AllocState.next-heap-ref (Freed.f-al FD)) (KFREE m′ FD)
                          , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
    where
      θ = VRelated.v-θ V
      AC = at-call ow-int refl refl V
      open AtCall AC renaming (c to cc)
      open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS)
      open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR)
      open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; tids-cnt; tcells-of)
      OffE′ = λ L → OffE θ L es
      OffS′ = λ L → OffS θ L os
      OffR′ = λ L → OffR θ L r
      RO = run (see es) v n
      w = RecOut.w RO
      -- the arguments: the environment's words, the tree's one word
      wsE = proj₁ argE
      XW = one-word (vv-len (proj₂ (proj₂ argV)))
      xw = proj₁ XW
      vvV : VV (VRelated.v-θ V , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) v (xw ∷ [])
      vvV = subst (VV _ v) (proj₂ XW) (proj₂ (proj₂ argV))
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (wsE ++ xw ∷ [])
      gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE)) (trans (proj₁ (proj₂ argV)) (cong just (proj₂ XW)))
      is = map (place θ) (tids v)
      CL = tcells-of h inj (top-le es v os r inv) (InvH.i-le1 inv) vvV
      CR = subst (λ q → FnRunAt ds′ fG pa alg run q) (sym g-at) (fn κ∈)
             (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
             wsE xw θ (see es) v n wv gA (proj₂ (proj₂ argE)) vvV CL (VRelated.v-run V)
      -- (D729) the frees mark only the cells, all below the counter
      KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
            → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
      KFREE m′ FD x le =
        trans (cong (λ a → AllocState.freed a x) (Freed.f-al FD))
              (Freed.f-M-miss FD x (Data.List.Relation.Unary.All.map
                 (λ lt e → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt le) (sym e)) (Cells.c-below CL)))
      SP = serials-place θ (tids v)
      OFF = off-top θ es v os r inv inj (tids v) (tabulate (tids-cnt v))
      σ′ : Mem → VState
      σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (wordOf {int} (er w))) m′ (VState.stack σ)
      REL : ∀ m′ → Freed (VState.vmem σ) m′ is → VRelated k r (es ∥ w ∷ˢ os) n″ (σ′ m′)
      REL m′ FD = after w (wordOf {int} (er w)) (vb w) m′ n″ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                    (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)
      REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → VRelated.v-θ (REL m′ FD) ≡ θ
      REL-θ m′ FD = after-θ w (wordOf {int} (er w)) (vb w) m′ n″ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                      (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)

  -- ★★ THE CALL: from the related call point to the related next point, R3's run's value bound
  rec-call : ∀ {Γ′} {ds′ : Defs Γ′} {G E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
               {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (E ∷ Es)} {v : MV (μt (Kone ⊕f G))} {os : Stk S} {n σ h}
           → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
           → (∀ (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → FnRun ds′ fG pa alg I (nameOf (idx p)))
           → (V : VRelated (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
           → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h → Worded v
           → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
               × Σ (VRelated k r (es ∥ RecOut.w (rec-run ds′ pa alg I (see es) v n) ∷ˢ os) n″ σ′) (λ W′ → VRelated.v-θ W′ ≡ VRelated.v-θ V)
               × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
               × FrameKeep σ σ′
               × Tr N σ
  rec-call {ds′ = ds′} {pa = pa} {alg = alg} fG I = rec-callAt fG (rec-run ds′ pa alg I)
