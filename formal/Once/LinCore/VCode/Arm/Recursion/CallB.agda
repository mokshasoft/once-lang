-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.CallB — plan 0.159 arm 2 B (L1, R4a lent): ★★ THE LENT TREE RECURSION'S CALL, ON
-- THE MACHINE. `Sim.Step.LentOpCall.lent-call`'s form over `Arm.Recursion.Call.rec-call`'s: at a related call of a lent
-- fold the recursion takes, the machine runs the fold's function to the caller's next point, related there with the
-- core's lent run's value (`CoreRun.runB-at`) at the result's name (`AtCall.after`).
--
-- The function's run is `FnRunB`: entered with the lent slot's words — the tree's word, then the environment's (the lent
-- function's parameters `wsz E ∷ upTo (wsz E)`) — it returns the run's value's word, NOTHING FREED (`Freed m₀ m′ []`),
-- every word kept (`offE[]`, `offS[]`, `offR[]`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.All
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (true; false)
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

module Once.LinCore.VCode.Arm.Recursion.CallB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_; _⊗t_; shapeF; lentOn; borrows)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; mone; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rec-runB; runB-at; atB)
open import Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Trace.Residue

module RCB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; fk)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-frm)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (vw-pair⁻)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (AtCall; module AtCall; at-call; ow-int)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; vbase)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (offE[]; offS[]; offR[])
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ THE LENT FOLD FUNCTION'S RUN at the name `g`: called with the tree's word and the environment's, it returns R3's lent
  -- run's value's word, nothing freed
  -- (the other tree walks W6) at any lent run of the fold in the core (`run`): the recursion's (`FnRunB`, below), a walk's
  FnRunBAt : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (fG : Flat G) (pa : SrcPath) {p : lentOn ≡ true}
               (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int))
           → (∀ e v n → RecOutW ds′ pa (borrows p) alg (mpair v e) mone n) → CanonicalName → Set
  FnRunBAt ds′ {G} {E} fG pa {p} alg run g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c xw wsE (θ : Id → ℕ) (e : MV E) (v : MV (μt (Kone ⊕f G))) n
    → Worded v
    → gets e₀ as ≡ just (xw ∷ wsE)
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) e wsE
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c (wordOf {int} (er (RecOutW.w (run e v n))))) m′ st₀
         × Freed m₀ m′ []
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  FnRunB : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (fG : Flat G) (pa : SrcPath) {p : lentOn ≡ true}
             (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int))
         → RecInv ds′ (Kone ⊕f G) alg → CanonicalName → Set
  FnRunB ds′ fG pa {p} alg I g = FnRunBAt ds′ fG pa {p} alg (rec-runB ds′ pa {p} alg I) g

  private
    one-word : ∀ {ws : List W} → Data.List.length ws ≡ 1 → Σ W λ xw → ws ≡ xw ∷ []
    one-word {xw ∷ []} e = xw , refl

    len0 : ∀ {ws : List W} → Data.List.length ws ≡ 0 → ws ≡ []
    len0 {[]} _ = refl

    -- an `Int`'s words, at any read
    vb : (w : MV (Bt int)) → ∀ {R} → VV R w (wordOf {int} (er w) ∷ [])
    vb (mbase x) = vbase

  -- ★★ THE LENT CALL, at any lent run (the other tree walks W6): from the related call point to the related next point,
  -- the run's value bound (the recursion's: `rec-callB`, below)
  rec-callBAt : ∀ {Γ′} {ds′ : Defs Γ′} {G E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                  {k : Codeᴵ ((μt (Kone ⊕f G) ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots ((μt (Kone ⊕f G) ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ}
              → (fG : Flat G) (run : ∀ e v n → RecOutW ds′ pa (borrows p) alg (mpair v e) mone n)
              → (∀ (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
                   → FnRunBAt ds′ fG pa {p} alg run (nameOf (idx q)))
              → (V : VRelated (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ k) r (es ∥ a ∷ˢ os) n σ)
              → Worded (see es)
              → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                 × Σ (VRelated k r (es ∥ RecOutW.w (atB run (see es) a n) ∷ˢ os) n″ σ′) (λ W′ → VRelated.v-θ W′ ≡ VRelated.v-θ V)
                 × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                 × FrameKeep σ σ′
                 × Tr N σ
  rec-callBAt {ds′ = ds′} {G = G} {E = E} {pa = pa} {p = p} {alg = alg} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n} {σ = σ}
              fG run fn V wd n″ = go (see es) refl a (proj₁ (proj₂ argV)) wd
    where
      θ = VRelated.v-θ V
      AC = at-call ow-int refl refl V
      open AtCall AC using (g; κ∈; g-at; aE; aV; cK; at-code; argE; argV; after; after-θ)
      cc = AtCall.c AC
      -- nothing freed: every mark kept
      KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
            → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
      KFREE m′ FD x le = trans (cong (λ al → AllocState.freed al x) (Freed.f-al FD)) (Freed.f-M-miss FD x Data.List.Relation.Unary.All.[])
      σ′ : W → Mem → VState
      σ′ w m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc w) m′ (VState.stack σ)

      Goal : MV (μt (Kone ⊕f G) ⊗t E) → MV One → Set
      Goal u a′ = Σ ℕ λ N → Σ VState λ σ₁ → stepsS Pv N σ ≡ σ₁
               × Σ (VRelated k r (es ∥ RecOutW.w (atB run u a′ n) ∷ˢ os) n″ σ₁) (λ W′ → VRelated.v-θ W′ ≡ θ)
               × LocState.ev-log (Mem.loc (VState.vmem σ₁)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
               × FrameKeep σ σ₁
               × Tr N σ

      go : ∀ u → see es ≡ u → ∀ a′ → gets (VState.env σ) aV ≡ just (proj₁ argV) → Worded u → Goal u a′
      go (mpair v e) eu mone gV (wv , _) =
        case CR of λ where
          (N , m′ , RUN , FD , T) → N , σ′ (wordOf {int} (er w)) m′
                            , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code) RUN
                            , (REL m′ FD , REL-θ m′ FD) , Freed.f-log FD
                            , fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong savedOf (Freed.f-al FD)) refl refl (cong AllocState.next-heap-ref (Freed.f-al FD)) (KFREE m′ FD)
                            , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
        where
          w = RecOutW.w (run e v n)
          -- the lent slot's words: the tree's one word, then the environment's
          PW = vw-pair⁻ (subst (λ u′ → VV _ u′ (proj₁ argE)) eu (proj₂ (proj₂ argE)))
          XW = one-word (vv-len (proj₁ (proj₂ (proj₂ (proj₂ PW)))))
          xw = proj₁ XW
          wsE = proj₁ (proj₂ PW)
          vvV : VV (θ , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) v (xw ∷ [])
          vvV = subst (VV _ v) (proj₂ XW) (proj₁ (proj₂ (proj₂ (proj₂ PW))))
          vvE : VV (θ , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) e wsE
          vvE = proj₂ (proj₂ (proj₂ (proj₂ PW)))
          gA : gets (VState.env σ) (aE ++ aV) ≡ just (xw ∷ wsE)
          gA = trans (gets-++⁺ (VState.env σ) aE aV
                        (trans (proj₁ (proj₂ argE)) (cong just (trans (proj₁ (proj₂ (proj₂ PW))) (cong (_++ wsE) (proj₂ XW)))))
                        gV)
                     (cong just (trans (cong ((xw ∷ wsE) ++_) (len0 (vv-len (proj₂ (proj₂ argV))))) (++-identityʳ (xw ∷ wsE))))
          CR = subst (λ q → FnRunBAt ds′ fG pa {p} alg run q) (sym g-at) (fn κ∈)
                 (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
                 xw wsE θ e v n wv gA vvV vvE (VRelated.v-run V)
          REL : ∀ m′ → Freed (VState.vmem σ) m′ [] → VRelated k r (es ∥ w ∷ˢ os) n″ (σ′ (wordOf {int} (er w)) m′)
          REL m′ FD = after w (wordOf {int} (er w)) (vb w) m′ n″ (freed-frm FD) (offE[] es) (offS[] os) (offR[] r) (Freed.f-hlt FD)
          REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ []) → VRelated.v-θ (REL m′ FD) ≡ θ
          REL-θ m′ FD = after-θ w (wordOf {int} (er w)) (vb w) m′ n″ (freed-frm FD) (offE[] es) (offS[] os) (offR[] r) (Freed.f-hlt FD)

  -- ★★ THE LENT CALL: from the related call point to the related next point, R3's lent run's value bound
  rec-callB : ∀ {Γ′} {ds′ : Defs Γ′} {G E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                {k : Codeᴵ ((μt (Kone ⊕f G) ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots ((μt (Kone ⊕f G) ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ}
            → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
            → (∀ (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
                 → FnRunB ds′ fG pa {p} alg I (nameOf (idx q)))
            → (V : VRelated (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ k) r (es ∥ a ∷ˢ os) n σ)
            → Worded (see es)
            → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
               × Σ (VRelated k r (es ∥ RecOutW.w (runB-at ds′ pa {p} alg I (see es) a n) ∷ˢ os) n″ σ′) (λ W′ → VRelated.v-θ W′ ≡ VRelated.v-θ V)
               × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
               × FrameKeep σ σ′
               × Tr N σ
  rec-callB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} fG I = rec-callBAt fG (rec-runB ds′ pa {p} alg I)
