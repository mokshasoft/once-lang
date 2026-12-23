-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.ListCall — plan 0.159 arm 5 (list-map) B2(c): ★ A LIST WRITE'S CALL AT ITS LIST ANSWER.
-- `Sim.Step.WalkSiteL`'s form at a plain call (`call κ ⨾ k`, `Sim.Step.CallPointL.AtCallL`), the top the list alone. The
-- function's run at its name (`ListFnRun`) ends as a walk's does (`WalkSiteL.ListEnd`: the answer's word at a placement
-- of its own, moving only the answer's ids, one-to-one on them, each at a block of the old top's or past the old
-- counter; the allocator grown, the heap written at such blocks only). The call's next point is then related at θ′
-- (`AtCallL.afterL`), one-to-one at the end's holds (`Sim.InjAfter`): what `Sim.Base.ListArm.ListOwed.o-call` asks.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (false; true)
import Data.List.Properties
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Sim.Step.ListCall (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; owns; lcata; borrows; lentOn; _⊗t_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; Heap)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Within)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (OwnR; InvH; module InvH; envR≤)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.InjAfter fmt ans bw using (inj-after)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.CallPointL
import Once.LinCore.VCode.Sim.Step.WalkSite
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Trace.Residue

module LC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; module VRelated; T₀; FrameKeep; fkG; FrameOK; Ctr)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-of)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺)
  open Once.LinCore.VCode.Sim.Step.CallPointL.SCL fmt ans bw {FS} ds f ldConst fr wordOf using (AtCallL; module AtCallL; at-callL)
  open Once.LinCore.VCode.Sim.Step.WalkSite.WS fmt ans bw {FS} ds f ldConst fr wordOf Pv using (wL)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd; module ListEnd; OldOrNew; nxt; fresh-rel)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (top-le; module Wi)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; module Frm; Off)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; allR-map)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; module Grow; Agree)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ AN OWNED LIST WRITE'S RUN at the name `g`: called with the view's words and the list's word (its cells the list
  -- layer's), it returns the answer's word, the list's cells rewritten or freed
  ListFnRun : ∀ {Γ′} (ds′ : Defs Γ′) {b₁ E A} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (LIST b₁) A) A)
            → (∀ e v n → RecOutW ds′ pa owns alg e v n) → CanonicalName → Set
  ListFnRun ds′ {b₁} {E} pa alg orun g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsE xw (θ : Id → ℕ) (e : MV E) (v : MV (μt (LIST b₁))) n
    → gets e₀ as ≡ just (wsE ++ xw ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) e wsE
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
    → Cells (wL b₁) (Mem.alloc m₀) (map (place θ) (ids v))
    → (∀ i → cnt (RecOutW.w (orun e v n)) i ≤ 1)
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
         × ListEnd m₀ m′ θ v n (RecOutW.w (orun e v n)) wR
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  private
    rearr : ∀ o c d R → (o + (c + d)) + R ≡ c + ((o + d) + R)
    rearr = solve-∀

    sep′ : ∀ {c x} → c + x ≤ 1 → 1 ≤ x → c ≡ 0
    sep′ {zero}  _ _ = refl
    sep′ {suc c} (s≤s le) p = ⊥-elim (lt0 (Data.Nat.Properties.≤-trans p (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m _ c) le)))
      where
        lt0 : 1 ≤ 0 → ⊥
        lt0 ()

    one-word : ∀ {ws : List W} → Data.List.length ws ≡ 1 → Σ W λ xw → ws ≡ xw ∷ []
    one-word {xw ∷ []} e = xw , refl

    once : ∀ {Es S U′} {es : Slots Es} {A} {w : MV A} {os : Stk S} {r : Ret U′ T₀} {n h}
         → InvH (es ∥ (w ∷ˢ os)) r n h → ∀ i → cnt w i ≤ 1
    once {es = es} {w = w} {os = os} {r = r} inv i = Data.Nat.Properties.≤-trans (top-le es w os r inv i) (InvH.i-le1 inv i)

  -- ★★ THE CALL'S END: from the function's end to the call's next point, related at θ′
  map-call : ∀ {E Es S U′ A F} {κ : Key (bsig (just E) A (μt F))}
               {k : Codeᴵ (E ∷ Es ∣ μt F ∷ S) U′} {r : Ret U′ T₀} {es : Slots (E ∷ Es)} {v : MV A} {os : Stk S}
               {n σ hh} (V : VRelated (call κ ⨾ k) r (es ∥ v ∷ˢ os) n σ) (AC : AtCallL κ k r es v os σ (VRelated.v-θ V))
           → InvH (es ∥ (v ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh
           → ∀ (w : MV (μt F)) n″ {h₀} → InvH (es ∥ (w ∷ˢ os)) r n″ h₀ → ∀ N m′ wR
           → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) (vcall (nameOf (idx (AtCallL.κ∈ AC))) (AtCallL.aE AC ++ AtCallL.aV AC) (AtCallL.c AC ∷ []) ⨾ AtCallL.cK AC) (VState.env σ) (VState.vmem σ) (VState.stack σ))
               ≡ vstate (VState.frame σ) (VState.blocks σ) (AtCallL.cK AC) (set (VState.env σ) (AtCallL.c AC) wR) m′ (VState.stack σ)
           → ListEnd (VState.vmem σ) m′ (VRelated.v-θ V) v n w wR
           → Tr N (vstate (VState.frame σ) (VState.blocks σ) (vcall (nameOf (idx (AtCallL.κ∈ AC))) (AtCallL.aE AC ++ AtCallL.aV AC) (AtCallL.c AC ∷ []) ⨾ AtCallL.cK AC) (VState.env σ) (VState.vmem σ) (VState.stack σ))
           → Σ ℕ λ N′ → Σ VState λ σ′ → stepsS Pv N′ σ ≡ σ′
               × Σ (VRelated k r (es ∥ w ∷ˢ os) n″ σ′) (λ W′ → Inj (VRelated.v-θ W′) h₀)
               × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
               × FrameKeep σ σ′
               × Tr N′ σ
  map-call {k = k} {r = r} {es = es} {v = top} {os = os} {n = n} {σ = σ} {hh = hh} V AC inv inj w n″ {h₀} inv″ N m′ wR RUN LE T =
      N , σ′
    , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code) RUN
    , (REL , subst (λ θx → Inj θx h₀) (sym REL-θ) (inj-after es top w os r inv inj FH inv″ keepθ injW plc))
    , log
    , fkG slots saved refl refl
          (Data.Nat.Properties.≤-trans (Grow.g-next gr) (Data.Nat.Properties.≤-reflexive (sym (Frm.a-next fm)))) kfree′
    , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
    where
      θ = VRelated.v-θ V
      open AtCallL AC
      open ListEnd LE
      nx = nxt (VState.vmem σ)
      FH : Fresh θ nx hh
      FH = fresh-rel V inv
      Oth : Heap
      Oth i = (own es i + held os i) + OwnR r i
      hx : ∀ i → hh i ≡ cnt top i + Oth i
      hx i = trans (InvH.i-exact inv i) (rearr (own es i) (cnt top i) (held os i) (OwnR r i))
      othH : ∀ i → 1 ≤ Oth i → 1 ≤ hh i
      othH i p = subst (1 ≤_) (sym (hx i)) (Data.Nat.Properties.≤-trans p (Data.Nat.Properties.m≤n+m (Oth i) (cnt top i)))
      topH : ∀ i → 1 ≤ cnt top i → 1 ≤ hh i
      topH i p = subst (1 ≤_) (sym (hx i)) (Data.Nat.Properties.≤-trans p (Data.Nat.Properties.m≤m+n (cnt top i) (Oth i)))
      hw : ∀ i → h₀ i ≡ cnt w i + Oth i
      hw i = trans (InvH.i-exact inv″ i) (rearr (own es i) (cnt w i) (held os i) (OwnR r i))
      ag : ∀ i → 1 ≤ Oth i → θ′ i ≡ θ i
      ag i p = keepθ i (sep′ (subst (_≤ 1) (hw i) (InvH.i-le1 inv″ i)) p)
      AGw : ∀ {A} (u : MV A) → Within (cnt u) Oth → Agree θ θ′ u
      AGw u wi i p = ag i (wi i p)
      twice : ∀ i → 1 ≤ cnt top i → 1 ≤ Oth i → ⊥
      twice i p q = Data.Nat.Properties.<-irrefl refl
                      (Data.Nat.Properties.≤-trans (subst (2 ≤_) (sym (hx i)) (Data.Nat.Properties.+-mono-≤ p q)) (InvH.i-le1 inv i))
      offW : ∀ {A} (u : MV A) → Within (cnt u) Oth → Off θ′ u L
      offW u wi i p pos = Data.List.Relation.Unary.All.map no wrt
        where
          oi = wi i p
          θi : θ′ i ≡ θ i
          θi = ag i oi
          no : ∀ {b} → OldOrNew θ top nx b → θ′ i ≡ b → ⊥
          no (inj₁ (k′ , tk , bk)) e =
            twice k′ tk (subst (λ z → 1 ≤ Oth z) (inj i k′ (othH i oi) (topH k′ tk) (subst (1 ≤_) θi pos) (trans (sym θi) (trans e bk))) oi)
          no (inj₂ le) e =
            Data.Nat.Properties.<-irrefl refl
              (Data.Nat.Properties.<-≤-trans (FH i (othH i oi) (subst (1 ≤_) θi pos)) (subst (nx ≤_) (sym (trans (sym θi) e)) le))
      WE = Wi.withinE Oth es (InvH.i-sees inv)
             (λ i → Data.Nat.Properties.+-mono-≤ (Data.Nat.Properties.m≤m+n (own es i) (held os i)) (envR≤ r i))
      WS = Wi.withinS Oth os (λ i → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (held os i) (own es i))
                                      (Data.Nat.Properties.m≤m+n (own es i + held os i) (OwnR r i)))
      WR = Wi.withinR Oth r (InvH.i-seesR inv) (λ i → Data.Nat.Properties.m≤n+m (OwnR r i) (own es i + held os i))
      σ′ : VState
      σ′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) c wR) m′ (VState.stack σ)
      REL : VRelated k r (es ∥ w ∷ˢ os) n″ σ′
      REL = afterL θ′ gr (allE-map AGw es WE) (allS-map AGw os WS) (allR-map AGw r WR) w wR m′ n″ vv fm
              (allE-map offW es WE) (allS-map offW os WS) (allR-map offW r WR) hlt
      REL-θ : VRelated.v-θ REL ≡ θ′
      REL-θ = afterL-θ θ′ gr (allE-map AGw es WE) (allS-map AGw os WS) (allR-map AGw r WR) w wR m′ n″ vv fm
                (allE-map offW es WE) (allS-map offW os WS) (allR-map offW r WR) hlt

  -- ★★ THE OWNED LIST WRITE'S CALL: what `ListOwed.o-call` asks, from the function's run at the key's name
  list-callO : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ E A Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (LIST b₁) (μt A)) (μt A)}
                 {k : Codeᴵ (E ∷ Es ∣ μt A ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt (LIST b₁))} {os : Stk S} {n σ hh}
             → (orun : ∀ e v n → RecOutW ds′ pa owns alg e v n)
             → (∀ (p : (bsig (just E) (μt (LIST b₁)) (μt A) , kfold {at = pa} ds′ (LIST b₁) alg) ∈ allK U)
                → ListFnRun ds′ pa alg orun (nameOf (idx p)))
             → (V : VRelated (call (kfold {at = pa} ds′ (LIST b₁) alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh
             → ∀ n″ {h₀} → InvH (es ∥ (RecOutW.w (orun (see es) v n) ∷ˢ os)) r n″ h₀
             → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                × Σ (VRelated k r (es ∥ RecOutW.w (orun (see es) v n) ∷ˢ os) n″ σ′) (λ W′ → Inj (VRelated.v-θ W′) h₀)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N σ
  list-callO {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} {σ = σ} {hh = hh} orun fn V inv inj n″ inv″ =
    case CR of λ where
      (N , m′ , wR , RUN , LE , T) → map-call V AC inv inj (RecOutW.w (orun (see es) v n)) n″ inv″ N m′ wR RUN LE T
    where
      θ = VRelated.v-θ V
      AC = at-callL refl refl V
      open AtCallL AC
      wsE = proj₁ argE
      XW = one-word (vv-len (proj₂ (proj₂ argV)))
      xw = proj₁ XW
      vvV : VV (θ , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) v (xw ∷ [])
      vvV = subst (VV _ v) (proj₂ XW) (proj₂ (proj₂ argV))
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (wsE ++ xw ∷ [])
      gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE)) (trans (proj₁ (proj₂ argV)) (cong just (proj₂ XW)))
      CL = cells-of hh inj (λ i → top-le es v os r inv i) (InvH.i-le1 inv) vvV
      CR = fn κ∈ (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) c
             wsE xw θ (see es) v n gA (proj₂ (proj₂ argE)) vvV CL (once inv″) (VRelated.v-run V)

  -- ★ (plan 0.159 arm 6) A LENT LIST WRITE'S RUN at the name `g`: called with the lent pair's words (the list's word, then
  -- the environment's), the allocator's counter in force, it returns the answer's word, the list only read
  ListFnRunB : ∀ {Γ′} (ds′ : Defs Γ′) {b₁ E A} (pa : SrcPath) (p : lentOn ≡ true)
                 (alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) A) A)
             → (∀ e v n → RecOutW ds′ pa (borrows p) alg e v n) → CanonicalName → Set
  ListFnRunB ds′ {b₁} {E} pa p alg orun g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsv (θ : Id → ℕ) (ev : MV (μt (LIST b₁) ⊗t E)) n
    → gets e₀ as ≡ just wsv
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) ev wsv
    → Ctr (Mem.alloc m₀)
    → (∀ i → cnt (RecOutW.w (orun ev mone n)) i ≤ 1)
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
         × ListEnd m₀ m′ θ mone n (RecOutW.w (orun ev mone n)) wR
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  -- ★★ THE LENT LIST WRITE'S CALL: what `ListOwedW.o-call` asks at a lent key, from the function's run at its name
  list-callB : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ E A Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt A)) (μt A)}
                 {k : Codeᴵ ((μt (LIST b₁) ⊗t E) ∷ Es ∣ μt A ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots ((μt (LIST b₁) ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ hh}
             → (orun : ∀ e v n → RecOutW ds′ pa (borrows p) alg e v n)
             → (∀ (q : (bsig (just (μt (LIST b₁) ⊗t E)) One (μt A) , kbfold {at = pa} ds′ (LIST b₁) p alg) ∈ allK U)
                → ListFnRunB ds′ pa p alg orun (nameOf (idx q)))
             → (V : VRelated (call (kbfold {at = pa} ds′ (LIST b₁) p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → FrameOK σ
             → ∀ n″ {h₀} → InvH (es ∥ (RecOutW.w (orun (see es) v n) ∷ˢ os)) r n″ h₀
             → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                × Σ (VRelated k r (es ∥ RecOutW.w (orun (see es) v n) ∷ˢ os) n″ σ′) (λ W′ → Inj (VRelated.v-θ W′) h₀)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N σ
  list-callB {k = k} {r = r} {es = es} {v = mone} {os = os} {n = n} {σ = σ} {hh = hh} orun fn V inv inj fok n″ inv″ =
    case CR of λ where
      (N , m′ , wR , RUN , LE , T) → map-call V AC inv inj (RecOutW.w (orun (see es) mone n)) n″ inv″ N m′ wR RUN LE T
    where
      θ = VRelated.v-θ V
      AC = at-callL refl refl V
      open AtCallL AC
      none : ∀ {R ws} → VV R mone ws → ws ≡ []
      none Once.LinCore.VCode.Sim.Words.VRelW.vone = refl
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (proj₁ argE)
      gA = trans (gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE)) (trans (proj₁ (proj₂ argV)) (cong just (none (proj₂ (proj₂ argV))))))
                 (cong just (Data.List.Properties.++-identityʳ (proj₁ argE)))
      CR = fn κ∈ (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) c
             (proj₁ argE) θ (see es) n gA (proj₂ (proj₂ argE)) (proj₁ fok) (once inv″) (VRelated.v-run V)
