-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Exchange.NullNil (was `VXchgN`, T4b) — plan 0.159 R2b (D505, D621, D726): ★ THE EXCHANGE
-- OF A NULL-NIL NODE (`StepI.i-xchg`, `muLay F ≡ lay-null`). The lowering
-- (`VCode.Compile.Lower.xchgL lay-null`, D803) is one join over the old node: a null node's
-- layer is the tag 0 and the new node is built as `muIn` builds it; a cons node's layer is
-- loaded, then the new tag decides: 0 frees the cell (the null node), a cons stores the new
-- payload over the old one and keeps the cell (the exchange in place). The image keeps
-- the node's id `i` (`Xchg`: no event); its place moves to the new node's
-- (`ext θ i 0`: no cell, `ext θ i nx`: the counter's block, `θ i`: the cell kept). Every other
-- value of the configuration and of the frames is held off `i` (the image
-- counts `i` once, at the top: `Oth i ≡ 0`), so off the old cell, at its
-- old place, and below the counter.
--
-- 1. the machine runs (a null node's read, a null-nil node's construction),
--    over any continuation: `VCode.Sim.Exchange.Runs`, `VCode.Sim.Exchange.BuildNode`;
-- 2. the values carried across a heap freed, grown, written;
-- 3. the four cases (old nil/cons × new nil/cons); step₀'s case.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.Exchange.NullNil
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; μt; LF∙; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; Xchg; xg)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ-same)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Within)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (module G)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext; ext-yes; ext-no; ext-inj; size-self; size-miss)
open import Once.LinCore.VCode.Sim.Step.NodeInNullNil fmt ans bw using (module SIN)
open import Once.LinCore.VCode.Compile.NullKeys fmt bw using (null-inv)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.CCC.Codegen.ChainFreeOk
import Once.LinCore.VCode.Sim.Exchange.Runs
import Once.LinCore.VCode.Sim.Exchange.BuildNode
import Once.LinCore.VCode.Sim.Exchange.CaseKit
import Once.LinCore.VCode.Sim.Exchange.OldCons

module XN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; joinAt; bjJ; outZ; outNZ; plainAt; plainCode; plainFin; plainOk)
  open Lowering U ncty using (seqI; muIn; muOut; lowC; branchJ)
  open G U ncty using (KG; KGN; lowC-g; muIn-g)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vone; vinl; vinr; vv-len; place; vmuC; vnil; vcons; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; mem; module Mem; withI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (Below; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up; set-miss; set-hit; sets-miss;
           gets-∷; gets-∷⁺; gets-len; gets-take; gets-drop; gets-cong; gets-sets-below; gets-sets-ord; cellOrd-ord; len-init)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tagsN-run; steps-+; tag-step; tagM; ldN-run; free-step; free-run; stN-run; alloc-step; allocM)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame; AllE; AllS; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; AllR; allR-map; off[])
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (top-le; module Wi)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree; vv-grow)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll; freeAll-miss; freeAll-mark-miss)
  open L P using (Land; land)
  open SIN {FS} ds f ldConst fr wordOf P using (inZ; inNZ)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  open Once.LinCore.VCode.Sim.Exchange.Runs.XR fmt ans bw {FS} ds f ldConst fr wordOf P
    using (module H; Agr; agr-trans; agr-down; gets-agr; envN-agr; stkN-agr)
  open Once.LinCore.VCode.Sim.Exchange.BuildNode.XI fmt ans bw {FS} ds f ldConst fr wordOf P using (inNil; inCons)
  open H using (up-fresh; hd-word; one-name)

  open Once.LinCore.VCode.Sim.Exchange.CaseKit.XK fmt ans bw {FS} ds f ldConst fr wordOf P using (XRes; goods)
  open Once.LinCore.VCode.Sim.Exchange.OldCons.XKS fmt ans bw {FS} ds f ldConst fr wordOf P using (module XCS)

  ----------------------------------------------------------------------
  -- 4. ★ the step, and step₀'s case
  ----------------------------------------------------------------------

  step-xchg-null : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots Es} {os : Stk S} {i} {v a : MV (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))} {n σ h}
                 → (V : VRelated (xchg refl ⨾ k) r (es ∥ mmu i v ∷ˢ a ∷ˢ os) n σ)
                 → InvH (es ∥ (mmu i v ∷ˢ a ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h → FrameOK σ
                 → XRes k r (es ∥ mmu i a ∷ˢ v ∷ˢ os) n σ h
  step-xchg-null {G} {r = r} {es = es} {os = os} {i = i} {v = v} {a = a} {σ = σ} {h = h}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (np ∷ nl ∷ nr)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (px , (pa , pr))) , (be , (bp , (bl , br)))) ; v-kr = kr ; v-run = ru } inv inj fok =
    XCS.xd ρ en np nl nr ec kk (plainOk F L pp) σL (plainFin F L pp) (trans hc (plainCode F L pp)) hb hf pe pr be bp bl br kr ru inj fok
          (proj₁ GD) (proj₂ (proj₁ (proj₂ GD))) (proj₂ (proj₂ GD)) FH hi
          vh (InvH.i-le1 inv i) (proj₁ (proj₂ px)) (proj₂ (proj₂ px)) (proj₁ (proj₂ pa)) (proj₂ (proj₂ pa)) (proj₁ (proj₁ (proj₂ GD)))
    where
      pp = plainAt F L refl refl refl
      one≤ : 1 ≤ cnt (mmu i v) i
      one≤ = subst (λ d → 1 ≤ d + cnt v i) (sym (δ-same i)) (s≤s z≤n)
      vh : ∀ x → cnt (mmu i v) x ≤ h x
      vh = top-le es (mmu i v) (a ∷ˢ os) r inv
      hi : 1 ≤ h i
      hi = Data.Nat.Properties.≤-trans one≤ (vh i)
      GD = goods es (mmu i v) (a ∷ˢ os) r i inv one≤
      FH : Fresh θ (AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))) h
      FH = fresh-held {nm = en ∥ₙ (np ∷ nl ∷ nr)} (pe , (px , (pa , pr))) kr inv

  -- ★ step₀'s case: the exchange of a null-nil node (`VCode.Sim.Base.Assembly.Owed.o-xchg-null`)
  land-xchg-null : ∀ {Es F₁ S U′} {k : Codeᴵ (Es ∣ μt F₁ ∷ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀} {es}
                     {x x′ : MV (μt F₁)} {a a′ : MV (LF∙ F₁ (μt F₁))} {os n σ h k₀}
                 → muLay F₁ ≡ lay-null → (g : Xchg refl x a x′ a′) → InvI (es ∥ x ∷ˢ a ∷ˢ os) r n h
                 → BaseR (xchg refl ⨾ k) r (es ∥ x ∷ˢ a ∷ˢ os) n σ k₀
                 → Land (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g) σ k₀
  land-xchg-null {F₁ = F₁} lnul = go (null-inv F₁ lnul)
    where
      go : ∀ {Es F₁ S U′} {k : Codeᴵ (Es ∣ μt F₁ ∷ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀} {es}
             {x x′ : MV (μt F₁)} {a a′ : MV (LF∙ F₁ (μt F₁))} {os n σ h k₀}
         → (Σ LF λ G → F₁ ≡ Kone ⊕f G) → (g : Xchg refl x a x′ a′) → InvI (es ∥ x ∷ˢ a ∷ˢ os) r n h
         → BaseR (xchg refl ⨾ k) r (es ∥ x ∷ˢ a ∷ˢ os) n σ k₀
         → Land (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g) σ k₀
      go {k = k} {r} {es} {os = os} {n} {σ} {h} {k₀} (G , refl) g@xg inv (base V (_ , hfk) inj hfr fok) =
        case step-xchg-null V (InvI.i-h inv) (inj (InvI.i-h inv)) fok of λ where
          (N , σ′ , Eq , (W , IJ) , LOG , FO , T) → case moved Eq W of λ where
            (W′ , θW′) →
              land N k₀ done refl
                (base W′ hfk
                   (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW′)
                      (inj-keep (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g) (InvI.i-h inv) [] IJ inv′))
                   hfr (subst FrameOK (sym Eq) FO))
                refl (trans (cong logOf Eq) (trans LOG (sym (Data.List.Properties.++-identityʳ _)))) (Data.Nat.Properties.m≤n+m k₀ _) T
