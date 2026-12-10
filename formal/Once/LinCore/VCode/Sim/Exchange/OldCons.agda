-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Exchange.OldCons (was `VXchgCases`, T4b) — plan 0.159 R2b (D505, D621, D726): the cases of
-- `VCode.Sim.Exchange.NullNil`'s EXCHANGE OF A NULL-NIL NODE (`StepI.i-xchg`, `muLay F ≡ lay-null`). The lowering
-- (`VCode.Compile.Lower.xchgL lay-null`) reads the node's old layer out (`muOut … true`:
-- a join; a cons node's cell freed), then builds the new node from the
-- carried layer (`muIn`: a join; a cons layer a fresh cell). The image keeps
-- the node's id `i` (`Xchg`: no event); its place moves to the new node's
-- (`ext θ i 0`: no cell, `ext θ i nx`: the counter's block). Every other
-- value of the configuration and of the frames is held off `i` (the image
-- counts `i` once, at the top: `Oth i ≡ 0`), so off the old cell, at its
-- old place, and below the counter.
--
-- 1. the machine runs (a null node's read, a null-nil node's construction),
--    over any continuation: `VCode.Sim.Exchange.Runs`, `VCode.Sim.Exchange.BuildNode`;
-- 2. the values carried across a heap freed, grown, written;
-- 3. the four cases (old nil/cons × new nil/cons); step₀'s case.
--
-- This module holds the old-cons cases; `VCode.Sim.Exchange.OldNil` the
-- old-nil ones. The exchange's cases are split by the OLD layer for the
-- module time cap (D739): 36 / 39 / 45 s CPU for the split modules, and
-- `VCode.Sim.Base.Assembly` 54 s with them applied.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.Exchange.OldCons
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; μt; LF∙; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; mone; minl; minr; wsz; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Within)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI; OwnR; envR≤; inv-stepH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-less)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext; ext-yes; ext-inj)
open import Once.LinCore.VCode.Sim.Step.NodeInNullNil fmt ans bw using (ext-inj0; module SIN)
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
import Once.LinCore.VCode.Sim.Exchange.OldNil

module XKS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; joinAt; bjJ; outZ; outNZ)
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

  open Once.LinCore.VCode.Sim.Exchange.Runs.XR fmt ans bw {FS} ds f ldConst fr wordOf P
    using (module H; Agr; agr-trans; agr-down; gets-agr; envN-agr; stkN-agr; outNil; outCons)
  open Once.LinCore.VCode.Sim.Exchange.BuildNode.XI fmt ans bw {FS} ds f ldConst fr wordOf P using (inNil; inCons)
  open H using (up-fresh; hd-word; one-name)
  open Once.LinCore.VCode.Sim.Exchange.CaseKit.XK fmt ans bw {FS} ds f ldConst fr wordOf P

  -- ★ the four cases (old nil/cons × new nil/cons) and their dispatch, over XC's helpers (split off for the time cap)
  module XCS {G : LF} {Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ S) U′} {r : Ret U′ T₀}
            {es : Slots Es} {os : Stk S} {i : Id} {n : ℕ} {σ : VState} {θ : Id → ℕ} {F : St} {h : (Id → ℕ)}
            (ρ : Root F) (en : All (λ _ → Nm) Es) (np nl : Nm) (nr : All (λ _ → Nm) S) (ec : CIn c) {kk : Kont U′} (kg : KG kk) (σL : St)
            (fi : Fin σL (proj₂ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true (hd np)
                     (λ old σ₁ → muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) nl (λ p′ σ₂ → lowC (en ∥ₙ (p′ ∷ old ∷ nr)) c ec kk σ₂) σ₁) σL)) F)
            (hc : VState.code σ ≡ proj₁ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true (hd np)
                     (λ old σ₁ → muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) nl (λ p′ σ₂ → lowC (en ∥ₙ (p′ ∷ old ∷ nr)) c ec kk σ₂) σ₁) σL))
            (hb : VState.blocks σ ≡ St.blks F) (hf : VState.frame σ ≡ fr (rootFun ρ))
            (pe : EnvN (rdOf θ σ) (VState.env σ) en es) (pr : StkN (rdOf θ σ) (VState.env σ) nr os)
            (be : BelowA (St.fresh σL) en) (bp : Below (St.fresh σL) np) (bl : Below (St.fresh σL) nl) (br : BelowA (St.fresh σL) nr)
            (kr : KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ)) (ru : LocState.halted (Mem.loc (VState.vmem σ)) ≡ false)
            (inj : Inj θ h) (fok : FrameOK σ)
            (GE : AllE (Good i h) es) (GS : AllS (Good i h) os) (GR : AllR (Good i h) r)
            (FH : Fresh θ (AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))) h) (hi : 1 ≤ h i) where
    open XC {G = G} {Es} {S} {U′} {c} {r} {es} {os} {i} {n} {σ} {θ} {F} {h} ρ en np nl nr ec {kk} kg σL fi hc hb hf pe pr be bp bl br kr ru inj fok GE GS GR FH hi
    open Once.LinCore.VCode.Sim.Exchange.OldNil.XKN.XCN fmt ans bw {FS} ds f ldConst fr wordOf P {G = G} {Es} {S} {U′} {c} {r} {es} {os} {i} {n} {σ} {θ} {F} {h} ρ en np nl nr ec {kk} kg σL fi hc hb hf pe pr be bp bl br kr ru inj fok GE GS GR FH hi

    ------------------------------------------------------------------
    -- old cons, new nil
    ------------------------------------------------------------------
    case-cn : ∀ {pad₀} {p : MV (LF∙ G (μt (Kone ⊕f G)))} {wp}
            → e (hd np) ≡ just (cellPtr (place θ i)) → hd np < cL → At H (place θ i) 0 (ordW wp) → LiveB al (θ i) K
            → VV (θ , H , al) p wp → Good i h p
            → gets e nl ≡ just (SV-Tag 0 ∷ pad₀)
            → XRes c r (es ∥ mmu i (minl mone) ∷ˢ minr p ∷ˢ os) n σ h
    case-cn gp pb atc lb vp gpd gl =
      case outCons w′ (hd np) kO kOg σL fi frm bl₀ e m sk hb (θ i) gp pb atc (vv-len vp) lb ru of λ where
        (σJ , fJ , bJ , N₁ , e₁ , m₁ , EQ₁ , gO , A₁ , fm1 , SL₁ , SV₁ , h₁ , LG₁ , T₁) →
          case inNil w nl (kI js) (kIg js) σJ fJ frm bl₀ e₁ m₁ sk hb (proj₁ (hd-word nl (trans (gets-agr nl A₁ bl) gl))) h₁ of λ where
            (σJ′ , fJ′ , bJ′ , N₂ , e₂ , m₂ , EQ₂ , gN , A₂ , HE₂ , AL₂ , h₂ , LG₂ , T₂) →
              let fm2 = frmEq HE₂ AL₂
                  O1  : ∀ {A} (u : MV A) → Good i h u → Off θ u (θ i ∷ [])
                  O1  = offOld inj hi
                  O0′ : ∀ {A} (u : MV A) → Good i h u → Off (ext θ i 0) u []
                  O0′ u _ = off[] u
              in finish σJ bJ N₁ e₁ m₁ EQ₁ A₁ σJ′ fJ′ bJ′ N₂ e₂ m₂ EQ₂ A₂ (ext θ i 0)
                   gN (vnil (ext-yes θ i 0)) gO (consLayer (XT.vvT fm1 growId fm2 O1 (agOf 0) O0′ gpd vp))
                   (XT.envT fm1 growId fm2 O1 (agOf 0) O0′ en es GE)
                   (XT.stkT fm1 growId fm2 O1 (agOf 0) O0′ nr os GS)
                   (XT.krT fm1 growId fm2 O1 (agOf 0) O0′ GR kr)
                   (inj-less (ext-inj0 i inj) less) h₂ (trans LG₂ LG₁)
                   (eqOK AL₂ (freeOK fm1 lb SL₁ SV₁)) T₁ T₂

    ------------------------------------------------------------------
    -- old cons, new cons
    ------------------------------------------------------------------
    case-cc : ∀ {pad₀} {p q : MV (LF∙ G (μt (Kone ⊕f G)))} {wp wq}
            → e (hd np) ≡ just (cellPtr (place θ i)) → hd np < cL → At H (place θ i) 0 (ordW wp) → LiveB al (θ i) K
            → VV (θ , H , al) p wp → Good i h p
            → gets e nl ≡ just (SV-Tag consTag ∷ wq ++ pad₀) → VV (θ , H , al) q wq → Good i h q
            → XRes c r (es ∥ mmu i (minr q) ∷ˢ minr p ∷ˢ os) n σ h
    case-cc gp pb atc lb vp gpd gl vq gq =
      case outCons w′ (hd np) kO kOg σL fi frm bl₀ e m sk hb (θ i) gp pb atc (vv-len vp) lb ru of λ where
        (σJ , fJ , bJ , N₁ , e₁ , m₁ , EQ₁ , gO , A₁ , fm1 , SL₁ , SV₁ , h₁ , LG₁ , T₁) →
          let FO₁ : FOKa (Mem.alloc m₁)
              FO₁ = freeOK fm1 lb SL₁ SV₁
              NX : AllocState.next-heap-ref (Mem.alloc m₁) ≡ AllocState.next-heap-ref al
              NX = Frm.a-next fm1
              cJ  = Data.Nat.Properties.≤-trans (up-fresh w cL) bJ
          in case inCons w′ nl (kI js) (kIg js) σJ fJ frm bl₀ e₁ m₁ sk hb (trans (gets-agr nl A₁ bl) gl) (below-up nl bl cJ) (vv-len vq)
                         (proj₂ (proj₁ FO₁) _ Data.Nat.Properties.≤-refl) h₁ of λ where
            (σJ′ , fJ′ , bJ′ , N₂ , e₂ , m₂ , EQ₂ , gN , A₂ , ALL₂ , HM₂ , AT₂ , h₂ , LG₂ , T₂) →
              let nx₁ = AllocState.next-heap-ref (Mem.alloc m₁)
                  gr  = growAlloc m₁ K
                  fm2 = frmIn {m₁} {m₂} ALL₂ HM₂
                  FH₁ : Fresh θ nx₁ h
                  FH₁ = subst (λ z → Fresh θ z h) (sym NX) FH
                  O1  : ∀ {A} (u : MV A) → Good i h u → Off θ u (θ i ∷ [])
                  O1  = offOld inj hi
                  O2  : ∀ {A} (u : MV A) → Good i h u → Off (ext θ i nx₁) u (nx₁ ∷ [])
                  O2  = offNew nx₁ FH₁
              in finish σJ bJ N₁ e₁ m₁ EQ₁ A₁ σJ′ fJ′ bJ′ N₂ e₂ m₂ EQ₂ A₂ (ext θ i nx₁)
                   gN (consNode {m₂} nx₁ (XT.vvT fm1 gr fm2 O1 (agOf nx₁) O2 gq vq) AT₂ (liveNew m₁ m₂ FO₁ ALL₂))
                   gO (consLayer (XT.vvT fm1 gr fm2 O1 (agOf nx₁) O2 gpd vp))
                   (XT.envT fm1 gr fm2 O1 (agOf nx₁) O2 en es GE)
                   (XT.stkT fm1 gr fm2 O1 (agOf nx₁) O2 nr os GS)
                   (XT.krT fm1 gr fm2 O1 (agOf nx₁) O2 GR kr)
                   (inj-less (ext-inj i nx₁ inj FH₁) less) h₂ (trans LG₂ LG₁) (allocOK m₁ m₂ FO₁ ALL₂) T₁ T₂

    ------------------------------------------------------------------
    -- the node's and the layer's words decide the case
    ------------------------------------------------------------------
    xd : ∀ {v a : MV (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))} {wsT wsA}
       → (∀ x → cnt (mmu i v) x ≤ h x) → h i ≤ 1
       → gets e np ≡ just wsT → VV (θ , H , al) (mmu i v) wsT
       → gets e nl ≡ just wsA → VV (θ , H , al) a wsA → Good i h a
       → XRes c r (es ∥ mmu i a ∷ˢ v ∷ˢ os) n σ h
    xd vh le gT (vmuC () _ _ _) gA vA ga
    xd vh le gT (vnil _) gA (vinl vone _) ga = case-nn (proj₁ (one-name np gT bp)) gA
    xd vh le gT (vnil _) gA (vinr vq _) ga = case-nc (proj₁ (one-name np gT bp)) gA vq ga
    xd vh le gT (vcons {p = p} vp atc lb) gA (vinl vone _) ga =
      case-cn (proj₁ (one-name np gT bp)) (proj₂ (one-name np gT bp)) atc lb vp (goodTop i {u = minr {A = One} p} vh le) gA
    xd vh le gT (vcons {p = p} vp atc lb) gA (vinr vq _) ga =
      case-cc (proj₁ (one-name np gT bp)) (proj₂ (one-name np gT bp)) atc lb vp (goodTop i {u = minr {A = One} p} vh le) gA vq ga
