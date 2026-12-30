-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Exchange.OldCons (was `VXchgCases`, T4b) — plan 0.159 R2b (D505, D621, D726): the cases of
-- `VCode.Sim.Exchange.NullNil`'s EXCHANGE OF A NULL-NIL NODE (`StepI.i-xchg`, `muLay F ≡ lay-null`). The lowering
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
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)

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
  open Md U ncty using (Mode; lowM; lowM-g; okM)
  open Lowering U ncty using (seqI; muIn; muOut; branchJ; xchgL)
  open G U ncty using (KGN; muIn-g)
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
    using (module H; Agr; agr-sets; agr-trans; agr-down; gets-agr; envN-agr; stkN-agr)
  open Once.LinCore.VCode.Sim.Exchange.BuildNode.XI fmt ans bw {FS} ds f ldConst fr wordOf P using (inNil; inCons)
  open H using (up-fresh; hd-word; one-name)
  open Once.LinCore.VCode.Sim.Exchange.CaseKit.XK fmt ans bw {FS} ds f ldConst fr wordOf P

  -- ★ the four cases (old nil/cons × new nil/cons) and their dispatch, over XC's helpers (split off for the time cap)
  module XCS {G : LF} {Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ S) U′} {r : Ret U′ T₀}
            {es : Slots Es} {os : Stk S} {i : Id} {n : ℕ} {σ : VState} {θ : Id → ℕ} {F : St} {h : (Id → ℕ)}
            (ρ : Root F) (en : All (λ _ → Nm) Es) (np nl : Nm) (nr : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
            (fi : Fin σL (proj₂ (xchgL lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) np nl (λ p′ old σ₂ → lowM (en ∥ₙ (p′ ∷ old ∷ nr)) c ec kk σ₂) σL)) F)
            (hc : VState.code σ ≡ proj₁ (xchgL lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) np nl (λ p′ old σ₂ → lowM (en ∥ₙ (p′ ∷ old ∷ nr)) c ec kk σ₂) σL))
            (hb : VState.blocks σ ≡ St.blks F) (hf : VState.frame σ ≡ fr (rootFun ρ))
            (pe : EnvN (rdOf θ σ) (VState.env σ) en es) (pr : StkN (rdOf θ σ) (VState.env σ) nr os)
            (be : BelowA (St.fresh σL) en) (bp : Below (St.fresh σL) np) (bl : Below (St.fresh σL) nl) (br : BelowA (St.fresh σL) nr)
            (kr : KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ)) (ru : LocState.halted (Mem.loc (VState.vmem σ)) ≡ false)
            (inj : Inj θ h) (fok : FrameOK σ)
            (GE : AllE (Good i h) es) (GS : AllS (Good i h) os) (GR : AllR (Good i h) r)
            (FH : Fresh θ (AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))) h) (hi : 1 ≤ h i) where
    open XC {G = G} {Es} {S} {U′} {c} {r} {es} {os} {i} {n} {σ} {θ} {F} {h} ρ en np nl nr ec kk ok σL fi hc hb hf pe pr be bp bl br kr ru inj fok GE GS GR FH hi
    open Once.LinCore.VCode.Sim.Exchange.OldNil.XKN.XCN fmt ans bw {FS} ds f ldConst fr wordOf P {G = G} {Es} {S} {U′} {c} {r} {es} {os} {i} {n} {σ} {θ} {F} {h} ρ en np nl nr ec kk ok σL fi hc hb hf pe pr be bp bl br kr ru inj fok GE GS GR FH hi

    ------------------------------------------------------------------
    -- old cons, new nil: the layer loaded, the cell freed, the null node
    ------------------------------------------------------------------
    case-cn : ∀ {pad₀} {p : MV (LF∙ G (μt (Kone ⊕f G)))} {wp}
            → e (hd np) ≡ just (cellPtr (place θ i)) → hd np < cL → At H (place θ i) 0 (ordW wp) → LiveB al (θ i) K
            → VV (θ , H , al) p wp → Good i h p
            → gets e nl ≡ just (SV-Tag 0 ∷ pad₀)
            → XRes c r (es ∥ mmu i (minl mone) ∷ˢ minr p ∷ˢ os) n σ h
    case-cn gp pb atc lb vp gpd gl =
      case X.xConsHead frm bl₀ sk hb e m (θ i) gp pb atc (vv-len vp) ru of λ where
        (e₁ , m₁ , EQ₁ , gO , ep₁ , A₁ , HE₁ , h₁ , AL₁ , LG₁ , T₁) →
          case X.xFree frm bl₀ sk hb e₁ m₁ (θ i) (proj₁ (hd-word nl (trans (gets-agr nl A₁ (below-up nl bl X.cn≥)) gl))) ep₁ gO (cong suc (vv-len vp))
                 (trans (cong (λ a → AllocState.block-size a (θ i)) AL₁) (proj₁ (proj₂ lb)))
                 (trans (cong (λ a → AllocState.freed a (θ i)) AL₁) (proj₁ lb)) h₁ of λ where
            (m₃ , L₃ , fm , SL , SV , h₃ , LG₃) →
              let fm1 = frmPre HE₁ AL₁ fm
                  fm2 = frmEq {H = LocState.heapMem (Mem.loc m₃)} {al = Mem.alloc m₃} refl refl
                  O1  : ∀ {A} (u : MV A) → Good i h u → Off θ u (θ i ∷ [])
                  O1  = offOld inj hi
                  O0′ : ∀ {A} (u : MV A) → Good i h u → Off (ext θ i 0) u []
                  O0′ u _ = off[] u
              in finish (X.lands-pre _ EQ₁ (agr-down A₁ X.cn≥) T₁ L₃) (ext θ i 0)
                   (vnil (ext-yes θ i 0)) (consLayer (XT.vvT fm1 growId fm2 O1 (agOf 0) O0′ gpd vp))
                   (XT.envT fm1 growId fm2 O1 (agOf 0) O0′ en es GE)
                   (XT.stkT fm1 growId fm2 O1 (agOf 0) O0′ nr os GS)
                   (XT.krT fm1 growId fm2 O1 (agOf 0) O0′ GR kr)
                   (inj-less (ext-inj0 i inj) less) h₃ (trans LG₃ LG₁)
                   (freeOK fm1 lb (trans SL (cong AllocState.frame-slots AL₁)) (trans SV (cong savedOf AL₁)))

    ------------------------------------------------------------------
    -- old cons, new cons (D803): the layer loaded, the new payload stored over it, the node the same cell
    -- (its place kept: the heap written at `θ i`'s block alone, every carried value off it)
    ------------------------------------------------------------------
    case-cc : ∀ {pad₀} {p q : MV (LF∙ G (μt (Kone ⊕f G)))} {wp wq}
            → e (hd np) ≡ just (cellPtr (place θ i)) → hd np < cL → At H (place θ i) 0 (ordW wp) → LiveB al (θ i) K
            → VV (θ , H , al) p wp → Good i h p
            → gets e nl ≡ just (SV-Tag consTag ∷ wq ++ pad₀) → VV (θ , H , al) q wq → Good i h q
            → XRes c r (es ∥ mmu i (minr q) ∷ˢ minr p ∷ˢ os) n σ h
    case-cc gp pb atc lb vp gpd gl vq gq =
      case X.xConsHead frm bl₀ sk hb e m (θ i) gp pb atc (vv-len vp) ru of λ where
        (e₁ , m₁ , EQ₁ , gO , ep₁ , A₁ , HE₁ , h₁ , AL₁ , LG₁ , T₁) →
          case X.xKeep frm bl₀ sk hb e₁ m₁ (θ i) (trans (gets-agr nl A₁ (below-up nl bl X.cn≥)) gl) (vv-len vq) ep₁ gO (cong suc (vv-len vp))
                 (trans (cong (λ a → AllocState.block-size a (θ i)) AL₁) (proj₁ (proj₂ lb)))
                 (trans (cong (λ a → AllocState.freed a (θ i)) AL₁) (proj₁ lb)) h₁ of λ where
            (m₃ , L₃ , MS , AT₃ , h₃ , AL₃ , LG₃) →
              let AL : Mem.alloc m₃ ≡ al
                  AL = trans AL₃ AL₁
                  fm1 : Frm H (LocState.heapMem (Mem.loc m₃)) al (Mem.alloc m₃) (θ i ∷ [])
                  fm1 = record
                    { h-miss = λ hl q′ → trans (MS hl (Data.List.Relation.Unary.All.head q′)) (cong (λ G′ → G′ hl) HE₁)
                    ; a-size = λ x → cong (λ a → AllocState.block-size a x) AL
                    ; a-next = cong AllocState.next-heap-ref AL
                    ; a-free = λ x _ → cong (λ a → AllocState.freed a x) AL }
                  fm2 = frmEq {H = LocState.heapMem (Mem.loc m₃)} {al = Mem.alloc m₃} refl refl
                  O1  : ∀ {A} (u : MV A) → Good i h u → Off θ u (θ i ∷ [])
                  O1  = offOld inj hi
                  O0  : ∀ {A} (u : MV A) → Good i h u → Off θ u []
                  O0 u _ = off[] u
                  AG  : ∀ {A} (u : MV A) → Good i h u → Agree θ θ u
                  AG u _ x _ = refl
              in finish (X.lands-pre _ EQ₁ (agr-down A₁ X.cn≥) T₁ L₃) θ
                   (vcons (XT.vvT fm1 growId fm2 O1 AG O0 gq vq) AT₃ (subst (λ a → LiveB a (θ i) K) (sym AL) lb))
                   (consLayer (XT.vvT fm1 growId fm2 O1 AG O0 gpd vp))
                   (XT.envT fm1 growId fm2 O1 AG O0 en es GE)
                   (XT.stkT fm1 growId fm2 O1 AG O0 nr os GS)
                   (XT.krT fm1 growId fm2 O1 AG O0 GR kr)
                   inj h₃ (trans LG₃ LG₁) (eqOK AL fok)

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
