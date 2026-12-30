-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Exchange.OldNil (was `VXchgCasesN`, T4b) — plan 0.159 R2b (D505, D621, D726): the cases of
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
-- This module holds the old-nil cases; `VCode.Sim.Exchange.OldCons` the
-- old-cons ones. The exchange's cases are split by the OLD layer for the
-- module time cap (D739): 36 / 39 / 45 s CPU for the split modules, and
-- `VCode.Sim.Base.Assembly` 54 s with them applied.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List
import Data.List.Properties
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

module Once.LinCore.VCode.Sim.Exchange.OldNil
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
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same; δ-≢)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Within)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI; OwnR; envR≤; inv-stepH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; jmp; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; grows-refl)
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
import Once.LinCore.VCode.Trace.Residue

module XKN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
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
           gets-∷; gets-∷⁺; gets-++⁺; gets-len; gets-take; gets-drop; gets-cong; gets-sets-below; gets-sets-ord; cellOrd-ord; len-init)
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
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)

  -- ★ the four cases (old nil/cons × new nil/cons) and their dispatch, over XC's helpers (split off for the time cap)
  module XCN {G : LF} {Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ S) U′} {r : Ret U′ T₀}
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

    ------------------------------------------------------------------
    -- the old node null: its head (the old layer the tag 0), a build of the new node, the join
    ------------------------------------------------------------------

    zws : List W
    zws = Data.List.map (λ _ → SV-Tag 0) X.oz

    cz : ℕ
    cz = St.fresh X.σz

    lenz : length zws ≡ w
    lenz = trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) X.oz) (freshV-len w cz)

    pad : List W
    pad = Data.List.map (λ _ → SV-Tag 0) (proj₁ (freshV w′ (suc cz)))

    lpad : length pad ≡ w′
    lpad = trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) (proj₁ (freshV w′ (suc cz)))) (freshV-len w′ (suc cz))

    cL≤cz : cL ≤ cz
    cL≤cz = up-fresh (suc w) cL

    cL≤b : cL ≤ St.fresh X.σ₂z
    cL≤b = Data.Nat.Properties.≤-trans cL≤cz (up-fresh w cz)

    e₁ : Env
    e₁ = sets e X.oz zws

    js′ : Nm
    js′ = proj₁ (freshV 1 (St.fresh X.σ₂z))

    -- the layer's names as they were
    gl₁ : gets e₁ nl ≡ gets e nl
    gl₁ = gets-sets-below e cz X.oz zws nl (below-up nl bl cL≤cz) (freshV-ge w cz)

    nilLand : ∀ {m₁ e₂ m₂ N₂ wN} → stepsS P (suc (length X.oz)) σ₀ ≡ vstate frm bl₀ X.cB e₁ m₁ sk → Tr (suc (length X.oz)) σ₀
            → stepsS P N₂ (vstate frm bl₀ X.cB e₁ m₁ sk) ≡ vstate frm bl₀ (jmp X.J (js′ ++ X.oz)) e₂ m₂ sk
            → Agr e₂ e₁ (St.fresh X.σ₂z) → gets e₂ js′ ≡ just (wN ∷ []) → LocState.halted (Mem.loc m₂) ≡ false
            → Tr N₂ (vstate frm bl₀ X.cB e₁ m₁ sk) → X.Lands σ₀ (wN ∷ zws) m₂
    nilLand {m₁} {e₂} {m₂} {N₂} {wN} EQ₁ T₁ EQ₂ A₂ gN h₂ T₂ =
      X.lands-pre (suc (length X.oz)) EQ₁ (agr-sets e cL X.oz zws (Data.List.Relation.Unary.All.map (Data.Nat.Properties.≤-trans cL≤cz) (freshV-ge w cz))) T₁
        (X.lands-pre N₂ EQ₂ (agr-down A₂ cL≤b) T₂
          (X.lands-jmp frm bl₀ sk hb e₂ m₂ (js′ ++ X.oz) (wN ∷ zws)
             (gets-++⁺ e₂ js′ X.oz gN (trans (gets-agr X.oz A₂ (freshV-below w cz)) (gets-sets-fresh e w cz zws lenz))) (cong suc lenz) h₂))

    ------------------------------------------------------------------
    -- old nil, new nil
    ------------------------------------------------------------------
    case-nn : ∀ {pad₀} → e (hd np) ≡ just (SV-Tag 0) → gets e nl ≡ just (SV-Tag 0 ∷ pad₀)
            → XRes c r (es ∥ mmu i (minl mone) ∷ˢ minl mone ∷ˢ os) n σ h
    case-nn gp gl =
      case X.xNilHead frm bl₀ sk hb e m gp ru of λ where
        (m₁ , EQ₁ , HE₁ , h₁ , AL₁ , LG₁ , T₁) →
          case inNil w nl X.kJ (λ r′ σ₃ → grows-refl) X.σ₂z X.finB frm bl₀ e₁ m₁ sk hb (proj₁ (hd-word nl (trans gl₁ gl))) h₁ of λ where
            (σJ′ , fJ′ , bJ′ , N₂ , e₂ , m₂ , EQ₂ , gN , A₂ , HE₂ , AL₂ , h₂ , LG₂ , T₂) →
              let fm1 = frmEq {H = H} HE₁ AL₁
                  fm2 = frmEq HE₂ AL₂
                  O0  : ∀ {A} (u : MV A) → Good i h u → Off θ u []
                  O0 u _ = off[] u
                  O0′ : ∀ {A} (u : MV A) → Good i h u → Off (ext θ i 0) u []
                  O0′ u _ = off[] u
              in finish (nilLand EQ₁ T₁ EQ₂ A₂ gN h₂ T₂) (ext θ i 0) (vnil (ext-yes θ i 0)) (vinl {wa = []} vone lpad)
                   (XT.envT fm1 growId fm2 O0 (agOf 0) O0′ en es GE)
                   (XT.stkT fm1 growId fm2 O0 (agOf 0) O0′ nr os GS)
                   (XT.krT fm1 growId fm2 O0 (agOf 0) O0′ GR kr)
                   (inj-less (ext-inj0 i inj) less) h₂ (trans LG₂ LG₁) (eqOK AL₂ (eqOK AL₁ fok))

    ------------------------------------------------------------------
    -- old nil, new cons
    ------------------------------------------------------------------
    case-nc : ∀ {pad₀} {q : MV (LF∙ G (μt (Kone ⊕f G)))} {wq}
            → e (hd np) ≡ just (SV-Tag 0)
            → gets e nl ≡ just (SV-Tag consTag ∷ wq ++ pad₀) → VV (θ , H , al) q wq → Good i h q
            → XRes c r (es ∥ mmu i (minr q) ∷ˢ minl mone ∷ˢ os) n σ h
    case-nc gp gl vq gq =
      case X.xNilHead frm bl₀ sk hb e m gp ru of λ where
        (m₁ , EQ₁ , HE₁ , h₁ , AL₁ , LG₁ , T₁) →
          let FO₁ : FOKa (Mem.alloc m₁)
              FO₁ = eqOK AL₁ fok
              NX : AllocState.next-heap-ref (Mem.alloc m₁) ≡ AllocState.next-heap-ref al
              NX = cong AllocState.next-heap-ref AL₁
          in case inCons w′ nl X.kJ (λ r′ σ₃ → grows-refl) X.σ₂z X.finB frm bl₀ e₁ m₁ sk hb (trans gl₁ gl) (below-up nl bl cL≤b) (vv-len vq)
                         (proj₂ (proj₁ FO₁) _ Data.Nat.Properties.≤-refl) h₁ of λ where
            (σJ′ , fJ′ , bJ′ , N₂ , e₂ , m₂ , EQ₂ , gN , A₂ , ALL₂ , HM₂ , AT₂ , h₂ , LG₂ , T₂) →
              let nx₁ = AllocState.next-heap-ref (Mem.alloc m₁)
                  fm1 = frmEq {H = H} HE₁ AL₁
                  gr  = growAlloc m₁ K
                  fm2 = frmIn {m₁} {m₂} ALL₂ HM₂
                  FH₁ : Fresh θ nx₁ h
                  FH₁ = subst (λ z → Fresh θ z h) (sym NX) FH
                  O0  : ∀ {A} (u : MV A) → Good i h u → Off θ u []
                  O0 u _ = off[] u
                  O2  : ∀ {A} (u : MV A) → Good i h u → Off (ext θ i nx₁) u (nx₁ ∷ [])
                  O2  = offNew nx₁ FH₁
              in finish (nilLand EQ₁ T₁ EQ₂ A₂ gN h₂ T₂) (ext θ i nx₁)
                   (consNode {m₂} nx₁ (XT.vvT fm1 gr fm2 O0 (agOf nx₁) O2 gq vq) AT₂ (liveNew m₁ m₂ FO₁ ALL₂))
                   (vinl {wa = []} vone lpad)
                   (XT.envT fm1 gr fm2 O0 (agOf nx₁) O2 en es GE)
                   (XT.stkT fm1 gr fm2 O0 (agOf nx₁) O2 nr os GS)
                   (XT.krT fm1 gr fm2 O0 (agOf nx₁) O2 GR kr)
                   (inj-less (ext-inj i nx₁ inj FH₁) less) h₂ (trans LG₂ LG₁) (allocOK m₁ m₂ FO₁ ALL₂)
