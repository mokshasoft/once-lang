-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepOutN — plan 0.159 R2b (D725): ★ VStepSim's step, the
-- LAYER-OUT case at a NULL-NIL layout (`eout`, `eoutq` of a `Kone ⊕f G`
-- node: `VLower.muOut lay-null`, a join). The node's word branches (`brt`):
--   * the null node (the tag 0): the layer's names each the tag 0, then the
--     join (`jmp`), its names the layer's words: `minl mone`, the tag and
--     padding;
--   * a cons node (a cell pointer): the tag 1, the cell's words in the
--     cell's order (`cellOrd`, read back in order: `VNames.gets-sets-ord`),
--     then the join: `minr` of the payload.
-- The join's names fresh past the point's counter, the branch's names past
-- them; every other name below (`VNames`), the heap and the allocator
-- untouched (tags and loads touch only the registers).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VStepOutN
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; LTy; LF; μt; LF∙; Kone; _⊕f_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; vw; see)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; mmu; wsz; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.VCode fmt using (VFun; vblock; brt; jmp; module Machine; module Step)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowBlocks fmt bw using (Fin; module Grows; module G; bAt)
open import Once.LinCore.VLowAt fmt bw
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VLoad
import Once.LinCore.VStepOut
import Once.LinCore.VStepCase
import Once.LinCore.VStepLoop

module SN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; outNull; outK; outZ; outNZ; muOut-null; bjJ)
  open Lowering U ncty using (seqI; muOut)
  open G U ncty using (KG)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vone; vinl; vinr; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst
    using (Below; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VLoad.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tagsN-run; steps-+)
  open Once.LinCore.VStepOut.SO fmt ans bw {FS} ds f ldConst fr wordOf P using (logOf; θ-subst)
  open Once.LinCore.VStepCase.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at)
  open Once.LinCore.VStepLoop.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)

  private
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (Data.Nat.Properties.m≤n+m c w)

    -- a block of the function's, found by the machine
    blk-at : ∀ (σ : VState) {F} → VState.blocks σ ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt (VState.blocks σ) l ≡ just b
    blk-at σ {F} hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

  ----------------------------------------------------------------------
  -- 1. ★ the null node: the tags, then the join
  ----------------------------------------------------------------------

  out-nil : ∀ {G Es S U′} {c : Codeᴵ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ μt (Kone ⊕f G) ∷ Es ∣ S) U′} {r : Ret U′ T₀}
              {es : Slots (μt (Kone ⊕f G) ∷ Es)} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
              (nn : Nm) (nv : All (λ _ → Nm) Es) (no : All (λ _ → Nm) S) (ec : CIn c) {kk : Kont U′} (kg : KG kk) (σL : St)
          → let w = wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) ; nm = (nn ∷ nv) ∥ₙ no in
            Fin σL (proj₂ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL)) F
          → VState.code σ ≡ proj₁ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL)
          → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
          → EnvN (rdOf θ σ) (VState.env σ) (nn ∷ nv) es → StkN (rdOf θ σ) (VState.env σ) no os
          → Below (St.fresh σL) nn → BelowA (St.fresh σL) nv → BelowA (St.fresh σL) no
          → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
          → VState.env σ (hd nn) ≡ just (SV-Tag 0)
          → Σ ℕ λ N → Σ (VRelated c r (vw (minl mone) es ∥ os) n (stepsS P N σ)) (λ V → VRelated.v-θ V ≡ θ)
              × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ)
  out-nil {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ nn nv no ec {kk} kg σL fi hc hb hf pe po bn bv bo kr ru gn =
    N , (subst (VRelated c r (vw (minl mone) es ∥ os) n) (sym EQ) W₃ , θ-subst (sym EQ) W₃)
      , trans (cong logOf EQ) LG
      , keep-by {σ = σ} EQ (fk (cong AllocState.frame-slots AL) (cong AllocState.saved-frames AL) refl refl)
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      nm = (nn ∷ nv) ∥ₙ no
      p  = hd nn
      cL = St.fresh σL
      JA = outNull F nm ec kg σL false refl fi
      J  = bjJ F σL
      σz = JoinAt.σz JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV w cL)
      cz = proj₂ (freshV w cL)
      rz = proj₁ (freshV w cz)
      e  = VState.env σ
      m  = VState.vmem σ
      zw : List W
      zw = Data.List.map (λ _ → SV-Tag 0) rz
      lenz : length zw ≡ w
      lenz = trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) rz) (freshV-len w cz)
      zc = proj₁ (outZ F w J σz)
      -- 1: the branch, to the zero side
      at0 : VState.code σ ≡ brt p (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) zc e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru) (jump-at σ (JoinAt.l₀ JA) [] (blk-at σ {F} hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)) refl)
      -- 2: the tags
      TR = tagsN-run (VState.frame σ) (VState.blocks σ) (jmp J rz) (VState.stack σ) rz 0 e m ru
      m₂ = proj₁ TR
      e₂ = sets e rz zw
      HE = proj₁ (proj₂ (proj₂ TR))
      h₂ = proj₁ (proj₂ (proj₂ (proj₂ TR)))
      AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TR))))
      LG = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ TR))))
      σ₂ = vstate (VState.frame σ) (VState.blocks σ) (jmp J rz) e₂ m₂ (VState.stack σ)
      -- 3: the join
      L′ : VLow F c
      L′ = vlow ((js ∷ nn ∷ nv) ∥ₙ no) ec kk kg σJ (JoinAt.finJ JA)
      e₃ = sets e₂ js zw
      σ₃ = vstate (VState.frame σ) (VState.blocks σ) (codeOf F L′) e₃ m₂ (VState.stack σ)
      E₃ : stepS P σ₂ ≡ σ₃
      E₃ = trans (jmp-at σ₂ refl h₂)
                 (jump-at σ₂ J rz (blk-at σ₂ {F} hb J (JoinAt.blkJ JA)) (gets-sets-fresh e w cz zw lenz))
      N = suc (length rz + 1)
      EQ : stepsS P N σ ≡ σ₃
      EQ = trans (cong (stepsS P (length rz + 1)) E₁)
             (trans (steps-+ (length rz) 1 σ₁)
                    (trans (cong (stepsS P 1) (proj₁ (proj₂ TR))) E₃))
      -- the relation: the layer at the join's names, the rest kept
      cz≥ : cL ≤ cz
      cz≥ = up-fresh w cL
      cJ : cL ≤ St.fresh σJ
      cJ = Data.Nat.Properties.≤-trans cz≥ (JoinAt.frJ JA)
      gej = freshV-ge w cL
      gez : All (cL ≤_) rz
      gez = Data.List.Relation.Unary.All.map (Data.Nat.Properties.≤-trans cz≥) (freshV-ge w cz)
      vvz : VV (rdOf θ σ) (minl {B = LF∙ G (μt (Kone ⊕f G))} mone) zw
      vvz = vinl vone (trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) (proj₁ (freshV w′ (suc cz)))) (freshV-len w′ (suc cz)))
      rd = rdOf θ σ
      cfgR : CfgN rd e₃ ((js ∷ nn ∷ nv) ∥ₙ no) (vw (minl mone) es ∥ os)
      cfgR = ( (zw , gets-sets-fresh e₂ w cL zw lenz , vvz)
             , envN-sets cL js zw (nn ∷ nv) es (bn , bv) gej (envN-sets cL rz zw (nn ∷ nv) es (bn , bv) gez pe) )
           , stkN-sets cL js zw no os bo gej (stkN-sets cL rz zw no os bo gez po)
      hq : (LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) ≡ (LocState.heapMem (Mem.loc m) , Mem.alloc m)
      hq = cong₂ _,_ HE AL
      W₃ : VRelated c r (vw (minl mone) es ∥ os) n σ₃
      W₃ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                 , subst (λ q → CfgN (θ , q) e₃ ((js ∷ nn ∷ nv) ∥ₙ no) (vw (minl mone) es ∥ os)) (sym hq) cfgR
                 , ( (below-up js (freshV-below w cL) (JoinAt.frJ JA) , belowA-up {Ts = μt (Kone ⊕f G) ∷ Es} (nn ∷ nv) (bn , bv) cJ)
                   , belowA-up no bo cJ )
        ; v-kr   = subst (λ q → KR (θ , q) (F , ρ) kk r (VState.stack σ)) (sym hq) kr
        ; v-run  = h₂ }
