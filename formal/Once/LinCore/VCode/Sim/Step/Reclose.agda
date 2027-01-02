-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.Reclose (was `VStepRecl`, T4b) — plan 0.159 R2b (D742): ★ A COPY'S RECLOSE, the
-- core, on the machine and in the base relation. `recloseIs` allocates the
-- counter's block, writes its own pointer, the old cell's words 1–4 and the
-- contents (`VCode.Machine.RecloseRun.recl-run`). The image's fresh cell takes the id `j`
-- (`(szc X , n)`, a ν's `(szν F S , n)`); the placement grows by
-- `j ↦ next`, as for a header (`VCode.Sim.Step.Header.hdr-core`, D735). The held values
-- keep their words (`vv-grow`, `vv-frame`), the old cell among them.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (false)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Sim.Step.Reclose
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH)
open import Once.LinCore.Image.Configurations fmt bw using (_∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; hdr; Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; module Lowering; _∥ₙ_; St)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module Md)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext; ext-yes; ext-no; size-miss; size-self)
import Once.LinCore.VCode.Machine.RecloseRun
import Once.LinCore.VCode.Machine.CopyCellWords
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.ResidueLowering
import Once.LinCore.VCode.Trace.StraightCopy

module SR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (KR; Root; rdOf; FrameOK; Ctr; SavedOK; T₀)
  open Lowering U ncty using (seqI; recloseIs)
  open Md U ncty using (Mode)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (Rd; θR; hpR; alR; VV; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; set-hit; sets-miss)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; BelowA; envN-sets; stkN-sets)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (allocM)
  open Once.LinCore.VCode.Machine.RecloseRun.RL fmt ans bw {FS} U ncty wordOf ldConst fr P using (recl-run; N4; W4)
  open Once.LinCore.VCode.Machine.CopyCellWords.RC fmt ans bw {FS} U ncty wordOf ldConst fr P using (twoLo; twoLo-eq)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; Str)
  open Once.LinCore.VCode.Trace.ResidueLowering.SL fmt bw {FS} ldConst fr P U ncty using (tr-seq)
  open Once.LinCore.VCode.Trace.StraightCopy.TS fmt bw {FS} ldConst fr P using (tr-len; str-stN; len-stN)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; allR-map)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (all-held; module Wi)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree; vv-grow)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)

  nextOf : VState → ℕ
  nextOf σ = AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))

  heapOf : VState → _
  heapOf σ = LocState.heapMem (Mem.loc (VState.vmem σ))

  -- the machine after a reclose: the new cell's name and the copied words' names bound
  envR : VState → ℕ → List ℕ → List W → Env
  envR σ c′ ts ws = sets (VState.env σ) (c′ ∷ ts) (cellPtr (0 , nextOf σ) ∷ ws)

  stR : VState → VCode ℕ → ℕ → List ℕ → List W → Mem → VState
  stR σ cK c′ ts ws m′ = vstate (VState.frame σ) (VState.blocks σ) cK (envR σ c′ ts ws) m′ (VState.stack σ)

  rdR : (Id → ℕ) → Id → VState → Mem → Rd
  rdR θ j σ m′ = ext θ j (nextOf σ) , LocState.heapMem (Mem.loc m′) , Mem.alloc m′

  -- ★ what the reclose's run leaves: the machine, the held values' words under the grown placement, the cell
  record RcOut (σ : VState) (cK : VCode ℕ) (θ : Id → ℕ) (j : Id) (h : Id → ℕ) (c′ K : ℕ) (ts : List ℕ) (ws : List W)
               {Es S} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (es : Slots Es) (os : Stk S)
               {A} (a : MV A) (wa : List W) (Fρ : Σ St Root) {U′} (κ : Mode U′) (r : Ret U′ T₀) : Set where
    field
      N    : ℕ
      m′   : Mem
      EQ   : stepsS P N σ ≡ stR σ cK c′ ts ws m′
      gtop : gets (envR σ c′ ts ws) (c′ ∷ []) ≡ just (cellPtr (place (ext θ j (nextOf σ)) j) ∷ [])
      pE   : EnvN (rdR θ j σ m′) (envR σ c′ ts ws) en es
      pS   : StkN (rdR θ j σ m′) (envR σ c′ ts ws) ns₀ os
      pA   : VV (rdR θ j σ m′) a wa
      at   : At (LocState.heapMem (Mem.loc m′)) (place (ext θ j (nextOf σ)) j) 0
                (cellPtr (place (ext θ j (nextOf σ)) j) ∷ ws Data.List.++ wa)
      lb   : LiveB (Mem.alloc m′) (ext θ j (nextOf σ) j) K
      kr   : KR (rdR θ j σ m′) Fρ κ r (VState.stack σ)
      hlt  : LocState.halted (Mem.loc m′) ≡ false
      lg   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
      fh   : Fresh θ (nextOf σ) h
      fo   : FrameOK (stR σ cK c′ ts ws m′)
      -- ★ (D745) the run's trace: `recloseIs` is plain
      tr   : Tr N σ

  -- ★★ the core: the reclose's run, the placement grown at the fresh id
  rc-core : ∀ {σ : VState} {θ : Id → ℕ} {j : Id} {h} (cK : VCode ℕ) c x c′ t₁ t₂ t₃ t₄ w w₁ w₂ w₃ w₄
              {Es S} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S)
              (es : Slots Es) (os : Stk S) {A} (a : MV A) na wa {Fρ U′} {κ : Mode U′} (r : Ret U′ T₀) {n}
          → VState.code σ ≡ seqI (recloseIs c w na (c′ ∷ N4 t₁ t₂ t₃ t₄)) cK
          → EnvN (rdOf θ σ) (VState.env σ) en es → BelowA c′ en
          → gets (VState.env σ) na ≡ just wa → VV (rdOf θ σ) a wa → Below c′ na
          → StkN (rdOf θ σ) (VState.env σ) ns₀ os → BelowA c′ ns₀
          → VState.env σ c ≡ just (cellPtr x) → At (heapOf σ) x 1 (W4 w₁ w₂ w₃ w₄) → serial x < nextOf σ
          → All (λ d → ¬ c ≡ d) (c′ ∷ N4 t₁ t₂ t₃ t₄) → All (λ t → ¬ c′ ≡ t) (N4 t₁ t₂ t₃ t₄) → All (c′ ≤_) (N4 t₁ t₂ t₃ t₄)
          → suc (4 + length na) ≤ hdr + w
          → KR (rdOf θ σ) Fρ κ r (VState.stack σ)
          → InvH (es ∥ (a ∷ˢ os)) r n h → h j ≡ 0 → FrameOK σ → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
          → RcOut σ cK θ j h c′ (hdr + w) (N4 t₁ t₂ t₃ t₄) (W4 w₁ w₂ w₃ w₄) en ns₀ es os a wa Fρ κ r
  rc-core {σ} {θ} {j} {h} cK c x c′ t₁ t₂ t₃ t₄ w w₁ w₂ w₃ w₄ en ns₀ es os a na wa r hc pe be ga pa bv po bo ec ax sx cn c′n geT hK kr inv hj fok ru = record
    { N    = suc (suc (twoLo (N4 t₁ t₂ t₃ t₄) + length na))
    ; m′   = m′
    ; EQ   = trans (cong (stepsS P (suc (suc (twoLo (N4 t₁ t₂ t₃ t₄) + length na)))) eqσ) (proj₁ (proj₂ R))
    ; gtop = subst (λ y → gets e′ (c′ ∷ []) ≡ just (cellPtr (0 , y) ∷ [])) (sym θ′j)
               (cong (maybe′ (λ w′ → maybe′ (λ ws → just (w′ ∷ ws)) nothing (gets e′ [])) nothing)
                     (trans (sets-miss (set e c′ ptr) (N4 t₁ t₂ t₃ t₄) (W4 w₁ w₂ w₃ w₄) c′ c′n) (set-hit e c′ ptr)))
    ; pE   = envN-sets c′ (c′ ∷ N4 t₁ t₂ t₃ t₄) (ptr ∷ W4 w₁ w₂ w₃ w₄) en es be ge
               (envN-frame fm en es (allE-map OFw es HE) (envN-grow gr en es (allE-map AGw es HE) pe))
    ; pS   = stkN-sets c′ (c′ ∷ N4 t₁ t₂ t₃ t₄) (ptr ∷ W4 w₁ w₂ w₃ w₄) ns₀ os bo ge
               (stkN-frame fm ns₀ os (allS-map OFw os HS) (stkN-grow gr ns₀ os (allS-map AGw os HS) po))
    ; pA   = vv-frame fm (OFw a Wa) (vv-grow gr (AGw a Wa) pa)
    ; at   = subst (λ y → At H′ (0 , y) 0 (cellPtr (0 , y) ∷ w₁ ∷ w₂ ∷ w₃ ∷ w₄ ∷ wa)) (sym θ′j) (proj₁ (proj₂ (proj₂ R)))
    ; lb   = subst (λ y → LiveB (Mem.alloc m′) y K) (sym θ′j) (subst (λ a′ → LiveB a′ nx K) (sym ALL) lb₁)
    ; kr   = kr-frame fm (allR-map OFw r HR) (kr-grow gr (allR-map AGw r HR) kr)
    ; hlt  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
    ; lg   = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
    ; fh   = FH
    ; fo   = subst (λ a′ → Ctr a′ × AllocState.frame-slots a′ ≡ VState.frame σ × SavedOK (savedOf a′) (VState.stack σ)) (sym ALL)
               ( (s≤s z≤n , λ y le → proj₂ (proj₁ fok) y (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n nx) le))
               , proj₁ (proj₂ fok) , proj₂ (proj₂ fok))
    ; tr   = tr-len LENR (tr-seq (recloseIs c w na (c′ ∷ N4 t₁ t₂ t₃ t₄)) cK σ hc STRR) }
    where
      STRR : Str (recloseIs c w na (c′ ∷ N4 t₁ t₂ t₃ t₄)) cK
      STRR = tt , tt , tt , tt , tt , tt , tt , tt , tt , tt , str-stN c′ hdr na cK
      LENR : length (recloseIs c w na (c′ ∷ N4 t₁ t₂ t₃ t₄)) ≡ suc (suc (twoLo (N4 t₁ t₂ t₃ t₄) + length na))
      LENR = trans (cong (λ z → 10 + z) (len-stN c′ hdr na)) (cong (λ z → suc (suc (z + length na))) (sym (twoLo-eq (N4 t₁ t₂ t₃ t₄))))
      K   = hdr + w
      e   = VState.env σ
      m   = VState.vmem σ
      H   = LocState.heapMem (Mem.loc m)
      al  = Mem.alloc m
      nx  = AllocState.next-heap-ref al
      θ′  = ext θ j nx
      ptr = cellPtr (0 , nx)
      e′  = envR σ c′ (N4 t₁ t₂ t₃ t₄) (W4 w₁ w₂ w₃ w₄)
      eqσ : σ ≡ vstate (VState.frame σ) (VState.blocks σ) (seqI (recloseIs c w na (c′ ∷ N4 t₁ t₂ t₃ t₄)) cK) e m (VState.stack σ)
      eqσ = cong (λ cd → record σ { code = cd }) hc
      R   = recl-run (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) c x c′ t₁ t₂ t₃ t₄ w na wa w₁ w₂ w₃ w₄ e m
                     ec ax sx cn c′n ga bv geT hK (proj₂ (proj₁ fok) nx Data.Nat.Properties.≤-refl) ru
      m′  = proj₁ R
      H′  = LocState.heapMem (Mem.loc m′)
      al₁ = Mem.alloc (allocM m K)
      ALL : Mem.alloc m′ ≡ al₁
      ALL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
      gr : Grow al al₁
      gr = record { g-next = Data.Nat.Properties.n≤1+n nx
                  ; g-size = λ y lt → size-miss K nx (AllocState.block-size al) y (Data.Nat.Properties.<⇒≢ lt)
                  ; g-free = λ y _ → refl }
      fm : Frm H H′ al₁ (Mem.alloc m′) (nx ∷ [])
      fm = record
        { h-miss = λ hl q → proj₁ (proj₂ (proj₂ (proj₂ R))) hl (Data.List.Relation.Unary.All.head q)
        ; a-size = λ y → cong (λ a′ → AllocState.block-size a′ y) ALL
        ; a-next = cong AllocState.next-heap-ref ALL
        ; a-free = λ y _ → cong (λ a′ → AllocState.freed a′ y) ALL }
      HD  = all-held es (a ∷ˢ os) r inv
      FH : Fresh θ nx h
      FH  = fresh-held {nm = en ∥ₙ (na ∷ ns₀)} (pe , ((wa , ga , pa) , po)) kr inv
      nj : ∀ i → 1 ≤ h i → ¬ i ≡ j
      nj i p q = Data.Nat.Properties.<⇒≢ (subst (1 ≤_) (cong h q) p) (sym hj)
      ag : ∀ i → 1 ≤ h i → θ′ i ≡ θ i
      ag i p = ext-no θ j nx i (nj i p)
      AGw : ∀ {A′} (v : MV A′) → Wi.WithinV h v → Agree θ θ′ v
      AGw v wi i p = ag i (wi i p)
      OFw : ∀ {A′} (v : MV A′) → Wi.WithinV h v → Off θ′ v (nx ∷ [])
      OFw v wi i p pos =
        (λ q → Data.Nat.Properties.<-irrefl (trans (sym (ag i (wi i p))) q) (FH i (wi i p) (subst (1 ≤_) (ag i (wi i p)) pos))) ∷ []
      HE  = proj₁ HD
      Wa  = proj₁ (proj₁ (proj₂ HD))
      HS  = proj₂ (proj₁ (proj₂ HD))
      HR  = proj₂ (proj₂ HD)
      ge  : All (c′ ≤_) (c′ ∷ N4 t₁ t₂ t₃ t₄)
      ge  = Data.Nat.Properties.≤-refl ∷ geT
      θ′j = ext-yes θ j nx
      lb₁ : LiveB al₁ nx K
      lb₁ = proj₂ (proj₁ fok) nx Data.Nat.Properties.≤-refl
          , size-self K nx (AllocState.block-size al)
          , Data.Nat.Properties.n<1+n nx , proj₁ (proj₁ fok)

  -- ★ the new cell on top, by its kind's word facts (a closure's `vfn`, a ν's `vnu`), over any reading
  rc-top : ∀ {σ cK θ j h c′ K ts ws Es S} {en : All (λ _ → Nm) Es} {ns₀ : All (λ _ → Nm) S} {es : Slots Es} {os : Stk S}
             {A} {a : MV A} {wa Fρ U′} {κ : Mode U′} {r : Ret U′ T₀} {Y} {y : MV Y}
         → (R : RcOut σ cK θ j h c′ K ts ws en ns₀ es os a wa Fρ κ r)
         → (∀ {rd : Rd} → VV rd a wa → At (hpR rd) (place (θR rd) j) 0 (cellPtr (place (θR rd) j) ∷ ws Data.List.++ wa)
              → LiveB (alR rd) (θR rd j) K → VV rd y (cellPtr (place (θR rd) j) ∷ []))
         → ValN (rdR θ j σ (RcOut.m′ R)) (envR σ c′ ts ws) (c′ ∷ []) y
  rc-top R mk = _ , RcOut.gtop R , mk (RcOut.pA R) (RcOut.at R) (RcOut.lb R)
