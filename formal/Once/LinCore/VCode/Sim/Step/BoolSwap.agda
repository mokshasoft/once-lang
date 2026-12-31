-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.BoolSwap — plan 0.159: ★ BOOL'S BRAIDING (`Core.BoolSwap.bswap`, the case
-- `lcase linr linl` at `One ⊕t One`) on the machine and in the base relation. A Bool's words are its tag
-- alone (`vinl vone`/`vinr vone`, no padding); the lowering flips it into a fresh name `t` (`vz t a`, the
-- machine's `out-z`: `sv-z` maps tag 0 to 1 and any other to 0). The image moves the value to the other
-- injection (`PrimRunView.bsw-inv`, no event): the placement, the heap and the allocator are kept. The
-- landing is `Step.SumTag.land-move`'s, as the injections'.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; SV-Tag; sv-z; LocState; module LocState)

module Once.LinCore.VCode.Sim.Step.BoolSwap
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; _⊕t_)
open import Once.LinCore.Core.BoolSwap fmt using (bswap)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; minl; minr; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vz; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (bnot; bsw-inv)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.SumTag
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.ResidueLowering

module BS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Pk U ncty using (plain-uf)
  open Md U ncty using (IsT)
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; vinl; vinr; vone)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; Mem; module Mem; zRun; named; faultM; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷; gets-sets-fresh; freshV-below)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module BaseR; module L)
  open L P using (Land; module Land)
  open Once.LinCore.VCode.Sim.Step.SumTag.ST fmt ans bw {FS} ds f ldConst fr wordOf P using (logOf; land-move; move-test)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open Once.LinCore.VCode.Trace.ResidueLowering.SL fmt bw {FS} ldConst fr P U ncty using (tr-seq)

  -- a Bool's word: its tag (a tag whatever the value, so `out-z`'s domain test reduces)
  boolTag : MV (One ⊕t One) → ℕ
  boolTag (minl _) = 0
  boolTag (minr _) = 1

  tagB : MV (One ⊕t One) → W
  tagB v = SV-Tag (boolTag v)

  boolW : ∀ {R} {v : MV (One ⊕t One)} {ws} → VV R v ws → ws ≡ tagB v ∷ []
  boolW (vinl {pad = []} vone _)    = refl
  boolW (vinl {pad = _ ∷ _} vone ())
  boolW (vinr {pad = []} vone _)    = refl
  boolW (vinr {pad = _ ∷ _} vone ())

  -- the braided value's word: the tag flipped
  bnotV : ∀ {R} (v : MV (One ⊕t One)) → VV R (bnot v) (sv-z (tagB v) ∷ [])
  bnotV (minl mone) = vinr vone refl
  bnotV (minr mone) = vinl vone refl

  private
    -- (to Names.N with the next low-cone batch; `Land.NullCall` has the same)
    hd-get : ∀ (e : Env) ns {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
    hd-get e []       ()
    hd-get e (n ∷ ns) g =
      let (w′ , ws′ , eq , en , _) = gets-∷ e n ns g
      in trans en (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

  -- a tag flipped: `Output` its word's `sv-z`, the name bound to it
  z-step : ∀ frm bl c sk d a (e : Env) m {w} → e a ≡ just w → LocState.halted (Mem.loc m) ≡ false
         → stepS P (vstate frm bl (vz d a ⨾ c) e m sk) ≡ vstate frm bl c (set e d (outOf (zRun w m))) (zRun w m) sk
  z-step frm bl c sk d a e m {w} g h =
    trans (step-run refl h)
          (cong (λ z → let q = maybe′ (λ x → named d e (zRun x m)) (e , faultM m) z
                       in vstate frm bl c (proj₁ q) (proj₂ q) sk) g)

  -- ★ the step: one tag flipped into a fresh name, the placement kept
  step-bsw : ∀ {Δ} {ds′ : Defs Δ} {Es S U′} {k : Codeᴵ (Es ∣ (One ⊕t One) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {v : MV (One ⊕t One)} {n σ}
           → (V : VRelated (prim ds′ (bswap {Δ} {One}) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
           → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
               × Σ (VRelated k r (es ∥ bnot v ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
               × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  step-bsw {k = k} {r} {es} {os} {v} {n} {σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } =
    1 , σ′ , EQ , (rel′ , refl) , refl , fk refl refl refl refl refl (λ _ _ → refl)
      , tr-seq (vz c (hd na) ∷ []) cK σ (trans hc (Next.at Nx)) (tt , tt)
    where
      c   = St.fresh σL
      Nx  = nextAt F L (tt , plain-uf refl refl L)
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      e   = VState.env σ
      m   = VState.vmem σ
      x   = tagB v
      y   = sv-z x
      e₁  = set e c y
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (vz c (hd na) ∷ []) cK) e m (VState.stack σ)
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd }) (trans hc (Next.at Nx))
      σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₁ (zRun x m) (VState.stack σ)
      gx  : e (hd na) ≡ just x
      gx  = hd-get e na (trans (proj₁ (proj₂ pv)) (cong just (boolW (proj₂ (proj₂ pv)))))
      EQ  : stepsS P 1 σ ≡ σ′
      EQ  = trans (cong (stepsS P 1) eqσ) (z-step (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) c (hd na) e m gx ru)
      ge  : All (c Data.Nat.≤_) (c ∷ [])
      ge  = Data.Nat.Properties.≤-refl ∷ []
      up  : c Data.Nat.≤ suc c
      up  = Data.Nat.Properties.n≤1+n c
      rel′ : VRelated k r (es ∥ bnot v ∷ˢ os) n σ′
      rel′ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                   , ( envN-sets c (c ∷ []) (y ∷ []) en es be ge pe
                     , ((y ∷ [] , gets-sets-fresh e 1 c (y ∷ []) refl , bnotV v)
                       , stkN-sets c (c ∷ []) (y ∷ []) ns₀ os bo ge po))
                   , belowA-up en be up , (freshV-below 1 c , belowA-up ns₀ bo up)
        ; v-kr   = kr
        ; v-run  = ru }

  -- ★ step₀'s case at Bool's braiding
  land-bsw : ∀ {Δ} {ds′ : Defs Δ} {Es S U′} {k : Codeᴵ (Es ∣ (One ⊕t One) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {v : MV (One ⊕t One)} {w : MV (One ⊕t One)} {n n′ t σ h k₀}
           → (R : Run ds′ (bswap {Δ} {One}) mone v n (gives w n′) t)
           → InvI (es ∥ v ∷ˢ os) r n h → BaseR (prim ds′ (bswap {Δ} {One}) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
           → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-bsw R = land-move (λ V _ _ → step-bsw V) R (bsw-inv R)

  -- ★ (plan 0.159, ana Part B, B3) the swap keeps its point in a while's test (`Next.kk`)
  bsw-test : ∀ {Δ} {ds′ : Defs Δ} {Es S U′} {k : Codeᴵ (Es ∣ (One ⊕t One) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {v : MV (One ⊕t One)} {n σ}
           → (V : VRelated (prim ds′ (bswap {Δ} {One}) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
           → InT (VRelated.v-pt V) → InT (VRelated.v-pt (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ (step-bsw V)))))))
  bsw-test record { v-pt = vp-low {F} ρ L@(vlow (_ ∥ₙ (_ ∷ _)) _ _ _ _ _) } t =
    subst IsT (sym (Next.kk (nextAt F L (tt , plain-uf refl refl L)))) t

  bsw-land-test : ∀ {Δ} {ds′ : Defs Δ} {Es S U′} {k : Codeᴵ (Es ∣ (One ⊕t One) ∷ S) U′} {r : Ret U′ T₀}
                    {es : Slots Es} {os : Stk S} {v : MV (One ⊕t One)} {w : MV (One ⊕t One)} {n n′ t σ h k₀}
                → (R : Run ds′ (bswap {Δ} {One}) mone v n (gives w n′) t)
                → (inv : InvI (es ∥ v ∷ˢ os) r n h) → (b : BaseR (prim ds′ (bswap {Δ} {One}) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
                → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-bsw R inv b))))
  bsw-land-test R inv b = move-test R (bsw-inv R) inv b (λ _ _ → step-bsw (BaseR.rel b)) (λ _ _ → bsw-test (BaseR.rel b))
