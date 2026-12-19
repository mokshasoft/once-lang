-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.Op (was `VStepOp`, T4b) — plan 0.159 R2b (D737): ★ AN OP LANDS.
--
-- `lop s` lowers to `vop s as rs` (`opCode`): the sigop on the argument's
-- names, its answer's words at fresh names; a comparison to the compare
-- block's sigop and its truth (`vnz`). The machine runs it by the world's
-- contract at its history (`VCode.Machine.OpRun.op-run`, `cmp-run`: `AgAt`, D735), in a
-- frame covering its buffer (`FitS`, D736): the relation lands at the
-- answer, its events logged, the heap and allocator kept (so `rdOf`, and
-- every other value's words, are the same). The step's trace (D744): the
-- vop's residue from the same contract (`VCode.Trace.OpResidue`: an in-memory answer
-- exists, D747; a register sigop's argument decodes), a compare's `vnz`
-- owing nothing.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.Arith.SigOp.Compare using (CmpAt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Type using (fits-int)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; FTy; funit; fvoid; fw; _f*_; _f+_)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Lit; sv-nz; writeReg; Output; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Sim.Step.Op
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; lop)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vop; vnz; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Machine.OpRun
import Once.LinCore.VCode.Trace.OpResidue
import Data.Maybe.Properties
import Once.LinCore.VCode.Trace.Residue

module SO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI; opCode)
  open Rel {FS} U wordOf using (W; VW)
  open VRelW {FS} U wordOf using (VV; vone; vpair; vinl; vinr; vbase; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; mem; module Mem; vopRun; pureW; faultM; outOf; nzRun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open Agree {FS} U wordOf using (OpVal; OpValM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; gets-len; set-hit; gets-sets-fresh; freshV-below; freshV-ge; freshV-len; freshV-end)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; BelowN; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (FitS; module FitS; needS; needOpS)
  open FitS using (f-code)
  open Once.LinCore.VCode.Machine.OpRun.O fmt ans bw {FS} U wordOf ldConst using (op-runV; op-runW; OpOut; module OpOut; cmp-runV; cmp-runW; CmpOut; module CmpOut)
  open Once.LinCore.VCode.Trace.OpResidue.OR fmt ans bw {FS} U wordOf ldConst fr P using (op-res; op-resW; cmp-res; cmp-resW)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; ResOp; AnsExV; RegInV; res-at; tr-step; tr-0)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  ----------------------------------------------------------------------
  -- ★ flat values: the machine's words are the contract's
  ----------------------------------------------------------------------

  vv-vw : ∀ (a : FTy Base) {R rd} {v : MV ⌜ a ⌝} {ws} → VV R v ws → VW rd v ws
  vv-vw funit    vone        = Rel.vone
  vv-vw fvoid    ()
  vv-vw (fw b)   vbase       = Rel.vbase
  vv-vw (a f* b) (vpair p q) = Rel.vpair (vv-vw a p) (vv-vw b q)
  vv-vw (a f+ b) (vinl p e)  = Rel.vinl (vv-vw a p) e
  vv-vw (a f+ b) (vinr p e)  = Rel.vinr (vv-vw b p) e

  vw-vv : ∀ (a : FTy Base) {R rd} {v : MV ⌜ a ⌝} {ws} → VW rd v ws → VV R v ws
  vw-vv funit    (Rel.vone)        = vone
  vw-vv fvoid    ()
  vw-vv (fw b)   (Rel.vbase)       = vbase
  vw-vv (a f* b) (Rel.vpair p q)   = vpair (vw-vv a p) (vw-vv b q)
  vw-vv (a f+ b) (Rel.vinl p e)    = vinl (vw-vv a p) e
  vw-vv (a f+ b) (Rel.vinr p e)    = vinr (vw-vv b p) e

  ----------------------------------------------------------------------
  -- ★ the op's step on the machine
  ----------------------------------------------------------------------

  op-step : ∀ frm bl c sk s as rs (e : Env) m {ws} → gets e as ≡ just ws → LocState.halted (Mem.loc m) ≡ false
          → stepS P (vstate frm bl (vop s as rs ⨾ c) e m sk)
            ≡ vstate frm bl c (sets e rs (proj₁ (vopRun s ws (length rs) m))) (proj₂ (vopRun s ws (length rs) m)) sk
  op-step frm bl c sk s as rs e m {ws} g h =
    trans (step-run refl h)
          (cong (λ z → let q = maybe′ (λ ws′ → let r = vopRun s ws′ (length rs) m in sets e rs (proj₁ r) , proj₂ r) (e , faultM m) z
                       in vstate frm bl c (proj₁ q) (proj₂ q) sk) g)

  -- a comparison's truth: `Output` its word made a tag, nothing else moved
  nz-step : ∀ frm bl c sk d a (e : Env) m {w} → e a ≡ just w → LocState.halted (Mem.loc m) ≡ false
          → stepS P (vstate frm bl (vnz d a ⨾ c) e m sk) ≡ vstate frm bl c (set e d (outOf (nzRun w m))) (nzRun w m) sk
  nz-step frm bl c sk d a e m {w} g h =
    trans (step-run refl h)
          (cong (λ z → let q = maybe′ (λ x → set e d (outOf (nzRun x m)) , nzRun x m) (e , faultM m) z
                       in vstate frm bl c (proj₁ q) (proj₂ q) sk) g)

  -- the int word's truth (definitional: `out-nz` is ungated, a register write)

  ----------------------------------------------------------------------
  -- ★★ THE OP'S STEP: its code by `cmpOf`, the machine by the contract, the relation at the answer
  ----------------------------------------------------------------------

  OpStep : ∀ {s : Sig} {Es S U′} (k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′) (r : Ret U′ T₀)
             (es : Slots Es) (os : Stk S) (y : MV ⌜ scod s ⌝) (E : List SigOpEvent) n (σ : VState) → (Id → ℕ) → Set
  OpStep {s = s} k r es os y E n σ θ =
    Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
      × Σ (VRelated k r (es ∥ y ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ θ)
      × logOf σ′ ≡ logOf σ ++ E × FrameKeep σ σ′
      -- (D744/D747) the residue along the machine's `N` steps
      × Tr N σ

  private
    keep-al : ∀ {σ σ′} → VState.frame σ′ ≡ VState.frame σ → VState.stack σ′ ≡ VState.stack σ
            → Mem.alloc (VState.vmem σ′) ≡ Mem.alloc (VState.vmem σ) → FrameKeep σ σ′
    keep-al ef es ea = fk (cong AllocState.frame-slots ea) (cong savedOf ea) ef es
                          (cong AllocState.next-heap-ref ea) (λ x _ → cong (λ a → AllocState.freed a x) ea)

  step-op : ∀ {Δ} {ds′ : Defs Δ} {s : Sig} {Es S U′} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots Es} {os : Stk S} {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E n σ}
          → (V : VRelated (prim ds′ (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n σ) → FitS σ → FrameOK σ
          → (∀ fs → LocState.ev-log (floc fs) ≡ logOf σ → OpVal s x y E fs)
          → OpStep {s = s} k r es os y E n σ (VRelated.v-θ V)
  step-op {ds′ = ds′} {s = s} {Es = Es} {S = S} {k = k} {r} {es} {os} {x} {y} {E} {n} {σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } fit fok C =
    dec (cmpOf s) refl
    where
      c   = St.fresh σL
      Nx  = nextAt F L tt
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      e   = VState.env σ
      m   = VState.vmem σ
      ws  = proj₁ pv
      ga  = proj₁ (proj₂ pv)
      pa  = proj₂ (proj₂ pv)
      oc  = opCode s na c (cmpOf s)
      hcN : VState.code σ ≡ seqI (proj₁ oc) cK
      hcN = trans hc (Next.at Nx)
      lws : length ws ≡ length na
      lws = gets-len e na ga
      frm : VState.frame σ ≡ AllocState.frame-slots (Mem.alloc m)
      frm = sym (proj₁ (proj₂ fok))

      -- a sigop whose answer is its words
      plain : cmpOf s ≡ nothing → OpStep {s = s} k r es os y E n σ θ
      plain eq = 1 , σ′ , EQ , (rel′ , refl) , OpOut.o-log O′ , keep-al refl refl (OpOut.o-al O′)
                 , tr-step {0} {σ} (λ _ → res-at σ cdE resO) (tr-0 {stepS P σ})
        where
          ocE : oc ≡ opCode s na c nothing
          ocE = cong (opCode s na c) eq
          K   = wsz ⌜ scod s ⌝
          rs  = proj₁ (freshV K c)
          c′  = proj₂ (freshV K c)
          cdE : VState.code σ ≡ vop s na rs ⨾ cK
          cdE = trans hcN (cong (λ q → seqI (proj₁ q) cK) ocE)
          σ₀  = vstate (VState.frame σ) (VState.blocks σ) (vop s na rs ⨾ cK) e m (VState.stack σ)
          eqσ : σ ≡ σ₀
          eqσ = cong (λ cd → record σ { code = cd }) cdE
          lrs : length rs ≡ K
          lrs = freshV-len K c
          -- (route 1) the code's need: a word SigOp's none (it steps with no frame), any other's its buffer
          nd₀ : needOpS s (length na) (length rs) ≤ VState.frame σ
          nd₀ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (needOpS s (length na) (length rs)) (needS cK))
                  (subst (λ cd → needS cd ≤ VState.frame σ) cdE (f-code fit))
          Cn  = λ fs l → subst (λ mo → OpValM s mo x y E fs) eq (C fs l)
          ORes = AnsExV s ws m × (pureW s ≡ true → RegInV s ws)
          byW : ∀ b → pureW s ≡ b → (if b then 0 else needOp s (length na) (length rs)) ≤ VState.frame σ
              → OpOut s y E m (vopRun s ws K m) × ORes
          byW true  q _  = op-runW s ws m ru (vv-vw (sdom s) pa) Cn q (proj₂ R q) , R
            where R = op-resW s ws m ru (vv-vw (sdom s) pa) Cn q
          byW false q le = op-runV s ws m ru nd (vv-vw (sdom s) pa) Cn (proj₂ R) , R
            where
              nd : needOp s (length ws) K ≤ AllocState.frame-slots (Mem.alloc m)
              nd = subst₂ (λ a b → needOp s a b ≤ AllocState.frame-slots (Mem.alloc m)) (sym lws) lrs (subst (needOp s (length na) (length rs) ≤_) frm le)
              R = op-res s ws m ru nd (vv-vw (sdom s) pa) Cn
          OR  = byW (pureW s) refl nd₀
          O   : OpOut s y E m (vopRun s ws K m)
          O   = proj₁ OR
          O′  : OpOut s y E m (vopRun s ws (length rs) m)
          O′  = subst (λ j → OpOut s y E m (vopRun s ws j m)) (sym lrs) O
          -- (D747) the vop's residue: its answer in memory exists, a register sigop's argument decodes
          resO : ResOp s na e m
          resO {ws′} g′ = subst (λ z → AnsExV s z m × (pureW s ≡ true → RegInV s z)) (Data.Maybe.Properties.just-injective (trans (sym ga) g′))
                            (proj₂ OR)
          wy  = proj₁ (vopRun s ws (length rs) m)
          m′  = proj₂ (vopRun s ws (length rs) m)
          e₁  = sets e rs wy
          σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₁ m′ (VState.stack σ)
          EQ  : stepsS P 1 σ ≡ σ′
          EQ  = trans (cong (stepsS P 1) eqσ) (op-step (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) s na rs e m ga ru)
          rdE : rdOf θ σ′ ≡ rdOf θ σ
          rdE = cong₂ (λ h a → θ , h , a) (OpOut.o-hp O′) (OpOut.o-al O′)
          vy  : VV (rdOf θ σ) y wy
          vy  = vw-vv (scod s) (OpOut.o-val O′ {rd = LocState.heapMem (Mem.loc m)})
          ge  = freshV-ge K c
          up  : c ≤ c′
          up  = subst (c ≤_) (sym (freshV-end K c)) (Data.Nat.Properties.m≤n+m c K)
          cfg : CfgN (rdOf θ σ) e₁ (en ∥ₙ (rs ∷ ns₀)) (es ∥ y ∷ˢ os)
          cfg = envN-sets c rs wy en es be ge pe
              , ((wy , gets-sets-fresh e K c wy (vv-len vy) , vy) , stkN-sets c rs wy ns₀ os bo ge po)
          blw : BelowN c′ {Es ∣ ⌜ scod s ⌝ ∷ S} (en ∥ₙ (rs ∷ ns₀))
          blw = belowA-up en be up , (freshV-below K c , belowA-up ns₀ bo up)
          rel′ : VRelated k r (es ∥ y ∷ˢ os) n σ′
          rel′ = record
            { v-θ    = θ
            ; v-pt   = vp-low ρ L′
            ; v-here = refl , hb , hf
                       , subst (λ q → CfgN (rdOf θ σ′) e₁ (en ∥ₙ (proj₁ (proj₂ q) ∷ ns₀)) (es ∥ y ∷ˢ os)) (sym ocE)
                               (subst (λ R → CfgN R e₁ (en ∥ₙ (rs ∷ ns₀)) (es ∥ y ∷ˢ os)) (sym rdE) cfg)
                       , subst (λ q → BelowN (proj₂ (proj₂ q)) {Es ∣ ⌜ scod s ⌝ ∷ S} (en ∥ₙ (proj₁ (proj₂ q) ∷ ns₀))) (sym ocE) blw
            ; v-kr   = subst (λ R → KR R (F , ρ) kk r (VState.stack σ)) (sym rdE) kr
            ; v-run  = OpOut.o-hlt O′ }


      -- a comparison: the compare block's sigop, its answer word's truth
      cmpB : (o : CmpAt (Sig.sA s)) → cmpOf s ≡ just o → OpStep {s = s} k r es os y E n σ θ
      cmpB o eq = 2 , σ′ , EQ , (rel′ , refl) , CmpOut.c-log Q , keep-al refl refl (CmpOut.c-al Q)
                , tr-step {1} {σ} (λ _ → res-at σ cdE resO) (tr-step {0} {stepS P σ} (λ _ → res-at (stepS P σ) cd₁ tt) (tr-0 {stepS P (stepS P σ)}))
        where
          ocE : oc ≡ opCode s na c (just o)
          ocE = cong (opCode s na c) eq
          s′  = opSig s (just o)
          cdE : VState.code σ ≡ vop s′ na (c ∷ []) ⨾ vnz (suc c) c ⨾ cK
          cdE = trans hcN (cong (λ q → seqI (proj₁ q) cK) ocE)
          σ₀  = vstate (VState.frame σ) (VState.blocks σ) (vop s′ na (c ∷ []) ⨾ vnz (suc c) c ⨾ cK) e m (VState.stack σ)
          eqσ : σ ≡ σ₀
          eqσ = cong (λ cd → record σ { code = cd }) cdE
          -- (route 1) the code's need: none for a word block SigOp, else its buffer
          nd₀ : needOpS s′ (length na) 1 ≤ VState.frame σ
          nd₀ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (needOpS s′ (length na) 1) (needS (vnz (suc c) c ⨾ cK)))
                  (subst (λ cd → needS cd ≤ VState.frame σ) cdE (f-code fit))
          Cm  = λ fs l → subst (λ mo → OpValM s mo x y E fs) eq (C fs l)
          CRes = AnsExV s′ ws m × (pureW s′ ≡ true → RegInV s′ ws)
          byW : ∀ b → pureW s′ ≡ b → (if b then 0 else needOp s′ (length na) 1) ≤ VState.frame σ
              → CmpOut s y E m (vopRun s′ ws 1 m) × CRes
          byW true  qw _  = cmp-runW s o ws m ru (vv-vw (sdom s) pa) Cm qw (proj₂ R qw) , R
            where R = cmp-resW s o ws m ru (vv-vw (sdom s) pa) Cm
          byW false qw le = cmp-runV s o ws m ru nd (vv-vw (sdom s) pa) Cm (proj₂ R) , R
            where
              nd : needOp s′ (length ws) 1 ≤ AllocState.frame-slots (Mem.alloc m)
              nd = subst (λ a → needOp s′ a 1 ≤ AllocState.frame-slots (Mem.alloc m)) (sym lws) (subst (needOp s′ (length na) 1 ≤_) frm le)
              R = cmp-res s o ws m ru nd (vv-vw (sdom s) pa) Cm
          QR  = byW (pureW s′) refl nd₀
          Q   : CmpOut s y E m (vopRun s′ ws 1 m)
          Q   = proj₁ QR
          -- (D747) the compare block's vop's residue, then the truth's (nothing)
          resO : ResOp s′ na e m
          resO {ws′} g′ = subst (λ z → AnsExV s′ z m × (pureW s′ ≡ true → RegInV s′ z)) (Data.Maybe.Properties.just-injective (trans (sym ga) g′))
                            (proj₂ QR)
          cd₁ : VState.code (stepS P σ) ≡ vnz (suc c) c ⨾ cK
          cd₁ = cong VState.code (trans (cong (stepS P) eqσ) (op-step (VState.frame σ) (VState.blocks σ) (vnz (suc c) c ⨾ cK) (VState.stack σ) s′ na (c ∷ []) e m ga ru))
          q   = vopRun s′ ws 1 m
          m₁  = proj₂ q
          e₁  = sets e (c ∷ []) (proj₁ q)
          w₁  = SV-Lit {FS} fits-int (CmpOut.c-k Q)
          wn  = sv-nz w₁
          g₁  : e₁ c ≡ just w₁
          g₁  = trans (cong (λ ws′ → sets e (c ∷ []) ws′ c) (CmpOut.c-wd Q)) (set-hit e c w₁)
          e₂  = set e₁ (suc c) wn
          m₂  = mem (record (Mem.loc m₁) { regs = writeReg (writeReg (LocState.regs (Mem.loc m₁)) Output w₁) Output wn }) (Mem.alloc m₁)
          σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₂ m₂ (VState.stack σ)
          EQ  : stepsS P 2 σ ≡ σ′
          EQ  = trans (cong (stepsS P 2) eqσ)
                  (trans (cong (stepsS P 1) (op-step (VState.frame σ) (VState.blocks σ) (vnz (suc c) c ⨾ cK) (VState.stack σ) s′ na (c ∷ []) e m ga ru))
                         (trans (nz-step (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (suc c) c e₁ m₁ g₁ (CmpOut.c-hlt Q))
                                (cong (λ b → let m′ = if b then m₂ else faultM (mem (record (Mem.loc m₁) { regs = writeReg (LocState.regs (Mem.loc m₁)) Output w₁ }) (Mem.alloc m₁)) in vstate (VState.frame σ) (VState.blocks σ) cK (set e₁ (suc c) (outOf m′)) m′ (VState.stack σ))
                                      (CmpOut.c-wrd Q))))
          rdE : rdOf θ σ′ ≡ rdOf θ σ
          rdE = cong₂ (λ h a → θ , h , a) (CmpOut.c-hp Q) (CmpOut.c-al Q)
          vy  : VV (rdOf θ σ) y (wn ∷ [])
          vy  = vw-vv (scod s) (CmpOut.c-val Q {rd = LocState.heapMem (Mem.loc m)})
          ge₁ : All (c ≤_) (c ∷ [])
          ge₁ = Data.Nat.Properties.≤-refl ∷ []
          ge₂ : All (c ≤_) (suc c ∷ [])
          ge₂ = Data.Nat.Properties.n≤1+n c ∷ []
          gt  : gets e₂ (suc c ∷ []) ≡ just (wn ∷ [])
          gt  = cong (maybe′ (λ w → just (w ∷ [])) nothing) (set-hit e₁ (suc c) wn)
          up  : c ≤ suc (suc c)
          up  = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n c) (Data.Nat.Properties.n≤1+n (suc c))
          cfg : CfgN (rdOf θ σ) e₂ (en ∥ₙ ((suc c ∷ []) ∷ ns₀)) (es ∥ y ∷ˢ os)
          cfg = envN-sets c (suc c ∷ []) (wn ∷ []) en es be ge₂ (envN-sets c (c ∷ []) (proj₁ q) en es be ge₁ pe)
              , ((wn ∷ [] , gt , vy) , stkN-sets c (suc c ∷ []) (wn ∷ []) ns₀ os bo ge₂ (stkN-sets c (c ∷ []) (proj₁ q) ns₀ os bo ge₁ po))
          blw : BelowN (suc (suc c)) {Es ∣ ⌜ scod s ⌝ ∷ S} (en ∥ₙ ((suc c ∷ []) ∷ ns₀))
          blw = belowA-up en be up , ((Data.Nat.Properties.n<1+n (suc c) ∷ []) , belowA-up ns₀ bo up)
          rel′ : VRelated k r (es ∥ y ∷ˢ os) n σ′
          rel′ = record
            { v-θ    = θ
            ; v-pt   = vp-low ρ L′
            ; v-here = refl , hb , hf
                       , subst (λ q → CfgN (rdOf θ σ′) e₂ (en ∥ₙ (proj₁ (proj₂ q) ∷ ns₀)) (es ∥ y ∷ˢ os)) (sym ocE)
                               (subst (λ R → CfgN R e₂ (en ∥ₙ ((suc c ∷ []) ∷ ns₀)) (es ∥ y ∷ˢ os)) (sym rdE) cfg)
                       , subst (λ q → BelowN (proj₂ (proj₂ q)) {Es ∣ ⌜ scod s ⌝ ∷ S} (en ∥ₙ (proj₁ (proj₂ q) ∷ ns₀))) (sym ocE) blw
            ; v-kr   = subst (λ R → KR R (F , ρ) kk r (VState.stack σ)) (sym rdE) kr
            ; v-run  = CmpOut.c-hlt Q }

      dec : (mo : Maybe (CmpAt (Sig.sA s))) → cmpOf s ≡ mo → OpStep {s = s} k r es os y E n σ θ
      dec nothing  eq = plain eq
      dec (just o) eq = cmpB o eq
