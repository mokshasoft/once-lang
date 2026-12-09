-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepHdrW — plan 0.159 R2b (D734): ★ A MANY-USE CLOSURE
-- BUILT (`llamω`, `llamωᶜ`) over `VStepHdr`'s core. Word 1 the lent
-- entry's block when the type is lent-called (`lentW`), word 4 the owned
-- body's block (`okey`). In its own module: each prim's step converts its
-- concrete lowering (~14 s each, D734 profile).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Data.Bool using (true; false)
open import Function using (case_of_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (LabelId)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VStepHdrW
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; LTy; Tm; _⊗t_; Gd; llamω; llamωᶜ; Fn; Kd; Gr; cin; cin-gd)
open import Once.LinCore.StepOp fmt ans bw using (ioEvent)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI)
open import Once.LinCore.ImageSim fmt ans bw using (done)
open import Once.LinCore.HeldI fmt ans bw using (InvH; module InvH; InvI; module InvI; inv-stepH)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; mone; mfn; cω; cωᶜ; szc; wsz; hdr; Id; alloc)
open import Once.LinCore.Events fmt ans bw using (Run; gives; ios; play)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.VCode fmt using (VFun; VCode; vst; valloc; module Machine; module Step)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowAt fmt bw
open import Once.LinCore.VOff fmt ans bw using (Inj)
open import Once.LinCore.VBaseR fmt ans bw using (inj-less; invH-unique)
open import Once.LinCore.VPRun fmt ans bw using (prun; lamω-inv; lamωᶜ-inv)
open import Once.LinCore.Lower fmt bw using (idx; tl; lentW; lentW-eq)
open import Once.LinCore.VStepIn fmt ans bw using (ext; ext-yes; ext-no; ext-inj; size-miss; size-self)
open import Once.LinCore.VLoadHdr fmt ans bw using (codeSt; twoL; hdrPs; mk4)
import Once.LinCore.VLoadHdr
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VLoad
import Once.LinCore.VFrame
import Once.LinCore.VFrameKR
import Once.LinCore.VOff
import Once.LinCore.VGrow
import Once.LinCore.VFresh
import Once.LinCore.VBaseR
import Once.LinCore.VStepHdr

module SW {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (inCc; inFc)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open VRelW {FS} U wordOf using (vfn; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (gets-len; freshV-ge)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (ValN; belowA-up)
  open Once.LinCore.VStepHdr.SH fmt ans bw {FS} ds f ldConst fr wordOf P using (HdrOut; module HdrOut; hdr-core; BuiltT; land-alloc; rdH; envH; stH; nextOf; fz-up)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module L)
  open L P using (Land)

  -- ★ a many-use closure (`llamω`): word 1 its lent entry (at a lent-called type), word 4 its owned body
  step-lamω : ∀ {Δ} {ds′ : Defs Δ} {g X A₀ B₀ Es S U′} {b : Tm Δ X A₀ B₀} {γ : Gd g b}
                {k : Codeᴵ (Es ∣ Fn Kd.many g A₀ B₀ ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {x : MV X} {n σ h}
            → (V : VRelated (prim ds′ (llamω b γ) ⨾ k) r (es ∥ x ∷ˢ os) n σ) → InvH (es ∥ (x ∷ˢ os)) r n h → FrameOK σ
            → BuiltT k r (es ∥ mfn (szc X , n) (cω ds′ b γ) x ∷ˢ os) (suc n) σ (VRelated.v-θ V) (szc X , n) h
  step-lamω {ds′ = ds′} {g = g} {X = X} {A₀} {B₀} {b = b} {γ = γ} {k = k} {r} {es} {os} {x} {n} {σ} {h}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) ((kbF , xX , ko) , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } inv fok =
    HdrOut.N O , _ , HdrOut.EQ O , (rel′ , refl) , HdrOut.fh O , HdrOut.lg O , HdrOut.fo O , HdrOut.tr O
    where
      c   = St.fresh σL
      Nx  = nextAt F L tt
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      jb  = lentW (Univ.lct U (Fn Kd.many g A₀ B₀)) kbF (idx ko)
      pz  = hdrPs c jb (idx (inCc xX)) (idx (inFc xX)) (idx ko)
      j   = (szc X , n)
      lna : length na ≡ wsz X
      lna = trans (sym (gets-len (VState.env σ) na (proj₁ (proj₂ pv)))) (vv-len (proj₂ (proj₂ pv)))
      O = hdr-core {σ = σ} {θ = θ} {j = j} {h = h} cK c (hdr + wsz X) pz en ns₀ es os x na (proj₁ pv) r (trans hc (Next.at Nx))
                   pe be (proj₁ (proj₂ pv)) (proj₂ (proj₂ pv)) bv po bo
                   (mk4 (freshV-ge 4 (suc c))) (subst (λ q → suc (4 + q) ≤ hdr + wsz X) (sym lna) Data.Nat.Properties.≤-refl)
                   kr inv (InvH.i-above inv j Data.Nat.Properties.≤-refl) fok ru
      w1 : Univ.lct U (Fn Kd.many g A₀ B₀) ≡ true → Rel.CodeOf {FS} U wordOf (_ , kbodyω ds′ b γ) (SV-Code (tl jb))
      w1 e = kbF e , cong (λ q → SV-Code (tl q)) (lentW-eq (Univ.lct U (Fn Kd.many g A₀ B₀)) kbF (idx ko) e)
      top : ValN (rdH θ j σ (HdrOut.m′ O)) (envH σ c pz) (c ∷ []) (mfn j (cω ds′ b γ) x)
      top = _ , HdrOut.gtop O , vfn w1 (xX , refl) (xX , refl) (ko , refl) (HdrOut.pA O) (HdrOut.at O) (HdrOut.lb O)
      up = Data.Nat.Properties.<⇒≤ (fz-up c)
      rel′ : VRelated k r (es ∥ mfn j (cω ds′ b γ) x ∷ˢ os) (suc n) (stH σ cK c pz (HdrOut.m′ O))
      rel′ = record
        { v-θ    = ext θ j (nextOf σ)
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , (HdrOut.pE O , (top , HdrOut.pS O))
                 , (belowA-up en be up , ((fz-up c ∷ []) , belowA-up ns₀ bo up))
        ; v-kr   = HdrOut.kr O
        ; v-run  = HdrOut.hlt O }

  land-lamω : ∀ {Δ} {ds′ : Defs Δ} {g X A₀ B₀ Es S U′} {b : Tm Δ X A₀ B₀} {γ : Gd g b}
                {k : Codeᴵ (Es ∣ Fn Kd.many g A₀ B₀ ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {x : MV X} {w n n′ t σ h k₀}
            → (R : Run ds′ (llamω b γ) mone x n (gives w n′) t)
            → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (llamω b γ) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
            → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-lamω R = land-alloc step-lamω R (lamω-inv (prun R))

  -- ★ a many-use closure made from a one-shot body (`llamωᶜ`): word 1 its lent entry, word 4 the body
  step-lamωᶜ : ∀ {Δ} {ds′ : Defs Δ} {g X A₀ B₀ Es S U′} {b : Tm Δ One (X ⊗t A₀) B₀} {γ : Gd g b}
                {k : Codeᴵ (Es ∣ Fn Kd.many g A₀ B₀ ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {x : MV X} {n σ h}
            → (V : VRelated (prim ds′ (llamωᶜ b γ) ⨾ k) r (es ∥ x ∷ˢ os) n σ) → InvH (es ∥ (x ∷ˢ os)) r n h → FrameOK σ
            → BuiltT k r (es ∥ mfn (szc X , n) (cωᶜ ds′ b γ) x ∷ˢ os) (suc n) σ (VRelated.v-θ V) (szc X , n) h
  step-lamωᶜ {ds′ = ds′} {g = g} {X = X} {A₀} {B₀} {b = b} {γ = γ} {k = k} {r} {es} {os} {x} {n} {σ} {h}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) ((kbF , xX , ko) , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } inv fok =
    HdrOut.N O , _ , HdrOut.EQ O , (rel′ , refl) , HdrOut.fh O , HdrOut.lg O , HdrOut.fo O , HdrOut.tr O
    where
      c   = St.fresh σL
      Nx  = nextAt F L tt
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      jb  = lentW (Univ.lct U (Fn Kd.many g A₀ B₀)) kbF (idx ko)
      pz  = hdrPs c jb (idx (inCc xX)) (idx (inFc xX)) (idx ko)
      j   = (szc X , n)
      lna : length na ≡ wsz X
      lna = trans (sym (gets-len (VState.env σ) na (proj₁ (proj₂ pv)))) (vv-len (proj₂ (proj₂ pv)))
      O = hdr-core {σ = σ} {θ = θ} {j = j} {h = h} cK c (hdr + wsz X) pz en ns₀ es os x na (proj₁ pv) r (trans hc (Next.at Nx))
                   pe be (proj₁ (proj₂ pv)) (proj₂ (proj₂ pv)) bv po bo
                   (mk4 (freshV-ge 4 (suc c))) (subst (λ q → suc (4 + q) ≤ hdr + wsz X) (sym lna) Data.Nat.Properties.≤-refl)
                   kr inv (InvH.i-above inv j Data.Nat.Properties.≤-refl) fok ru
      w1 : Univ.lct U (Fn Kd.many g A₀ B₀) ≡ true → Rel.CodeOf {FS} U wordOf (_ , kbodyω ds′ (cin b) (cin-gd b γ)) (SV-Code (tl jb))
      w1 e = kbF e , cong (λ q → SV-Code (tl q)) (lentW-eq (Univ.lct U (Fn Kd.many g A₀ B₀)) kbF (idx ko) e)
      top : ValN (rdH θ j σ (HdrOut.m′ O)) (envH σ c pz) (c ∷ []) (mfn j (cωᶜ ds′ b γ) x)
      top = _ , HdrOut.gtop O , vfn w1 (xX , refl) (xX , refl) (ko , refl) (HdrOut.pA O) (HdrOut.at O) (HdrOut.lb O)
      up = Data.Nat.Properties.<⇒≤ (fz-up c)
      rel′ : VRelated k r (es ∥ mfn j (cωᶜ ds′ b γ) x ∷ˢ os) (suc n) (stH σ cK c pz (HdrOut.m′ O))
      rel′ = record
        { v-θ    = ext θ j (nextOf σ)
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , (HdrOut.pE O , (top , HdrOut.pS O))
                 , (belowA-up en be up , ((fz-up c ∷ []) , belowA-up ns₀ bo up))
        ; v-kr   = HdrOut.kr O
        ; v-run  = HdrOut.hlt O }

  land-lamωᶜ : ∀ {Δ} {ds′ : Defs Δ} {g X A₀ B₀ Es S U′} {b : Tm Δ One (X ⊗t A₀) B₀} {γ : Gd g b}
                {k : Codeᴵ (Es ∣ Fn Kd.many g A₀ B₀ ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {x : MV X} {w n n′ t σ h k₀}
            → (R : Run ds′ (llamωᶜ b γ) mone x n (gives w n′) t)
            → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (llamωᶜ b γ) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
            → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-lamωᶜ R = land-alloc step-lamωᶜ R (lamωᶜ-inv (prun R))
