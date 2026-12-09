-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.Oncify (was `VLandOncify`, T4b) — plan 0.159 R2b (D740): ★ step₀'s case at
-- `oncify`. The lowering is a renaming (`lowI oncify`: the same names, no
-- instruction), so the machine stays (`stayL`). The top pair's words are
-- the same; its closure's `vfn` is carried over: a one-shot closure's word 1
-- is ⊤ (`Word1 (c1 …)`), its body's key `okey (once-of lam)` is `okey lam`
-- by refl on each of `cω` and `cωᶜ`, the copy and free words unchanged. The
-- placement is kept, one-to-one by `inj-keep` over the empty trace.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Land.Oncify
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Fn; once; many; _⊗t_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; oncify)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mfn; Lam; cω; cωᶜ; once-of)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (_∥ₙ_)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Base.Relation

module LO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; vp-low)
  open At U ncty using (vlow; Next; module Next; nextAt)
  open VRelW {FS} U wordOf using (VV; vpair; vfn)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L Pv using (Land; stayL)

  -- ★ the pair's words read the one-shot closure too
  vv-once : ∀ {R g X A B i} {lam : Lam many g X A B} {x : MV X} {a : MV A} {ws}
          → VV R (mpair (mfn i lam x) a) ws → VV R (mpair (mfn i (once-of lam) x) a) ws
  vv-once {lam = cω _ _ _}  (vpair (vfn _ cc cf co px at lv) pa) = vpair (vfn tt cc cf co px at lv) pa
  vv-once {lam = cωᶜ _ _ _} (vpair (vfn _ cc cf co px at lv) pa) = vpair (vfn tt cc cf co px at lv) pa

  valN-once : ∀ {rd e g X A B i} {lam : Lam many g X A B} {x : MV X} {a : MV A} ns
            → ValN rd e ns (mpair (mfn i lam x) a) → ValN rd e ns (mpair (mfn i (once-of lam) x) a)
  valN-once ns (w , g , p) = w , g , vv-once p

  -- ★ the step: no VCode step, the point the next one, the same names
  step-oncify : ∀ {Es g X A B S U′} {k : Codeᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {i}
                  {lam : Lam many g X A B} {x : MV X} {a : MV A} {os : Stk S} {n σ}
              → (V : VRelated (oncify ⨾ k) r (es ∥ mpair (mfn i lam x) a ∷ˢ os) n σ)
              → Σ (VRelated k r (es ∥ mpair (mfn i (once-of lam) x) a ∷ˢ os) n σ) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
  step-oncify
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , bl) ; v-kr = kr ; v-run = ru } =
    record
      { v-θ    = θ
      ; v-pt   = vp-low ρ (Next.L′ Nx)
      ; v-here = trans hc (Next.at Nx) , hb , hf , (pe , (valN-once na pv , po)) , bl
      ; v-kr   = kr
      ; v-run  = ru } , refl
    where
      Nx = nextAt F L tt

  -- ★ step₀'s case at oncify: the machine stays
  land-oncify : ∀ {Es g X A B S U′} {k : Codeᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {i}
                  {lam : Lam many g X A B} {x : MV X} {a : MV A} {os : Stk S} {n σ h k₀}
              → InvI (es ∥ mpair (mfn i lam x) a ∷ˢ os) r n h
              → BaseR (oncify ⨾ k) r (es ∥ mpair (mfn i lam x) a ∷ˢ os) n σ k₀
              → Land (StepI.i-oncify {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n}) σ k₀
  land-oncify {k = k} {r} {es} {i} {lam} {x} {a} {os} {n} inv (base V (_ , hfk) inj hfr fok) =
    stayL st
      (base W hfk
         (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW) (inj-keep st (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′))
         hfr fok)
      refl refl
    where
      st = StepI.i-oncify {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n}
      W  = proj₁ (step-oncify V)
      θW = proj₂ (step-oncify V)
