-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.ArmExit — plan 0.159, ana Part B, B3: ★ A WHILE'S ARM'S LAST `inl`, then only pops: the
-- exit. The injection is lowered as nothing (`Lower.lowArmI`): its payload stays at the sum's names.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (≤-refl; m≤n+m)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
import Data.List.Base
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Function.Base using (case_of_)
open import Data.List.Properties using (length-replicate)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Step.ArmExit
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (_⊕t_; One; Defs; LTm; linl)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; prim; loop; case)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_; stepsI-++; loops-++)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; Stk; _∥_; _∣_; _∷ˢ_)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.Core.Values fmt bw using (wsz; MV; mone; minl)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (Mute; mute-na)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; inl-inv)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md)
open import Once.LinCore.VCode.Compile.While fmt bw using (Pops; popsC)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nms; Nm; _∥ₙ_; Kont; module Lowering; St; module St)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ; module In)
open import Once.LinCore.VCode.Syntax fmt using (VFun; jmp; module Step; module Machine)
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Sim.Step.LoopDispatch
import Once.LinCore.VCode.Lowering.WhileExit
import Once.LinCore.VCode.Compile.While
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.InjFuse
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Trace.Residue
open import Once.LinCore.VCode.Sim.Step.ArmPops fmt ans bw using (popSl; popsI; popsI-loops; pops-ok; inj-steps; withLoops; log-mute; bsplitT)
import Once.LinCore.VCode.Sim.Step.ArmPops

module AE {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Lowering U ncty using (lowArm; flatN; isPops; withTop; topO; outsC)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; module VRelated; T₀; vp-low; kr-while; wm-arm; KR; moved; rdOf; fk; keep-by; frame-keep)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L P using (Land; module Land; land)
  open At U ncty using (vlow; exitW)
  open Md U ncty using (Mode; mK; mT₁; mT₂; mArm; lowM; plain-ok; plainNI; if-true)
  open Once.LinCore.VCode.Sim.Step.InjFuse.IF fmt ans bw {FS} ds f ldConst fr wordOf P using (InA)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-0; tr-1; res-code)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (CfgN; BelowN)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; blockAt)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (logOf; bAt-blockAt)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (cfgN-gets; cfg-fresh; freshS-below; jmp-at; jump-at)
  open Once.LinCore.VCode.Sim.Step.LoopDispatch.SD fmt ans bw {FS} ds f ldConst fr wordOf P using (withTop-sized)
  open Once.LinCore.VCode.Lowering.WhileExit.WX fmt bw using (module ExitAt; whileExit)
  open Once.LinCore.VCode.Sim.Step.ArmPops.AE fmt ans bw {FS} ds f ldConst fr wordOf P using (popT; lowC-pops; envN-pops; belowE-pops)

  ------------------------------------------------------------------------
  -- 3. ★ inl, THE EXIT: the image pops, returns from the round, takes its exit; the machine still, the exit inline, or
  -- jumps to the exit's block (`Lowering.WhileExit`)
  ------------------------------------------------------------------------

  private
    exitW-in : ∀ {E Es B S T} (F : _) (k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T) ek m x o → o ≡ true → ∀ nT σ
             → exitW F k′ ek m x o nT σ ≡ lowM nT k′ ek m σ
    exitW-in F k′ ek m x true refl nT σ = refl

    exitW-out : ∀ {E Es B S T} (F : _) (k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T) ek m x o → o ≡ false → ∀ nT σ
              → exitW F k′ ek m x o nT σ ≡ (jmp x (flatN nT) , σ)
    exitW-out F k′ ek m x false refl nT σ = refl

    kr-eq : ∀ {rd ρ U′} {m m′ : Mode U′} {r st} → m′ ≡ m → KR rd ρ m r st → KR rd ρ m′ r st
    kr-eq refl k = k

  -- the arm's last `inl`, then only pops: the exit, at the payload's names past the pops
  armEnd-eq : ∀ {Δ} {ds′ : Defs Δ} {Es E Es₀ A B S} (l₁ l₂ : ℕ) (x : Kont (E ∷ Es₀ ∣ B ∷ S))
                (cR : Codeᴵ (E ∷ Es₀ ∣ A ∷ S) (E ∷ Es₀ ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es₀ ∣ A ∷ S))
                (en : All (λ _ → Nm) Es) (na : Nm) (on : All (λ _ → Nm) S) (q : Pops Es (E ∷ Es₀)) ei ek σ
            → lowArm l₁ l₂ x cR evR nC (en ∥ₙ (na ∷ on)) (prim ds′ (linl {A = B} {B = A}) ⨾ popsC q) (ei , ek) σ
              ≡ x (popT B q en na on) σ
  armEnd-eq {B = B} l₁ l₂ x cR evR nC en na on q ei ek σ =
    trans (if-true (isPops (popsC q)) (pops-ok q)) (lowC-pops q (en ∥ₙ (na ∷ on)) ek (λ nE σ′ → x (withTop {B = B} nE (topO nE)) σ′) σ)

  private
    exit-core : ∀ {Δ} {ds′ : Defs Δ} {Es Es′ A B S} {r : Ret (Es′ ∣ (B ⊕t A) ∷ S) T₀} {es : Slots Es} {a : MV B} {w : MV (B ⊕t A)}
                  {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
              → (q : Pops Es Es′) → (R : Run ds′ (linl {A = B} {B = A}) mone a n (gives w n′) t)
              → (w ≡ minl a) × (n′ ≡ n) × All Mute t → InvI (es ∥ a ∷ˢ os) r n h
              → (b : BaseR (prim ds′ (linl {A = B} {B = A}) ⨾ popsC {O = (B ⊕t A) ∷ S} q) r (es ∥ a ∷ˢ os) n σ k₀)
              → InA (VRelated.v-pt (BaseR.rel b))
              → (Land (StepI.i-prim {k = popsC q} {r = r} {es = es} {os = os} R) σ k₀ → X) → X
    exit-core {ds′ = ds′} {B = B} {es = es} {a = a} {os = os} {σ = σ} {k₀ = k₀} q R (refl , refl , mt) inv
      (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (na ∷ on)) (ei , ek) (mArm l₁ l₂ x xg cR evR nC) ok σA fi)
                   ; v-here = (hc , hb , hfm , (ce , co) , (be , bo))
                   ; v-kr = kr-while {cnt = cnt} {k′ = k′} _ Lw@(vlow nmL (eb , ekL) mL okL σL fiL) wl sz (wm-arm AB) krL
                   ; v-run = ru }
            hf inj ((hfk , hfl) , hfr₀) fok) ia toL =
      bsplitT (outsC cR Data.Nat.≡ᵇ 1) (λ eo →
        let nT  = popT B q en na on
            eqL = trans (armEnd-eq l₁ l₂ x cR evR nC en na on q ei ek σA)
                        (exitW-in F k′ ekL mL (Data.List.Base.length (St.blks σL)) (outsC cR Data.Nat.≡ᵇ 1) eo nT σA)
            ok′ = plain-ok mL (loop {cnt = cnt} cR) k′ ekL (plainNI mL {i = loop {cnt = cnt} cR} {c = k′} {ec = ekL} refl refl refl) okL
            fi′ = subst (λ z → Fin σA (proj₂ z) F) eqL fi
            path = stepsI-++ (popsI q es) (StepI.i-reti ⟫ (StepI.i-case₁ ⟫ done))
            ih  = InvI.i-h inv
            inj′ = λ {h′} inv′ → inj-steps (StepI.i-prim R ⟫ path) ih (Data.List.Relation.Unary.All.Properties.++⁺ (mute-na mt) Data.List.Relation.Unary.All.[])
                                            (inj ih) {h′} inv′
        in toL (land 0 k₀ path refl
                 (base (record { v-θ = θ ; v-pt = vp-low ρ (vlow nT ekL mL ok′ σA fi′)
                               ; v-here = (trans hc (cong proj₁ eqL) , hb , hfm , (envN-pops q en es ce , co) , (belowE-pops q en be , bo))
                               ; v-kr = krL ; v-run = ru })
                       hfk inj′ hfr₀ fok)
                 (sym (cong (_+ k₀) (trans (loops-++ (popsI q es) (StepI.i-reti ⟫ (StepI.i-case₁ ⟫ done))) (cong (_+ 0) (popsI-loops q es)))))
                 (log-mute _ mt) ≤-refl (tr-0 {σ})))
        (λ eo →
        let nT  = popT B q en na on
            xb  = Data.List.Base.length (St.blks σL)
            hj  = trans hc (cong proj₁ (trans (armEnd-eq l₁ l₂ x cR evR nC en na on q ei ek σA)
                                              (exitW-out F k′ ekL mL xb (outsC cR Data.Nat.≡ᵇ 1) eo nT σA)))
        in case whileExit U ncty F Lw wl eo of λ XA →
        case withLoops (popsI q es) (popsI-loops q es) (StepI.i-reti ⟫ (StepI.i-case₁ ⟫ done)) of λ PL →
        let Lx  = ExitAt.Lx XA
            tm  = withTop {B = B} nmL (Data.List.Base.replicate (wsz B) 0)
            stm = withTop-sized {B = B} nmL (Data.List.Base.replicate (wsz B) 0) sz (length-replicate (wsz B))
            cf  = (envN-pops q en es ce , co)
            CG  = cfgN-gets nT (popSl q es ∥ a ∷ˢ os) cf
            eb′ = trans (cong (λ z → blockAt z xb) hb) (trans (sym (bAt-blockAt (St.blks F) xb)) (ExitAt.blk XA))
            Eq  = trans (jmp-at σ hj ru) (jump-at σ xb (flatN nT) eb′ (proj₂ CG))
            W   = record { v-θ = θ ; v-pt = vp-low ρ Lx
                         ; v-here = refl , hb , hfm
                                  , subst (λ z → CfgN (rdOf θ σ) (sets (VState.env σ) (flatN z) (proj₁ CG)) z (popSl q es ∥ a ∷ˢ os)) (sym (ExitAt.nx XA))
                                          (cfg-fresh tm nT (ExitAt.tx XA) (popSl q es ∥ a ∷ˢ os) stm cf)
                                  , subst₂ (λ c z → BelowN c z) (sym (ExitAt.fx XA)) (sym (ExitAt.nx XA)) (freshS-below tm (ExitAt.tx XA))
                         ; v-kr = kr-eq (ExitAt.mx XA) krL ; v-run = ru }
            path = proj₁ PL
            ih   = InvI.i-h inv
        in case moved Eq W of λ V →
          toL (land 1 k₀ path refl
            (base (proj₁ V) hfk
              (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (proj₂ V))
                 (inj-steps (StepI.i-prim R ⟫ path) ih (Data.List.Relation.Unary.All.Properties.++⁺ (mute-na mt) Data.List.Relation.Unary.All.[]) (inj ih) inv′))
              hfr₀ (frame-keep (keep-by {σ = σ} Eq (fk refl refl refl refl refl (λ _ _ → refl))) fok))
            (sym (cong (_+ k₀) (proj₂ PL)))
            (trans (cong logOf Eq) (log-mute _ mt)) (m≤n+m k₀ _) (tr-1 (λ _ → res-code σ hj tt))))
    exit-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mK _ _) _ _ _) } _ _ _ _) () toL
    exit-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) } _ _ _ _) () toL
    exit-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _) } _ _ _ _) () toL

  -- ★ inl then only pops: a landing at the loop's continuation
  arm-exit : ∀ {Δ} {ds′ : Defs Δ} {Es Es′ A B S} {r : Ret (Es′ ∣ (B ⊕t A) ∷ S) T₀} {es : Slots Es} {a : MV B} {w : MV (B ⊕t A)}
               {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
           → (q : Pops Es Es′) → (R : Run ds′ (linl {A = B} {B = A}) mone a n (gives w n′) t) → InvI (es ∥ a ∷ˢ os) r n h
           → (b : BaseR (prim ds′ (linl {A = B} {B = A}) ⨾ popsC {O = (B ⊕t A) ∷ S} q) r (es ∥ a ∷ˢ os) n σ k₀)
           → InA (VRelated.v-pt (BaseR.rel b))
           → (Land (StepI.i-prim {k = popsC q} {r = r} {es = es} {os = os} R) σ k₀ → X) → X
  arm-exit q R inv b ia toL = exit-core q R (inl-inv (prun R)) inv b ia toL
