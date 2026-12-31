-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.ArmNext — plan 0.159, ana Part B, B3: ★ A WHILE'S ARM'S LAST `inr`, then only pops: the
-- round again. The machine moves the next state to the loop's names and stands at the rotated test, the round owed.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; m≤n+m)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Function.Base using (case_of_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; module LocState)

module Once.LinCore.VCode.Sim.Step.ArmNext
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (_⊕t_; One; Defs; LTm; linr)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; prim; loop; case)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_; loops)
open import Once.LinCore.Image.Configurations fmt bw using (Cfg; Slots; Stk; _∥_; _∣_; _∷ˢ_)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minr)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (Mute; mute-na)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; inr-inv)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md)
open import Once.LinCore.VCode.Compile.While fmt bw using (Pops; popsC; nextOK; movOK)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nms; Nm; _∥ₙ_; Kont; module Lowering; St; module St)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ; module In)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step; module Machine)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (s-here)
open import Once.LinCore.VCode.Sim.Step.ArmJump fmt ans bw using (∧-l; ∧-r)
import Once.LinCore.VCode.Sim.Step.ArmJump
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Compile.While
import Once.LinCore.VCode.Arm.Recursion.Moves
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
  open Lowering U ncty using (lowArm; lowT₂; movesT; flatN; isPops; withTop; topO)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (SizedN; VRelated; module VRelated; T₀; vp-low; kr-while; wm-arm; wm-t₂; InT; moved; rdOf; fk; keep-by; frame-keep)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L P using (Land; module Land; land)
  open At U ncty using (vlow; pre-fst; fin-pre)
  open Md U ncty using (mK; mT₁; mT₂; mArm; if-true)
  open Once.LinCore.VCode.Sim.Step.InjFuse.IF fmt ans bw {FS} ds f ldConst fr wordOf P using (InA)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (CfgN; BelowN)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (logOf)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (cfgN-gets; cfgN-sized)
  open Once.LinCore.VCode.Sim.Step.ArmJump.AJ fmt ans bw {FS} ds f ldConst fr wordOf P using (cfg-same; flat-len; belowB-all; flat-below)
  open Once.LinCore.VCode.Arm.Recursion.Moves.MV fmt ans bw {FS} U ncty wordOf ldConst fr P using (movC; moves-run; module MovesOut)
  open Once.LinCore.VCode.Sim.Step.ArmPops.AE fmt ans bw {FS} ds f ldConst fr wordOf P using (popT; lowC-pops; envN-pops; belowE-pops)

  ------------------------------------------------------------------------
  -- 4. ★ inr, THE ROUND AGAIN: the image pops, returns from the round, takes its case back to the loop and enters it;
  -- the machine moves the next state to the loop's names (or keeps it where it is) and stands at the rotated test, the
  -- round owed (`Sim.Base.Debt`)
  ------------------------------------------------------------------------

  -- the arm's last `inr`, then only pops: the moves, then the test
  armNext-eq : ∀ {Δ} {ds′ : Defs Δ} {Es E Es₀ A B S} (l₁ l₂ : ℕ) (x : Kont (E ∷ Es₀ ∣ B ∷ S))
                 (cR : Codeᴵ (E ∷ Es₀ ∣ A ∷ S) (E ∷ Es₀ ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es₀ ∣ A ∷ S))
                 (en : All (λ _ → Nm) Es) (na : Nm) (on : All (λ _ → Nm) S) (q : Pops Es (E ∷ Es₀)) ei ek σ
             → lowArm l₁ l₂ x cR evR nC (en ∥ₙ (na ∷ on)) (prim ds′ (linr {A = B} {B = A}) ⨾ popsC q) (ei , ek) σ
               ≡ movesT nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN (popT A q en na on)) (popT A q en na on) σ
  armNext-eq {A = A} l₁ l₂ x cR evR nC en na on q ei ek σ =
    trans (if-true (isPops (popsC q)) (pops-ok q))
          (lowC-pops q (en ∥ₙ (na ∷ on)) ek
             (λ nA σ′ → movesT nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN (withTop {B = A} nA (topO nA))) (withTop {B = A} nA (topO nA)) σ′) σ)

  -- the machine at the rotated test: its names, its code's equation, the run there
  record Again {F : St} {E Es A B S} (l₁ l₂ : ℕ) (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (σA : St)
               (rd : _) (m : Cfg (E ∷ Es ∣ A ∷ S)) (σ : VState) : Set where
    field
      nN   : Nms (E ∷ Es ∣ A ∷ S)
      fin  : Fin σA (proj₂ (lowT₂ l₁ l₂ nN cR evR σA)) F
      N    : ℕ
      e′   : Env
      run  : stepsS P N σ ≡ record σ { code = proj₁ (lowT₂ l₁ l₂ nN cR evR σA) ; env = e′ }
      cfg  : CfgN rd e′ nN m
      bel  : BelowN (St.fresh σA) nN
      tr   : Tr N σ

  private
    ite-t : ∀ {X : Set} {b : Bool} {x y : X} → b ≡ true → (if b then x else y) ≡ x
    ite-t refl = refl

    ite-f : ∀ {X : Set} {b : Bool} {x y : X} → b ≡ false → (if b then x else y) ≡ y
    ite-f refl = refl

    at-code : ∀ (σ : VState) {c} → VState.code σ ≡ c → σ ≡ record σ { code = c }
    at-code σ refl = refl

  again : ∀ {F E Es A B S rd m σ} (l₁ l₂ : ℕ) (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC nT : Nms (E ∷ Es ∣ A ∷ S)) σA
        → SizedN nC → VState.code σ ≡ proj₁ (movesT nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN nT) nT σA)
        → Fin σA (proj₂ (movesT nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN nT) nT σA)) F
        → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
        → CfgN rd (VState.env σ) nT m → BelowN (St.fresh σA) nT
        → Again {F} l₁ l₂ cR evR σA rd m σ
  again {F} {rd = rd} {m} {σ} l₁ l₂ cR evR nC nT σA sC hc fi ru cf bl =
    bsplitT (nextOK (St.fresh σA) (flatN nC) (flatN nT))
      (λ g →
        let mo = ∧-l (movOK (flatN nC) (flatN nT)) g
            eq = ite-t g
            is = movC (Once.LinCore.VCode.Compile.While.moved fmt bw (flatN nC) (flatN nT))
            t  = lowT₂ l₁ l₂ nC cR evR σA
            CG = cfgN-gets nT m cf
            sT = cfgN-sized nT m cf
            hc′ = trans hc (trans (cong proj₁ eq) (pre-fst F is t))
            M  = moves-run (VState.frame σ) (VState.blocks σ) (proj₁ t) (VState.stack σ) (VState.env σ) (VState.vmem σ)
                   (flatN nC) (flatN nT) ru mo (flat-len nC nT sC sT) (proj₂ CG)
        in record { nN = nC ; fin = fin-pre F is t (subst (λ z → Fin σA (proj₂ z) F) eq fi)
                  ; N = MovesOut.N M ; e′ = MovesOut.e′ M
                  ; run = trans (cong (stepsS P (MovesOut.N M)) (at-code σ hc′)) (MovesOut.run M)
                  ; cfg = cfg-same nT nC m sT sC (proj₂ CG) (MovesOut.get M) cf
                  ; bel = flat-below nC (belowB-all (St.fresh σA) (flatN nC) (∧-r (movOK (flatN nC) (flatN nT)) g))
                  ; tr = subst (Tr (MovesOut.N M)) (sym (at-code σ hc′)) (MovesOut.tr M) })
      (λ g → record { nN = nT ; fin = subst (λ z → Fin σA (proj₂ z) F) (ite-f g) fi ; N = 0 ; e′ = VState.env σ
                    ; run = at-code σ (trans hc (cong proj₁ (ite-f g))) ; cfg = cf ; bel = bl ; tr = tr-0 })

  private
    one-loop : ∀ c k → ((if c then 1 else 0) + 0) + k ≤ suc k
    one-loop true  k = ≤-refl
    one-loop false k = n≤1+n k

    -- a relation moved back along a machine equation, its placement and its point's walk kept (`Relation.moved`)
    movedT : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ₁ σ₂ : VState} → σ₁ ≡ σ₂ → (V : VRelated c r m n σ₂)
           → Σ (VRelated c r m n σ₁) λ W → (VRelated.v-θ W ≡ VRelated.v-θ V) × (InT (VRelated.v-pt V) → InT (VRelated.v-pt W))
    movedT refl V = V , refl , (λ t → t)

    next-core : ∀ {Δ} {ds′ : Defs Δ} {Es Es′ A B S} {r : Ret (Es′ ∣ (B ⊕t A) ∷ S) T₀} {es : Slots Es} {a : MV A} {w : MV (B ⊕t A)}
                  {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
              → (q : Pops Es Es′) → (R : Run ds′ (linr {A = B} {B = A}) mone a n (gives w n′) t)
              → (w ≡ minr a) × (n′ ≡ n) × All Mute t → InvI (es ∥ a ∷ˢ os) r n h
              → (b : BaseR (prim ds′ (linr {A = B} {B = A}) ⨾ popsC {O = (B ⊕t A) ∷ S} q) r (es ∥ a ∷ˢ os) n σ k₀)
              → InA (VRelated.v-pt (BaseR.rel b))
              → ((La : Land (StepI.i-prim {k = popsC q} {r = r} {es = es} {os = os} R) σ (suc k₀))
                 → InT (VRelated.v-pt (BaseR.rel (Land.base′ La))) → X) → X
    next-core {ds′ = ds′} {A = A} {es = es} {a = a} {os = os} {n = n} {σ = σ} {k₀ = k₀} q R (refl , refl , mt) inv
      (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (na ∷ on)) (ei , ek) (mArm l₁ l₂ x xg cR evR nC) ok σA fi)
                   ; v-here = (hc , hb , hfm , (ce , co) , (be , bo))
                   ; v-kr = kr-while {cnt = cnt} {k′ = k′} _ Lw@(vlow nmL (eb , ekL) mL okL σL fiL) wl sz (wm-arm AB) krL
                   ; v-run = ru }
            hf inj ((hfk , (hfb , hfk′)) , hfr₀) fok) ia toT =
        let nT  = popT A q en na on
            eqL = armNext-eq {ds′ = ds′} l₁ l₂ x cR evR nC en na on q ei ek σA
        in
        -- (PERFORMANCE.md 1.1, 5 and 13: the landing at variables — the run to the test, the image's path)
        case again {F} {rd = rdOf θ σ} {m = popSl q es ∥ a ∷ˢ os} {σ = σ} l₁ l₂ cR evR nC nT σA sz
                    (trans hc (cong proj₁ eqL)) (subst (λ z → Fin σA (proj₂ z) F) eqL fi) ru
                    (envN-pops q en es ce , co) (belowE-pops q en be , bo)
        of λ G →
        case withLoops (popsI q es) (popsI-loops q es) (StepI.i-reti ⟫ (StepI.i-case₂ ⟫ (StepI.i-loop {cnt = cnt} {body = cR} {k = k′} ⟫ done))) of λ PL →
        let path = proj₁ PL
            lp   = proj₂ PL
            ih   = InvI.i-h inv
            W    = record { v-θ = θ
                          ; v-pt = vp-low ρ (vlow (Again.nN G) evR (mT₂ l₁ l₂ cR) (∧-r cnt wl , s-here) σA (Again.fin G))
                          ; v-here = refl , hb , hfm , Again.cfg G , Again.bel G
                          ; v-kr = kr-while ρ Lw wl sz (wm-t₂ AB) krL ; v-run = ru }
            Eq   = Again.run G
        in case movedT Eq W of λ V →
          toT (land (Again.N G) (loops path + k₀) path refl
            (base (proj₁ V) hfb
              (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (proj₁ (proj₂ V)))
                 (inj-steps (StepI.i-prim R ⟫ path) ih (Data.List.Relation.Unary.All.Properties.++⁺ (mute-na mt) Data.List.Relation.Unary.All.[]) (inj ih) inv′))
              ((hfk , (hfb , hfk′)) , hfr₀) (frame-keep (keep-by {σ = σ} Eq (fk refl refl refl refl refl (λ _ _ → refl))) fok))
            refl
            (trans (cong logOf Eq) (log-mute _ mt))
            (≤-trans (subst (λ z → z + k₀ ≤ suc k₀) (sym lp) (one-loop cnt k₀)) (m≤n+m (suc k₀) _))
            (Again.tr G)) (proj₂ (proj₂ V) tt)
    next-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mK _ _) _ _ _) } _ _ _ _) () toT
    next-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) } _ _ _ _) () toT
    next-core q R _ inv (base record { v-pt = vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _) } _ _ _ _) () toT

  -- ★ inr then only pops: a landing at the rotated test, the round owed
  arm-next : ∀ {Δ} {ds′ : Defs Δ} {Es Es′ A B S} {r : Ret (Es′ ∣ (B ⊕t A) ∷ S) T₀} {es : Slots Es} {a : MV A} {w : MV (B ⊕t A)}
               {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
           → (q : Pops Es Es′) → (R : Run ds′ (linr {A = B} {B = A}) mone a n (gives w n′) t) → InvI (es ∥ a ∷ˢ os) r n h
           → (b : BaseR (prim ds′ (linr {A = B} {B = A}) ⨾ popsC {O = (B ⊕t A) ∷ S} q) r (es ∥ a ∷ˢ os) n σ k₀)
           → InA (VRelated.v-pt (BaseR.rel b))
           → ((La : Land (StepI.i-prim {k = popsC q} {r = r} {es = es} {os = os} R) σ (suc k₀))
              → InT (VRelated.v-pt (BaseR.rel (Land.base′ La))) → X) → X
  arm-next q R inv b ia toT = next-core q R (inr-inv (prun R)) inv b ia toT
