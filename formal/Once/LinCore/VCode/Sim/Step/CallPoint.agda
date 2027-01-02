-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.CallPoint (was `VStepCall`, T4b) — plan 0.159 R2b (D695): ★ A CALL POINT, THE
-- CALLER'S SIDE. At a related call (`call κ ⨾ k`, an environment-viewing
-- block returning an `Int`), the machine is at `vcall g as (c ∷ []) ⨾ cK`,
-- the arguments' names hold the viewed entry's and the operand's words; and
-- whatever the callee does to the memory, if it only frees blocks no other
-- value of the caller holds (`VCode.Sim.FreeKeepsWords.Frm`, `Off*`), the caller is related
-- at the next point with the result's word at the fresh name `c`: what
-- the sum arm's call (`VCode.Arm.Monoid.Function.callRun`) gives.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Bool.Base using (false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst; cong)
open import Data.Unit.Base using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Sim.Step.CallPoint
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Bt; LTy; _⊕t_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack

module SC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; callJNext; codeOf; plainAt; plainCode; plainFin; plainOk)
  open Lowering U ncty using (callJ; lowC; nullK)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; freshV-ge; freshV-below; gets-sets-fresh)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; BelowA; envN-sets; stkN-sets; envN-see; belowA-up)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; kr-frame)

  -- (T3b S6a, D769) a result of one word: an `Int` (the op form's arms), a `Unit + Unit` (the case form's)
  data OneW : LTy → Set where
    ow-int  : OneW (Bt int)
    ow-bool : OneW (One ⊕t One)

  -- ★ a related call point, the caller's side
  record AtCall {E Es S U′ A B} (κ : Key (bsig (just E) A B)) (k : Codeᴵ (E ∷ Es ∣ B ∷ S) U′) (r : Ret U′ T₀)
                (es : Slots (E ∷ Es)) (v : MV A) (os : Stk S) (σ : VState) (θ : Id → ℕ) : Set where
    field
      g    : CanonicalName
      -- (D701) the callee: the universe's block, called by its index's name
      κ∈   : (bsig (just E) A B , κ) ∈ allK U
      g-at : g ≡ nameOf (idx κ∈)
      aE aV : Nm
      c    : ℕ
      cK   : VCode ℕ
      at-code : VState.code σ ≡ vcall g (aE ++ aV) (c ∷ []) ⨾ cK
      argE : ValN (rdOf θ σ) (VState.env σ) aE (see es)
      argV : ValN (rdOf θ σ) (VState.env σ) aV v
      -- whatever the callee leaves, framed off the caller's other values, the result (any value whose words
      -- are one word `w`, whatever the memory) at `c`
      after : ∀ (x : MV B) (w : W) → (∀ {R} → VV R x (w ∷ [])) → (m′ : Mem) → ∀ {L} n′
            → Frm (heapOf σ) (LocState.heapMem (Mem.loc m′)) (Mem.alloc (VState.vmem σ)) (Mem.alloc m′) L
            → OffE θ L es → OffS θ L os → OffR θ L r → LocState.halted (Mem.loc m′) ≡ false
            → VRelated k r (es ∥ x ∷ˢ os) n′
                (vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) c w) m′ (VState.stack σ))
      -- (D706) the ids' places are the caller's
      after-θ : ∀ (x : MV B) w (vv : ∀ {R} → VV R x (w ∷ [])) (m′ : Mem) {L} n′ fm oe os′ or hm′ → VRelated.v-θ (after x w vv m′ {L} n′ fm oe os′ or hm′) ≡ θ

  at-call : ∀ {E Es S U′ A B} {κ : Key (bsig (just E) A B)} {k : Codeᴵ (E ∷ Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots (E ∷ Es)} {v : MV A} {os : Stk S} {n σ}
          → OneW B → flatK? κ ≡ nothing → nullK κ ≡ false
          → (V : VRelated (call κ ⨾ k) r (es ∥ v ∷ˢ os) n σ) → AtCall κ k r es v os σ (VRelated.v-θ V)
  at-call {E = E} {Es = Es} {κ = κ} {k = k} {es = es} {v} {os} {σ = σ} ow-int nf nk
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pV , pOs)) , ((bE , bEs) , (bV , bOs))) ; v-kr = kr ; v-run = ru } =
    record
      { g = _ ; κ∈ = ei ; g-at = refl ; aE = nE ; aV = nV ; c = c₀ ; cK = codeOf F (Next.L′ Nx)
      ; at-code = trans hc (trans (plainCode F L pp) (trans (cong (λ q → proj₁ (callJ nm κ (idx ei) K σL q)) nf) (Next.at Nx)))
      ; argE = envN-see nE nEs es pe
      ; argV = pV
      ; after = λ x w vv m′ {L} n′ fm oe os′ or hm′ → record
          { v-θ    = θ
          ; v-pt   = vp-low ρ (Next.L′ Nx)
          ; v-here = refl , hb , hf
                   , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                         (envN-frame fm (nE ∷ nEs) es oe pe)
                     , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                       , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ pOs) ) )
                   , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                     , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
          ; v-kr   = subst (λ κ′ → KR _ _ κ′ _ _) (sym (Next.kk Nx)) (kr-frame fm or kr)
          ; v-run  = hm′ }
      ; after-θ = λ x w vv m′ {L} n′ fm oe os′ or hm′ → refl }
    where
      pp = plainAt F L refl refl refl
      c₀ = St.fresh σL
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → Md.lowM U ncty nm′ k ec kk σ′
      -- (B2) a call is lowered as itself in every walk
      -- (G1) not a flat copy: the call's code (over variables, D701)
      Nx = callJNext F nm κ (idx ei) ec kk (plainOk F L pp) σL nothing nk (subst (λ q → Fin σL (proj₂ (callJ nm κ (idx ei) K σL q)) F) nf (plainFin F L pp))
      up : c₀ ≤ suc c₀
      up = Data.Nat.Properties.n≤1+n c₀
  at-call {E = E} {Es = Es} {κ = κ} {k = k} {es = es} {v} {os} {σ = σ} ow-bool nf nk
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pV , pOs)) , ((bE , bEs) , (bV , bOs))) ; v-kr = kr ; v-run = ru } =
    record
      { g = _ ; κ∈ = ei ; g-at = refl ; aE = nE ; aV = nV ; c = c₀ ; cK = codeOf F (Next.L′ Nx)
      ; at-code = trans hc (trans (plainCode F L pp) (trans (cong (λ q → proj₁ (callJ nm κ (idx ei) K σL q)) nf) (Next.at Nx)))
      ; argE = envN-see nE nEs es pe
      ; argV = pV
      ; after = λ x w vv m′ {L} n′ fm oe os′ or hm′ → record
          { v-θ    = θ
          ; v-pt   = vp-low ρ (Next.L′ Nx)
          ; v-here = refl , hb , hf
                   , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                         (envN-frame fm (nE ∷ nEs) es oe pe)
                     , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                       , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ pOs) ) )
                   , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                     , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
          ; v-kr   = subst (λ κ′ → KR _ _ κ′ _ _) (sym (Next.kk Nx)) (kr-frame fm or kr)
          ; v-run  = hm′ }
      ; after-θ = λ x w vv m′ {L} n′ fm oe os′ or hm′ → refl }
    where
      pp = plainAt F L refl refl refl
      c₀ = St.fresh σL
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → Md.lowM U ncty nm′ k ec kk σ′
      -- (B2) a call is lowered as itself in every walk
      -- (G1) not a flat copy: the call's code (over variables, D701)
      Nx = callJNext F nm κ (idx ei) ec kk (plainOk F L pp) σL nothing nk (subst (λ q → Fin σL (proj₂ (callJ nm κ (idx ei) K σL q)) F) nf (plainFin F L pp))
      up : c₀ ≤ suc c₀
      up = Data.Nat.Properties.n≤1+n c₀
