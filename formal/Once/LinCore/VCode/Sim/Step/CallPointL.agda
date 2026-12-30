-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.CallPointL — plan 0.159 arm 5 (list-map) B2(c): ★ A CALL POINT AT A LIST ANSWER, THE
-- CALLER'S SIDE (`Sim.Step.CallPoint`'s, the answer a list's one word, as `Sim.Step.SitePoint`'s `sw-mu`). At a related
-- call (`call κ ⨾ k`) of a fold whose answer is a list, the machine is at `vcall g as (c ∷ []) ⨾ cK`, the arguments'
-- names hold the viewed entry's and the operand's words; whatever the callee does to the memory, the caller is related
-- at the next point with the result's word at `c`: its cells at a new placement θ′ that puts every held id where θ did,
-- the allocator grown, the heap written off the caller's other values (`afterL`).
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
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Sim.Step.CallPointL
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; Id)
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
import Once.LinCore.VCode.Sim.AllocKeepsWords

module SCL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; callJNext; codeOf; plainAt; plainCode; plainFin; plainOk)
  open Md U ncty using (lowM)
  open Lowering U ncty using (callJ; lowC; nullK)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; freshV-ge; freshV-below; gets-sets-fresh)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; BelowA; envN-sets; stkN-sets; envN-see; belowA-up)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; envN-frame; stkN-frame; AllE; AllS)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; kr-frame; AllR)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)

  -- ★ a related call point of a list answer, the caller's side
  record AtCallL {E Es S U′ A F} (κ : Key (bsig (just E) A (μt F))) (k : Codeᴵ (E ∷ Es ∣ μt F ∷ S) U′) (r : Ret U′ T₀)
                 (es : Slots (E ∷ Es)) (v : MV A) (os : Stk S) (σ : VState) (θ : Id → ℕ) : Set where
    field
      κ∈   : (bsig (just E) A (μt F) , κ) ∈ allK U
      aE aV : Nm
      c    : ℕ
      cK   : VCode ℕ
      at-code : VState.code σ ≡ vcall (nameOf (idx κ∈)) (aE ++ aV) (c ∷ []) ⨾ cK
      argE : ValN (rdOf θ σ) (VState.env σ) aE (see es)
      argV : ValN (rdOf θ σ) (VState.env σ) aV v
      afterL : ∀ (θ′ : Id → ℕ) {al₁} → Grow (Mem.alloc (VState.vmem σ)) al₁
             → AllE (Agree θ θ′) es → AllS (Agree θ θ′) os → AllR (Agree θ θ′) r
             → ∀ (x : MV (μt F)) (w : W) (m′ : Mem) {L} n′
             → VV (θ′ , LocState.heapMem (Mem.loc m′) , Mem.alloc m′) x (w ∷ [])
             → Frm (heapOf σ) (LocState.heapMem (Mem.loc m′)) al₁ (Mem.alloc m′) L
             → OffE θ′ L es → OffS θ′ L os → OffR θ′ L r → LocState.halted (Mem.loc m′) ≡ false
             → VRelated k r (es ∥ x ∷ˢ os) n′
                 (vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) c w) m′ (VState.stack σ))
      afterL-θ : ∀ θ′ {al₁} gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → VRelated.v-θ (afterL θ′ {al₁} gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′) ≡ θ′

  at-callL : ∀ {E Es S U′ A F} {κ : Key (bsig (just E) A (μt F))} {k : Codeᴵ (E ∷ Es ∣ μt F ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (E ∷ Es)} {v : MV A} {os : Stk S} {n σ}
           → flatK? κ ≡ nothing → nullK κ ≡ false
           → (V : VRelated (call κ ⨾ k) r (es ∥ v ∷ˢ os) n σ) → AtCallL κ k r es v os σ (VRelated.v-θ V)
  at-callL {E = E} {Es = Es} {κ = κ} {k = k} {es = es} {v} {os} {σ = σ} nf nk
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pV , pOs)) , ((bE , bEs) , (bV , bOs))) ; v-kr = kr ; v-run = ru } =
    record
      { κ∈ = ei ; aE = nE ; aV = nV ; c = c₀ ; cK = codeOf F (Next.L′ Nx)
      ; at-code = trans hc (trans (plainCode F L pp) (trans (cong (λ q → proj₁ (callJ nm κ (idx ei) K σL q)) nf) (Next.at Nx)))
      ; argE = envN-see nE nEs es pe
      ; argV = pV
      ; afterL = λ θ′ gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → record
          { v-θ    = θ′
          ; v-pt   = vp-low ρ (Next.L′ Nx)
          ; v-here = refl , hb , hf
                   , ( envN-sets c₀ (c₀ ∷ []) (w ∷ []) (nE ∷ nEs) es ((bE , bEs)) (freshV-ge 1 c₀)
                         (envN-frame fm (nE ∷ nEs) es oe (envN-grow gr (nE ∷ nEs) es ae pe))
                     , ( (w ∷ [] , gets-sets-fresh (VState.env σ) 1 c₀ (w ∷ []) refl , vv)
                       , stkN-sets c₀ (c₀ ∷ []) (w ∷ []) nOs os bOs (freshV-ge 1 c₀) (stkN-frame fm nOs os os′ (stkN-grow gr nOs os as pOs)) ) )
                   , ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                     , (freshV-below 1 c₀ , belowA-up {c = c₀} nOs bOs up) )
          ; v-kr   = subst (λ κ′ → KR _ _ κ′ _ _) (sym (Next.kk Nx)) (kr-frame fm or (kr-grow gr ar kr))
          ; v-run  = hm′ }
      ; afterL-θ = λ θ′ gr ae as ar x w m′ {L} n′ vv fm oe os′ or hm′ → refl }
    where
      pp = plainAt F L refl refl refl
      c₀ = St.fresh σL
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowM nm′ k ec kk σ′
      Nx = callJNext F nm κ (idx ei) ec kk (plainOk F L pp) σL nothing nk (subst (λ q → Fin σL (proj₂ (callJ nm κ (idx ei) K σL q)) F) nf (plainFin F L pp))
      up : c₀ ≤ suc c₀
      up = Data.Nat.Properties.n≤1+n c₀
