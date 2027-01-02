-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.FlatCall — plan 0.159 T4d G1: ★ A FLAT COPY OR FREE, A STEP
-- THE MACHINE DOES NOT TAKE. At a related call of `kcopy A` or `kfree A` for a type of words
-- only (`VCode.Compile.Lower.FlatK`, `CoreOpt.Rewrite.wordsOnly`), the lowering emitted
-- nothing (`Lowering.callJ`/`callN`: the result is the view's names, or none). The image
-- runs the copy or free block whole (`Image.Simulation.copyS`/`freeS`): its path, io-free
-- and entering no loop, is held as the ahead relation's (`VCode.Sim.AheadRun.ahead-step`,
-- as the sum fold's arm, D674/D685); the machine stays where it is and is related at the
-- path's end, the copy being its value (`copy-flat`) at the view's names, the free's unit
-- at none. The held cells are those before (`cnt-words`: no cell in such a value).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; T; _∧_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Sim.Land.FlatCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy; _⊗t_; _⊕t_)
open import Once.LinCore.CoreOpt.Rewrite fmt using (wordsOnly)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mct; copy; Trace; Id; freeAll)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; call; kcopy; kfree; halted; Key; BSig; module BSig; _⊳_;
  kbody1; kbodyω; kfold; kbfold; kobs; ktr1; ktrω; ktro; ktrc; ktrf)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; OutI; module OutI; loops; copyS; freeS)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (ios-erase)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw using (univ; module In; module ProgramW)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH; OwnR)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; ios; ios-weave; ios-freeAll)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh; inj-less)
open import Once.LinCore.VCode.Sim.AheadRun fmt ans bw using (ahead-step)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Arm.Monoid.Step fmt ans bw using (uncons; uc; clen)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (FlatK; fcopy; ffree; flatK?; flatIf; _∥ₙ_; module Lowering)
open import Once.LinCore.VCode.Compile.While fmt bw using (quietK)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin)
open import Once.LinCore.Lower fmt bw using (idx)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Trace.Residue

------------------------------------------------------------------------
-- 1. ★ A VALUE OF WORDS ONLY: its copy is itself, it holds no cell
------------------------------------------------------------------------

private
  ∧-l : ∀ a {b} → T (a ∧ b) → T a
  ∧-l true  t = tt

  ∧-r : ∀ a {b} → T (a ∧ b) → T b
  ∧-r true  t = t

copy-flat : ∀ {A} → T (wordsOnly A) → (v : MV A) (n : ℕ) → copy v n ≡ (v , n , [])
copy-flat w mone n = refl
copy-flat {A ⊗t B} w (mpair a b) n =
  trans (cong (λ q → mpair (proj₁ q) (proj₁ (copy b (proj₁ (proj₂ q)))) , proj₁ (proj₂ (copy b (proj₁ (proj₂ q))))
                     , proj₂ (proj₂ q) ++ proj₂ (proj₂ (copy b (proj₁ (proj₂ q)))))
              (copy-flat (∧-l (wordsOnly A) w) a n))
        (cong (λ q → mpair a (proj₁ q) , proj₂ q) (copy-flat (∧-r (wordsOnly A) w) b n))
copy-flat {A ⊕t B} w (minl a) n = cong (λ q → minl (proj₁ q) , proj₂ q) (copy-flat (∧-l (wordsOnly A) w) a n)
copy-flat {A ⊕t B} w (minr b) n = cong (λ q → minr (proj₁ q) , proj₂ q) (copy-flat (∧-r (wordsOnly A) w) b n)
copy-flat w (mbase x) n = refl
copy-flat w (mct x) n = cong (λ q → mct (proj₁ q) , proj₂ q) (copy-flat w x n)

cnt-words : ∀ {A} → T (wordsOnly A) → (v : MV A) (i : Id) → cnt v i ≡ 0
cnt-words w mone i = refl
cnt-words {A ⊗t B} w (mpair a b) i = cong₂ _+_ (cnt-words (∧-l (wordsOnly A) w) a i) (cnt-words (∧-r (wordsOnly A) w) b i)
cnt-words {A ⊕t B} w (minl a) i = cnt-words (∧-l (wordsOnly A) w) a i
cnt-words {A ⊕t B} w (minr b) i = cnt-words (∧-r (wordsOnly A) w) b i
cnt-words w (mbase x) i = refl
cnt-words w (mct x) i = cnt-words w x i

-- (plan 0.159, ana Part B, B3) a call a while's test may hold (`While.quietK`) is a flat copy or free
flatIf-just : ∀ {σ} {κ : Key σ} (b : Bool) (g : T b → FlatK κ) → b ≡ true → flatIf b g ≡ nothing → ⊥
flatIf-just true  g _ ()
flatIf-just false g () _

quiet-flat : ∀ {σ} (κ : Key σ) → quietK κ ≡ true → flatK? κ ≡ nothing → ⊥
quiet-flat (kcopy A)       q e = flatIf-just (wordsOnly A) fcopy q e
quiet-flat (kfree A)       q e = flatIf-just (wordsOnly A) ffree q e
quiet-flat (kbody1 _ _ _)  () _
quiet-flat (kbodyω _ _ _)  () _
quiet-flat (kfold _ _ _)   () _
quiet-flat (kbfold _ _ _ _) () _
quiet-flat (kobs _ _ _)    () _
quiet-flat (ktr1 _ _ _)    () _
quiet-flat (ktrω _ _ _)    () _
quiet-flat (ktro _ _ _)    () _
quiet-flat (ktrc _ _)      () _
quiet-flat (ktrf _ _)      () _

------------------------------------------------------------------------
-- 2. ★ THE LANDING
------------------------------------------------------------------------

module LF {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Lowering U ncty using (callJ; callN; lowC)
  open At U ncty using (vlow; callJNext; callNNext; module Next; plainAt; plainCode; plainFin; plainOk)
  open Md U ncty using (lowM; IsT)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; vp-low; InT)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; module Land; land)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (envN-see)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (vone)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (tr-0)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)


  -- ★ the path from the call's step on: the image's actual step is the predicted path's first (`ahead-step`)
  record Rest {sh U′ sh* U*} (c′ : Codeᴵ sh U′) (r′ : Ret U′ T₀) m′ n′ (c* : Codeᴵ sh* U*) (r* : Ret U* T₀) m* n*
              (t : Trace) : Set where
    constructor rest
    field
      {t₂}  : Trace
      path  : StepsI c′ r′ m′ n′ t₂ c* r* m* n*
      nio   : ios t₂ ≡ []
      zl    : loops path ≡ 0
      iot   : ios t ≡ []

  path-of : ∀ {σ′ : BSig} {Es S U′ sh U″} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
              {m m* n n* mt} {c′ : Codeᴵ sh U″} {r′ : Ret U″ T₀} {m′ n′ t}
          → CIn (call κ ⨾ k) → (k ≡ halted → ⊥)
          → (ps : StepsI (call κ ⨾ k) r m n mt k r m* n*) → ios mt ≡ [] → loops ps ≡ 0
          → StepI (call κ ⨾ k) r m n t c′ r′ m′ n′
          → Rest c′ r′ m′ n′ k r m* n* t
  path-of {k = k} C nh ps nio lz st =
    case uncons ps (Data.Nat.Properties.n<1+n (clen k)) of λ where
      (uc st₀ rs refl lps) →
        case ahead-step U C st₀ rs nio nh st of λ where
          (rs′ , el , e₂ , et) → rest rs′ e₂ (trans el (trans (sym lps) lz)) et

  -- ★ a flat copy: the view's value on top, at the view's names; (B3) in a while's test, landing there (`Next.kk`)
  land-copyT : ∀ {A Es S U′} {k : Codeᴵ (A ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀} {es : Slots (A ∷ Es)} {a : MV One}
                 {os : Stk S} {n σ h k₀} (w : T (wordsOnly A))
             → flatK? (kcopy A) ≡ just (fcopy w)
             → InvI (es ∥ a ∷ˢ os) r n h → CIn (call (kcopy A) ⨾ k) → (b : BaseR (call (kcopy A) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀)
             → Σ (Land (StepI.i-call {κ = kcopy A} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀)
                 λ La → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ La)))
  land-copyT {A = A} {k = k} {r = r} {es = es} {a = mone} {os = os} {n = n} {σ = σ} {h = h} {k₀ = k₀} w e inv C
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (p , ec) kk ok σL fi)
                 ; v-here = (hc , hb , hf , (pe , (_ , pOs)) , ((bE , bEs) , (_ , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr fok) =
    land 0 (loops (Rest.path R) + 0) (Rest.path R) (Rest.nio R) (base V′ hfk inj′ hfr fok) refl
         (sym (++-identityʳ _)) (subst (λ z → z + 0 ≤ _) (sym (Rest.zl R)) z≤n) (tr-0 {σ})
    , λ t → subst IsT (sym (Next.kk Nx)) t
    where
      pp = plainAt F L refl refl refl
      v = see es
      P : OutI (call (kcopy A) ⨾ k) r (es ∥ mone ∷ˢ os) n [] k r (es ∥ v ∷ˢ os) n 0
      P = subst (λ q → OutI (call (kcopy A) ⨾ k) r (es ∥ mone ∷ˢ os) n (proj₂ (proj₂ q)) k r (es ∥ proj₁ q ∷ˢ os) (proj₁ (proj₂ q)) 0)
                (copy-flat w v n) (copyS v {es = es} refl os {k = k} {r = r} n)
      R = path-of C (hf-nh hfk) (OutI.steps P) (trans (ios-weave (OutI.woven P)) (ios-erase [])) (OutI.lp P)
                  (StepI.i-call {κ = kcopy A} {k = k} {r = r} {es = es} {a = mone} {os = os} {n = n})
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowM nm′ k ec kk σ′
      fi′ : Fin σL (proj₂ (callJ nm (kcopy A) (idx p) K σL (just (fcopy w)))) F
      fi′ = subst (λ q → Fin σL (proj₂ (callJ nm (kcopy A) (idx p) K σL q)) F) e (plainFin F L pp)
      Nx = callJNext F nm (kcopy A) (idx p) ec kk (plainOk F L pp) σL (just (fcopy w)) tt fi′
      L′ = Next.L′ Nx
      V′ : VRelated k r (es ∥ v ∷ˢ os) n σ
      V′ = record
        { v-θ = θ ; v-pt = vp-low ρ L′
        ; v-here = trans hc (trans (plainCode F L pp) (cong (λ q → proj₁ (callJ nm (kcopy A) (idx p) K σL q)) e)) , hb , hf
                 , (pe , (envN-see nE nEs es pe , pOs)) , ((bE , bEs) , (bE , bOs))
        ; v-kr = kr ; v-run = ru }
      inj′ : ∀ {h′} → InvH (es ∥ v ∷ˢ os) r n h′ → Inj θ h′
      inj′ inv′ = inj-less (inj (InvI.i-h inv)) (λ i → Data.Nat.Properties.≤-reflexive
                    (trans (InvH.i-exact inv′ i)
                      (trans (cong (λ z → (own es i + (z + held os i)) + OwnR r i) (cnt-words w v i))
                             (sym (InvH.i-exact (InvI.i-h inv) i)))))

  -- ★ a flat free: the unit on top, at no names; (B3) in a while's test, landing there
  land-freeT : ∀ {A Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {a : MV A}
                 {os : Stk S} {n σ h k₀} (w : T (wordsOnly A))
             → flatK? (kfree A) ≡ just (ffree w)
             → InvI (es ∥ a ∷ˢ os) r n h → CIn (call (kfree A) ⨾ k) → (b : BaseR (call (kfree A) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀)
             → Σ (Land (StepI.i-call {κ = kfree A} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀)
                 λ La → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ La)))
  land-freeT {A = A} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n} {σ = σ} {h = h} {k₀ = k₀} w e inv C
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (nV ∷ nOs)) (p , ec) kk ok σL fi)
                 ; v-here = (hc , hb , hf , (pe , (_ , pOs)) , (be , (_ , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr fok) =
    land 0 (loops (Rest.path R) + 0) (Rest.path R) (Rest.nio R) (base V′ hfk inj′ hfr fok) refl
         (sym (++-identityʳ _)) (subst (λ z → z + 0 ≤ _) (sym (Rest.zl R)) z≤n) (tr-0 {σ})
    , λ t → subst IsT (sym (Next.kk Nx)) t
    where
      pp = plainAt F L refl refl refl
      P = freeS a os {k = k} {r = r} n
      R = path-of C (hf-nh hfk) (OutI.steps P)
                  (trans (ios-weave (OutI.woven P)) (trans (ios-erase (freeAll a)) (ios-freeAll a))) (OutI.lp P)
                  (StepI.i-call {κ = kfree A} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n})
      nm = en ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowM nm′ k ec kk σ′
      fi′ : Fin σL (proj₂ (callN nm (kfree A) (idx p) K σL (just (ffree w)))) F
      fi′ = subst (λ q → Fin σL (proj₂ (callN nm (kfree A) (idx p) K σL q)) F) e (plainFin F L pp)
      Nx = callNNext F nm (kfree A) (idx p) ec kk (plainOk F L pp) σL (just (ffree w)) tt fi′
      L′ = Next.L′ Nx
      V′ : VRelated k r (es ∥ mone ∷ˢ os) n σ
      V′ = record
        { v-θ = θ ; v-pt = vp-low ρ L′
        ; v-here = trans hc (trans (plainCode F L pp) (cong (λ q → proj₁ (callN nm (kfree A) (idx p) K σL q)) e)) , hb , hf
                 , (pe , (([] , refl , vone) , pOs)) , (be , ([] , bOs))
        ; v-kr = kr ; v-run = ru }
      inj′ : ∀ {h′} → InvH (es ∥ mone ∷ˢ os) r n h′ → Inj θ h′
      inj′ inv′ = inj-less (inj (InvI.i-h inv)) (λ i → Data.Nat.Properties.≤-reflexive
                    (trans (InvH.i-exact inv′ i)
                      (trans (cong (λ z → (own es i + (z + held os i)) + OwnR r i) (sym (cnt-words w a i)))
                             (sym (InvH.i-exact (InvI.i-h inv) i)))))

  -- ★ G1's call: a flat copy or free, by its key
  land-flatT : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
             → (fk : FlatK κ) → flatK? κ ≡ just fk
             → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → (b : BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀)
             → Σ (Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀)
                 λ La → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ La)))
  land-flatT (fcopy w) e = land-copyT w e
  land-flatT (ffree w) e = land-freeT w e

  land-flat : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
            → (fk : FlatK κ) → flatK? κ ≡ just fk
            → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
            → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-flat fk e inv C b = proj₁ (land-flatT fk e inv C b)

  -- ★ a call's landing: a flat copy's or free's here, any other's `owe`'s (the key's equation, over variables)
  land-flatOr : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
              → (m : Maybe (FlatK κ)) → flatK? κ ≡ m
              → (flatK? κ ≡ nothing → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀)
              → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-flatOr (just fk) e owe = land-flat fk e
  land-flatOr nothing   e owe inv C b = owe e
