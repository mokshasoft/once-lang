-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeRun — plan 0.159 arm 2 B (R4c): ★★ THE NODE'S FUNCTION, BY STRUCTURAL
-- INDUCTION ON THE TREE. `FoldFun.FF.GRun g` (called with a node's word, `g` returns R3's run's value's word, the node's
-- cells freed) holds at every node when it holds at a node whose children that are nodes have it (`KidsIH`): the node
-- function calls itself only on a child that is a node (a null child's answer is inline, D822). The step at one node is
-- the node function's code (`nodeFun`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Function.Base using (case_of_)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (e-fn)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.NodeRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mpair)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VIns; _⨾_; vcall; ret; module Machine; module Step)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; RecInv)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
import Once.LinCore.VCode.Arm.Recursion.FoldFun
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Expr

module NR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS; stepsS; findFn; susp; ∅; enterM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; step+)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ret-step; call-step; cells-enter)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (tr-at; tr-then)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (gets-1)
  module FFM = Once.LinCore.VCode.Arm.Recursion.FoldFun.FF fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; place)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-1; steps-+)

  module _ {Γ′} (ds′ : Defs Γ′) {G E} (fG : Flat G) (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (I : RecInv ds′ (Kone ⊕f G) alg) (g : CanonicalName) where
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Once.LinCore.VCode.Arm.Recursion.FoldFun.FF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (GRun; ansW)

    -- ★ `GRun g` at one node `mmu i (minr p)`
    GAt : Id → MV (LF∙ G (μt (Kone ⊕f G))) → Set
    GAt i p = ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ a c xw (θ : Id → ℕ) (e : MV E) n
            → e₀ a ≡ just xw
            → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) (mmu {F = Kone ⊕f G} i (minr p)) (xw ∷ [])
            → Cells wC (Mem.alloc m₀) (map (place θ) (tids (mmu i (minr p))))
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                 ≡ vstate frm₀ bl₀ cK (set e₀ c (ansW ds′ fG pa alg I e (mmu i (minr p)) n)) m′ st₀
                 × Freed m₀ m′ (map (place θ) (tids (mmu i (minr p))))
                 × Tr N (vstate frm₀ bl₀ (vcall g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀)

    -- the children that are nodes have it
    KidsIH : ∀ {H} → Flat H → MV (LF∙ H (μt (Kone ⊕f G))) → Set
    KidsIH f-id (mmu i (minl _)) = ⊤
    KidsIH f-id (mmu i (minr p)) = GAt i p
    KidsIH f-one x = ⊤
    KidsIH f-b x = ⊤
    KidsIH (f-pair fa fb) (mpair x y) = KidsIH fa x × KidsIH fb y

    -- ★★ THE INDUCTION: the step at one node, from its children's, gives `GRun g`
    module Ind (step : ∀ i p → KidsIH fG p → GAt i p) where
      mutual
        at : ∀ i p → GAt i p
        at i p = step i p (kids fG p)

        kids : ∀ {H} (fH : Flat H) (x : MV (LF∙ H (μt (Kone ⊕f G)))) → KidsIH fH x
        kids f-id (mmu i (minl _)) = tt
        kids f-id (mmu i (minr p)) = at i p
        kids f-one x = tt
        kids f-b x = tt
        kids (f-pair fa fb) (mpair x y) = kids fa x , kids fb y

      g-run : GRun ds′ fG pa alg I g
      g-run frm₀ bl₀ cK st₀ e₀ m₀ a c xw θ e i p n = at i p frm₀ bl₀ cK st₀ e₀ m₀ a c xw θ e n

    -- ★ THE CALL: `g`'s function `Fn` (one parameter, the node's word at `x`) entered, its body run to its `ret` (`BodyAt`),
    -- the frame left
    module Call (Fn : VFun ℕ) (fF : findFn Pv (e-fn g) ≡ just Fn) (x rn : ℕ) (eP : VFun.params Fn ≡ x ∷ []) where
      open FFM.Frame ds′ fG pa alg I Fn

      -- the body at one node: from `g`'s entry, in its frame, to its `ret` of the answer's word, the node's cells freed
      BodyAt : Id → MV (LF∙ G (μt (Kone ⊕f G))) → Set
      BodyAt i p = ∀ (eF : Env) mE stF xw (θ : Id → ℕ) (e : MV E) n
                 → eF x ≡ just xw
                 → VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) (mmu {F = Kone ⊕f G} i (minr p)) (xw ∷ [])
                 → Cells wC (Mem.alloc mE) (map (place θ) (tids (mmu i (minr p))))
                 → LocState.halted (Mem.loc mE) ≡ false
                 → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′
                     → stepsS Pv N (vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF) ≡ vstate (fr Fn) (VFun.blocks Fn) (ret (rn ∷ [])) e′ m′ stF
                     × e′ rn ≡ just (ansW ds′ fG pa alg I e (mmu i (minr p)) n)
                     × Freed mE m′ (map (place θ) (tids (mmu i (minr p))))
                     × Tr N (vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF)

      step : (∀ i p → KidsIH fG p → BodyAt i p) → ∀ i p → KidsIH fG p → GAt i p
      step body i p ih frm₀ bl₀ cK st₀ e₀ m₀ a c xw θ e n ea vv C hm =
        case body i p ih eF mE stF xw θ e n ex (vv-enter {θ} {m₀} vv) (cells-enter C) hm of λ where
          (N₂ , e′ , m′ , RUN , er′ , FD , T) →
            let RS = ret-step (fr Fn) (VFun.blocks Fn) rn e′ m′ frm₀ bl₀ e₀ cK (c ∷ []) st₀ er′ (Freed.f-hlt FD)
            in suc (N₂ + 1) , mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
               , step+ (N₂ + 1) σ₀ σ₁ CS
                   (trans (steps-+ N₂ 1 σ₁) (trans (cong (stepsS Pv 1) RUN)
                     (trans RS (cong (λ q → vstate frm₀ bl₀ cK (set e₀ c (ansW ds′ fG pa alg I e (mmu i (minr p)) n)) q st₀) (leave-eq FD)))))
               , leave-freed FD
               , tr-at σ₀ σ₁ CS (λ _ → tt) (tr-then N₂ σ₁ _ RUN T (tr-1 (λ _ → tt)))
        where
          σ₀ = vstate frm₀ bl₀ (vcall g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀
          stF = susp frm₀ bl₀ e₀ cK (c ∷ []) ∷ st₀
          eF = sets ∅ (VFun.params Fn) (xw ∷ [])
          mE = enterM (fr Fn) m₀
          σ₁ = vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF
          CS : stepS Pv σ₀ ≡ σ₁
          CS = call-step frm₀ bl₀ cK st₀ g (a ∷ []) (c ∷ []) e₀ m₀ fF (gets-1 e₀ a ea) hm
          ex : eF x ≡ just xw
          ex = subst (λ ps → sets ∅ ps (xw ∷ []) x ≡ just xw) (sym eP) (set-hit ∅ x xw)
