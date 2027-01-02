-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.TreeCall — plan 0.159, the other tree walks, map B3: ★ A TREE WRITE'S CALL AT ITS TREE
-- ANSWER. `ListCall.list-callO` at a tree: the function's run at its name (`TreeFnRun`) ends as a list write's does
-- (`WalkSiteL.ListEnd`, generic in the answer), called with the view's words and the tree's word, the tree's cells
-- the layer's (`Recursion.Cells.TC.tcells-of`); the call's next point is then `ListCall.LC.map-call`'s. (Map B21) A lent
-- tree write's (`TreeFnRunB`, `tree-callB`): `ListCall.list-callB`'s, generic in the walked functor.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
import Data.Nat
import Data.Nat.Properties
import Data.List.Properties
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Data.Bool.Base using (false; true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Sim.Step.TreeCall (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF; LF∙; μt; owns; borrows; lentOn; shapeF; _⊗t_; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.CallPointL
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.Step.ListCall
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Trace.Residue

module TCall {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
             (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
             (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
             (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; module VRelated; T₀; FrameKeep; FrameOK; Ctr)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺)
  open Once.LinCore.VCode.Sim.Step.CallPointL.SCL fmt ans bw {FS} ds f ldConst fr wordOf using (AtCallL; module AtCallL; at-callL)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd)
  open Once.LinCore.VCode.Sim.Step.ListCall.LC fmt ans bw {FS} ds f ldConst fr wordOf Pv using (map-call)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (top-le)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ AN OWNED TREE WRITE'S RUN at the name `g`: called with the view's words and the tree's word (its cells the
  -- layer's), it returns the answer's word, the tree's cells rewritten or freed
  TreeFnRun : ∀ {Γ′} (ds′ : Defs Γ′) {G E A} (fG : Flat G) (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) A) A)
            → (∀ e v n → RecOutW ds′ pa owns alg e v n) → CanonicalName → Set
  TreeFnRun ds′ {G} {E} fG pa alg orun g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsE xw (θ : Id → ℕ) (e : MV E) (v : MV (μt (Kone ⊕f G))) n
    → Worded v
    → gets e₀ as ≡ just (wsE ++ xw ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) e wsE
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
    → Cells (TC.wC {FS} U ncty wordOf ldConst fr Pv fG) (Mem.alloc m₀) (map (place θ) (TC.tids {FS} U ncty wordOf ldConst fr Pv fG v))
    → (∀ i → cnt (RecOutW.w (orun e v n)) i ≤ 1)
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
         × ListEnd m₀ m′ θ v n (RecOutW.w (orun e v n)) wR
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  private
    one-word : ∀ {ws : List W} → Data.List.length ws ≡ 1 → Σ W λ xw → ws ≡ xw ∷ []
    one-word {xw ∷ []} e = xw , refl

    once : ∀ {Es S U′} {es : Slots Es} {A} {w : MV A} {os : Stk S} {r : Ret U′ T₀} {n h}
         → InvH (es ∥ (w ∷ˢ os)) r n h → ∀ i → cnt w i ≤ 1
    once {es = es} {w = w} {os = os} {r = r} inv i = Data.Nat.Properties.≤-trans (top-le es w os r inv i) (InvH.i-le1 inv i)

  -- ★★ THE OWNED TREE WRITE'S CALL: what `ListOwedW.o-call` asks, from the function's run at the key's name
  tree-callO : ∀ {Γ′} {ds′ : Defs Γ′} {G E A Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt A)) (μt A)}
                 {k : Codeᴵ (E ∷ Es ∣ μt A ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt (Kone ⊕f G))} {os : Stk S} {n σ hh}
             → (fG : Flat G) (orun : ∀ e v n → RecOutW ds′ pa owns alg e v n)
             → (∀ (p : (bsig (just E) (μt (Kone ⊕f G)) (μt A) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
                → TreeFnRun ds′ fG pa alg orun (nameOf (idx p)))
             → (V : VRelated (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → Worded v
             → ∀ n″ {h₀} → InvH (es ∥ (RecOutW.w (orun (see es) v n) ∷ˢ os)) r n″ h₀
             → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                × Σ (VRelated k r (es ∥ RecOutW.w (orun (see es) v n) ∷ˢ os) n″ σ′) (λ W′ → Inj (VRelated.v-θ W′) h₀)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N σ
  tree-callO {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} {σ = σ} {hh = hh} fG orun fn V inv inj wv n″ inv″ =
    case CR of λ where
      (N , m′ , wR , RUN , LE , T) → map-call V AC inv inj (RecOutW.w (orun (see es) v n)) n″ inv″ N m′ wR RUN LE T
    where
      θ = VRelated.v-θ V
      AC = at-callL refl refl V
      open AtCallL AC
      open TC {FS} U ncty wordOf ldConst fr Pv fG using (tcells-of)
      wsE = proj₁ argE
      XW = one-word (vv-len (proj₂ (proj₂ argV)))
      xw = proj₁ XW
      vvV : VV (θ , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) v (xw ∷ [])
      vvV = subst (VV _ v) (proj₂ XW) (proj₂ (proj₂ argV))
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (wsE ++ xw ∷ [])
      gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE)) (trans (proj₁ (proj₂ argV)) (cong just (proj₂ XW)))
      CL = tcells-of hh inj (top-le es v os r inv) (InvH.i-le1 inv) vvV
      CR = fn κ∈ (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) c
             wsE xw θ (see es) v n wv gA (proj₂ (proj₂ argE)) vvV CL (once inv″) (VRelated.v-run V)

  -- ★ (map B21) A LENT TREE WRITE'S RUN at the name `g`: called with the pair's words (the tree's and the view's), the
  -- tree only read, it returns the answer's word (`ListCall.ListFnRunB`, any walked functor)
  TreeFnRunB : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (pa : SrcPath) (p : lentOn ≡ true)
                 (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
             → (∀ e v n → RecOutW ds′ pa (borrows p) alg e v n) → CanonicalName → Set
  TreeFnRunB ds′ {F} {E} pa p alg orun g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsv (θ : Id → ℕ) (ev : MV (μt F ⊗t E)) n
    → gets e₀ as ≡ just wsv
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) ev wsv
    → Ctr (Mem.alloc m₀)
    → (∀ i → cnt (RecOutW.w (orun ev mone n)) i ≤ 1)
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
         × ListEnd m₀ m′ θ mone n (RecOutW.w (orun ev mone n)) wR
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  -- ★★ THE LENT TREE WRITE'S CALL: what `ListOwedW.o-call` asks at a lent key, from the function's run at its name
  tree-callB : ∀ {Γ′} {ds′ : Defs Γ′} {F E A Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) (μt A)) (μt A)}
                 {k : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ μt A ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots ((μt F ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ hh}
             → (orun : ∀ e v n → RecOutW ds′ pa (borrows p) alg e v n)
             → (∀ (q : (bsig (just (μt F ⊗t E)) One (μt A) , kbfold {at = pa} ds′ F p alg) ∈ allK U)
                → TreeFnRunB ds′ pa p alg orun (nameOf (idx q)))
             → (V : VRelated (call (kbfold {at = pa} ds′ F p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → FrameOK σ
             → ∀ n″ {h₀} → InvH (es ∥ (RecOutW.w (orun (see es) v n) ∷ˢ os)) r n″ h₀
             → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                × Σ (VRelated k r (es ∥ RecOutW.w (orun (see es) v n) ∷ˢ os) n″ σ′) (λ W′ → Inj (VRelated.v-θ W′) h₀)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N σ
  tree-callB {k = k} {r = r} {es = es} {v = mone} {os = os} {n = n} {σ = σ} {hh = hh} orun fn V inv inj fok n″ inv″ =
    case CR of λ where
      (N , m′ , wR , RUN , LE , T) → map-call V AC inv inj (RecOutW.w (orun (see es) mone n)) n″ inv″ N m′ wR RUN LE T
    where
      θ = VRelated.v-θ V
      AC = at-callL refl refl V
      open AtCallL AC
      none : ∀ {R ws} → VV R mone ws → ws ≡ []
      none Once.LinCore.VCode.Sim.Words.VRelW.vone = refl
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (proj₁ argE)
      gA = trans (gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE)) (trans (proj₁ (proj₂ argV)) (cong just (none (proj₂ (proj₂ argV))))))
                 (cong just (Data.List.Properties.++-identityʳ (proj₁ argE)))
      CR = fn κ∈ (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) c
             (proj₁ argE) θ (see es) n gA (proj₂ (proj₂ argE)) (proj₁ fok) (once inv″) (VRelated.v-run V)
