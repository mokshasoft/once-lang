-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2Node — plan 0.159 arm 2 B (R4c, assembly A3): ★ THE BODY AT A NODE, END TO END.
-- The owned two-child layer's function, entered at a node (`BodyAt`'s premises), run from its entry to its `ret`: the
-- entry (`Body2.entryRun`: the room, child 0's word, its test), child 0 (a node: `Body2S0C`; nil: `Body2S0N`), the mid
-- block (`Body2Mid`), child 1 (a node: `Body2S1C`; nil: `Body2S1N`), the answer (`Body2Ret`), composed (`Seg.seg-trans`):
--   * each child's word and value from its slot (`NodeVal.kid-slot`, `Body2.field-at`), seen (`Body2.kid-view`);
--   * the frees in order, the node's (`Kids.Two.freed-node`);
--   * the answer's word the fold's (`BHWord.vw-bh`), R3's (`ansW-fold`).
-- The code facts are the six stages' gates (`Gates2`, A1); the node's premises `KidsIH`, `Worded` (D878), `Keyed`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Data.Bool.Base
import Data.Unit
open import Data.List.Base using (List; []; _∷_; _++_; length; map; upTo)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-applyUpTo⁺; ∈-applyUpTo⁻)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Any
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Body2Node (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; serial; mbase)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; cnt)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; ret; module Machine; module Step)
import Once.LinCore.VCode.Trace.Residue
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rinv; layered; nodeIn; w-bt; rec-run; module Induction; σS; Syms)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts; Keyed; rngL)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.Moves fmt ans bw using (movOK)
open import Once.LinCore.VCode.Arm.Recursion.NodeCode fmt bw using (module NC)
open import Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.Recursion.Slots
import Once.LinCore.VCode.Arm.Recursion.Join
import Once.LinCore.VCode.Arm.Recursion.Last
import Once.LinCore.VCode.Arm.Recursion.FoldFun
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.Body2
import Once.LinCore.VCode.Arm.Recursion.Body2J0
import Once.LinCore.VCode.Arm.Recursion.Body2C0
import Once.LinCore.VCode.Arm.Recursion.Body2J1
import Once.LinCore.VCode.Arm.Recursion.Body2Val
import Once.LinCore.VCode.Arm.Recursion.Body2Fld
import Once.LinCore.VCode.Arm.Recursion.Kids
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.Recursion.NodeCells
import Once.LinCore.VCode.Arm.Recursion.Body2S1C
import Once.LinCore.VCode.Arm.Recursion.NodeRange
import Once.LinCore.VCode.Arm.Recursion.Worded
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.LinCore.VCode.Arm.Recursion.BHWord
import Once.LinCore.VCode.Arm.Recursion.Seg
import Once.LinCore.VCode.Arm.Recursion.Body2Ret
import Once.LinCore.VCode.Arm.Recursion.Body2S1N
import Once.LinCore.VCode.Arm.Recursion.Body2Mid
import Once.LinCore.VCode.Arm.Recursion.Body2M
import Once.LinCore.VCode.Arm.Recursion.Body2S0N
import Once.LinCore.VCode.Arm.Recursion.Body2S0C
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.Body2C1
import Once.LinCore.VCode.Arm.Recursion.Decide
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.FreeKeepsWords
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (cutSyms; BH)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Sum.Base
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)

module B2N {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open VRelW {FS} U wordOf using (VV; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK; ldM)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; Freed; module Freed)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (KidsIH; SK; cur)
  open Once.LinCore.VCode.Arm.Recursion.Body2.B2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (NodeV; module NodeV; node-view; kid-view; KidV; kv-nil; kv-node)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (VWs; RO; ro-ld)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Two)
  open Once.LinCore.VCode.Arm.Recursion.Seg.SG fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Seg; seg-trans)
  open Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
  open FlatMachine {FS} using (tag-test)

  module _ {G : LF} (fG : Flat G) {Γ′} (ds′ : Defs Γ′) {E : LTy} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (I : RecInv ds′ (Kone ⊕f G) alg) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC)
           (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
           (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
           (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           (eI : I ≡ rinv (layered fG kids) w-bt nilS nodeS)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (module N2; module TR; module At; module SO; field-at)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (cellOff)
    open Once.LinCore.VCode.Arm.Recursion.FoldFun.FF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ansW)

    module _ (j₀ j₁ : N2.J) (e₀ : N2.J₀ ≡ just j₀) (e₁ : N2.J₁ j₀ ≡ just j₁) where
      open At j₀ j₁

      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))

      nR : ℕ
      nR = length rn₀

      rn₁ : List ℕ
      rn₁ = proj₁ (proj₂ (proj₂ (proj₂ j₁)))

      -- ★ the code's facts (A1 decides them)
      record Gates2 : Set where
        field
          g0  : Once.LinCore.VCode.Arm.Recursion.Body2S0C.B2S0C.Gates0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₀
          gn  : Once.LinCore.VCode.Arm.Recursion.Body2S0N.B2S0N.GatesN fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀
          gm  : Once.LinCore.VCode.Arm.Recursion.Body2Mid.B2Mid.GatesM fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀
          g1  : Once.LinCore.VCode.Arm.Recursion.Body2S1C.B2S1C.Gates1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₁
          gn1 : Once.LinCore.VCode.Arm.Recursion.Body2S1N.B2S1N.GatesN1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₁
          gr  : Once.LinCore.VCode.Arm.Recursion.Body2Ret.B2Ret.GatesR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₁
          aEq : proj₂ (layIn G 0) ≡ TR.a₀
          eN  : nodes ≡ c ∷ []
          rN  : rngL nodes ≡ true
          r0  : rngL (proj₂ TR.split) ≡ true
          r1  : rngL (proj₁ TR.split) ≡ true

      -- ★ (A1) decided (the nil's and node's normal forms, `eZ` and `eN`, are the recursion's: given)
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Bool
      d0 = Once.LinCore.VCode.Arm.Recursion.Body2S0C.B2S0C.gates0? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₀
      d1 = Once.LinCore.VCode.Arm.Recursion.Body2S0N.B2S0N.gatesN? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀
      d2 = Once.LinCore.VCode.Arm.Recursion.Body2Mid.B2Mid.gatesM? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀
      d3 = Once.LinCore.VCode.Arm.Recursion.Body2S1C.B2S1C.gates1? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₁
      d4 = Once.LinCore.VCode.Arm.Recursion.Body2S1N.B2S1N.gatesN1? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₁
      d5 = Once.LinCore.VCode.Arm.Recursion.Body2Ret.B2Ret.gatesR? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₁
      d6 = proj₂ (layIn G 0) Data.Nat.≡ᵇ TR.a₀
      d7 = rngL nodes
      d8 = rngL (proj₂ TR.split)
      d9 = rngL (proj₁ TR.split)

      gates2? : Bool
      gates2? = d0 Data.Bool.Base.∧ (d1 Data.Bool.Base.∧ (d2 Data.Bool.Base.∧ (d3 Data.Bool.Base.∧ (d4 Data.Bool.Base.∧ (d5 Data.Bool.Base.∧
                (d6 Data.Bool.Base.∧ (d7 Data.Bool.Base.∧ (d8 Data.Bool.Base.∧ d9))))))))

      gates2-ok : nils ≡ z ∷ [] → nodes ≡ c ∷ [] → gates2? ≡ true → Gates2
      gates2-ok eZ eN′ q = record
        { g0  = Once.LinCore.VCode.Arm.Recursion.Body2S0C.B2S0C.gates0-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₀ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d0 q)
        ; gn  = Once.LinCore.VCode.Arm.Recursion.Body2S0N.B2S0N.gatesN-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀ eZ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d1 q₁)
        ; gm  = Once.LinCore.VCode.Arm.Recursion.Body2Mid.B2Mid.gatesM-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d2 q₂)
        ; g1  = Once.LinCore.VCode.Arm.Recursion.Body2S1C.B2S1C.gates1-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₁ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d3 q₃)
        ; gn1 = Once.LinCore.VCode.Arm.Recursion.Body2S1N.B2S1N.gatesN1-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₁ eZ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d4 q₄)
        ; gr  = Once.LinCore.VCode.Arm.Recursion.Body2Ret.B2Ret.gatesR-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₁ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d5 q₅)
        ; aEq = Once.LinCore.VCode.Arm.Recursion.Decide.eq-ok (proj₂ (layIn G 0)) TR.a₀ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d6 q₆)
        ; eN  = eN′
        ; rN  = Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d7 q₇
        ; r0  = Once.LinCore.VCode.Arm.Recursion.Decide.∧-l d8 q₈
        ; r1  = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d8 q₈ }
        where
          q₁ : _ ≡ true
          q₁ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d0 q
          q₂ : _ ≡ true
          q₂ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d1 q₁
          q₃ : _ ≡ true
          q₃ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d2 q₂
          q₄ : _ ≡ true
          q₄ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d3 q₃
          q₅ : _ ≡ true
          q₅ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d4 q₄
          q₆ : _ ≡ true
          q₆ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d5 q₅
          q₇ : _ ≡ true
          q₇ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d6 q₆
          q₈ : _ ≡ true
          q₈ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r d7 q₇

      -- ★ the body at a node: entered, run to its `ret`, the answer the fold's, the node's cells freed
      module Run (Gt : Gates2) (eF : Env) (mE : Mem) (stF : List Susp) (xw : W) (θ : Id → ℕ) (eE : MV E) (ι : Id)
                 (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) (ex : eF x ≡ just xw)
                 (vv : VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) (mmu {F = Kone ⊕f G} ι (minr p)) (xw ∷ []))
                 (Cn : Cells wC (Mem.alloc mE) (map (place θ) (tids (mmu ι (minr p)))))
                 (hm : LocState.halted (Mem.loc mE) ≡ false)
                 (ih : KidsIH ds′ fG pa alg I g fG p) (wp : Worded p)
                 (ky : Keyed (Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.nodeSyms fmt ans bw ds′ pa alg fG kids nilS nodeS eE p n)) where
        open Gates2 Gt

        Rr = (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE)

        N : NodeV Rr ι p xw
        N = node-view vv

        ci : Id
        ci = place θ ι

        v₀ v₁ : MV (μt (Kone ⊕f G))
        v₀ = proj₁ (Two.vn₀ ds′ pa alg fG kids nilS nodeS eE I g i l k2 p n)
        v₁ = proj₁ (Two.vn₁ ds′ pa alg fG kids nilS nodeS eE I g i l k2 p n)

        X₀ X₁ : List Id
        X₀ = map (place θ) (tids v₀)
        X₁ = map (place θ) (tids v₁)

        -- each child's slot
        slot : ∀ {f cn v nc} → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (kidsOf G 0) cn ≡ just f
             → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.kidsN fmt ans bw ds′ pa alg fG kids nilS nodeS eE fG p n) cn ≡ just (v , nc)
             → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (SO.slots fG p) f ≡ just (SO.sk v)
        slot qk qn = let (j , ej , sj) = Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.kid-slot fmt ans bw ds′ pa alg fG kids nilS nodeS eE fG 0 p n qk qn
                     in subst (λ f′ → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (SO.slots fG p) f′ ≡ just (SO.sk _)) (sym ej) sj

        sl0 : Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (SO.slots fG p) i ≡ just (SO.sk v₀)
        sl0 = slot (cong (λ ks → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw ks 0) k2)
                   (cong (λ ks → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw ks 0) (Two.ek ds′ pa alg fG kids nilS nodeS eE I g i l k2 p n))

        sl1 : Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (SO.slots fG p) l ≡ just (SO.sk v₁)
        sl1 = slot (cong (λ ks → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw ks 1) k2)
                   (cong (λ ks → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw ks 1) (Two.ek ds′ pa alg fG kids nilS nodeS eE I g i l k2 p n))

        F0 = field-at N sl0
        F1 = field-at N sl1

        cw0 cw1 : W
        cw0 = proj₁ F0
        cw1 = proj₁ F1

        mL : Mem
        mL = ldM mE (cellPtr ci) cw0

        σe : VState
        σe = vstate frF blF (VFun.entry Fn) eF mE stF

        t0 : List ℕ
        t0 = Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0.t0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ e₀

        avs₀ : List (Σ LTy MV)
        avs₀ = proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VC0 fmt ans bw U ncty ds′ pa alg fG kids nilS nodeS eE x wC i l g nils nodes ι p n eN ky rN nR r0 r1)

        -- (an `AtJ` as a segment)
        atj-seg : ∀ {σ K xw′ m fs t avs} (A : AtJ σ K stF xw′ m fs t avs) → Seg σ (vstate frF blF K (AtJ.e′ A) (AtJ.m′ A) stF) m (AtJ.m′ A) fs
        atj-seg A = record { N = AtJ.N A ; run = AtJ.run A ; tr = AtJ.tr A ; fd = AtJ.fd A ; sk = AtJ.sk A }

        -- ★ the entry and child 0: to child 0's join, by either path
        Part0 : W → Set
        Part0 w = Σ VState λ σ₀ → Seg σe σ₀ mE (ldM mE (cellPtr ci) w) [] × AtJ σ₀ (bodyAt 2) stF xw (ldM mE (cellPtr ci) w) X₀ t0 avs₀

        entry-seg : ∀ w → LocState.heapMem (Mem.loc mE) (cellLoc ci (cellOff wC i)) ≡ just w
                  → ∀ {z₀} → tag-test (just w) ≡ just z₀
                  → Seg σe (vstate frF blF (if z₀ then bodyAt 1 else bodyAt 0) (set eF tv w) (ldM mE (cellPtr ci) w) stF) mE (ldM mE (cellPtr ci) w) []
        entry-seg w hp tg =
          let E = entryRun eF mE stF ci w (trans ex (cong just (NodeV.ex N))) hp hm tg
          in record { N = 3 ; run = proj₁ E ; tr = proj₂ E ; fd = ro-freed (ro-ld mE (cellPtr ci) w) hm ; sk = ro-sk (ro-ld mE (cellPtr ci) w) }

        part0-by : ∀ {v w} → v ≡ v₀ → LocState.heapMem (Mem.loc mE) (cellLoc ci (cellOff wC i)) ≡ just w → VV Rr v₀ (w ∷ []) → KidV Rr v w → Part0 w
        part0-by ev hp vw (kv-node {j} {q} vvn) =
          _ , entry-seg _ hp refl
            , Once.LinCore.VCode.Arm.Recursion.Body2S0C.B2S0C.S0.stage0c fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₀ (Gates2.g0 Gt) aEq eE eF mE stF xw θ N n ex Cn hm ih eN ky rN nR r0 r1
                (sym ev) sl0 hp vw
        part0-by ev hp vw (kv-nil {j} z₀) =
          _ , entry-seg _ hp refl
            , Once.LinCore.VCode.Arm.Recursion.Body2S0N.B2S0N.S0.stage0n fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀ (Gates2.gn Gt) aEq eE eF mE stF xw θ N n ex hm wp eN ky rN nR r0 r1 (sym ev) sl0

        part0 : Part0 cw0
        part0 = part0-by refl (proj₁ (proj₂ F0)) (proj₂ (proj₂ F0)) (kid-view (proj₂ (proj₂ F0)))

