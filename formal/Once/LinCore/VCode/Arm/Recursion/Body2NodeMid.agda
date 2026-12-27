-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2NodeMid — plan 0.159 arm 2 B (R4c, assembly A3): ★ THE BODY AT A NODE, ITS MIDDLE.
-- From child 0's join (`Body2Node.Run.part0`) to child 1's: the mid block (`Body2Mid`), then child 1, a node
-- (`Body2S1C`, at the loaded memory) or nil (`Body2S1N`), seen from its slot (`kid-view`). (Split from `Body2Node` for
-- its check time.)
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

module Once.LinCore.VCode.Arm.Recursion.Body2NodeMid (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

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
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Answer)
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
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI; module FoldI)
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
import Once.LinCore.VCode.Arm.Recursion.Body2Node
import Once.LinCore.VCode.Arm.Recursion.Body2M
import Once.LinCore.VCode.Arm.Recursion.Body2S0N
import Once.LinCore.VCode.Arm.Recursion.Body2S0C
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.Body2C1
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.FreeKeepsWords
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (cutSyms; BH)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Sum.Base
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)

module B2NM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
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

  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (tl : Answer) (lok : LitOK) (oV : OpC)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open FoldI FI using (z; c)
    open Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (module N2; module TR; module At; module SO; field-at)
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (cellOff)

    private
      eta-b : ∀ (w : MV (Bt int)) → mbase (er w) ≡ w
      eta-b (mbase u) = refl

      -- the answer's words: its one word
      ans1 : ∀ {ws} (w0 : MV (Bt int)) → VWs ((Bt int , w0) ∷ []) ws → ws ≡ wordOf {int} (er w0) ∷ []
      ans1 (mbase u) (vw VWs.∷ VWs.[]) = cong (_∷ []) (Once.LinCore.VCode.Arm.Recursion.BHWord.BW.vw-bh fmt ans bw {FS} U wordOf refl vw)

      tf : true ≡ false → ⊥
      tf ()

    ansW-fold : ∀ eE v n → C.ansW eE v n ≡ wordOf {int} (er (FoldI.ansF FI eE v n))
    ansW-fold eE v n = refl

    module _ (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) (e₀ : N2.J₀ ≡ just j₀) (e₁ : N2.J₁ cut1 j₀ ≡ just j₁)
             (R1P : ∀ (eE : MV E) → Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.R1F fmt ans bw U ncty fG FI eE own x wC i l g nils nodes cut1 (length (proj₁ (proj₂ (proj₂ (proj₂ j₀)))))) where
      open At j₀ j₁ t cut1

      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))

      nR : ℕ
      nR = length rn₀

      rn₁ : List ℕ
      rn₁ = proj₁ (proj₂ (proj₂ (proj₂ j₁)))

      open Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Gates2; module Gates2)

      -- ★ the body at a node, end to end
      module RunM (Gt : Gates2 fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ e₁ R1P)
                 (eF : Env) (mE : Mem) (stF : List Susp) (xw : W) (θ : Id → ℕ) (eE : MV E) (ι : Id)
                 (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) (ex : eF x ≡ just xw)
                 (vv : VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) (mmu {F = Kone ⊕f G} ι (minr p)) (xw ∷ []))
                 (Cn : C.FG.CellsO mE θ (mmu ι (minr p)))
                 (hm : LocState.halted (Mem.loc mE) ≡ false)
                 (ih : C.NRG.KidsIH fG p) (wp : Worded p)
                 (ky : Keyed (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n))
                 {avN : List (Σ LTy MV)} (mN : Mts (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n) nodes avN) where
        open Gates2 Gt
        open Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Run fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ e₁ R1P
               Gt eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky mN
          using (Rr; N; ci; X₀; X₁; v₁; sl0; F1; mL; σe; part0; atj-seg)
        σ₀ : VState
        σ₀ = proj₁ part0

        A0 = proj₂ (proj₂ part0)

        σ₂ : VState
        σ₂ = vstate frF blF (bodyAt 2) (AtJ.e′ A0) (AtJ.m′ A0) stF

        t1 : List ℕ
        t1 = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.t1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁

        avs₁ : List (Σ LTy MV)
        avs₁ = proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n mN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n mN ky rN r0 r1)))

        -- ★ the mid block and child 1: to child 1's join, by either path
        Part1 : Set
        Part1 = Σ Env λ e₅ → Σ Mem λ m₅ → Seg σ₂ (vstate frF blF (bodyAt 5) e₅ m₅ stF) (AtJ.m′ A0) m₅ ((Data.Bool.Base.if own then ci ∷ [] else []) ++ X₁)
                × (e₅ x ≡ just xw) × (LocState.halted (Mem.loc m₅) ≡ false) × Σ (List W) λ ws → (gets e₅ t1 ≡ just ws) × VWs avs₁ ws

        -- ★ the mid block, then child 1
        part1-by : ∀ {v w} → v ≡ v₁ → LocState.heapMem (Mem.loc mE) (cellLoc ci (cellOff wC l)) ≡ just w → VV Rr v₁ (w ∷ []) → KidV Rr v w → Part1
        part1-by ev hl vw (kv-node {j} {q} vvn) =
          AtJ.e′ A1 , AtJ.m′ A1
          , seg-trans SM (atj-seg A1)
          , AtJ.ptr A1 , Freed.f-hlt (AtJ.fd A1) , AtJ.ws A1 , AtJ.get A1 , AtJ.vals A1
          where
            Mo = Once.LinCore.VCode.Arm.Recursion.Body2Mid.B2Mid.SM.stageM fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ (Gates2.gm Gt) aEq eE eF mE stF xw θ N n Cn mN ky rN nR r0 r1 A0 sl0 hl refl
            SM : Seg σ₂ (vstate frF blF (bodyAt 3) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.e′ Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.m′ Mo) stF) (AtJ.m′ A0) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.m′ Mo) (Data.Bool.Base.if own then ci ∷ [] else [])
            SM = record { N = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.N Mo ; run = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.run Mo ; tr = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.tr Mo ; fd = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.fd Mo ; sk = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.sk Mo }
            A1 = Once.LinCore.VCode.Arm.Recursion.Body2S1C.B2S1C.S1.stage1c fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₁ R1P (Gates2.g1 Gt) aEq eE mL stF xw θ N n Cn ih mN ky rN r0 r1
                   (sym ev) vw (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.e′ Mo) (AtJ.fd A0) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.fd Mo) (trans (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.ptr Mo) (cong just (sym (NodeV.ex N)))) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.kid Mo)
                   (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.get Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.vals Mo)
        part1-by ev hl vw (kv-nil {j} z₀) =
          AtJ.e′ A1 , AtJ.m′ A1
          , seg-trans SM (atj-seg A1)
          , AtJ.ptr A1 , Freed.f-hlt (AtJ.fd A1) , AtJ.ws A1 , AtJ.get A1 , AtJ.vals A1
          where
            Mo = Once.LinCore.VCode.Arm.Recursion.Body2Mid.B2Mid.SM.stageM fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ (Gates2.gm Gt) aEq eE eF mE stF xw θ N n Cn mN ky rN nR r0 r1 A0 sl0 hl refl
            SM : Seg σ₂ (vstate frF blF (bodyAt 4) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.e′ Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.m′ Mo) stF) (AtJ.m′ A0) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.m′ Mo) (Data.Bool.Base.if own then ci ∷ [] else [])
            SM = record { N = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.N Mo ; run = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.run Mo ; tr = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.tr Mo ; fd = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.fd Mo ; sk = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.sk Mo }
            A1 = Once.LinCore.VCode.Arm.Recursion.Body2S1N.B2S1N.S1N.stage1n fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₁ R1P (Gates2.gn1 Gt) aEq eE mL stF xw θ N n wp mN ky rN r0 r1
                   (sym ev) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.e′ Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.fd Mo) (trans (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.ptr Mo) (cong just (sym (NodeV.ex N))))
                   (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.get Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.vals Mo)

        part1 : Part1
        part1 = part1-by refl (proj₁ (proj₂ F1)) (proj₂ (proj₂ F1)) (kid-view (proj₂ (proj₂ F1)))

