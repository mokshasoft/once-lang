-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2NodeRet — plan 0.159 arm 2 B (R4c, assembly A3): ★ THE BODY AT A NODE, ITS END.
-- `Body2Node.Run`'s two parts (the entry and child 0; the mid block and child 1), then the answer (`Body2Ret`), composed
-- (`Seg.seg-trans`) into the body's run from its entry to its `ret`: the answer's word the fold's (`BHWord.vw-bh`,
-- `ansW-fold`), the frees in order the node's (`Kids.Two.freed-node`). (Split from `Body2Node` for its check time.)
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

module Once.LinCore.VCode.Arm.Recursion.Body2NodeRet (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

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
import Once.LinCore.VCode.Arm.Recursion.Body2NodeMid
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

module B2NR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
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

      ans1′ : ∀ {avs ws} (w0 : MV (Bt int)) → avs ≡ (Bt int , w0) ∷ [] → VWs avs ws → ws ≡ wordOf {int} (er w0) ∷ []
      ans1′ w0 refl v = ans1 w0 v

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
      module RunR (Gt : Gates2 fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ e₁ R1P)
                 -- (the answer form `rets`: the last cuts' values are the fold's answer)
                 (R1A : ∀ eE ι p n {avN} mN ky rN r0 r1 → proj₁ (R1P eE ι p n {avN} mN ky rN r0 r1) ≡ avN)
                 (eF : Env) (mE : Mem) (stF : List Susp) (xw : W) (θ : Id → ℕ) (eE : MV E) (ι : Id)
                 (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) (ex : eF x ≡ just xw)
                 (vv : VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) (mmu {F = Kone ⊕f G} ι (minr p)) (xw ∷ []))
                 (Cn : C.FG.CellsO mE θ (mmu ι (minr p)))
                 (hm : LocState.halted (Mem.loc mE) ≡ false)
                 (ih : C.NRG.KidsIH fG p) (wp : Worded p)
                 (ky : Keyed (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n))
                 {avN : List (Σ LTy MV)} (mN : Mts (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n) nodes avN)
                 (aN : avN ≡ (Bt int , FoldI.ansF FI eE (mmu ι (minr p)) n) ∷ []) where
        open Gates2 Gt
        open Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Run fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ e₁ R1P
               Gt eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky mN
          using (N; ci; X₀; X₁; σe; part0; atj-seg)
        open Once.LinCore.VCode.Arm.Recursion.Body2NodeMid.B2NM.RunM fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ e₁ R1P
               Gt eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky mN
          using (A0; part1)
        -- ★ the answer
        e₅ : Env
        e₅ = proj₁ part1
        m₅ : Mem
        m₅ = proj₁ (proj₂ part1)

        Ro = Once.LinCore.VCode.Arm.Recursion.Body2Ret.B2Ret.SR.stageR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₁ R1P (Gates2.gr Gt) aEq eE mE stF xw θ N n mN ky rN r0 r1 e₅ m₅
               (proj₁ (proj₂ (proj₂ (proj₂ part1)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ part1)))))
               (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ part1)))))))
               (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ part1)))))))

        SR : Seg (vstate frF blF (bodyAt 5) e₅ m₅ stF) (vstate frF blF (proj₁ t) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.e′ Ro) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro) stF) m₅ (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro) []
        SR = record { N = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.N Ro ; run = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.run Ro ; tr = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.tr Ro
                     ; fd = ro-freed (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.ro Ro) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ part1)))))
                     ; sk = ro-sk (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.ro Ro) }

        Whole : Seg σe (vstate frF blF (proj₁ t) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.e′ Ro) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro) stF) mE (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro)
                  ([] ++ (X₀ ++ (((Data.Bool.Base.if own then ci ∷ [] else []) ++ X₁) ++ [])))
        Whole = seg-trans (proj₁ (proj₂ part0)) (seg-trans (atj-seg A0) (seg-trans (proj₁ (proj₂ (proj₂ part1))) SR))

        -- ★ end to end
        result : Σ ℕ λ N′ → Σ Env λ e′ → Σ Mem λ m′
                   → stepsS Pv N′ σe ≡ vstate frF blF (proj₁ t) e′ m′ stF
                   × gets e′ rn₁ ≡ just (C.ansW eE (mmu ι (minr p)) n ∷ [])
                   × Freed mE m′ (C.FG.frees θ (mmu ι (minr p)))
                   × Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr Pv N′ σe
                   × SK (cur mE) mE m′
        result =
          Seg.N Whole , Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.e′ Ro , Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro , Seg.run Whole
          , trans (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.get Ro)
              (cong just (trans (ans1′ (FoldI.ansF FI eE (mmu ι (minr p)) n) (trans (R1A eE ι p n mN ky rN r0 r1) aN) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.vals Ro))
                                (cong (_∷ []) (sym (ansW-fold eE (mmu ι (minr p)) n)))))
          , Two.freed-nodeO fG FI eE own g i l k2 p n own θ ι (Seg.fd Whole)
          , Seg.tr Whole
          , Seg.sk Whole
