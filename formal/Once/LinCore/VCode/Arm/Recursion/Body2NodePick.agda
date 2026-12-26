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

module Once.LinCore.VCode.Arm.Recursion.Body2NodePick (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; serial; mbase)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; cnt)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VIns; ret; module Machine; module Step)
import Once.LinCore.VCode.Trace.Residue
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rinv; layered; nodeIn; w-bt; rec-run; module Induction; σS; Syms)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts; Keyed; rngL; cutSyms; module XS)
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
import Once.LinCore.VCode.Arm.Recursion.Body2Pick
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.Kids
import Once.LinCore.VCode.Arm.Recursion.Body2Fld
import Once.LinCore.VCode.Arm.Recursion.PickCuts
import Once.LinCore.VCode.Arm.Recursion.Seg
import Once.LinCore.VCode.Arm.Recursion.Body2Ret
import Once.LinCore.VCode.Arm.Recursion.Body2Node
import Once.LinCore.VCode.Arm.Recursion.Body2NodeMid
open import Once.LinCore.VCode.Arm.Recursion.PickCode fmt bw using (testOf)
open import Once.LinCore.VCode.Arm.Recursion.PickCuts fmt ans bw using (mtsT)
open import Once.LinCore.Core.Syntax fmt using (_⊕t_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥; ⊥-elim)

-- ★ the test's derivation's value is the third's, the sides' the first two (a pick's three results)
mts3 : ∀ {ss es avs} (m : Mts ss es avs) {x y z a b c} → avs ≡ x ∷ y ∷ z ∷ [] → es ≡ a ∷ b ∷ c ∷ []
     → Mts ss (a ∷ []) (x ∷ []) × Mts ss (b ∷ []) (y ∷ []) × (proj₁ (mtsT m) ≡ z ∷ [])
mts3 (d1 Mts.∷ (d2 Mts.∷ (d3 Mts.∷ Mts.[]))) refl refl = (d1 Mts.∷ Mts.[]) , (d2 Mts.∷ Mts.[]) , refl

-- (the test among the three)
test-in : ∀ es {e} → e ∈ testOf es → e ∈ es
test-in (_ ∷ _ ∷ c ∷ []) (here refl) = there (there (here refl))
test-in (_ ∷ _ ∷ c ∷ []) (there ())
test-in [] ()
test-in (_ ∷ []) ()
test-in (_ ∷ _ ∷ []) ()
test-in (_ ∷ _ ∷ _ ∷ _ ∷ _) ()

all-12 : ∀ {X : Set} {P : X → Set} {a b c} → All P (a ∷ b ∷ c ∷ []) → All P (a ∷ []) × All P (b ∷ [])
all-12 (pa All.∷ (pb All.∷ _)) = (pa All.∷ All.[]) , (pb All.∷ All.[])

module B2NP {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open VRelW {FS} U wordOf using (VV; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK; ldM)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; Freed; module Freed)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (KidsIH; SK; cur)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (VWs; RO)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Two)
  open Once.LinCore.VCode.Arm.Recursion.Seg.SG fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Seg; seg-trans)
  open Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
  open Lowering U ncty using (readsF)
  open Once.LinCore.VCode.Arm.Recursion.Body2Fld.B2F fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module NF)

  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open FoldI FI using (z; c)
    open Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes Answer.pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (module N2; module TR; module At)
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes Answer.pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (seqI)

    private
      ans1 : ∀ {ws} (w0 : MV (Bt int)) → VWs ((Bt int , w0) ∷ []) ws → ws ≡ wordOf {int} (er w0) ∷ []
      ans1 (mbase u) (vw VWs.∷ VWs.[]) = cong (_∷ []) (Once.LinCore.VCode.Arm.Recursion.BHWord.BW.vw-bh fmt ans bw {FS} U wordOf refl vw)

    -- ★ a pick's node function at its joins, its sides' words; the test's cuts the last (`PickCuts.R1T`)
    module _ (aEq : proj₂ (layIn G 0) ≡ wC) (j₀ j₁ : N2.J) (isA : List (VIns ℕ)) (rsA : List ℕ) (isB : List (VIns ℕ)) (rsB : List ℕ) (frB : ℕ) where
      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))

      nR : ℕ
      nR = length rn₀

      rn₁ : List ℕ
      rn₁ = proj₁ (proj₂ (proj₂ (proj₂ j₁)))

      fr₂ : ℕ
      fr₂ = proj₂ (proj₂ (proj₂ (proj₂ j₁)))

      t : N2.T
      t = TR.brtOn 1 rn₁ , seqI isA (ret rsA) ∷ seqI isB (ret rsB) ∷ [] , frB

      module PKm (eE : MV E) = Once.LinCore.VCode.Arm.Recursion.PickCuts.PK fmt ans bw U ncty fG FI eE own x wC i l g nils nodes aEq k2

      -- (child 1's cuts of the three; the test's, the last)
      cutX : List SV × List SV
      cutX = TR.cutsX 1 (TR.b₀ + nR) (proj₁ TR.split) []

      cut1 : List SV × List SV
      cut1 = testOf (proj₁ cutX) , proj₂ cutX

      R1P : ∀ (eE : MV E) → Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.R1F fmt ans bw U ncty fG FI eE own x wC i l g nils nodes cut1 nR
      R1P eE = PKm.R1T eE nR

      -- (what the sides read: the three results')
      RdX : ℕ → Set
      RdX k = Any (λ e → k ∈ readsF e []) (proj₁ cutX)

      resX : ∀ {e} → e ∈ proj₁ cutX → ∀ {k} → k ∈ readsF e [] → RdX k
      resX me {k} mk = Data.List.Relation.Unary.Any.map (λ {e′} q → subst (λ e″ → k ∈ readsF e″ []) q mk) me

      module _ (e₀ : N2.J₀ ≡ just j₀) (e₁ : N2.J₁ cut1 j₀ ≡ just j₁) where
        open At j₀ j₁ t cut1
        open Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Gates2; module Gates2)
        open Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes Answer.pick lok
               (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ using (t1)

        -- ★ the pick's own code facts (A1 decides them)
        record GatesP : Set where
          field
            a′ b′ c′ : SV
            er3  : proj₁ cutX ≡ a′ ∷ b′ ∷ c′ ∷ []
            rdX  : ∀ {k} → RdX k → TR.b₀ + nR ≤ k
            pX   : All (λ e → plainE e ≡ true) (proj₁ cutX)
            frA  : ℕ
            eA   : TR.words TR.sym (rn₀ ++ t1) [] (a′ ∷ []) (suc fr₂) ≡ just (isA , rsA , frA)
            eB   : TR.words TR.sym (rn₀ ++ t1) [] (b′ ∷ []) frA ≡ just (isB , rsB , frB)
            leA  : fr₂ ≤ frA

        -- ★ the body at a node, end to end, to the taken side's `ret`
        module RunP (Gt : Gates2 fG FI own g x i l nils nodes Answer.pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ e₁ R1P) (GP : GatesP)
                   (eF : Env) (mE : Mem) (stF : List Susp) (xw : W) (θ : Id → ℕ) (eE : MV E) (ι : Id)
                   (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) (ex : eF x ≡ just xw)
                   (vv : VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) (mmu {F = Kone ⊕f G} ι (minr p)) (xw ∷ []))
                   (Cn : C.FG.CellsO mE θ (mmu ι (minr p)))
                   (hm : LocState.halted (Mem.loc mE) ≡ false)
                   (ih : C.NRG.KidsIH fG p) (wp : Worded p)
                   (ky : Keyed (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n))
                   {avN : List (Σ LTy MV)} (mN : Mts (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n) nodes avN) where
          open Gates2 Gt using (rN; r0; r1)
          open GatesP GP
          open Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Run fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes Answer.pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ e₁ R1P
                 Gt eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky mN
            using (N; ci; X₀; X₁; σe; part0; atj-seg)
          open Once.LinCore.VCode.Arm.Recursion.Body2NodeMid.B2NM.RunM fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes Answer.pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₀ e₁ R1P
                 Gt eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky mN
            using (A0; part1)
          module SRm = Once.LinCore.VCode.Arm.Recursion.Body2Ret.B2Ret.SR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes Answer.pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₁ R1P (Gates2.gr Gt) aEq eE
          module R1 = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n mN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n mN ky rN r0 r1))

          -- block 5 reached
          e₅ : Env
          e₅ = proj₁ part1
          m₅ : Mem
          m₅ = proj₁ (proj₂ part1)
          ex₅ = proj₁ (proj₂ (proj₂ (proj₂ part1)))
          h₅ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ part1))))
          gt₅ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ part1))))))
          vs₅ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ part1))))))

          fw : ℕ → W
          fw = NF.fw fG FI own g x i l nils nodes Answer.pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw

          -- the symbols block 5's words read: the node's, the held words', the last cuts'
          ss : Syms
          ss = (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n
                 Data.List.Base.++ cutSyms TR.b₀ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.H fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n mN ky rN nR r0 r1))
               Data.List.Base.++ cutSyms (TR.b₀ + nR) R1.V1

          module PPm = Once.LinCore.VCode.Arm.Recursion.Body2Pick.B2P.PickP fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
                         j₀ j₁ isA rsA isB rsB frB cut1 e₁ ci fw [] ss RdX

          -- ★ block 5's words' precondition, at the sides' reads
          Pr = SRm.preR RdX rdX mE xw θ N n mN ky rN r0 r1 e₅ m₅ ex₅ h₅ gt₅ vs₅

          -- (the three cut: R1T's cuts)
          M3 = XS.CutsR.mts (PKm.R1X eE nR ι p n mN ky rN r0 r1)

          -- (the test's reads and plainness, among the three)
          resT : All (λ e → ∀ {k} → k ∈ readsF e [] → RdX k) (proj₁ cut1)
          resT = Data.List.Relation.Unary.All.tabulate (λ me → resX (test-in (proj₁ cutX) me))

          sideP : ∀ {s} → s ∈ proj₁ cutX → All (λ e → ∀ {k} → k ∈ readsF e [] → RdX k) (s ∷ [])
          sideP ms = (λ mk → resX ms mk) All.∷ All.[]

          ansV : MV (Bt int)
          ansV = FoldI.ansF FI eE (mmu ι (minr p)) n

          Res : List ℕ → Set
          Res rs = Σ ℕ λ N′ → Σ Env λ e′ → Σ Mem λ m′
                     → stepsS Pv N′ σe ≡ vstate frF blF (ret rs) e′ m′ stF
                     × gets e′ rs ≡ just (C.ansW eE (mmu ι (minr p)) n ∷ [])
                     × Freed mE m′ (C.FG.frees θ (mmu ι (minr p)))
                     × Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr Pv N′ σe
                     × SK (cur mE) mE m′

          -- (from the taken side's run: the body, end to end)
          whole : ∀ {av} → (O : PPm.PickOut stF e₅ m₅ av) → av ≡ (Bt int , ansV) → Res (PPm.PickOut.rs O)
          whole O refl =
            Seg.N W′ , PPm.PickOut.e′ O , PPm.PickOut.m′ O , Seg.run W′
            , trans (PPm.PickOut.get O) (cong just (ans1 ansV (PPm.PickOut.vals O)))
            , Two.freed-nodeO fG FI eE own g i l k2 p n own θ ι (Seg.fd W′)
            , Seg.tr W′
            , Seg.sk W′
            where
              SP : Seg (vstate frF blF (bodyAt 5) e₅ m₅ stF) (vstate frF blF (ret (PPm.PickOut.rs O)) (PPm.PickOut.e′ O) (PPm.PickOut.m′ O) stF) m₅ (PPm.PickOut.m′ O) []
              SP = record { N = PPm.PickOut.N O ; run = PPm.PickOut.run O ; tr = PPm.PickOut.tr O ; fd = ro-freed (PPm.PickOut.ro O) h₅ ; sk = ro-sk (PPm.PickOut.ro O) }
              W′ = seg-trans (proj₁ (proj₂ part0)) (seg-trans (atj-seg A0) (seg-trans (proj₁ (proj₂ (proj₂ part1))) SP))

          -- ★★ the test `inl`: side a's answer (block 6)
          result-l : ∀ {C D} (u : MV C) y → avN ≡ (Bt int , ansV) ∷ y ∷ ((C ⊕t D) , minl {B = D} u) ∷ [] → Res rsA
          result-l {C} {D} u y eAv =
            let (mA , mB , eqL) = mts3 M3 eAv er3
                mT = subst (λ L → Mts ss (proj₁ cut1) L) eqL R1.mts1
                (pa , pb) = all-12 (subst (All (λ e → plainE e ≡ true)) er3 pX)
            in whole (PPm.pickL stF u (Bt int , ansV) e₅ m₅ Pr mT
                       (Once.LinCore.VCode.Arm.Recursion.Body2Ret.B2Ret.GatesR.pesR (Gates2.gr Gt)) resT a′ eA mA pa
                       (sideP (subst (a′ ∈_) (sym er3) (here refl)))) refl

          -- ★★ the test `inr`: side b's answer (block 7)
          result-r : ∀ {C D} (u : MV D) y → avN ≡ y ∷ (Bt int , ansV) ∷ ((C ⊕t D) , minr {A = C} u) ∷ [] → Res rsB
          result-r {C} {D} u y eAv =
            let (mA , mB , eqL) = mts3 M3 eAv er3
                mT = subst (λ L → Mts ss (proj₁ cut1) L) eqL R1.mts1
                (pa , pb) = all-12 (subst (All (λ e → plainE e ≡ true)) er3 pX)
            in whole (PPm.pickR stF u (Bt int , ansV) e₅ m₅ Pr mT
                       (Once.LinCore.VCode.Arm.Recursion.Body2Ret.B2Ret.GatesR.pesR (Gates2.gr Gt)) resT b′ frA leA eB mB pb
                       (sideP (subst (b′ ∈_) (sym er3) (there (here refl))))) refl
