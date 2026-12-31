-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeStep — plan 0.159 arm 2 B (R4c, A4): ★ THE NODE STEP FROM THE BODY.
-- `NodeRun.NR.Call.step` (the call's frame entered and left around the body) applied to `Body2NodeRet.RunR.result`
-- (the body at a node, end to end) at the node function `(Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.fun fmt bw U ncty own x wC 1 i l g nils nodes pick) j₀ j₁` (`NodeCode.NC.two` reads the joins off
-- `TreeRecCode.nodeFun`), the answer at its one name (`rn₁ ≡ rn ∷ []`, a code fact like the gates) and the node's
-- symbols keyed (`NodeKeys.keyed-node`): the step `NodeRun.NR.Ind` takes, from the children's `GAtS` to the node's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<ᵇ_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Unary.All using (All)
import Data.Maybe.Base
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Relation.Binary.PropositionalEquality.Core
open import Function.Base using (case_of_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-fn)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.NodeStepPick (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minr)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf; layerOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (pick)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vfun; vfun′; ret; module Machine; module Step)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; RecInv; rinv; layered; nodeIn; w-bt)
open import Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)
open import Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
open import Once.LinCore.VCode.Arm.Recursion.NodeKeys fmt ans bw using (keyed-node)
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.Body2
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI; module FoldI)
import Once.LinCore.VCode.Arm.Recursion.Body2Node
import Once.LinCore.VCode.Arm.Recursion.Body2NodeRet
import Once.LinCore.VCode.Arm.Recursion.Body2Val
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
import Once.LinCore.VCode.Arm.Recursion.Decide
import Once.LinCore.VCode.Arm.Recursion.Body2NodePick
import Once.LinCore.VCode.Arm.Recursion.Body2J1
import Once.LinCore.VCode.Arm.Recursion.Join
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.PickCode
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.Recursion.Form
import Once.LinCore.VCode.Arm.Recursion.NodeCode
import Relation.Nullary
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-cond)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn)
open import Once.LinCore.Core.FlatTypes using (FTy)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS)
open import Once.LinCore.VCode.Arm.Recursion.Straight fmt ans bw using (infer)
open import Once.LinCore.VCode.Arm.Recursion.PickVal fmt ans bw using (τL; layer-def; PickV; pv-l; pv-r; pickV)
open import Once.LinCore.VCode.Syntax fmt using (VIns)
open import Once.LinCore.Core.Values fmt bw using (mbase)
open import Once.LinCore.Core.Syntax fmt using (_⊕t_)

module NSP {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (Pv : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; gets)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (SK; cur)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepsS; findFn)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; gets-inv; plainE)
  open Lowering U ncty using (readsF)
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv

  private
    -- (an answer's one name: its word)
    get1 : ∀ (e : Env) r {w} → gets e (r ∷ []) ≡ just (w ∷ []) → e r ≡ just w
    get1 e r q = let (w′ , ws′ , er , _ , eq) = gets-inv e r [] q in trans er (cong just (sym (hd-eq eq)))
      where
        hd-eq : ∀ {A : Set} {a b : A} {as bs : List A} → a ∷ as ≡ b ∷ bs → a ≡ b
        hd-eq refl = refl

  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open FoldI FI using (z; c; node-mtI)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (wC)

    -- (the layer's static bases, the node's symbols numbered as `nodeSyms`)
    τN : ℕ → Data.Maybe.Base.Maybe Base
    τN = τL fG 0 (proj₂ (layIn G 0))

    -- ★ a pick node: its normal form `sv-cond ct na nb`, the sides typed on the code
    module _ (aEq : proj₂ (layIn G 0) ≡ wC) (na nb ct : SV) (eC : c ≡ sv-cond ct na nb) (eNo : nodes ≡ na ∷ nb ∷ ct ∷ [])
             {Aa Ab : FTy Base} (ea : infer τN na ≡ just Aa) (eb : infer τN nb ≡ just Ab) where

      module _ (j₀ j₁ : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.J fmt bw U ncty own x wC 1 i l g nils nodes pick)) (isA : List (VIns ℕ)) (rsA : List ℕ) (isB : List (VIns ℕ)) (rsB : List ℕ) (frB : ℕ)
               (e₀ : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.J₀ fmt bw U ncty own x wC 1 i l g nils nodes pick) ≡ just j₀) (e₁ : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.J₁ fmt bw U ncty own x wC 1 i l g nils nodes pick) (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB) j₀ ≡ just j₁)
               (Gt : Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
                       j₀ j₁ (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.t fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB) (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB) e₀ e₁ (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.R1P fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB))
               (GP : Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.GatesP fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB e₀ e₁)
               (rnA rnB : ℕ) (erA : rsA ≡ rnA ∷ []) (erB : rsB ≡ rnB ∷ [])
               (fF : findFn Pv (e-fn g) ≡ just ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.fun fmt bw U ncty own x wC 1 i l g nils nodes pick) j₀ (j₁ , Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.t fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB))) where
        Fn : VFun ℕ
        Fn = (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.fun fmt bw U ncty own x wC 1 i l g nils nodes pick) j₀ (j₁ , Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.t fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB)

        -- ★ the body at a node, as `Call` states it: the taken side's answer
        body : ∀ ι p → Worded p → (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.KidsIH fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) fG p → (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.Call.BodyAt fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) Fn fF x refl ι p
        body ι p wp ih eF mE stF xw θ eE n ex vv Cn hm =
          by (pickV (NSy p n) τN (layer-def fG 0 (proj₂ (layIn G 0)) (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.mapY fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE fG p n))
                    ea eb (subst (λ e → Mt (σS (NSy p n)) e (Bt int) (FoldI.ansF FI eE (mmu ι (minr p)) n)) eC (node-mtI eE ι p n)))
          where
            NSy = Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE
            ky = keyed-node fG FI eE p n
            mN′ : ∀ {avs} → Mts (NSy p n) (na ∷ nb ∷ ct ∷ []) avs → Mts (NSy p n) nodes avs
            mN′ {avs} m = subst (λ ns → Mts (NSy p n) ns avs) (sym eNo) m


            σ₀ = vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF
            BR : Set
            BR = Σ ℕ λ N′ → Σ Env λ e′ → Σ Mem λ m′ → Σ ℕ λ rn
                   → stepsS Pv N′ σ₀ ≡ vstate (fr Fn) (VFun.blocks Fn) (ret (rn ∷ [])) e′ m′ stF
                   × e′ rn ≡ just ((Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.ansW fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) eE (mmu ι (minr p)) n)
                   × Freed mE m′ ((Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.FG.frees fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) θ (mmu ι (minr p)))
                   × Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr Pv N′ σ₀
                   × SK (cur mE) mE m′

            fin : ∀ {rs rn} → rs ≡ rn ∷ [] → ∀ avs m → Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.RunP.Res fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB e₀ e₁ Gt GP eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky {avs} m rs → BR
            fin {rs} {rn} er avs m (N′ , e′ , m′ , RUN , GE , FD , T , S) =
              N′ , e′ , m′ , rn
              , subst (λ r → stepsS Pv N′ (vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF) ≡ vstate (fr Fn) (VFun.blocks Fn) (ret r) e′ m′ stF) er RUN
              , get1 e′ rn (subst (λ r → gets e′ r ≡ just _) er GE)
              , FD , T , S

            by : PickV (NSy p n) na nb ct (FoldI.ansF FI eE (mmu ι (minr p)) n) → BR
            by (pv-l u vb mc ma mb) = fin erA _ (mN′ (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))) (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.RunP.result-l fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB e₀ e₁ Gt GP eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky (mN′ (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))) u _ refl)
            by (pv-r u va mc ma mb) = fin erB _ (mN′ (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))) (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.RunP.result-r fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB e₀ e₁ Gt GP eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky (mN′ (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))) u _ refl)

        -- ★★ the node step
        node-step : ∀ ι p → Worded p → (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.KidsIH fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) fG p → ∀ t → (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.GAtS fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) t ι p
        node-step = (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.Call.step fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) Fn fF x refl body

      -- ★ THE PICK NODE FUNCTION'S CODE FACTS, at the function `g′` the lowering gives: its joins and sides read off it
      -- (`PickCode.pickJ`), the gates at them, each side's answer at one name
      module _ {g′ : VFun ℕ} (eg2 : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TRF.nodeFun fmt bw U ncty own x wC 1 i l g nils nodes pick) ≡ just g′) where
        private
          T2 = (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.two fmt bw U ncty own x wC 1 i l g nils nodes pick) eg2
          J0 : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.J fmt bw U ncty own x wC 1 i l g nils nodes pick)
          J0 = (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.Two.j₀) T2
          E0 : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.J₀ fmt bw U ncty own x wC 1 i l g nils nodes pick) ≡ just J0
          E0 = (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.Two.e₀) T2
          PJ : (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ fmt bw U ncty own x wC 1 i l g nils nodes) J0 ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.Two.jt) T2)
          PJ = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.pickJ fmt bw U ncty own x wC 1 i l g nils nodes) J0 ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.Two.e₁) T2)
          J1 : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.J fmt bw U ncty own x wC 1 i l g nils nodes pick)
          J1 = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.j₁) PJ
          iA iB : List (VIns ℕ)
          iA = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.isA) PJ
          iB = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.isB) PJ
          rA rB : List ℕ
          rA = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.rsA) PJ
          rB = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.rsB) PJ
          fB : ℕ
          fB = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frB) PJ
          E1 : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.J₁ fmt bw U ncty own x wC 1 i l g nils nodes pick) (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) J0 ≡ just J1
          E1 = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.eJ) PJ
          tP : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.T fmt bw U ncty own x wC 1 i l g nils nodes pick)
          tP = Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.t fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB
          JT : (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.Two.jt) T2 ≡ (J1 , tP)
          JT = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.eT) PJ
          rn₀ : List ℕ
          rn₀ = proj₁ (proj₂ (proj₂ (proj₂ J0)))
          fr₂ : ℕ
          fr₂ = proj₂ (proj₂ (proj₂ (proj₂ J1)))

          -- (the join's names, as Body2's stages read them: pickJ's)
          V = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.V fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok
                (λ {s} {x} {y₀} → oV {s} {x} {y₀}) J0 J1 tP (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E1
          t1 = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.t1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok
                (λ {s} {x} {y₀} → oV {s} {x} {y₀}) J0 J1 tP (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E1

          just-inj : ∀ {X : Set} {a b : X} → Data.Maybe.Base.just a ≡ just b → a ≡ b
          just-inj refl = refl

          ecs : proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cutX fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) ≡ (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.cs) PJ
          ecs = cong proj₂ ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.er) PJ)

          eC′ = trans (sym (JNM.JoinV.eC V))
                  (subst (λ cs′ → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.words fmt bw U ncty own x wC 1 i l g nils nodes pick) (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.sym fmt bw U ncty own x wC 1 i l g nils nodes pick) ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.freshL fmt bw U ncty own x wC 1 i l g nils nodes pick) (proj₂ (proj₂ (proj₂ (proj₂ J0)))) (length rn₀)) [] (map (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.fieldsLast fmt bw U ncty own x wC 1 i l g nils nodes pick) cs′) (proj₂ (proj₂ (proj₂ (proj₂ J0))) + length rn₀)
                                ≡ just ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.ccW) PJ , (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.cN) PJ , (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frc) PJ)) (sym ecs) ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.eC) PJ))
          qC = just-inj eC′
          qfrc : JNM.JoinV.frc V ≡ (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frc) PJ
          qfrc = cong (λ r → proj₂ (proj₂ r)) qC
          eN′ = trans (sym (JNM.JoinV.eN V))
                  (subst (λ f → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.words fmt bw U ncty own x wC 1 i l g nils nodes pick) f rn₀ [] (map ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.nilOf fmt bw U ncty own x wC 1 i l g nils nodes pick) 1) (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cutX fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB))) (f + wC) ≡ just ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.ncW) PJ , (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.nN) PJ , (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frn) PJ))
                     (sym qfrc)
                     (subst (λ cs′ → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.words fmt bw U ncty own x wC 1 i l g nils nodes pick) ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frc) PJ) rn₀ [] (map ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.nilOf fmt bw U ncty own x wC 1 i l g nils nodes pick) 1) cs′) ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frc) PJ + wC) ≡ just ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.ncW) PJ , (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.nN) PJ , (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frn) PJ))
                        (sym ecs) ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.eN) PJ)))
          qN = just-inj eN′

          t1-eq : t1 ≡ (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.joinN fmt bw U ncty own x wC 1 i l g nils nodes pick) rn₀ ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.cN) PJ) ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.nN) PJ)
          t1-eq = Relation.Binary.PropositionalEquality.Core.cong₂ ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.joinN fmt bw U ncty own x wC 1 i l g nils nodes pick) rn₀) (cong (λ r → proj₁ (proj₂ r)) qC) (cong (λ r → proj₁ (proj₂ r)) qN)

        private
          CX : List SV
          CX = proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cutX fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB)

        -- (each conjunct opaque: a check unfolds only the one it reads)
        opaque
          G2? : Bool
          G2? = Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 J0 J1 tP (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E0 E1 (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.R1P fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB)
        opaque
          RD? : Bool
          RD? = Once.LinCore.VCode.Arm.Recursion.Decide.rdAll (λ e → readsF e []) (λ k → ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.b₀ fmt bw U ncty own x wC 1 i l g nils nodes pick) + length rn₀) Data.Nat.≤ᵇ k) CX
        opaque
          PX? : Bool
          PX? = Once.LinCore.VCode.Arm.Recursion.Decide.allB plainE CX
        opaque
          LE? : Bool
          LE? = fr₂ Data.Nat.≤ᵇ (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frA) PJ
        opaque
          R? : Bool
          R?  = Once.LinCore.VCode.Arm.Recursion.Decide.one? rA Data.Bool.Base.∧ Once.LinCore.VCode.Arm.Recursion.Decide.one? rB

        opaque
          unfolding G2?
          g2-ok : nils ≡ z ∷ [] → G2? ≡ true → Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
                    J0 J1 tP (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E0 E1 (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.R1P fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB)
          g2-ok eZ q = Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 J0 J1 tP (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E0 E1 (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.R1P fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) eZ q
        opaque
          unfolding RD?
          rd-ok′ : RD? ≡ true → ∀ {k} → Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.RdX fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB k → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.b₀ fmt bw U ncty own x wC 1 i l g nils nodes pick) + length rn₀ ≤ k
          rd-ok′ q {k} r = Once.LinCore.VCode.Arm.Recursion.Decide.le-ok ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.b₀ fmt bw U ncty own x wC 1 i l g nils nodes pick) + length rn₀) k (Once.LinCore.VCode.Arm.Recursion.Decide.rd-ok (λ e → readsF e []) (λ k′ → ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.b₀ fmt bw U ncty own x wC 1 i l g nils nodes pick) + length rn₀) Data.Nat.≤ᵇ k′) CX q r)
        opaque
          unfolding PX?
          px-ok : PX? ≡ true → All (λ e → plainE e ≡ true) CX
          px-ok q = Once.LinCore.VCode.Arm.Recursion.Decide.all-true plainE CX q
        opaque
          unfolding LE?
          le-ok′ : LE? ≡ true → fr₂ ≤ (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frA) PJ
          le-ok′ q = Once.LinCore.VCode.Arm.Recursion.Decide.le-ok fr₂ ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frA) PJ) q
        opaque
          unfolding R?
          r-ok : R? ≡ true → Σ ℕ (λ r → rA ≡ r ∷ []) × Σ ℕ (λ r → rB ≡ r ∷ [])
          r-ok q = Once.LinCore.VCode.Arm.Recursion.Decide.one-ok rA (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l (Once.LinCore.VCode.Arm.Recursion.Decide.one? rA) q) , Once.LinCore.VCode.Arm.Recursion.Decide.one-ok rB (Once.LinCore.VCode.Arm.Recursion.Decide.∧-r (Once.LinCore.VCode.Arm.Recursion.Decide.one? rA) q)

        record FactsP : Set where
          field
            Gt  : Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
                    J0 J1 tP (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.cut1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E0 E1 (Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.R1P fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB)
            rdX : ∀ {k} → Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.RdX fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB k → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.b₀ fmt bw U ncty own x wC 1 i l g nils nodes pick) + length rn₀ ≤ k
            pX  : All (λ e → plainE e ≡ true) CX
            leA : fr₂ ≤ (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frA) PJ
            rnA rnB : ℕ
            erA : rA ≡ rnA ∷ []
            erB : rB ≡ rnB ∷ []


        -- ★ (A1) decided: the node's gates, its reads above the join's names, its words plain, each side one word
        opaque
          factsP? : Bool
          factsP? = G2? Data.Bool.Base.∧ (RD? Data.Bool.Base.∧ (PX? Data.Bool.Base.∧ (LE? Data.Bool.Base.∧ R?)))

        opaque
          unfolding factsP?
          factsP-ok : nils ≡ z ∷ [] → factsP? ≡ true → FactsP
          factsP-ok eZ q =
            let q₁ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r G2? q ; q₂ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r RD? q₁ ; q₃ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r PX? q₂ ; q₄ = Once.LinCore.VCode.Arm.Recursion.Decide.∧-r LE? q₃
                R = r-ok q₄
            in record
              { Gt = g2-ok eZ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l G2? q) ; rdX = rd-ok′ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l RD? q₁) ; pX = px-ok (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l PX? q₂) ; leA = le-ok′ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l LE? q₃)
              ; rnA = proj₁ (proj₁ R) ; rnB = proj₁ (proj₂ R) ; erA = proj₂ (proj₁ R) ; erB = proj₂ (proj₂ R) }

        -- (the pick's gates, from its code facts)
        gatesP : FactsP → Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP.GatesP fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB E0 E1
        gatesP Fa = record
          { a′ = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.a) PJ ; b′ = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.b) PJ ; c′ = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.c) PJ ; er3 = cong proj₁ ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.er) PJ)
          ; rdX = FactsP.rdX Fa ; pX = FactsP.pX Fa ; frA = (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frA) PJ
          ; eA = subst (λ t′ → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.words fmt bw U ncty own x wC 1 i l g nils nodes pick) (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.sym fmt bw U ncty own x wC 1 i l g nils nodes pick) (rn₀ ++ t′) [] ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.a) PJ ∷ []) (suc fr₂) ≡ just (iA , rA , (Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frA) PJ)) (sym t1-eq) ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.eA) PJ)
          ; eB = subst (λ t′ → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.words fmt bw U ncty own x wC 1 i l g nils nodes pick) (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TR.sym fmt bw U ncty own x wC 1 i l g nils nodes pick) (rn₀ ++ t′) [] ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.b) PJ ∷ []) ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.frA) PJ) ≡ just (iB , rB , fB)) (sym t1-eq) ((Once.LinCore.VCode.Arm.Recursion.PickCode.PC.PickJ.eB) PJ)
          ; leA = FactsP.leA Fa }

        -- ★★ the node step at `g′`
        node-step-at : FactsP
                     → findFn Pv (e-fn g) ≡ just (vfun′ (e-fn g) (VFun.frame g′) (VFun.params g′) (VFun.entry g′) (VFun.blocks g′) (VFun.retw g′) (VFun.arms g′))
                     → ∀ ι p → Worded p → (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.KidsIH fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) fG p → ∀ t → (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.GAtS fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) t ι p
        node-step-at Fa fF′ =
          node-step J0 J1 iA rA iB rB fB E0 E1 (FactsP.Gt Fa) (gatesP Fa) (FactsP.rnA Fa) (FactsP.rnB Fa) (FactsP.erA Fa) (FactsP.erB Fa)
            (subst (λ h → findFn Pv (e-fn g) ≡ just (vfun′ (e-fn g) (VFun.frame h) (VFun.params h) (VFun.entry h) (VFun.blocks h) (VFun.retw h) (VFun.arms h)))
                   (trans ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.Two.eF) T2) (cong ((Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.fun fmt bw U ncty own x wC 1 i l g nils nodes pick) J0) JT)) fF′)

    -- (the lowering's node function at the layer's two children, as `N2` reads it)
    eg2-fromP : ∀ {g′ ks} → ks ≡ i ∷ l ∷ []
              → Lowering.TreeRecFun.nodeFun U ncty own x (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))))) 1 ks g nils nodes pick ≡ just g′
              → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TRF.nodeFun fmt bw U ncty own x wC 1 i l g nils nodes pick) ≡ just g′
    eg2-fromP refl q = q

    NodeSteps : Set
    NodeSteps = ∀ ι p → Worded p → (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.KidsIH fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) fG p → ∀ t → (Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code.NRG.GAtS fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})) t ι p

    -- ★★ A PICK NODE'S STEP, DECIDED: where its normal form is a test's (`cs`), the layer's base the cell's, both sides
    -- typed on the code and its code facts hold (`factsP?`); else nothing (what the caller owes)
    pickStep : ∀ cs → c ≡ cs → nodes ≡ Once.LinCore.VCode.Arm.Recursion.Form.FM.nodesOf fmt bw U ncty pick cs → nils ≡ z ∷ []
             → ∀ {g′} → (Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG.TRF.nodeFun fmt bw U ncty own x wC 1 i l g nils nodes pick) ≡ just g′
             → Maybe (findFn Pv (e-fn g) ≡ just (vfun′ (e-fn g) (VFun.frame g′) (VFun.params g′) (VFun.entry g′) (VFun.blocks g′) (VFun.retw g′) (VFun.arms g′)) → NodeSteps)
    pickStep (sv-cond ct na nb) eC eNo eZ {g′} eg2 = byA (proj₂ (layIn G 0) Data.Nat.≟ wC)
      where
        R : Set
        R = findFn Pv (e-fn g) ≡ just (vfun′ (e-fn g) (VFun.frame g′) (VFun.params g′) (VFun.entry g′) (VFun.blocks g′) (VFun.retw g′) (VFun.arms g′)) → NodeSteps
        byA : Relation.Nullary.Dec (proj₂ (layIn G 0) ≡ wC) → Maybe R
        byA (Relation.Nullary.no _) = nothing
        byA (Relation.Nullary.yes aEq) = byI (infer τN na) refl (infer τN nb) refl
          where
            byI : ∀ ma → infer τN na ≡ ma → ∀ mb → infer τN nb ≡ mb → Maybe R
            byI (just Aa) ea (just Ab) eb = byF (factsP? aEq na nb ct eC eNo ea eb eg2) refl
              where
                byF : ∀ b → factsP? aEq na nb ct eC eNo ea eb eg2 ≡ b → Maybe R
                byF true  q = just (node-step-at aEq na nb ct eC eNo ea eb eg2 (factsP-ok aEq na nb ct eC eNo ea eb eg2 eZ q))
                byF false _ = nothing
            byI (just _) _ nothing  _ = nothing
            byI nothing  _ _        _ = nothing
    {-# CATCHALL #-}
    pickStep _ _ _ _ _ = nothing
