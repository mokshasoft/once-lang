-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeStep — plan 0.159 arm 2 B (R4c, A4): ★ THE NODE STEP FROM THE BODY.
-- `NodeRun.NR.Call.step` (the call's frame entered and left around the body) applied to `Body2NodeRet.RunR.result`
-- (the body at a node, end to end) at the node function `N2.fun j₀ j₁` (`NodeCode.NC.two` reads the joins off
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
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vfun; ret; module Machine; module Step)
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
    open Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (module N2)
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (wC)
    module PCm = Once.LinCore.VCode.Arm.Recursion.PickCode.PC fmt bw U ncty own x wC 1 i l g nils nodes
    module NP0 = Once.LinCore.VCode.Arm.Recursion.Body2NodePick.B2NP fmt ans bw {FS} U ncty wordOf ldConst fr Pv

    -- (the layer's static bases, the node's symbols numbered as `nodeSyms`)
    τN : ℕ → Data.Maybe.Base.Maybe Base
    τN = τL fG 0 (proj₂ (layIn G 0))

    -- ★ a pick node: its normal form `sv-cond ct na nb`, the sides typed on the code
    module _ (aEq : proj₂ (layIn G 0) ≡ wC) (na nb ct : SV) (eC : c ≡ sv-cond ct na nb) (eNo : nodes ≡ na ∷ nb ∷ ct ∷ [])
             {Aa Ab : FTy Base} (ea : infer τN na ≡ just Aa) (eb : infer τN nb ≡ just Ab) where

      module _ (j₀ j₁ : N2.J) (isA : List (VIns ℕ)) (rsA : List ℕ) (isB : List (VIns ℕ)) (rsB : List ℕ) (frB : ℕ)
               (e₀ : N2.J₀ ≡ just j₀) (e₁ : N2.J₁ (NP0.cut1 fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB) j₀ ≡ just j₁)
               (Gt : Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
                       j₀ j₁ (NP0.t fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB) (NP0.cut1 fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB) e₀ e₁ (NP0.R1P fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB))
               (GP : NP0.GatesP fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB e₀ e₁)
               (rnA rnB : ℕ) (erA : rsA ≡ rnA ∷ []) (erB : rsB ≡ rnB ∷ [])
               (fF : findFn Pv (e-fn g) ≡ just (N2.fun j₀ (j₁ , NP0.t fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB))) where
        Fn : VFun ℕ
        Fn = N2.fun j₀ (j₁ , NP0.t fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB)

        -- ★ the body at a node, as `Call` states it: the taken side's answer
        body : ∀ ι p → Worded p → C.NRG.KidsIH fG p → C.NRG.Call.BodyAt Fn fF x refl ι p
        body ι p wp ih eF mE stF xw θ eE n ex vv Cn hm =
          by (pickV (NSy p n) τN (layer-def fG 0 (proj₂ (layIn G 0)) (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.mapY fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE fG p n))
                    ea eb (subst (λ e → Mt (σS (NSy p n)) e (Bt int) (FoldI.ansF FI eE (mmu ι (minr p)) n)) eC (node-mtI eE ι p n)))
          where
            NSy = Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE
            ky = keyed-node fG FI eE p n
            mN′ : ∀ {avs} → Mts (NSy p n) (na ∷ nb ∷ ct ∷ []) avs → Mts (NSy p n) nodes avs
            mN′ {avs} m = subst (λ ns → Mts (NSy p n) ns avs) (sym eNo) m

            module R (avs : _) (m : Mts (NSy p n) nodes avs) =
              NP0.RunP fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq j₀ j₁ isA rsA isB rsB frB e₀ e₁ Gt GP eF mE stF xw θ eE ι p n ex vv Cn hm ih wp ky m

            σ₀ = vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF
            BR : Set
            BR = Σ ℕ λ N′ → Σ Env λ e′ → Σ Mem λ m′ → Σ ℕ λ rn
                   → stepsS Pv N′ σ₀ ≡ vstate (fr Fn) (VFun.blocks Fn) (ret (rn ∷ [])) e′ m′ stF
                   × e′ rn ≡ just (C.ansW eE (mmu ι (minr p)) n)
                   × Freed mE m′ (C.FG.frees θ (mmu ι (minr p)))
                   × Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr Pv N′ σ₀
                   × SK (cur mE) mE m′

            fin : ∀ {rs rn} → rs ≡ rn ∷ [] → ∀ avs m → R.Res avs m rs → BR
            fin {rs} {rn} er avs m (N′ , e′ , m′ , RUN , GE , FD , T , S) =
              N′ , e′ , m′ , rn
              , subst (λ r → stepsS Pv N′ (vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF) ≡ vstate (fr Fn) (VFun.blocks Fn) (ret r) e′ m′ stF) er RUN
              , get1 e′ rn (subst (λ r → gets e′ r ≡ just _) er GE)
              , FD , T , S

            by : PickV (NSy p n) na nb ct (FoldI.ansF FI eE (mmu ι (minr p)) n) → BR
            by (pv-l u vb mc ma mb) = fin erA _ (mN′ (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))) (R.result-l _ (mN′ (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))) u _ refl)
            by (pv-r u va mc ma mb) = fin erB _ (mN′ (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))) (R.result-r _ (mN′ (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))) u _ refl)

        -- ★★ the node step
        node-step : ∀ ι p → Worded p → C.NRG.KidsIH fG p → ∀ t → C.NRG.GAtS t ι p
        node-step = C.NRG.Call.step Fn fF x refl body

      -- ★ THE PICK NODE FUNCTION'S CODE FACTS, at the function `g′` the lowering gives: its joins and sides read off it
      -- (`PickCode.pickJ`), the gates at them, each side's answer at one name
      module _ {g′ : VFun ℕ} (eg2 : N2.TRF.nodeFun ≡ just g′) where
        private
          T2 = N2.two eg2
          J0 : N2.J
          J0 = N2.Two.j₀ T2
          E0 : N2.J₀ ≡ just J0
          E0 = N2.Two.e₀ T2
          PJ : PCm.PickJ J0 (N2.Two.jt T2)
          PJ = PCm.pickJ J0 (N2.Two.e₁ T2)
          J1 : N2.J
          J1 = PCm.PickJ.j₁ PJ
          iA iB : List (VIns ℕ)
          iA = PCm.PickJ.isA PJ
          iB = PCm.PickJ.isB PJ
          rA rB : List ℕ
          rA = PCm.PickJ.rsA PJ
          rB = PCm.PickJ.rsB PJ
          fB : ℕ
          fB = PCm.PickJ.frB PJ
          E1 : N2.J₁ (NP0.cut1 fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) J0 ≡ just J1
          E1 = PCm.PickJ.eJ PJ
          tP : N2.T
          tP = NP0.t fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB
          JT : N2.Two.jt T2 ≡ (J1 , tP)
          JT = PCm.PickJ.eT PJ
          rn₀ : List ℕ
          rn₀ = proj₁ (proj₂ (proj₂ (proj₂ J0)))
          fr₂ : ℕ
          fr₂ = proj₂ (proj₂ (proj₂ (proj₂ J1)))

          -- (the join's names, as Body2's stages read them: pickJ's)
          V = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.V fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok
                (λ {s} {x} {y₀} → oV {s} {x} {y₀}) J0 J1 tP (NP0.cut1 fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E1
          t1 = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.t1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok
                (λ {s} {x} {y₀} → oV {s} {x} {y₀}) J0 J1 tP (NP0.cut1 fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E1

          just-inj : ∀ {X : Set} {a b : X} → Data.Maybe.Base.just a ≡ just b → a ≡ b
          just-inj refl = refl

          ecs : proj₂ (NP0.cutX fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) ≡ PCm.PickJ.cs PJ
          ecs = cong proj₂ (PCm.PickJ.er PJ)

          eC′ = trans (sym (JNM.JoinV.eC V))
                  (subst (λ cs′ → N2.TR.words N2.TR.sym (N2.TR.freshL (proj₂ (proj₂ (proj₂ (proj₂ J0)))) (length rn₀)) [] (map N2.TR.fieldsLast cs′) (proj₂ (proj₂ (proj₂ (proj₂ J0))) + length rn₀)
                                ≡ just (PCm.PickJ.ccW PJ , PCm.PickJ.cN PJ , PCm.PickJ.frc PJ)) (sym ecs) (PCm.PickJ.eC PJ))
          qC = just-inj eC′
          qfrc : JNM.JoinV.frc V ≡ PCm.PickJ.frc PJ
          qfrc = cong (λ r → proj₂ (proj₂ r)) qC
          eN′ = trans (sym (JNM.JoinV.eN V))
                  (subst (λ f → N2.TR.words f rn₀ [] (map (N2.TR.nilOf 1) (proj₂ (NP0.cutX fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB))) (f + wC) ≡ just (PCm.PickJ.ncW PJ , PCm.PickJ.nN PJ , PCm.PickJ.frn PJ))
                     (sym qfrc)
                     (subst (λ cs′ → N2.TR.words (PCm.PickJ.frc PJ) rn₀ [] (map (N2.TR.nilOf 1) cs′) (PCm.PickJ.frc PJ + wC) ≡ just (PCm.PickJ.ncW PJ , PCm.PickJ.nN PJ , PCm.PickJ.frn PJ))
                        (sym ecs) (PCm.PickJ.eN PJ)))
          qN = just-inj eN′

          t1-eq : t1 ≡ N2.TR.joinN rn₀ (PCm.PickJ.cN PJ) (PCm.PickJ.nN PJ)
          t1-eq = Relation.Binary.PropositionalEquality.Core.cong₂ (N2.TR.joinN rn₀) (cong (λ r → proj₁ (proj₂ r)) qC) (cong (λ r → proj₁ (proj₂ r)) qN)

        record FactsP : Set where
          field
            Gt  : Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
                    J0 J1 tP (NP0.cut1 fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB) E0 E1 (NP0.R1P fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB)
            rdX : ∀ {k} → NP0.RdX fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB k → N2.TR.b₀ + length rn₀ ≤ k
            pX  : All (λ e → plainE e ≡ true) (proj₁ (NP0.cutX fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB))
            leA : fr₂ ≤ PCm.PickJ.frA PJ
            rnA rnB : ℕ
            erA : rA ≡ rnA ∷ []
            erB : rB ≡ rnB ∷ []

        -- (the pick's gates, from its code facts)
        gatesP : FactsP → NP0.GatesP fG FI own g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 aEq J0 J1 iA rA iB rB fB E0 E1
        gatesP Fa = record
          { a′ = PCm.PickJ.a PJ ; b′ = PCm.PickJ.b PJ ; c′ = PCm.PickJ.c PJ ; er3 = cong proj₁ (PCm.PickJ.er PJ)
          ; rdX = FactsP.rdX Fa ; pX = FactsP.pX Fa ; frA = PCm.PickJ.frA PJ
          ; eA = subst (λ t′ → N2.TR.words N2.TR.sym (rn₀ ++ t′) [] (PCm.PickJ.a PJ ∷ []) (suc fr₂) ≡ just (iA , rA , PCm.PickJ.frA PJ)) (sym t1-eq) (PCm.PickJ.eA PJ)
          ; eB = subst (λ t′ → N2.TR.words N2.TR.sym (rn₀ ++ t′) [] (PCm.PickJ.b PJ ∷ []) (PCm.PickJ.frA PJ) ≡ just (iB , rB , fB)) (sym t1-eq) (PCm.PickJ.eB PJ)
          ; leA = FactsP.leA Fa }

        -- ★★ the node step at `g′`
        node-step-at : FactsP
                     → findFn Pv (e-fn g) ≡ just (vfun (e-fn g) (VFun.frame g′) (VFun.params g′) (VFun.entry g′) (VFun.blocks g′) (VFun.retw g′))
                     → ∀ ι p → Worded p → C.NRG.KidsIH fG p → ∀ t → C.NRG.GAtS t ι p
        node-step-at Fa fF′ =
          node-step J0 J1 iA rA iB rB fB E0 E1 (FactsP.Gt Fa) (gatesP Fa) (FactsP.rnA Fa) (FactsP.rnB Fa) (FactsP.erA Fa) (FactsP.erB Fa)
            (subst (λ h → findFn Pv (e-fn g) ≡ just (vfun (e-fn g) (VFun.frame h) (VFun.params h) (VFun.entry h) (VFun.blocks h) (VFun.retw h)))
                   (trans (N2.Two.eF T2) (cong (N2.fun J0) JT)) fF′)
