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

open import Data.Nat.Base using (ℕ; _<ᵇ_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length; map)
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

module Once.LinCore.VCode.Arm.Recursion.NodeStep (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minr)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf; layerOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (rets)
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
import Data.Bool.Base

-- a flat layer's evidence is unique (each functor one constructor)
flat-u : ∀ {G} (a b : Flat G) → a ≡ b
flat-u f-id f-id = refl
flat-u f-one f-one = refl
flat-u f-b f-b = refl
flat-u (f-pair a b) (f-pair c d) = Relation.Binary.PropositionalEquality.Core.cong₂ f-pair (flat-u a c) (flat-u b d)

-- the recursion's layer is the functor's own (`layerOf`)
lay-of : ∀ {G G′} → layerOf (Kone ⊕f G) ≡ just G′ → G ≡ G′
lay-of {G} e = lay _ e
  where
    lay : ∀ {G′} b → (Data.Bool.Base.if b then just G else nothing) ≡ just G′ → G ≡ G′
    lay true  refl = refl
    lay false ()

module NSt {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (Pv : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepsS; findFn)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using ()

  private
    get1 : ∀ (e : Env) r {w} → gets e (r ∷ []) ≡ just (w ∷ []) → e r ≡ just w
    get1 e r {w} q = go (e r) q
      where
        go : ∀ m → maybe′ (λ v → maybe′ (λ ws → just (v ∷ ws)) nothing (just [])) nothing m ≡ just (w ∷ []) → m ≡ just w
        go (just v) refl = refl
        go nothing ()

  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open FoldI FI using (z; c)
    open Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (module N2)
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (module NRG)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (wC)

    -- (`rets`: the last cuts' values at every node, `Body2Val.R1r`)
    R1P : ∀ (j₀ : N2.J) (eE : MV E) → Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.R1F fmt ans bw U ncty fG FI eE own x wC i l g nils nodes (N2.cutR j₀) (length (proj₁ (proj₂ (proj₂ (proj₂ j₀)))))
    R1P j₀ eE = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.R1r fmt ans bw U ncty fG FI eE own x wC i l g nils nodes (length (proj₁ (proj₂ (proj₂ (proj₂ j₀)))))

    module _ (j₀ j₁ : N2.J) (e₀ : N2.J₀ ≡ just j₀) (e₁ : N2.J₁ (N2.cutR j₀) j₀ ≡ just j₁)
             (Gt : Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ (N2.retTail j₁) (N2.cutR j₀) e₀ e₁ (R1P j₀))
             (eN : nodes ≡ c ∷ []) (rn : ℕ)
             (er₁ : Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.rn₁ fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ (N2.retTail j₁) (N2.cutR j₀) e₀ e₁ (R1P j₀) ≡ rn ∷ [])
             (fF : findFn Pv (e-fn g) ≡ just (N2.fun j₀ (N2.retT j₁))) where

      -- ★ the body at a node, as `Call` states it
      body : ∀ ι p → Worded p → C.NRG.KidsIH fG p → C.NRG.Call.BodyAt (N2.fun j₀ (N2.retT j₁)) fF x refl ι p
      body ι p wp ih eF mE stF xw θ eE n ex vv Cn hm =
        case Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.RunR.result fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ (N2.retTail j₁) (N2.cutR j₀) e₀ e₁ (R1P j₀)
               Gt (λ _ _ _ _ _ _ _ _ _ → refl) eF mE stF xw θ eE ι p n ex vv Cn hm ih wp (keyed-node fG FI eE p n)
               (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.mtsR fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n
                 eN)
               refl of λ where
          (N′ , e′ , m′ , RUN , GE , FD , T , S) →
            N′ , e′ , m′ , rn
            , subst (λ rs → stepsS Pv N′ (vstate (fr (N2.fun j₀ (N2.retT j₁))) (VFun.blocks (N2.fun j₀ (N2.retT j₁))) (VFun.entry (N2.fun j₀ (N2.retT j₁))) eF mE stF)
                            ≡ vstate (fr (N2.fun j₀ (N2.retT j₁))) (VFun.blocks (N2.fun j₀ (N2.retT j₁))) (ret rs) e′ m′ stF) er₁ RUN
            , get1 e′ rn (subst (λ rs → gets e′ rs ≡ just _) er₁ GE)
            , FD , T , S

      -- ★★ the node step
      node-step : ∀ ι p → Worded p → C.NRG.KidsIH fG p → ∀ t → C.NRG.GAtS t ι p
      node-step = C.NRG.Call.step (N2.fun j₀ (N2.retT j₁)) fF x refl body

    -- (the lowering's node function at children `ks`, the cell `cellW lay-null …`: `Form.FM.Shape.eg`'s spelling)
    eg2-from : ∀ {g′ ks} → ks ≡ i ∷ l ∷ []
             → Lowering.TreeRecFun.nodeFun U ncty own x (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))))) 1 ks g nils nodes rets ≡ just g′
             → N2.TRF.nodeFun ≡ just g′
    eg2-from refl q = q

    -- ★ THE NODE FUNCTION'S CODE FACTS, at the function `g′` the lowering gives (`nodeFun ≡ just g′`): the gates at its
    -- two joins (`NodeCode.NC.two`) and the answer at its one name. (Static: what `A1` decides on a program's code.)
    module _ {g′ : VFun ℕ} (eg2 : N2.TRF.nodeFun ≡ just g′) where
      private
        T2 = N2.two eg2
        J0 : N2.J
        J0 = N2.Two.j₀ T2
        E0 : N2.J₀ ≡ just J0
        E0 = N2.Two.e₀ T2
        -- (`rets`: the last join, back from `lastOf rets`'s `map retT`)
        RI : Σ N2.J λ j₁ → N2.J₁ (N2.cutR J0) J0 ≡ just j₁ × N2.Two.jt T2 ≡ N2.retT j₁
        RI = N2.ret-inv (N2.J₁ (N2.cutR J0) J0) (N2.Two.e₁ T2)
        J1 : N2.J
        J1 = proj₁ RI
        E1 : N2.J₁ (N2.cutR J0) J0 ≡ just J1
        E1 = proj₁ (proj₂ RI)
        JT : N2.Two.jt T2 ≡ N2.retT J1
        JT = proj₂ (proj₂ RI)

      record Facts : Set where
        field
          Gt  : Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
                  J0 J1 (N2.retTail J1) (N2.cutR J0) E0 E1 (R1P J0)
          eN  : nodes ≡ c ∷ []
          rn  : ℕ
          er₁ : Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.rn₁ fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
                  J0 J1 (N2.retTail J1) (N2.cutR J0) E0 E1 (R1P J0) ≡ rn ∷ []

      -- ★ (A1) decided (the nil's and the node's normal forms given)
      -- (opaque: a user compares it, never runs the gates' computation over the code)
      opaque
        facts? : Bool
        facts? = Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 J0 J1 (N2.retTail J1) (N2.cutR J0) E0 E1 (R1P J0)
                 Data.Bool.Base.∧ Once.LinCore.VCode.Arm.Recursion.Decide.one? (Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.rn₁ fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 J0 J1 (N2.retTail J1) (N2.cutR J0) E0 E1 (R1P J0))

      opaque
        unfolding facts?
        facts-ok : nils ≡ z ∷ [] → nodes ≡ c ∷ [] → facts? ≡ true → Facts
        facts-ok eZ eN q =
          let (r , er) = Once.LinCore.VCode.Arm.Recursion.Decide.one-ok (Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.rn₁ fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 J0 J1 (N2.retTail J1) (N2.cutR J0) E0 E1 (R1P J0))
                           (Once.LinCore.VCode.Arm.Recursion.Decide.∧-r (Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 J0 J1 (N2.retTail J1) (N2.cutR J0) E0 E1 (R1P J0)) q)
          in record { Gt = Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 J0 J1 (N2.retTail J1) (N2.cutR J0) E0 E1 (R1P J0) eZ (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l (Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes rets lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 J0 J1 (N2.retTail J1) (N2.cutR J0) E0 E1 (R1P J0)) q)
                    ; eN = eN ; rn = r ; er₁ = er }

      -- ★★ the node step at `g′`, its name finding it as the recursion renames it (`Lowering.recNamed`)
      node-step-at : Facts
                   → findFn Pv (e-fn g) ≡ just (vfun′ (e-fn g) (VFun.frame g′) (VFun.params g′) (VFun.entry g′) (VFun.blocks g′) (VFun.retw g′) (VFun.arms g′))
                   → ∀ ι p → Worded p → C.NRG.KidsIH fG p → ∀ t → C.NRG.GAtS t ι p
      node-step-at Fa fF′ =
        node-step J0 J1 E0 E1 (Facts.Gt Fa) (Facts.eN Fa) (Facts.rn Fa) (Facts.er₁ Fa)
          (subst (λ h → findFn Pv (e-fn g) ≡ just (vfun′ (e-fn g) (VFun.frame h) (VFun.params h) (VFun.entry h) (VFun.blocks h) (VFun.retw h) (VFun.arms h)))
                 (trans (N2.Two.eF T2) (cong (N2.fun J0) JT)) fF′)
