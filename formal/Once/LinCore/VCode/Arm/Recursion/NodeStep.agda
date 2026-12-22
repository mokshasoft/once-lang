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
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vfun; ret; module Machine; module Step)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; RecInv; rinv; layered; nodeIn; w-bt)
open import Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)
open import Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
open import Once.LinCore.VCode.Arm.Recursion.NodeKeys fmt ans bw using (keyed-node)
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.Body2
import Once.LinCore.VCode.Arm.Recursion.Body2Node
import Once.LinCore.VCode.Arm.Recursion.Body2NodeRet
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
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (KidsIH; GAtS; module Call)

  private
    get1 : ∀ (e : Env) r {w} → gets e (r ∷ []) ≡ just (w ∷ []) → e r ≡ just w
    get1 e r {w} q = go (e r) q
      where
        go : ∀ m → maybe′ (λ v → maybe′ (λ ws → just (v ∷ ws)) nothing (just [])) nothing m ≡ just (w ∷ []) → m ≡ just w
        go (just v) refl = refl
        go nothing ()

  module _ {G : LF} (fG : Flat G) {Γ′} (ds′ : Defs Γ′) {E : LTy} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (I : RecInv ds′ (Kone ⊕f G) alg) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC)
           (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
           (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
           (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           (eI : I ≡ rinv (layered fG kids) w-bt nilS nodeS)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (module N2)

    module _ (j₀ j₁ : N2.J) (e₀ : N2.J₀ ≡ just j₀) (e₁ : N2.J₁ j₀ ≡ just j₁)
             (Gt : Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₀ e₁)
             (rn : ℕ)
             (er₁ : Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.rn₁ fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₀ e₁ ≡ rn ∷ [])
             (fF : findFn Pv (e-fn g) ≡ just (N2.fun j₀ j₁)) where

      -- ★ the body at a node, as `Call` states it
      body : ∀ ι p → Worded p → KidsIH ds′ fG pa alg I g fG p → Call.BodyAt ds′ fG pa alg I g (N2.fun j₀ j₁) fF x rn refl ι p
      body ι p wp ih eF mE stF xw θ eE n ex vv Cn hm =
        case Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.RunR.result fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₀ e₁
               Gt eF mE stF xw θ eE ι p n ex vv Cn hm ih wp (keyed-node ds′ pa alg fG kids nilS nodeS eE p n) of λ where
          (N′ , e′ , m′ , RUN , GE , FD , T , S) →
            N′ , e′ , m′
            , subst (λ rs → stepsS Pv N′ (vstate (fr (N2.fun j₀ j₁)) (VFun.blocks (N2.fun j₀ j₁)) (VFun.entry (N2.fun j₀ j₁)) eF mE stF)
                            ≡ vstate (fr (N2.fun j₀ j₁)) (VFun.blocks (N2.fun j₀ j₁)) (ret rs) e′ m′ stF) er₁ RUN
            , get1 e′ rn (subst (λ rs → gets e′ rs ≡ just _) er₁ GE)
            , FD , T , S

      -- ★★ the node step
      node-step : ∀ ι p → Worded p → KidsIH ds′ fG pa alg I g fG p → ∀ t → GAtS ds′ fG pa alg I g t ι p
      node-step = Call.step ds′ fG pa alg I g (N2.fun j₀ j₁) fF x rn refl body

    -- (the lowering's node function at children `ks`, the cell `cellW lay-null …`: `Form.FM.Shape.eg`'s spelling)
    eg2-from : ∀ {g′ ks} → ks ≡ i ∷ l ∷ []
             → Lowering.TreeRecCode.nodeFun U ncty true x (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))))) 1 ks g nils nodes ≡ just g′
             → N2.TR.nodeFun ≡ just g′
    eg2-from refl q = q

    -- ★ THE NODE FUNCTION'S CODE FACTS, at the function `g′` the lowering gives (`nodeFun ≡ just g′`): the gates at its
    -- two joins (`NodeCode.NC.two`) and the answer at its one name. (Static: what `A1` decides on a program's code.)
    module _ {g′ : VFun ℕ} (eg2 : N2.TR.nodeFun ≡ just g′) where
      private
        T2 = N2.two eg2

      record Facts : Set where
        field
          Gt  : Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.Gates2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2
                  (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2)
          rn  : ℕ
          er₁ : Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.rn₁ fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2
                  (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2) ≡ rn ∷ []

      -- ★ (A1) decided (the nil's and the node's normal forms given)
      -- (opaque: a user compares it, never runs the gates' computation over the code)
      opaque
        facts? : Bool
        facts? = Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2)
                 Data.Bool.Base.∧ Once.LinCore.VCode.Arm.Recursion.Decide.one? (Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.rn₁ fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2))

      opaque
        unfolding facts?
        facts-ok : nils ≡ z ∷ [] → nodes ≡ c ∷ [] → facts? ≡ true → Facts
        facts-ok eZ eN q =
          let (r , er) = Once.LinCore.VCode.Arm.Recursion.Decide.one-ok (Once.LinCore.VCode.Arm.Recursion.Body2NodeRet.B2NR.rn₁ fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2))
                           (Once.LinCore.VCode.Arm.Recursion.Decide.∧-r (Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2)) q)
          in record { Gt = Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2-ok fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2) eZ eN (Once.LinCore.VCode.Arm.Recursion.Decide.∧-l (Once.LinCore.VCode.Arm.Recursion.Body2Node.B2N.gates2? fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2)) q)
                    ; rn = r ; er₁ = er }

      -- ★★ the node step at `g′`, its name finding it as the recursion renames it (`Lowering.recNamed`)
      node-step-at : Facts
                   → findFn Pv (e-fn g) ≡ just (vfun (e-fn g) (VFun.frame g′) (VFun.params g′) (VFun.entry g′) (VFun.blocks g′) (VFun.retw g′))
                   → ∀ ι p → Worded p → KidsIH ds′ fG pa alg I g fG p → ∀ t → GAtS ds′ fG pa alg I g t ι p
      node-step-at Fa fF′ =
        node-step (N2.Two.j₀ T2) (N2.Two.j₁ T2) (N2.Two.e₀ T2) (N2.Two.e₁ T2) (Facts.Gt Fa) (Facts.rn Fa) (Facts.er₁ Fa)
          (subst (λ h → findFn Pv (e-fn g) ≡ just (vfun (e-fn g) (VFun.frame h) (VFun.params h) (VFun.entry h) (VFun.blocks h) (VFun.retw h)))
                 (N2.Two.eF T2) fF′)
