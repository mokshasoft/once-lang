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
  open Once.LinCore.VCode.Arm.Recursion.NodeRange fmt ans bw using (Worded)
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

    private
      eta-b : ∀ (w : MV (Bt int)) → mbase (er w) ≡ w
      eta-b (mbase u) = refl

      -- the answer's words: its one word
      ans1 : ∀ {ws} (w0 : MV (Bt int)) → VWs ((Bt int , w0) ∷ []) ws → ws ≡ wordOf {int} (er w0) ∷ []
      ans1 (mbase u) (vw VWs.∷ VWs.[]) = cong (_∷ []) (Once.LinCore.VCode.Arm.Recursion.BHWord.BW.vw-bh fmt ans bw {FS} U wordOf refl vw)

      tf : true ≡ false → ⊥
      tf ()

    ansW-fold : ∀ eE v n → ansW ds′ fG pa alg I eE v n ≡ wordOf {int} (er (RecOut.w (Induction.fold ds′ pa alg fG kids w-bt nilS nodeS eE v n)))
    ansW-fold eE v n = cong (λ I′ → wordOf {int} (er (RecOut.w (rec-run ds′ pa alg I′ eE v n)))) eI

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

        σ₀ : VState
        σ₀ = proj₁ part0

        A0 = proj₂ (proj₂ part0)

        σ₂ : VState
        σ₂ = vstate frF blF (bodyAt 2) (AtJ.e′ A0) (AtJ.m′ A0) stF

        t1 : List ℕ
        t1 = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.t1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ e₁

        avs₁ : List (Σ LTy MV)
        avs₁ = proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VC1 fmt ans bw U ncty ds′ pa alg fG kids nilS nodeS eE x wC i l g nils nodes ι p n eN ky rN nR r0 r1)

        -- ★ the mid block and child 1: to child 1's join, by either path
        Part1 : Set
        Part1 = Σ Env λ e₅ → Σ Mem λ m₅ → Seg σ₂ (vstate frF blF (bodyAt 5) e₅ m₅ stF) (AtJ.m′ A0) m₅ ((ci ∷ []) ++ X₁)
                × (e₅ x ≡ just xw) × (LocState.halted (Mem.loc m₅) ≡ false) × Σ (List W) λ ws → (gets e₅ t1 ≡ just ws) × VWs avs₁ ws

        -- ★ the mid block, then child 1
        part1-by : ∀ {v w} → v ≡ v₁ → LocState.heapMem (Mem.loc mE) (cellLoc ci (cellOff wC l)) ≡ just w → VV Rr v₁ (w ∷ []) → KidV Rr v w → Part1
        part1-by ev hl vw (kv-node {j} {q} vvn) =
          AtJ.e′ A1 , AtJ.m′ A1
          , seg-trans SM (atj-seg A1)
          , AtJ.ptr A1 , Freed.f-hlt (AtJ.fd A1) , AtJ.ws A1 , AtJ.get A1 , AtJ.vals A1
          where
            Mo = Once.LinCore.VCode.Arm.Recursion.Body2Mid.B2Mid.SM.stageM fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀ (Gates2.gm Gt) aEq eE eF mE stF xw θ N n Cn eN ky rN nR r0 r1 A0 sl0 hl refl
            SM : Seg σ₂ (vstate frF blF (bodyAt 3) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.e′ Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.m′ Mo) stF) (AtJ.m′ A0) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.m′ Mo) (ci ∷ [])
            SM = record { N = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.N Mo ; run = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.run Mo ; tr = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.tr Mo ; fd = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.fd Mo ; sk = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.sk Mo }
            A1 = Once.LinCore.VCode.Arm.Recursion.Body2S1C.B2S1C.S1.stage1c fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₁ (Gates2.g1 Gt) aEq eE mL stF xw θ N n Cn ih eN ky rN r0 r1
                   (sym ev) vw (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.e′ Mo) (AtJ.fd A0) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.fd Mo) (trans (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.ptr Mo) (cong just (sym (NodeV.ex N)))) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.kid Mo)
                   (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.get Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.vals Mo)
        part1-by ev hl vw (kv-nil {j} z₀) =
          AtJ.e′ A1 , AtJ.m′ A1
          , seg-trans SM (atj-seg A1)
          , AtJ.ptr A1 , Freed.f-hlt (AtJ.fd A1) , AtJ.ws A1 , AtJ.get A1 , AtJ.vals A1
          where
            Mo = Once.LinCore.VCode.Arm.Recursion.Body2Mid.B2Mid.SM.stageM fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₀ (Gates2.gm Gt) aEq eE eF mE stF xw θ N n Cn eN ky rN nR r0 r1 A0 sl0 hl refl
            SM : Seg σ₂ (vstate frF blF (bodyAt 4) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.e′ Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.m′ Mo) stF) (AtJ.m′ A0) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.m′ Mo) (ci ∷ [])
            SM = record { N = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.N Mo ; run = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.run Mo ; tr = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.tr Mo ; fd = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.fd Mo ; sk = Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.sk Mo }
            A1 = Once.LinCore.VCode.Arm.Recursion.Body2S1N.B2S1N.S1N.stage1n fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eI k2 j₀ j₁ e₁ (Gates2.gn1 Gt) aEq eE mL stF xw θ N n wp eN ky rN r0 r1
                   (sym ev) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.e′ Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.fd Mo) (trans (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.ptr Mo) (cong just (sym (NodeV.ex N))))
                   (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.get Mo) (Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut.vals Mo)

        part1 : Part1
        part1 = part1-by refl (proj₁ (proj₂ F1)) (proj₂ (proj₂ F1)) (kid-view (proj₂ (proj₂ F1)))

        -- ★ the answer
        e₅ : Env
        e₅ = proj₁ part1
        m₅ : Mem
        m₅ = proj₁ (proj₂ part1)

        Ro = Once.LinCore.VCode.Arm.Recursion.Body2Ret.B2Ret.SR.stageR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS k2 j₀ j₁ e₁ (Gates2.gr Gt) aEq eE mE stF xw θ N n eN ky rN r0 r1 e₅ m₅
               (proj₁ (proj₂ (proj₂ (proj₂ part1)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ part1)))))
               (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ part1)))))))
               (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ part1)))))))

        SR : Seg (vstate frF blF (bodyAt 5) e₅ m₅ stF) (vstate frF blF (ret rn₁) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.e′ Ro) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro) stF) m₅ (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro) []
        SR = record { N = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.N Ro ; run = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.run Ro ; tr = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.tr Ro
                     ; fd = ro-freed (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.ro Ro) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ part1)))))
                     ; sk = ro-sk (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.ro Ro) }

        Whole : Seg σe (vstate frF blF (ret rn₁) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.e′ Ro) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro) stF) mE (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro)
                  ([] ++ (X₀ ++ (((ci ∷ []) ++ X₁) ++ [])))
        Whole = seg-trans (proj₁ (proj₂ part0)) (seg-trans (atj-seg A0) (seg-trans (proj₁ (proj₂ (proj₂ part1))) SR))

        -- ★ end to end
        result : Σ ℕ λ N′ → Σ Env λ e′ → Σ Mem λ m′
                   → stepsS Pv N′ σe ≡ vstate frF blF (ret rn₁) e′ m′ stF
                   × gets e′ rn₁ ≡ just (ansW ds′ fG pa alg I eE (mmu ι (minr p)) n ∷ [])
                   × Freed mE m′ (map (place θ) (tids (mmu ι (minr p))))
                   × Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr Pv N′ σe
                   × SK (cur mE) mE m′
        result =
          Seg.N Whole , Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.e′ Ro , Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.m′ Ro , Seg.run Whole
          , trans (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.get Ro)
              (cong just (trans (ans1 (RecOut.w (Induction.fold ds′ pa alg fG kids w-bt nilS nodeS eE (mmu ι (minr p)) n)) (Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut.vals Ro))
                                (cong (_∷ []) (sym (ansW-fold eE (mmu ι (minr p)) n)))))
          , Two.freed-node ds′ pa alg fG kids nilS nodeS eE I g i l k2 p n θ ι (Seg.fd Whole)
          , Seg.tr Whole
          , Seg.sk Whole
