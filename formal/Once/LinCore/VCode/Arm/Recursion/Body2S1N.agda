-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2S1N — plan 0.159 arm 2 B (R4c, assembly A3): ★ CHILD 1 NIL, AT A NODE. From
-- block 4 (the mid block's branch taken at nil's tag; the node's cell freed) to block 5: `Body2J1.nilRun1` with every
-- hypothesis given by the node and what ran before:
--   * no field read (`FA = []`): the held symbols the held words (`Body2S1C.held-by`), names below `frc + wC`;
--   * the cut words' nil forms keep the values `avs₁` (`Fold0.nilOf-mt`): child 1's symbol is nil's answer, the symbols
--     words (`NodeRange.rs-node`, `rs-ext` over the held words, D878).
-- The rest are decided on the code (`GatesN1`, A1).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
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

module Once.LinCore.VCode.Arm.Recursion.Body2S1N (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; mbase; serial)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; sv-lit; envOf; normal)
import Data.Integer.Base
import Data.Maybe.Base
import Data.List.Base
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rinv; layered; nodeIn; w-bt; rec-run; module Induction; Syms; σS; σS₀; atW; nil-mt)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts; Keyed; rngL; splitOK)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.Moves fmt ans bw using (movOK)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Answer)
open import Once.LinCore.VCode.Arm.Recursion.NodeCode fmt bw using (module NC)
open import Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.SunkWords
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
import Once.LinCore.VCode.Arm.Recursion.Body2Val
import Once.LinCore.VCode.Arm.Recursion.Body2Fld
import Once.LinCore.VCode.Arm.Recursion.Kids
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.Recursion.Sunk
open import Once.LinCore.VCode.Arm.Recursion.Decide using (∧-l; ∧-r; not-t; eq-ok; le-ok; lt-ok; allB; all-ok; all-true; notIn?; notIn-ok; rdAll; rd-ok)
import Data.Empty
import Once.LinCore.VCode.Arm.Recursion.Fold0
import Once.LinCore.VCode.Arm.Recursion.NodeRange
import Once.LinCore.VCode.Arm.Recursion.Worded
import Once.LinCore.VCode.Arm.Recursion.Body2S1C
import Once.LinCore.VCode.Arm.Recursion.Body2J1
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (cutSyms; BH)
import Data.Sum.Base
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
import Once.LinCore.VCode.Arm.Recursion.Sunk
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (mt-mono)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Data.Empty using (⊥; ⊥-elim)

module B2S1N {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; Susp)
  open VRelW {FS} U wordOf using (VV; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed)
  open Once.LinCore.VCode.Arm.Recursion.Body2.B2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (NodeV; module NodeV)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (VWs)
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (JoinV; module JoinV)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Two)
  open Once.LinCore.VCode.Arm.Recursion.Body2Fld.B2F fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module NF)
  open Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)

  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (tl : Answer) (lok : LitOK) (oV : OpC)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open FoldI FI using (z; c)
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (readsF; cellOff)

    private
      -- child `1`'s symbol, one word wide: `a₀ + 1`
      ofk1 : ∀ a j → (Data.Bool.Base.not (j <ᵇ a + 1) Data.Bool.Base.∧ (j <ᵇ a + 2)) ≡ true → j ≡ a + 1
      ofk1 zero    zero          ()
      ofk1 zero    (suc zero)    q  = refl
      ofk1 zero    (suc (suc j)) ()
      ofk1 (suc a) zero          ()
      ofk1 (suc a) (suc j)       q  = cong suc (ofk1 a j q)

      eta-b : ∀ (w : MV (Bt int)) → mbase (er w) ≡ w
      eta-b (mbase u) = refl

      add1 : ∀ a c′ → a + 1 ≡ a + c′ → c′ ≡ 1
      add1 zero    c′ e = sym e
      add1 (suc a) c′ e = add1 a c′ (Data.Nat.Properties.suc-injective e)

      just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
      just-inj refl = refl

      cut-in : ∀ bs us {k bh} → (k , bh) ∈ cutSyms bs us → bs ≤ k
      cut-in bs (u ∷ us) (Data.List.Relation.Unary.Any.here refl) = Data.Nat.Properties.≤-refl
      cut-in bs (u ∷ us) (Data.List.Relation.Unary.Any.there m) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n bs) (cut-in (suc bs) us m)

    module _ (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) (e₁ : N2.J₁ cut1 j₀ ≡ just j₁)
             (R1P : ∀ (eE : MV E) → Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.R1F fmt ans bw U ncty fG FI eE own x wC i l g nils nodes cut1 (length (proj₁ (proj₂ (proj₂ (proj₂ j₀)))))) where
      open C.At j₀ j₁ t cut1

      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))


      Ln1 : List SV
      Ln1 = map (TR.nilOf 1) (proj₂ cut1)

      Rd1 : ℕ → Set
      Rd1 k = Any (λ e → k ∈ readsF e []) Ln1

      res1 : All (λ e → ∀ {k} → k ∈ readsF e [] → Rd1 k) Ln1
      res1 = Data.List.Relation.Unary.All.tabulate
               (λ {e} me {k} mk → Data.List.Relation.Unary.Any.map (λ {e′} q → subst (λ e″ → k ∈ readsF e″ []) q mk) me)

      open Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
             (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ using (V; t1)

      frc : ℕ
      frc = JNM.JoinV.frc V

      -- ★ child 1's nil path's facts on its code (A1 decides them)
      record GatesN1 : Set where
        field
          rdF  : ∀ {k} → Rd1 k → (k <ᵇ TR.a₀) ≡ true → ⊥
          rdH  : ∀ {k} → Rd1 k → (k <ᵇ TR.a₀) ≡ false → (k <ᵇ TR.b₀) ≡ false
          symb : TR.sym + TR.b₀ ≤ frc + wC
          rnB  : All (_< frc + wC) rn₀
          xl   : x < frc + wC
          pesN : All (λ e → plainE e ≡ true) Ln1
          rgN  : All (λ e → Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw (TR.subK 1 e) ≡ true) (proj₂ cut1)
          okN  : movOK t1 (JNM.JoinV.nN V) ≡ true
          lenN : length t1 ≡ length (JNM.JoinV.nN V)
          xt   : ¬ (x ∈ t1)
          eZ   : nils ≡ z ∷ []
          rz   : Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw z ≡ true
          rc   : Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw c ≡ true

      -- ★ (A1) decided (`eZ` given)
      rdn1? : ℕ → Bool
      rdn1? k = Data.Bool.Base.not (k <ᵇ TR.a₀) Data.Bool.Base.∧ Data.Bool.Base.not (k <ᵇ TR.b₀)

      h1a h1b h1c h1d h1e h1f h1g h1h h1i h1j : Bool
      h1a = rdAll (λ e → readsF e []) rdn1? Ln1
      h1b = TR.sym + TR.b₀ Data.Nat.≤ᵇ frc + wC
      h1c = allB (λ n′ → suc n′ Data.Nat.≤ᵇ frc + wC) rn₀
      h1d = suc x Data.Nat.≤ᵇ frc + wC
      h1e = allB plainE Ln1
      h1f = allB (λ e → Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw (TR.subK 1 e)) (proj₂ cut1)
      h1g = movOK t1 (JNM.JoinV.nN V)
      h1h = length t1 Data.Nat.≡ᵇ length (JNM.JoinV.nN V)
      h1i = notIn? x t1
      h1j = Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw z Data.Bool.Base.∧ Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw c

      gatesN1? : Bool
      gatesN1? = h1a Data.Bool.Base.∧ (h1b Data.Bool.Base.∧ (h1c Data.Bool.Base.∧ (h1d Data.Bool.Base.∧ (h1e Data.Bool.Base.∧ (h1f Data.Bool.Base.∧
                 (h1g Data.Bool.Base.∧ (h1h Data.Bool.Base.∧ (h1i Data.Bool.Base.∧ h1j))))))))

      gatesN1-ok : nils ≡ z ∷ [] → gatesN1? ≡ true → GatesN1
      gatesN1-ok eZ q = record
        { rdF  = λ {k} r t → tf1 (trans (sym t) (not-t (∧-l (Data.Bool.Base.not (k <ᵇ TR.a₀)) (rd k r))))
        ; rdH  = λ {k} r f → not-t (∧-r (Data.Bool.Base.not (k <ᵇ TR.a₀)) (rd k r))
        ; symb = le-ok (TR.sym + TR.b₀) (frc + wC) (∧-l h1b q₁)
        ; rnB  = all-ok (λ n′ → suc n′ Data.Nat.≤ᵇ frc + wC) (λ n′ → lt-ok n′ (frc + wC)) rn₀ (∧-l h1c q₂)
        ; xl   = lt-ok x (frc + wC) (∧-l h1d q₃)
        ; pesN = all-true plainE Ln1 (∧-l h1e q₄)
        ; rgN  = all-true (λ e → Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw (TR.subK 1 e)) (proj₂ cut1) (∧-l h1f q₅)
        ; okN  = ∧-l h1g q₆
        ; lenN = eq-ok (length t1) (length (JNM.JoinV.nN V)) (∧-l h1h q₇)
        ; xt   = notIn-ok x t1 (∧-l h1i q₈)
        ; eZ   = eZ
        ; rz   = ∧-l (Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw z) (∧-r h1i q₈)
        ; rc   = ∧-r (Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw z) (∧-r h1i q₈) }
        where
          tf1 : true ≡ false → Data.Empty.⊥
          tf1 ()
          rd : ∀ k → Rd1 k → rdn1? k ≡ true
          rd k r = rd-ok (λ e → readsF e []) rdn1? Ln1 (∧-l h1a q) r
          q₁ : _ ≡ true
          q₁ = ∧-r h1a q
          q₂ : _ ≡ true
          q₂ = ∧-r h1b q₁
          q₃ : _ ≡ true
          q₃ = ∧-r h1c q₂
          q₄ : _ ≡ true
          q₄ = ∧-r h1d q₃
          q₅ : _ ≡ true
          q₅ = ∧-r h1e q₄
          q₆ : _ ≡ true
          q₆ = ∧-r h1f q₅
          q₇ : _ ≡ true
          q₇ = ∧-r h1g q₆
          q₈ : _ ≡ true
          q₈ = ∧-r h1h q₇

      module S1N (Gt : GatesN1) (aEq : proj₂ (layIn G 0) ≡ TR.a₀) (eE : MV E) where
        open GatesN1 Gt
        open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE using (nodeSyms; kidsN; ls-in; LS; ls-field; ls-kid)

        -- ★ child 1 nil: from block 4 to block 5
        stage1n : ∀ mE stF xw (θ : Id → ℕ) {ι p} (N : NodeV {G} (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) ι p xw) n → Worded p
          → {avN : List (Σ LTy MV)} (eN : Mts (nodeSyms p n) nodes avN) (ky : Keyed (nodeSyms p n)) (rN : splitOK TR.const TR.early nodes ≡ true)
            (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
          → ∀ {j} → proj₁ (Two.vn₁ fG FI eE own g i l k2 p n) ≡ mmu j (minl mone)
          → ∀ {m₁ m} (e : Env) → Freed m₁ m (Data.Bool.Base.if own then place θ ι ∷ [] else []) → e x ≡ just xw
          → ∀ {hws} → gets e rn₀ ≡ just hws
          → VWs (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1)) hws
          → AtJ (vstate frF blF (bodyAt 4) e m stF) (bodyAt 5) stF xw m (C.FG.frees θ (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n))) t1
                (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))))
        stage1n mE stF xw θ {ι} {p} N n wp eN ky rN r0 r1 {j} ev {m₁} {m} e fd1 ex {hws} gt vh =
          subst (λ v → AtJ (vstate frF blF (bodyAt 4) e m stF) (bodyAt 5) stF xw m (C.FG.frees θ v) t1 avs₁) (sym ev)
            (subst (λ fs → AtJ (vstate frF blF (bodyAt 4) e m stF) (bodyAt 5) stF xw m fs t1 avs₁)
                   (sym (Once.LinCore.VCode.Arm.Recursion.FoldFun.FF.if-same fmt ans bw {FS} U ncty wordOf ldConst fr Pv own [])) AT)
          where
            ci : Id
            ci = place θ ι
            nR : ℕ
            nR = length rn₀
            avs₁ : List (Σ LTy MV)
            avs₁ = proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1)))
            Hs : List BH
            Hs = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.H fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1
            ss : Syms
            ss = nodeSyms p n ++ cutSyms TR.b₀ Hs
            n₁ : ℕ
            n₁ = proj₂ (Two.vn₁ fG FI eE own g i l k2 p n)

            RS : Once.LinCore.VCode.Arm.Recursion.Fold0.F0.RS fmt ans bw (σS ss)
            RS = Once.LinCore.VCode.Arm.Recursion.NodeRange.rs-ext fmt ans bw
                   (Once.LinCore.VCode.Arm.Recursion.NodeRange.NRg.rs-node fmt ans bw fG FI eE rz rc p n wp) TR.b₀
                   (proj₁ (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1)))
                   r0
                   (proj₂ (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1)))

            -- child 1's symbol, child 1 nil: nil's answer
            kid-nil : ∀ {B} (u : MV B) {b} {h′ : ⟦ b ⟧b} → LS fG 0 (proj₂ (layIn G 0)) p n (TR.a₀ + 1) (b , h′) → atW h′ B (er u)
                    → Mt (σS ss) z B u
            kid-nil u (ls-field jj h′ ej nj) q =
              ⊥-elim (Data.Nat.Properties.≤⇒≯ (Data.Nat.Properties.m≤m+n wC 1)
                        (subst (_< wC) (sym ej) (NF.field-lt fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw nj)))
            kid-nil {Bt b′} (mbase a) (ls-kid cn v nc ek nk) refl =
              let c1 = add1 TR.a₀ cn (trans ek (cong (_+ cn) aEq))
                  vq = just-inj (trans (sym (subst (λ c′ → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (kidsN fG p n) c′ ≡ just (v , nc)) c1 nk))
                                       (cong (λ ks → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw ks 1) (Two.ek fG FI eE own g i l k2 p n)))
                  w0 = FoldI.ansF FI eE (mmu j (minl mone)) n₁
                  mz : Mt (σS []) z (Bt int) w0
                  mz = FoldI.nil-mtI FI eE j n₁
              in subst (λ w′ → Mt (σS ss) z (Bt int) (mbase (er (FoldI.ansF FI eE (proj₁ w′) (proj₂ w′))))) (sym vq)
                   (subst (λ v′ → Mt (σS ss) z (Bt int) (mbase (er (FoldI.ansF FI eE v′ n₁)))) (sym ev)
                     (subst (Mt (σS ss) z (Bt int)) (sym (eta-b w0)) (mt-mono (λ ()) mz)))
            kid-nil {One} u (ls-kid cn v nc ek nk) ()
            kid-nil {Zero} u (ls-kid cn v nc ek nk) ()
            kid-nil {_ ⊗t _} u (ls-kid cn v nc ek nk) ()
            kid-nil {_ ⊕t _} u (ls-kid cn v nc ek nk) ()
            kid-nil {Ct _ _} u (ls-kid cn v nc ek nk) ()
            kid-nil {Fn _ _ _ _} u (ls-kid cn v nc ek nk) ()
            kid-nil {Nu _} u (ls-kid cn v nc ek nk) ()
            kid-nil {μt _} u (ls-kid cn v nc ek nk) ()

            hN : ∀ {j′ B} {u : MV B} → TR.ofK 1 j′ ≡ true → σS₀ ss j′ B (er u) → Mt (σS ss) (TR.nilW (j′ Data.Nat.∸ (TR.a₀ + 1 * 1))) B u
            hN {j′} {B} {u} ok (_ , (b , h′) , mm , q) =
              let ea = ofk1 TR.a₀ j′ ok
              in subst (λ j″ → Mt (σS ss) (TR.nilW (j″ Data.Nat.∸ (TR.a₀ + 1 * 1))) B u) (sym ea)
                   (subst (λ k → Mt (σS ss) (TR.nilW k) B u) (sym (Data.Nat.Properties.n∸n≡0 (TR.a₀ + 1)))
                     (subst (λ ns → Mt (σS ss) (Data.Maybe.Base.fromMaybe (sv-lit {int} (Data.Integer.Base.+ 0)) (Data.List.Base.head ns)) B u) (sym eZ)
                       (byS (∈-++⁻ (nodeSyms p n) (subst (λ k → (k , (b , h′)) ∈ ss) ea mm)) q)))
              where
                byS : ((TR.a₀ + 1 , (b , h′)) ∈ nodeSyms p n) Data.Sum.Base.⊎ ((TR.a₀ + 1 , (b , h′)) ∈ cutSyms TR.b₀ Hs) → atW h′ B (er u) → Mt (σS ss) z B u
                byS (inj₁ m₁′) q′ = kid-nil u (ls-in fG 0 _ p n m₁′) q′
                byS (inj₂ m₂) q′ = ⊥-elim (Data.Nat.Properties.≤⇒≯ (cut-in TR.b₀ Hs m₂) (Data.Nat.Properties.+-monoʳ-< TR.a₀ (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s Data.Nat.Base.z≤n))))

            mts-nil : ∀ {cs avs} → Mts ss cs avs → All (λ e → Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw (TR.subK 1 e) ≡ true) cs
                    → Mts ss (map (TR.nilOf 1) cs) avs
            mts-nil Mts.[] _ = Mts.[]
            mts-nil (d Mts.∷ ds) (r Data.List.Relation.Unary.All.∷ rs) =
              Once.LinCore.VCode.Arm.Recursion.Fold0.F0.Fold.nilOf-mt fmt ans bw (σS ss) U ncty own x wC 1 (i ∷ l ∷ []) g nils nodes 1 d hN RS r Mts.∷ mts-nil ds rs

            Pr : Once.LinCore.VCode.Arm.Recursion.SunkWords.SW.Words.WPre fmt ans bw {FS} U ncty wordOf ldConst fr Pv own x wC 1 (i ∷ l ∷ []) g nils nodes
                   frc ci (NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw) []
                   lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss rn₀ Rd1 e m (frc + wC) []
            Pr = record
              { hf = λ ()
              ; hFA = Data.List.Relation.Unary.All.[]
              ; sym-f = λ _ rk lt → ⊥-elim (rdF rk lt)
              ; sym-n = λ {k} mk rk qa en →
                  Once.LinCore.VCode.Arm.Recursion.Body2S1C.B2S1C.held-by fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
                    (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 j₀ j₁ t cut1 e₁ R1P eE ι p n eN ky rN r0 r1 e hws gt vh
                    (NF.sym-lt fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw k2)
                    (∈-++⁻ (nodeSyms p n) mk) (rdH rk qa) (trans (sym (C.env-held frc rn₀ k qa (rdH rk qa))) en)
                  , (λ ())
              ; bel = C.bel-env frc rn₀ (frc + wC) Data.Nat.Properties.≤-refl symb rnB
              ; fbb = λ ()
              ; ptr = trans ex (cong just (NodeV.ex N))
              ; xnf = λ ()
              ; xlt = xl
              ; cw = λ ()
              ; hlt = Freed.f-hlt fd1 }

            AT : AtJ (vstate frF blF (bodyAt 4) e m stF) (bodyAt 5) stF xw m [] t1 avs₁
            AT = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.NilP1.nilRun1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
                   (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ ci (NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw) [] ss Rd1
                   stF xw avs₁ e m Pr ex
                   (mts-nil (proj₁ (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))))) rgN)
                   pesN res1 okN lenN xl xt
