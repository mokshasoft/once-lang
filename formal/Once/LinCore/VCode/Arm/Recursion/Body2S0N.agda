-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2S0N — plan 0.159 arm 2 B (R4c, assembly A3): ★ CHILD 0 A NODE, AT A NODE.
-- From block 0 (the entry's branch taken: child 0's word loaded at `tv`) to block 2: `Body2C0.callRun0` with every
-- hypothesis given by the node:
--   * its fields' words: the cell's (`Body2Fld.fw`), every offset of it loaded (`FA = upTo wC`);
--   * child 0's value and cells (`Kids`, `KidCells`), its answer the fold's (`Body2Fld.kid`, `eI`);
--   * the cut words' values (`Body2Val`: child 0's join's cuts `avs₀`, their swap `Last.fl-mt`);
--   * what the expressions read (`Rd0`: the call path's expressions' reads).
-- The rest are the join's facts decided on the code (`Gates0`, A1).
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

module Once.LinCore.VCode.Arm.Recursion.Body2S0N (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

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
open import Once.LinCore.VCode.Arm.Recursion.Decide using (∧-l; ∧-r; ∨-r; neq?; neq-ok; eq-ok; le-ok; lt-ok; allB; all-true; notIn?; notIn-ok; rdAll; rd-ok; tf)
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.Fold0
import Once.LinCore.VCode.Arm.Recursion.NodeRange
import Once.LinCore.VCode.Arm.Recursion.Worded
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (mt-mono)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Data.Empty using (⊥; ⊥-elim)

module B2S0N {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; Susp)
  open VRelW {FS} U wordOf using (VV; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (ldM; LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; serials)
  open Once.LinCore.VCode.Arm.Recursion.Body2.B2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (NodeV; module NodeV)
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (JoinV; module JoinV)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Two)
  open Once.LinCore.VCode.Arm.Recursion.Body2Fld.B2F fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module NF)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss)
  open Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)

  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (tl : Answer) (lok : LitOK) (oV : OpC)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open FoldI FI using (z; c)
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (readsF; cellOff)

    private
      ltb : ∀ {m n} → (m <ᵇ n) ≡ true → m < n
      ltb {m} {n} q = Data.Nat.Properties.<ᵇ⇒< m n (subst Data.Bool.Base.T (sym q) _)

      -- child `0`'s symbol, one word wide: `a₀`
      ofk : ∀ a j → (Data.Bool.Base.not (j <ᵇ a + 0) Data.Bool.Base.∧ (j <ᵇ a + 1)) ≡ true → j ≡ a
      ofk zero    zero    q  = refl
      ofk zero    (suc j) ()
      ofk (suc a) zero    ()
      ofk (suc a) (suc j) q  = cong suc (ofk a j q)

      n∸n+0 : ∀ a → a Data.Nat.∸ (a + 0) ≡ 0
      n∸n+0 zero    = refl
      n∸n+0 (suc a) = n∸n+0 a

      eta-b : ∀ (w : MV (Bt int)) → mbase (er w) ≡ w
      eta-b (mbase u) = refl

      add0 : ∀ a c′ → a ≡ a + c′ → c′ ≡ 0
      add0 zero    c′ e = sym e
      add0 (suc a) c′ e = add0 a c′ (Data.Nat.Properties.suc-injective e)

      just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
      just-inj refl = refl

    cut0 : List SV × List SV
    cut0 = TR.cutsK false 0 (TR.b₀ + 0) (proj₂ TR.split) []

    -- the nil path's expressions, what they read
    LnN : List SV
    LnN = map (TR.nilOf 0) (proj₂ cut0)

    RdN : ℕ → Set
    RdN k = Any (λ e → k ∈ readsF e []) LnN

    resN : All (λ e → ∀ {k} → k ∈ readsF e [] → RdN k) LnN
    resN = Data.List.Relation.Unary.All.tabulate
             (λ {e} me {k} mk → Data.List.Relation.Unary.Any.map (λ {e′} q → subst (λ e″ → k ∈ readsF e″ []) q mk) me)

    FA : List ℕ
    FA = upTo wC

    fa-lt : ∀ {j} → j ∈ FA → j < wC
    fa-lt m = let (k , lt , q) = ∈-applyUpTo⁻ (λ k → k) m in subst (_< wC) (sym q) lt

    module _ (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) (e₀ : N2.J₀ ≡ just j₀) where
      open C.At j₀ j₁ t cut1

      V0 : JNM.JoinV own x wC 1 (i ∷ l ∷ []) g nils nodes 0 [] [] (proj₁ cut0) (proj₂ cut0) (TR.sym + TR.b₀)
             (proj₁ j₀) (proj₁ (proj₂ j₀)) (proj₁ (proj₂ (proj₂ j₀))) (proj₁ (proj₂ (proj₂ (proj₂ j₀)))) (proj₂ (proj₂ (proj₂ (proj₂ j₀))))
      V0 = Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0.V fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
             (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₀

      frc : ℕ
      frc = JNM.JoinV.frc V0

      t0 : List ℕ
      t0 = Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0.t0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
             (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₀

      -- ★ the nil path's facts on its code (A1 decides them)
      record GatesN : Set where
        field
          xtv  : ¬ (x ≡ tv)
          rdN  : ∀ {k} → RdN k → (k <ᵇ TR.a₀) ≡ false → ⊥
          symb : TR.sym + TR.b₀ ≤ frc + wC
          xf   : x < frc
          pesN : All (λ e → plainE e ≡ true) LnN
          rgN  : All (λ e → Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw (TR.subK 0 e) ≡ true) (proj₂ cut0)
          okN  : movOK t0 (JNM.JoinV.nN V0) ≡ true
          lenN : length t0 ≡ length (JNM.JoinV.nN V0)
          xt   : ¬ (x ∈ t0)
          eZ   : nils ≡ z ∷ []
          rz   : Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw z ≡ true
          rc   : Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw c ≡ true

      -- ★ (A1) decided (`eZ`, the nil's normal form, is the recursion's: given)
      gna gnb gnc gnd gne gnf gng gnh gni gnj gnk : Bool
      gna = neq? x tv
      gnb = rdAll (λ e → readsF e []) (λ k → k <ᵇ TR.a₀) LnN
      gnc = TR.sym + TR.b₀ Data.Nat.≤ᵇ frc + wC
      gnd = suc x Data.Nat.≤ᵇ frc
      gne = allB plainE LnN
      gnf = allB (λ e → Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw (TR.subK 0 e)) (proj₂ cut0)
      gng = movOK t0 (JNM.JoinV.nN V0)
      gnh = length t0 Data.Nat.≡ᵇ length (JNM.JoinV.nN V0)
      gni = notIn? x t0
      gnj = Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw z
      gnk = Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw c

      gatesN? : Bool
      gatesN? = gna Data.Bool.Base.∧ (gnb Data.Bool.Base.∧ (gnc Data.Bool.Base.∧ (gnd Data.Bool.Base.∧ (gne Data.Bool.Base.∧ (gnf Data.Bool.Base.∧
                (gng Data.Bool.Base.∧ (gnh Data.Bool.Base.∧ (gni Data.Bool.Base.∧ (gnj Data.Bool.Base.∧ gnk)))))))))

      gatesN-ok : nils ≡ z ∷ [] → gatesN? ≡ true → GatesN
      gatesN-ok eZ q = record
        { xtv  = neq-ok x tv (∧-l gna q)
        ; rdN  = λ {k} r f → tf (trans (sym (rd-ok (λ e → readsF e []) (λ k → k <ᵇ TR.a₀) LnN (∧-l gnb q₁) r)) f)
        ; symb = le-ok (TR.sym + TR.b₀) (frc + wC) (∧-l gnc q₂)
        ; xf   = lt-ok x frc (∧-l gnd q₃)
        ; pesN = all-true plainE LnN (∧-l gne q₄)
        ; rgN  = all-true (λ e → Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw (TR.subK 0 e)) (proj₂ cut0) (∧-l gnf q₅)
        ; okN  = ∧-l gng q₆
        ; lenN = eq-ok (length t0) (length (JNM.JoinV.nN V0)) (∧-l gnh q₇)
        ; xt   = notIn-ok x t0 (∧-l gni q₈)
        ; eZ   = eZ
        ; rz   = ∧-l gnj q₉
        ; rc   = ∧-r gnj q₉ }
        where
          q₁ : _ ≡ true
          q₁ = ∧-r gna q
          q₂ : _ ≡ true
          q₂ = ∧-r gnb q₁
          q₃ : _ ≡ true
          q₃ = ∧-r gnc q₂
          q₄ : _ ≡ true
          q₄ = ∧-r gnd q₃
          q₅ : _ ≡ true
          q₅ = ∧-r gne q₄
          q₆ : _ ≡ true
          q₆ = ∧-r gnf q₅
          q₇ : _ ≡ true
          q₇ = ∧-r gng q₆
          q₈ : _ ≡ true
          q₈ = ∧-r gnh q₇
          q₉ : _ ≡ true
          q₉ = ∧-r gni q₈

      module S0 (Gt : GatesN) (aEq : proj₂ (layIn G 0) ≡ TR.a₀) (eE : MV E) where
        open GatesN Gt
        open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE using (nodeSyms; kidsN; ls-in; LS; ls-field; ls-kid)

        VC0 : ∀ ι p n {avN : List (Σ LTy MV)} (eN : Mts (nodeSyms p n) nodes avN) (ky : Keyed (nodeSyms p n)) (rN : splitOK TR.const TR.early nodes ≡ true) (nR : ℕ)
              (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
            → Σ (List (Σ LTy MV)) λ avs → Mts (nodeSyms p n) (proj₂ cut0) avs × Once.LinCore.VCode.Arm.Recursion.Body2Val.AVs fmt ans bw avs
                (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.V0 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1)
        VC0 = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VC0 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes

        -- ★ child 0 nil: from block 1 to block 2
        stage0n : ∀ (eF : Env) mE stF xw (θ : Id → ℕ) {ι p} (N : NodeV {G} (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) ι p xw) n
          → eF x ≡ just xw → LocState.halted (Mem.loc mE) ≡ false → Worded p
          → {avN : List (Σ LTy MV)} (eN : Mts (nodeSyms p n) nodes avN) (ky : Keyed (nodeSyms p n)) (rN : splitOK TR.const TR.early nodes ≡ true) (nR : ℕ)
            (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
          → let module T2 = Two fG FI eE own g i l k2 p n in
            ∀ {j} → proj₁ T2.vn₀ ≡ mmu j (minl mone)
          → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (C.SO.slots fG p) i ≡ just (C.SO.sk (proj₁ T2.vn₀))
          → AtJ (vstate frF blF (bodyAt 1) (set eF tv (SV-Tag 0)) (ldM mE (cellPtr (place θ ι)) (SV-Tag 0)) stF) (bodyAt 2) stF xw
                (ldM mE (cellPtr (place θ ι)) (SV-Tag 0)) (C.FG.frees θ (proj₁ T2.vn₀)) t0
                (proj₁ (VC0 ι p n eN ky rN nR r0 r1))
        stage0n eF mE stF xw θ {ι} {p} N n ex h wp eN ky rN nR r0 r1 {j} ev sl =
          subst (λ v → AtJ (vstate frF blF (bodyAt 1) e₁ m stF) (bodyAt 2) stF xw m (C.FG.frees θ v) t0 avs₀) (sym ev)
            (subst (λ fs → AtJ (vstate frF blF (bodyAt 1) e₁ m stF) (bodyAt 2) stF xw m fs t0 avs₀)
                   (sym (Once.LinCore.VCode.Arm.Recursion.FoldFun.FF.if-same fmt ans bw {FS} U ncty wordOf ldConst fr Pv own [])) AT)
          where
            module T2 = Two fG FI eE own g i l k2 p n
            ci = place θ ι
            m = ldM mE (cellPtr ci) (SV-Tag 0)
            e₁ = set eF tv (SV-Tag 0)
            avs₀ = proj₁ (VC0 ι p n eN ky rN nR r0 r1)
            ss = nodeSyms p n
            n₀ = proj₂ T2.vn₀
            fw = NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw
            RS = Once.LinCore.VCode.Arm.Recursion.NodeRange.NRg.rs-node fmt ans bw fG FI eE rz rc p n wp

            -- child 0's symbol, child 0 nil: nil's answer
            kid-nil : ∀ {B} (u : MV B) {b} {h′ : ⟦ b ⟧b} → LS fG 0 (proj₂ (layIn G 0)) p n TR.a₀ (b , h′) → atW h′ B (er u)
                    → Mt (σS ss) z B u
            kid-nil u (ls-field jj h′ ej nj) q =
              ⊥-elim (Data.Nat.Properties.<-irrefl (sym ej)
                        (NF.field-lt fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw nj))
            kid-nil {Bt b′} (mbase a) (ls-kid cn v nc ek nk) refl =
              let c0 = add0 TR.a₀ cn (trans ek (cong (_+ cn) aEq))
                  vq = just-inj (trans (sym (subst (λ c′ → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (kidsN fG p n) c′ ≡ just (v , nc)) c0 nk))
                                       (cong (λ ks → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw ks 0) T2.ek))
                  w0 = FoldI.ansF FI eE (mmu j (minl mone)) n₀
                  mz : Mt (σS []) z (Bt int) w0
                  mz = FoldI.nil-mtI FI eE j n₀
              in subst (λ w′ → Mt (σS ss) z (Bt int) (mbase (er (FoldI.ansF FI eE (proj₁ w′) (proj₂ w′))))) (sym vq)
                   (subst (λ v′ → Mt (σS ss) z (Bt int) (mbase (er (FoldI.ansF FI eE v′ n₀)))) (sym ev)
                     (subst (Mt (σS ss) z (Bt int)) (sym (eta-b w0)) (mt-mono (λ ()) mz)))
            kid-nil {One} u (ls-kid cn v nc ek nk) ()
            kid-nil {Zero} u (ls-kid cn v nc ek nk) ()
            kid-nil {_ ⊗t _} u (ls-kid cn v nc ek nk) ()
            kid-nil {_ ⊕t _} u (ls-kid cn v nc ek nk) ()
            kid-nil {Ct _ _} u (ls-kid cn v nc ek nk) ()
            kid-nil {Fn _ _ _ _} u (ls-kid cn v nc ek nk) ()
            kid-nil {Nu _} u (ls-kid cn v nc ek nk) ()
            kid-nil {μt _} u (ls-kid cn v nc ek nk) ()

            hN : ∀ {j′ B} {u : MV B} → TR.ofK 0 j′ ≡ true → σS₀ ss j′ B (er u) → Mt (σS ss) (TR.nilW (j′ Data.Nat.∸ (TR.a₀ + 0 * 1))) B u
            hN {j′} {B} {u} ok (_ , (b , h′) , mm , q) =
              let ea = ofk TR.a₀ j′ ok
              in subst (λ j″ → Mt (σS ss) (TR.nilW (j″ Data.Nat.∸ (TR.a₀ + 0 * 1))) B u) (sym ea)
                   (subst (λ k → Mt (σS ss) (TR.nilW k) B u) (sym (n∸n+0 TR.a₀))
                     (subst (λ ns → Mt (σS ss) (Data.Maybe.Base.fromMaybe (sv-lit {int} (Data.Integer.Base.+ 0)) (Data.List.Base.head ns)) B u) (sym eZ)
                       (kid-nil u (ls-in fG 0 _ p n (subst (λ k → (k , (b , h′)) ∈ ss) ea mm)) q)))

            mts-nil : ∀ {cs avs} → Mts ss cs avs → All (λ e → Once.LinCore.VCode.Arm.Recursion.Fold0.rngE fmt ans bw (TR.subK 0 e) ≡ true) cs
                    → Mts ss (map (TR.nilOf 0) cs) avs
            mts-nil Mts.[] _ = Mts.[]
            mts-nil (d Mts.∷ ds) (r Data.List.Relation.Unary.All.∷ rs) =
              Once.LinCore.VCode.Arm.Recursion.Fold0.F0.Fold.nilOf-mt fmt ans bw (σS ss) U ncty own x wC 1 (i ∷ l ∷ []) g nils nodes 0 d hN RS r Mts.∷ mts-nil ds rs

            ptr : e₁ x ≡ just (cellPtr ci)
            ptr = trans (set-miss eF tv (SV-Tag 0) x xtv) (trans ex (cong just (NodeV.ex N)))

            Pr : Once.LinCore.VCode.Arm.Recursion.SunkWords.SW.Words.WPre fmt ans bw {FS} U ncty wordOf ldConst fr Pv own x wC 1 (i ∷ l ∷ []) g nils nodes
                   frc ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss [] RdN e₁ m (frc + wC) []
            Pr = record
              { hf = λ ()
              ; hFA = Data.List.Relation.Unary.All.[]
              ; sym-f = λ mk _ lt → proj₂ (NF.fld fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw mk lt)
                                    , ∈-applyUpTo⁺ (λ k → k) (ltb lt)
              ; sym-n = λ _ rk lt _ → ⊥-elim (rdN rk lt)
              ; bel = C.bel-env frc [] (frc + wC) Data.Nat.Properties.≤-refl symb Data.List.Relation.Unary.All.[]
              ; fbb = λ mj → Data.Nat.Properties.+-monoʳ-< frc (fa-lt mj)
              ; ptr = ptr
              ; xnf = λ {jj} _ q → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans xf (Data.Nat.Properties.m≤m+n frc jj)) q
              ; xlt = Data.Nat.Properties.<-≤-trans xf (Data.Nat.Properties.m≤m+n frc wC)
              ; cw = λ mj → NF.cell-at fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw
                               (NF.ne-of fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw sl) (fa-lt mj)
              ; hlt = h }

            AT : AtJ (vstate frF blF (bodyAt 1) e₁ m stF) (bodyAt 2) stF xw m [] t0 avs₀
            AT = Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0.NilP.nilRun fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
                   (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₀ ci fw FA ss RdN stF xw avs₀ e₁ m Pr
                   (trans (set-miss eF tv (SV-Tag 0) x xtv) ex)
                   (mts-nil (proj₁ (proj₂ (VC0 ι p n eN ky rN nR r0 r1))) rgN)
                   pesN resN okN lenN (Data.Nat.Properties.<-≤-trans xf (Data.Nat.Properties.m≤m+n frc wC)) xt
