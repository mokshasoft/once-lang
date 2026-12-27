-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2Mid — plan 0.159 arm 2 B (R4c, assembly A3): ★ BETWEEN THE CHILDREN, AT A NODE.
-- From block 2 (child 0's join reached, by either path: its `AtJ`) to child 1's test: `Body2M.midRun` with every
-- hypothesis given by the node and the join:
--   * the rest's `WPre` at `sym` over the held names `t0`: its fields the cell's (kept across child 0's frees: the
--     node's cell is apart, `NodeCells`), its held symbols the join's words (`Body2.held-word`: the join's `get`,
--     `vals`; the cuts' values `Body2Val`'s), the layer's symbols below `b₀` (`Body2Fld.sym-lt`);
--   * the rest's values (`Body2Val.mts0`, at the held words' values `avsH`);
--   * child 1's word in the cell, the node's cell live (`KidCells.cells-keep`).
-- The rest are decided on the code (`GatesM`, A1).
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

module Once.LinCore.VCode.Arm.Recursion.Body2Mid (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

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
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rinv; layered; nodeIn; w-bt; rec-run; module Induction; Syms; σS; atW; nil-mt)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts; Keyed; rngL; splitOK)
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
import Once.LinCore.VCode.Arm.Recursion.Body2Val
open import Once.LinCore.VCode.Arm.Recursion.Decide using (∧-l; ∧-r; ∨-r; not-t; le-ok; lt-ok; allB; all-ok; all-true; notIn?; notIn-ok; rdAll; rd-ok)
import Once.LinCore.VCode.Arm.Recursion.Body2Fld
import Once.LinCore.VCode.Arm.Recursion.Kids
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.SunkWords
import Once.LinCore.VCode.Arm.Recursion.Fold0
import Once.LinCore.VCode.Arm.Recursion.NodeRange
import Once.LinCore.VCode.Arm.Recursion.NodeCells
import Once.LinCore.VCode.Arm.Recursion.Body2M
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (cutSyms)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
import Data.Sum.Base
open import Data.Sum.Base using (inj₁; inj₂)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (mt-mono)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Data.Empty using (⊥; ⊥-elim)

module B2Mid {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; Susp)
  open VRelW {FS} U wordOf using (VV; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (ldM; LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; serials; module Freed)
  open Once.LinCore.VCode.Arm.Recursion.Body2.B2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (NodeV; module NodeV)
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (JoinV; module JoinV)
  open Once.LinCore.VCode.Arm.Recursion.Body2Fld.B2F fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module NF)
  open Once.LinCore.VCode.Arm.Recursion.KidCells.KC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-keep)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Two)
  open Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Cells3; cells3O; dι₀O; cιO)
  open FlatMachine {FS} using (tag-test)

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

      lt-ltb : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
      lt-ltb {m} {n} lt = by (m <ᵇ n) refl (Data.Nat.Properties.<⇒<ᵇ lt)
        where
          by : ∀ t → (m <ᵇ n) ≡ t → Data.Bool.Base.T (m <ᵇ n) → (m <ᵇ n) ≡ true
          by true  e _ = e
          by false e q = ⊥-elim (subst Data.Bool.Base.T e q)

      tf : true ≡ false → ⊥
      tf ()

      ltb-f : ∀ {k a} → a ≤ k → (k <ᵇ a) ≡ false
      ltb-f {k} {a} le = by (k <ᵇ a) refl
        where
          by : ∀ t → (k <ᵇ a) ≡ t → (k <ᵇ a) ≡ false
          by true  e = ⊥-elim (Data.Nat.Properties.≤⇒≯ le (ltb e))
          by false e = e

      cut-in : ∀ bs us {k bh} → (k , bh) ∈ cutSyms bs us → bs ≤ k
      cut-in bs (u ∷ us) (Data.List.Relation.Unary.Any.here refl) = Data.Nat.Properties.≤-refl
      cut-in bs (u ∷ us) (Data.List.Relation.Unary.Any.there m) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n bs) (cut-in (suc bs) us m)

      held-in : ∀ hs j {n′} → TR.heldAt hs j ≡ just n′ → n′ ∈ hs
      held-in (h ∷ hs) zero    refl = Data.List.Relation.Unary.Any.here refl
      held-in (h ∷ hs) (suc j) q    = Data.List.Relation.Unary.Any.there (held-in hs j q)

    cut0 : List SV × List SV
    cut0 = TR.cutsK false 0 (TR.b₀ + 0) (proj₂ TR.split) []

    -- the rest's expressions, what they read
    RdM : ℕ → Set
    RdM k = Any (λ e → k ∈ readsF e []) (proj₁ cut0)

    resM : All (λ e → ∀ {k} → k ∈ readsF e [] → RdM k) (proj₁ cut0)
    resM = Data.List.Relation.Unary.All.tabulate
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

      frn : ℕ
      frn = JNM.JoinV.frn V0

      t0 : List ℕ
      t0 = Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0.t0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
             (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₀

      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))

      -- (the name child 1's test reads: `Body2M.tM`)
      tMo : ℕ
      tMo = Data.Bool.Base.if own then TR.sym + l else proj₂ (proj₂ (proj₂ (proj₂ j₁)))

      -- ★ the rest's facts on its code (A1 decides them)
      record GatesM : Set where
        field
          rdM  : ∀ {k} → RdM k → (k <ᵇ TR.a₀) ≡ false → (k <ᵇ TR.b₀) ≡ false
          t0b  : All (λ n′ → TR.sym + TR.a₀ ≤ n′) t0
          t0f  : All (_< frn) t0
          frnA : TR.sym + TR.b₀ ≤ frn
          pesM : All (λ e → plainE e ≡ true) (proj₁ cut0)
          nl   : ¬ (tMo ∈ rn₀)
          xt   : x < tMo

      -- ★ (A1) decided
      gma gmb gmc gmd gme gmf gmg : Bool
      gma = rdAll (λ e → readsF e []) (λ k → (k <ᵇ TR.a₀) Data.Bool.Base.∨ Data.Bool.Base.not (k <ᵇ TR.b₀)) (proj₁ cut0)
      gmb = allB (λ n′ → TR.sym + TR.a₀ Data.Nat.≤ᵇ n′) t0
      gmc = allB (λ n′ → suc n′ Data.Nat.≤ᵇ frn) t0
      gmd = TR.sym + TR.b₀ Data.Nat.≤ᵇ frn
      gme = allB plainE (proj₁ cut0)
      gmf = notIn? tMo rn₀
      gmg = suc x Data.Nat.≤ᵇ tMo

      gatesM? : Bool
      gatesM? = gma Data.Bool.Base.∧ (gmb Data.Bool.Base.∧ (gmc Data.Bool.Base.∧ (gmd Data.Bool.Base.∧ (gme Data.Bool.Base.∧ (gmf Data.Bool.Base.∧ gmg)))))

      gatesM-ok : gatesM? ≡ true → GatesM
      gatesM-ok q = record
        { rdM  = λ {k} r f → not-t (∨-r (rd-ok (λ e → readsF e []) (λ k → (k <ᵇ TR.a₀) Data.Bool.Base.∨ Data.Bool.Base.not (k <ᵇ TR.b₀)) (proj₁ cut0) (∧-l gma q) r) f)
        ; t0b  = all-ok (λ n′ → TR.sym + TR.a₀ Data.Nat.≤ᵇ n′) (λ n′ → le-ok (TR.sym + TR.a₀) n′) t0 (∧-l gmb q₁)
        ; t0f  = all-ok (λ n′ → suc n′ Data.Nat.≤ᵇ frn) (λ n′ → lt-ok n′ frn) t0 (∧-l gmc q₂)
        ; frnA = le-ok (TR.sym + TR.b₀) frn (∧-l gmd q₃)
        ; pesM = all-true plainE (proj₁ cut0) (∧-l gme q₄)
        ; nl   = notIn-ok tMo rn₀ (∧-l gmf q₅)
        ; xt   = lt-ok x tMo (∧-r gmf q₅) }
        where
          q₁ : _ ≡ true
          q₁ = ∧-r gma q
          q₂ : _ ≡ true
          q₂ = ∧-r gmb q₁
          q₃ : _ ≡ true
          q₃ = ∧-r gmc q₂
          q₄ : _ ≡ true
          q₄ = ∧-r gmd q₃
          q₅ : _ ≡ true
          q₅ = ∧-r gme q₄

      module SM (Gt : GatesM) (aEq : proj₂ (layIn G 0) ≡ TR.a₀) (eE : MV E) where
        open GatesM Gt
        open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE using (nodeSyms)
        module BVA = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At fmt ans bw U ncty fG FI eE own x wC i l g nils nodes
          using (V0; VC0; VH; mts0)

        -- ★ child 0's join reached (either path): the rest run, child 1's word loaded, the node's cell freed, the test
        stageM : ∀ (eF : Env) mE stF xw (θ : Id → ℕ) {ι p} (N : NodeV {G} (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) ι p xw) n
          → C.FG.CellsO mE θ (mmu ι (minr p))
          → {avN : List (Σ LTy MV)} (eN : Mts (nodeSyms p n) nodes avN) (ky : Keyed (nodeSyms p n)) (rN : splitOK TR.const TR.early nodes ≡ true) (nR : ℕ)
            (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
          → ∀ {cw0 σ₀} (A0 : AtJ σ₀ (bodyAt 2) stF xw (ldM mE (cellPtr (place θ ι)) cw0)
                                (C.FG.frees θ (proj₁ (Two.vn₀ fG FI eE own g i l k2 p n))) t0
                                (proj₁ (BVA.VC0 ι p n eN ky rN nR r0 r1)))
          → ∀ {j s} → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (C.SO.slots fG p) j ≡ just s
          → ∀ {cl z₁} → LocState.heapMem (Mem.loc mE) (cellLoc (place θ ι) (cellOff wC l)) ≡ just cl → tag-test (just cl) ≡ just z₁
          → Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.MidOut fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
              (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₀ (place θ ι)
              (NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw) FA
              (nodeSyms p n ++ cutSyms (TR.b₀ + 0) (BVA.V0 ι p n eN ky rN nR r0 r1)) RdM
              stF (AtJ.e′ A0) (AtJ.m′ A0) (proj₁ (BVA.VH ι p n eN ky rN nR r0 r1)) cl z₁
        stageM eF mE stF xw θ {ι} {p} N n C eN ky rN nR r0 r1 {cw0} {σ₀} A0 sl {cl} {z₁} hl tg =
          Once.LinCore.VCode.Arm.Recursion.Body2M.B2M.MidP.midRun fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
            (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₀ ci fw FA ss RdM stF avsH e′ m′ cl Pr
            (BVA.mts0 ι p n eN ky rN nR r0 r1) pesM resM
            (trans (Freed.f-miss (AtJ.fd A0) _ (dι₀O fG FI eE own g i l k2 p n own C3)) hl)
            (cιO fG FI eE own g i l k2 p n own C3 (AtJ.fd A0))
            tg nl xt
          where
            ci = place θ ι
            V0v = BVA.V0 ι p n eN ky rN nR r0 r1
            ss = nodeSyms p n ++ cutSyms (TR.b₀ + 0) V0v
            avsH = proj₁ (BVA.VH ι p n eN ky rN nR r0 r1)
            avs₀ = proj₁ (BVA.VC0 ι p n eN ky rN nR r0 r1)
            e′ = AtJ.e′ A0
            m′ = AtJ.m′ A0
            C3 = cells3O fG FI eE own g i l k2 p n own θ ι C
            fw = NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw

            symN : ∀ {k b h n′} → (k , (b , h)) ∈ ss → RdM k → (k <ᵇ TR.a₀) ≡ false → TR.env TR.sym t0 k ≡ just n′
                 → (e′ n′ ≡ just (wordOf h)) × (∀ {jj} → jj ∈ FA → ¬ (n′ ≡ TR.sym + jj))
            symN {k} {b} {h} {n′} mk rk qa en =
              let qb = rdM rk qa
                  hn = trans (sym (C.env-held TR.sym t0 k qa qb)) en
                  nin = held-in t0 (k Data.Nat.∸ TR.b₀) hn
              in byM (∈-++⁻ (nodeSyms p n) mk) qb hn
                 , (λ {jj} mj q → Data.Nat.Properties.<⇒≢
                      (Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< TR.sym (fa-lt mj))
                         (Data.List.Relation.Unary.All.lookup t0b nin)) (sym q))
              where
                byM : ((k , (b , h)) ∈ nodeSyms p n) Data.Sum.Base.⊎ ((k , (b , h)) ∈ cutSyms (TR.b₀ + 0) V0v) → (k <ᵇ TR.b₀) ≡ false → TR.heldAt t0 (k Data.Nat.∸ TR.b₀) ≡ just n′ → e′ n′ ≡ just (wordOf h)
                byM (inj₁ m₁) qb hn =
                  ⊥-elim (tf (trans (sym (lt-ltb (NF.sym-lt fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw k2 m₁))) qb))
                byM (inj₂ m₂) qb hn =
                  C.held-word e′ t0 (AtJ.ws A0) (TR.b₀ + 0) avs₀ V0v (AtJ.get A0) (AtJ.vals A0) (proj₂ (proj₂ (BVA.VC0 ι p n eN ky rN nR r0 r1))) m₂
                    (subst (λ q → TR.heldAt t0 (k Data.Nat.∸ q) ≡ just n′) (sym (Data.Nat.Properties.+-identityʳ TR.b₀)) hn)

            Pr : Once.LinCore.VCode.Arm.Recursion.SunkWords.SW.Words.WPre fmt ans bw {FS} U ncty wordOf ldConst fr Pv own x wC 1 (i ∷ l ∷ []) g nils nodes
                   TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss t0 RdM e′ m′ frn []
            Pr = record
              { hf = λ ()
              ; hFA = Data.List.Relation.Unary.All.[]
              ; sym-f = λ mk _ lt → byF (∈-++⁻ (nodeSyms p n) mk) lt , ∈-applyUpTo⁺ (λ k → k) (ltb lt)
              ; sym-n = symN
              ; bel = C.bel-env TR.sym t0 frn (Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ TR.sym (Data.Nat.Properties.m≤m+n wC 2)) frnA) frnA t0f
              ; fbb = λ mj → Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< TR.sym (Data.Nat.Properties.<-≤-trans (fa-lt mj) (Data.Nat.Properties.m≤m+n wC 2))) frnA
              ; ptr = trans (AtJ.ptr A0) (cong just (NodeV.ex N))
              ; xnf = λ {jj} _ q → Data.Nat.Properties.<⇒≢ (C.x<sym jj) q
              ; xlt = Data.Nat.Properties.<-≤-trans (C.x<sym TR.b₀) frnA
              ; cw = λ mj → trans (Freed.f-miss (AtJ.fd A0) _ (dι₀O fG FI eE own g i l k2 p n own C3))
                                  (NF.cell-at fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw
                                    (NF.ne-of fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw sl) (fa-lt mj))
              ; hlt = Freed.f-hlt (AtJ.fd A0) }
              where
                byF : ∀ {k b} {h : ⟦ b ⟧b} → ((k , (b , h)) ∈ nodeSyms p n) Data.Sum.Base.⊎ ((k , (b , h)) ∈ cutSyms (TR.b₀ + 0) V0v) → (k <ᵇ TR.a₀) ≡ true → fw k ≡ wordOf h
                byF (inj₁ m₁) lt = proj₂ (NF.fld fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw m₁ lt)
                byF {k} (inj₂ m₂) lt = ⊥-elim (tf (trans (sym lt) (cut-ge k m₂)))
                  where
                    cut-ge : ∀ k′ {bh} → (k′ , bh) ∈ cutSyms (TR.b₀ + 0) V0v → (k′ <ᵇ TR.a₀) ≡ false
                    cut-ge k′ m = ltb-f (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n wC 2)
                                    (subst (_≤ k′) (Data.Nat.Properties.+-identityʳ TR.b₀) (cut-in (TR.b₀ + 0) V0v m)))
