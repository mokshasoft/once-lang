-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2S0C — plan 0.159 arm 2 B (R4c, assembly A3): ★ CHILD 0 A NODE, AT A NODE.
-- From block 0 (the entry's branch taken: child 0's word loaded at `tv`) to block 2: `Body2C0.callRun0` with every
-- hypothesis given by the node:
--   * its fields' words: the cell's (`Body2Fld.fw`), every offset of it loaded (`FA = upTo wC`);
--   * child 0's value and cells (`Kids`, `KidCells`), its answer the fold's (`Body2Fld.kid`, `eI`);
--   * the cut words' values (`Body2Val`: child 0's join's cuts `avs₀`, their swap `Last.fl-mt`);
--   * what the expressions read (`Rd0`: the call path's expressions' reads).
-- The rest are the join's facts decided on the code (`Gates0`, A1).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_)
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

module Once.LinCore.VCode.Arm.Recursion.Body2S0C (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; serial)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rinv; layered; nodeIn; w-bt; rec-run; module Induction)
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
import Once.LinCore.VCode.Arm.Recursion.Body2Val
import Once.LinCore.VCode.Arm.Recursion.Body2Fld
import Once.LinCore.VCode.Arm.Recursion.Kids
import Once.LinCore.VCode.Arm.Recursion.KidCells
open import Once.LinCore.VCode.Arm.Recursion.Decide using (∧-l; ∧-r; ∨-r; neq?; neq-ok; eq-ok; allB; all-true; notIn?; notIn-ok; rdAll; rd-ok)

module B2S0C {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; Susp)
  open VRelW {FS} U wordOf using (VV; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (ldM; LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; serials)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (KidsIH)
  open Once.LinCore.VCode.Arm.Recursion.Body2.B2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (NodeV; module NodeV)
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module JoinV)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (kids-ih; module Two)
  open Once.LinCore.VCode.Arm.Recursion.KidCells.KC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-∷; cells-++; ser-++)
  open Once.LinCore.VCode.Arm.Recursion.Body2Fld.B2F fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module NF)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss)

  module _ {G : LF} (fG : Flat G) {Γ′} (ds′ : Defs Γ′) {E : LTy} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (I : RecInv ds′ (Kone ⊕f G) alg) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC)
           (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
           (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
           (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           (eI : I ≡ rinv (layered fG kids) w-bt nilS nodeS)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (readsF; cellOff)
    open Once.LinCore.VCode.Arm.Recursion.FoldFun.FF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ansW)

    -- child 0's join's cuts, its call path's expressions, what they read
    cut0 : List SV × List SV
    cut0 = TR.cutsK false 0 (TR.b₀ + 0) (proj₂ TR.split) []

    Lc0 : List SV
    Lc0 = map TR.fieldsLast (proj₂ cut0)

    Rd0 : ℕ → Set
    Rd0 k = Any (λ e → k ∈ readsF e []) Lc0

    res0 : All (λ e → ∀ {k} → k ∈ readsF e [] → Rd0 k) Lc0
    res0 = Data.List.Relation.Unary.All.tabulate
             (λ {e} me {k} mk → Data.List.Relation.Unary.Any.map (λ {e′} q → subst (λ e″ → k ∈ readsF e″ []) q mk) me)

    private
      ltb : ∀ {m n} → (m <ᵇ n) ≡ true → m < n
      ltb {m} {n} q = Data.Nat.Properties.<ᵇ⇒< m n (subst Data.Bool.Base.T (sym q) _)

    -- the cell's offsets, every one loaded
    FA : List ℕ
    FA = upTo wC

    fa-lt : ∀ {j} → j ∈ FA → j < wC
    fa-lt m = let (k , lt , q) = ∈-applyUpTo⁻ (λ k → k) m in subst (_< wC) (sym q) lt

    -- R3's answer is the fold's
    ansW-fold : ∀ eE v n → ansW ds′ fG pa alg I eE v n ≡ wordOf {int} (er (RecOut.w (Induction.fold ds′ pa alg fG kids w-bt nilS nodeS eE v n)))
    ansW-fold eE v n = cong (λ I′ → wordOf {int} (er (RecOut.w (rec-run ds′ pa alg I′ eE v n)))) eI

    module _ (j₀ j₁ : N2.J) (e₀ : N2.J₀ ≡ just j₀) where
      open C.At j₀ j₁
      -- child 0's join's names, its call path's
      t0 : List ℕ
      t0 = Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0.t0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok
             (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ e₀
      cN0 : List ℕ
      cN0 = JNM.JoinV.cN (Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0.V fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok
             (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ e₀)

      -- ★ the join's facts on its code (A1 decides them)
      record Gates0 : Set where
        field
          xtv  : ¬ (x ≡ tv)
          nf0  : ¬ (TR.sym + TR.a₀ ≡ suc (suc (proj₂ (proj₂ (proj₂ (proj₂ j₁))))) + 0)
          rdA  : ∀ {k} → Rd0 k → (k <ᵇ TR.a₀) ≡ false → k ≡ TR.a₀
          pes  : All (λ e → plainE e ≡ true) Lc0
          ok   : movOK t0 cN0 ≡ true
          len  : length t0 ≡ length cN0
          xt   : ¬ (x ∈ t0)

      -- ★ (A1) decided
      g0a g0b g0c g0d g0e g0f g0g : Bool
      g0a = neq? x tv
      g0b = neq? (TR.sym + TR.a₀) (suc (suc (proj₂ (proj₂ (proj₂ (proj₂ j₁))))) + 0)
      g0c = rdAll (λ e → readsF e []) (λ k → (k <ᵇ TR.a₀) Data.Bool.Base.∨ (k Data.Nat.≡ᵇ TR.a₀)) Lc0
      g0d = allB plainE Lc0
      g0e = movOK t0 cN0
      g0f = length t0 Data.Nat.≡ᵇ length cN0
      g0g = notIn? x t0

      gates0? : Bool
      gates0? = g0a Data.Bool.Base.∧ (g0b Data.Bool.Base.∧ (g0c Data.Bool.Base.∧ (g0d Data.Bool.Base.∧ (g0e Data.Bool.Base.∧ (g0f Data.Bool.Base.∧ g0g)))))

      gates0-ok : gates0? ≡ true → Gates0
      gates0-ok q = record
        { xtv = neq-ok x tv (∧-l g0a q)
        ; nf0 = neq-ok (TR.sym + TR.a₀) (suc (suc (proj₂ (proj₂ (proj₂ (proj₂ j₁))))) + 0) (∧-l g0b q₁)
        ; rdA = λ {k} r f → eq-ok k TR.a₀ (∨-r (rd-ok (λ e → readsF e []) (λ k → (k <ᵇ TR.a₀) Data.Bool.Base.∨ (k Data.Nat.≡ᵇ TR.a₀)) Lc0 (∧-l g0c q₂) r) f)
        ; pes = all-true plainE Lc0 (∧-l g0d q₃)
        ; ok  = ∧-l g0e q₄
        ; len = eq-ok (length t0) (length cN0) (∧-l g0f q₅)
        ; xt  = notIn-ok x t0 (∧-r g0f q₅) }
        where
          q₁ : _ ≡ true
          q₁ = ∧-r g0a q
          q₂ : _ ≡ true
          q₂ = ∧-r g0b q₁
          q₃ : _ ≡ true
          q₃ = ∧-r g0c q₂
          q₄ : _ ≡ true
          q₄ = ∧-r g0d q₃
          q₅ : _ ≡ true
          q₅ = ∧-r g0e q₄

      module S0 (Gt : Gates0) (aEq : proj₂ (layIn G 0) ≡ TR.a₀) (eE : MV E) where
        open Gates0 Gt
        open Once.LinCore.VCode.Arm.Recursion.NodeVal.NV fmt ans bw ds′ pa alg fG kids nilS nodeS eE using (nodeSyms; kidsN)

        -- child 0's join's cuts' values
        VC0 : ∀ ι p n (eN : nodes ≡ c ∷ []) (ky : Keyed (nodeSyms p n)) (rN : rngL nodes ≡ true) (nR : ℕ)
              (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
            → Σ (List (Σ LTy MV)) λ avs → Mts (nodeSyms p n) (proj₂ cut0) avs × Once.LinCore.VCode.Arm.Recursion.Body2Val.AVs fmt ans bw avs
                (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.V0 fmt ans bw U ncty ds′ pa alg fG kids nilS nodeS eE x wC i l g nils nodes ι p n eN ky rN nR r0 r1)
        VC0 = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VC0 fmt ans bw U ncty ds′ pa alg fG kids nilS nodeS eE x wC i l g nils nodes

        -- ★ child 0 a node: from block 0 to block 2
        stage0c : ∀ (eF : Env) mE stF xw (θ : Id → ℕ) {ι p} (N : NodeV {G} (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) ι p xw) n
          → eF x ≡ just xw
          → Cells wC (Mem.alloc mE) (map (place θ) (tids (mmu ι (minr p)))) → LocState.halted (Mem.loc mE) ≡ false
          → KidsIH ds′ fG pa alg I g fG p
          → (eN : nodes ≡ c ∷ []) (ky : Keyed (nodeSyms p n)) (rN : rngL nodes ≡ true) (nR : ℕ)
            (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
          → let module T2 = Two ds′ pa alg fG kids nilS nodeS eE I g i l k2 p n in
            ∀ {cw j q} → proj₁ T2.vn₀ ≡ mmu j (minr q)
          → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (C.SO.slots fG p) i ≡ just (C.SO.sk (proj₁ T2.vn₀))
          → LocState.heapMem (Mem.loc mE) (cellLoc (place θ ι) (cellOff wC i)) ≡ just cw
          → VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) (proj₁ T2.vn₀) (cw ∷ [])
          → AtJ (vstate frF blF (bodyAt 0) (set eF tv cw) (ldM mE (cellPtr (place θ ι)) cw) stF) (bodyAt 2) stF xw
                (ldM mE (cellPtr (place θ ι)) cw) (map (place θ) (tids (proj₁ T2.vn₀))) t0
                (proj₁ (VC0 ι p n eN ky rN nR r0 r1))
        stage0c eF mE stF xw θ {ι} {p} N n ex C h ih eN ky rN nR r0 r1 {cw} {j} {q} ev sl hp vv0 =
          subst (λ v → AtJ (vstate frF blF (bodyAt 0) (set eF tv cw) m stF) (bodyAt 2) stF xw m (map (place θ) (tids v)) t0 avs₀) (sym ev) AT
          where
            module T2 = Two ds′ pa alg fG kids nilS nodeS eE I g i l k2 p n
            module F = NF fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) kids nilS nodeS eE aEq N n xw
            ci = place θ ι
            m = ldM mE (cellPtr ci) cw
            avs₀ = proj₁ (VC0 ι p n eN ky rN nR r0 r1)
            ss = nodeSyms p n
            v₀ = proj₁ T2.vn₀
            n₀ = proj₂ T2.vn₀

            -- child 0's cells, the node's apart
            Cn : Cells wC (Mem.alloc mE) (ci ∷ map (place θ) (tids v₀ ++ (tids (proj₁ T2.vn₁) ++ [])))
            Cn = subst (λ L → Cells wC (Mem.alloc mE) (map (place θ) L)) (T2.tids-two ι) C
            S∷ = cells-∷ ci (map (place θ) (tids v₀ ++ (tids (proj₁ T2.vn₁) ++ []))) Cn
            e++ = Data.List.Properties.map-++ (place θ) (tids v₀) (tids (proj₁ T2.vn₁) ++ [])
            S++ = cells-++ (map (place θ) (tids v₀)) (map (place θ) (tids (proj₁ T2.vn₁) ++ []))
                    (subst (Cells wC (Mem.alloc mE)) e++ (proj₁ (proj₂ S∷)))
            C₀ : Cells wC (Mem.alloc mE) (map (place θ) (tids v₀))
            C₀ = proj₁ S++
            nk₀ : All (λ b → ¬ serial ci ≡ b) (serials (map (place θ) (tids v₀)))
            nk₀ = Data.List.Relation.Unary.All.Properties.++⁻ˡ (serials (map (place θ) (tids v₀)))
                    (subst (All (λ b → ¬ serial ci ≡ b))
                           (trans (cong serials e++) (ser-++ (map (place θ) (tids v₀)) (map (place θ) (tids (proj₁ T2.vn₁) ++ []))))
                           (proj₂ (proj₂ S∷)))

            -- child 0's answer
            just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
            just-inj refl = refl

            add0 : ∀ a c′ → a ≡ a + c′ → c′ ≡ 0
            add0 zero    c′ e = sym e
            add0 (suc a) c′ e = add0 a c′ (Data.Nat.Properties.suc-injective e)

            kidA : ∀ {b h} → (TR.a₀ , (b , h)) ∈ ss → wordOf h ≡ ansW ds′ fG pa alg I eE (mmu j (minr q)) n₀
            kidA {b} {h} mA =
              let (cn , v , nc , ek , nk , wh) = F.kid mA (C.ltb-irr TR.a₀)
                  c0 = add0 TR.a₀ cn ek
                  vq = just-inj (trans (sym (subst (λ c′ → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (kidsN fG p n) c′ ≡ just (v , nc)) c0 nk))
                                       (cong (λ ks → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw ks 0) T2.ek))
              in trans wh (trans (cong (λ vn → wordOf {int} (er (RecOut.w (Induction.fold ds′ pa alg fG kids w-bt nilS nodeS eE (proj₁ vn) (proj₂ vn))))) vq)
                                 (trans (cong (λ v′ → wordOf {int} (er (RecOut.w (Induction.fold ds′ pa alg fG kids w-bt nilS nodeS eE v′ n₀)))) ev)
                                        (sym (ansW-fold eE (mmu j (minr q)) n₀))))

            AT : AtJ (vstate frF blF (bodyAt 0) (set eF tv cw) m stF) (bodyAt 2) stF xw m (map (place θ) (tids (mmu j (minr q)))) t0 avs₀
            AT = Once.LinCore.VCode.Arm.Recursion.Body2C0.B2C0.CallP.callRun0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok
                   (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ e₀ ci F.fw FA ss Rd0 stF xw cw θ eE j q n₀ avs₀ (set eF tv cw) m
                   (trans (set-miss eF tv cw x xtv) ex) (NodeV.ex N) hp
                   (kids-ih ds′ pa alg fG kids nilS nodeS eE I g fG p n ih T2.in₀ ev)
                   (subst (λ v → VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) v (cw ∷ [])) ev vv0)
                   (subst (λ v → Cells wC (Mem.alloc mE) (map (place θ) (tids v))) ev C₀) h
                   (subst (λ v → All (λ b → ¬ serial ci ≡ b) (serials (map (place θ) (tids v)))) ev nk₀)
                   (λ mj → F.cell-at (F.ne-of sl) (fa-lt mj)) fa-lt
                   (λ mk _ lt → proj₂ (F.fld mk lt) , ∈-applyUpTo⁺ (λ k → k) (ltb lt))
                   rdA kidA nf0
                   (Once.LinCore.VCode.Arm.Recursion.Body2Val.mts-map fmt ans bw TR.fieldsLast (λ d → Once.LinCore.VCode.Arm.Recursion.Last.FL.fl-mt fmt ans bw _ U ncty true x wC 1 (i ∷ l ∷ []) g nils nodes d)
                      (proj₁ (proj₂ (VC0 ι p n eN ky rN nR r0 r1))))
                   pes res0 ok len xt
