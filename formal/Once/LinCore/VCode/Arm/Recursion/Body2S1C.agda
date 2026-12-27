-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2S1C — plan 0.159 arm 2 B (R4c, assembly A3): ★ CHILD 1 A NODE, AT A NODE.
-- From block 3 (the mid block's branch taken: child 1's word at `sym + l`, the held words at `rn₀`, the node's cell
-- freed) to block 5: `Body2C1.callRun1` with every hypothesis given by the node and what ran before:
--   * child 1's value and cells, framed across child 0's frees and the node's cell's (`FreeKeepsWords.vv-frame` over
--     `Segment.freed-frm`; `KidCells.cells-keep`): its counted ids are its tids (`KidCells.cnt-tids`), apart from
--     child 0's and the node's (`NodeCells`);
--   * its answer the fold's (`Body2Fld.kid` at `a₀ + 1`);
--   * the held symbols the held words (`Body2.held-word`, the held words' values `Body2Val.avsH`);
--   * the cut words' values (`Body2Val`: child 1's join's cuts `avs₁`, their swap `Last.fl-mt`).
-- No field is read past the node's cell's free (`FA = []`). The rest are decided on the code (`Gates1`, A1).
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

module Once.LinCore.VCode.Arm.Recursion.Body2S1C (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; serial)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; cnt)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rinv; layered; nodeIn; w-bt; rec-run; module Induction; σS; Syms)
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
import Once.LinCore.VCode.Arm.Recursion.Body2J1
import Once.LinCore.VCode.Arm.Recursion.Body2Val
import Once.LinCore.VCode.Arm.Recursion.Body2Fld
import Once.LinCore.VCode.Arm.Recursion.Kids
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.Recursion.NodeCells
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.Body2C1
open import Once.LinCore.VCode.Arm.Recursion.Decide using (∧-l; ∧-r; ∨-r; not-t; eq-ok; le-ok; allB; all-true; notIn?; notIn-ok; rdAll; rd-ok)
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.FreeKeepsWords
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (cutSyms; BH)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Sum.Base
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)

module B2S1C {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; Susp)
  open VRelW {FS} U wordOf using (VV; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; serials; Freed)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (KidsIH)
  open Once.LinCore.VCode.Arm.Recursion.Body2.B2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (NodeV; module NodeV)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (VWs)
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module JoinV)
  open Once.LinCore.VCode.Arm.Recursion.Kids.KD fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (kids-ih; module Two)
  open Once.LinCore.VCode.Arm.Recursion.KidCells.KC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-keep; cnt-tids)
  open Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells3; module Cells3; cells3; keep1; vv1)
  open Once.LinCore.VCode.Arm.Recursion.Body2Fld.B2F fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module NF)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-frm)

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

      ltb-f : ∀ {k a} → a ≤ k → (k <ᵇ a) ≡ false
      ltb-f {k} {a} le = by (k <ᵇ a) refl
        where
          by : ∀ t → (k <ᵇ a) ≡ t → (k <ᵇ a) ≡ false
          by true  e = ⊥-elim (Data.Nat.Properties.≤⇒≯ le (ltb e))
          by false e = e

      lt-ltb : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
      lt-ltb {m} {n} lt = by (m <ᵇ n) refl (Data.Nat.Properties.<⇒<ᵇ lt)
        where
          by : ∀ t → (m <ᵇ n) ≡ t → Data.Bool.Base.T (m <ᵇ n) → (m <ᵇ n) ≡ true
          by true  e _ = e
          by false e q = ⊥-elim (subst Data.Bool.Base.T e q)

      tf : true ≡ false → ⊥
      tf ()

      cut-in : ∀ bs us {k bh} → (k , bh) ∈ cutSyms bs us → bs ≤ k
      cut-in bs (u ∷ us) (Data.List.Relation.Unary.Any.here refl) = Data.Nat.Properties.≤-refl
      cut-in bs (u ∷ us) (Data.List.Relation.Unary.Any.there m) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n bs) (cut-in (suc bs) us m)

      just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
      just-inj refl = refl

      add1 : ∀ a c′ → a + 1 ≡ a + c′ → c′ ≡ 1
      add1 zero    c′ e = sym e
      add1 (suc a) c′ e = add1 a c′ (Data.Nat.Properties.suc-injective e)

    -- R3's answer is the fold's
    ansW-fold : ∀ eE v n → C.ansW eE v n ≡ wordOf {int} (er (FoldI.ansF FI eE v n))
    ansW-fold eE v n = refl

    module _ (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) (e₁ : N2.J₁ cut1 j₀ ≡ just j₁)
             (R1P : ∀ (eE : MV E) → Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.R1F fmt ans bw U ncty fG FI eE own x wC i l g nils nodes cut1 (length (proj₁ (proj₂ (proj₂ (proj₂ j₀)))))) where
      open C.At j₀ j₁ t cut1

      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))

      fr₁ : ℕ
      fr₁ = proj₂ (proj₂ (proj₂ (proj₂ j₀)))


      Lc1 : List SV
      Lc1 = map TR.fieldsLast (proj₂ cut1)

      Rd1 : ℕ → Set
      Rd1 k = Any (λ e → k ∈ readsF e []) Lc1

      res1 : All (λ e → ∀ {k} → k ∈ readsF e [] → Rd1 k) Lc1
      res1 = Data.List.Relation.Unary.All.tabulate
               (λ {e} me {k} mk → Data.List.Relation.Unary.Any.map (λ {e′} q → subst (λ e″ → k ∈ readsF e″ []) q mk) me)

      open Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
                   (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ using (V; t1)

      -- ★ child 1's call path's facts on its code (A1 decides them)
      record Gates1 : Set where
        field
          rdF  : ∀ {k} → Rd1 k → (k <ᵇ TR.a₀) ≡ true → ⊥
          rdK  : ∀ {k} → Rd1 k → (k <ᵇ TR.a₀) ≡ false → (k <ᵇ TR.b₀) ≡ true → k ≡ TR.a₀ + 1
          symF : TR.sym + TR.b₀ ≤ fr₁
          pes  : All (λ e → plainE e ≡ true) Lc1
          ok   : movOK t1 (JNM.JoinV.cN V) ≡ true
          len  : length t1 ≡ length (JNM.JoinV.cN V)
          xt   : ¬ (x ∈ t1)

      -- ★ (A1) decided
      rd1? : ℕ → Bool
      rd1? k = Data.Bool.Base.not (k <ᵇ TR.a₀) Data.Bool.Base.∧ (Data.Bool.Base.not (k <ᵇ TR.b₀) Data.Bool.Base.∨ (k Data.Nat.≡ᵇ TR.a₀ + 1))

      g1a g1b g1c g1d g1e g1f : Bool
      g1a = rdAll (λ e → readsF e []) rd1? Lc1
      g1b = TR.sym + TR.b₀ Data.Nat.≤ᵇ fr₁
      g1c = allB plainE Lc1
      g1d = movOK t1 (JNM.JoinV.cN V)
      g1e = length t1 Data.Nat.≡ᵇ length (JNM.JoinV.cN V)
      g1f = notIn? x t1

      gates1? : Bool
      gates1? = g1a Data.Bool.Base.∧ (g1b Data.Bool.Base.∧ (g1c Data.Bool.Base.∧ (g1d Data.Bool.Base.∧ (g1e Data.Bool.Base.∧ g1f))))

      gates1-ok : gates1? ≡ true → Gates1
      gates1-ok q = record
        { rdF  = λ {k} r t → tf (trans (sym t) (not-t (∧-l (Data.Bool.Base.not (k <ᵇ TR.a₀)) (rd k r))))
        ; rdK  = λ {k} r f t → eq-ok k (TR.a₀ + 1) (∨-r (∧-r (Data.Bool.Base.not (k <ᵇ TR.a₀)) (rd k r)) (cong Data.Bool.Base.not t))
        ; symF = le-ok (TR.sym + TR.b₀) fr₁ (∧-l g1b q₁)
        ; pes  = all-true plainE Lc1 (∧-l g1c q₂)
        ; ok   = ∧-l g1d q₃
        ; len  = eq-ok (length t1) (length (JNM.JoinV.cN V)) (∧-l g1e q₄)
        ; xt   = notIn-ok x t1 (∧-r g1e q₄) }
        where
          rd : ∀ k → Rd1 k → rd1? k ≡ true
          rd k r = rd-ok (λ e → readsF e []) rd1? Lc1 (∧-l g1a q) r
          q₁ : _ ≡ true
          q₁ = ∧-r g1a q
          q₂ : _ ≡ true
          q₂ = ∧-r g1b q₁
          q₃ : _ ≡ true
          q₃ = ∧-r g1c q₂
          q₄ : _ ≡ true
          q₄ = ∧-r g1d q₃

      -- ★ the held symbols: the held words (the layer's lie below `b₀`)
      held-by : ∀ (eE : MV E) ι p n {avN : List (Σ LTy MV)} (eN : Mts (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n) nodes avN) (ky : Keyed (Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n)) (rN : splitOK TR.const TR.early nodes ≡ true)
                  (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true) (e : Env) (hws : List W)
              → gets e rn₀ ≡ just hws → VWs (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1)) hws
              → (∀ {k bh} → (k , bh) ∈ Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n → k < TR.b₀)
              → ∀ {k b h n₀} → ((k , (b , h)) ∈ Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE p n) Data.Sum.Base.⊎ ((k , (b , h)) ∈ cutSyms TR.b₀ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.H fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1))
              → (k <ᵇ TR.b₀) ≡ false → TR.heldAt rn₀ (k Data.Nat.∸ TR.b₀) ≡ just n₀ → e n₀ ≡ just (wordOf h)
      held-by eE ι p n eN ky rN r0 r1 e hws gt vh slt (inj₁ m₁) qb hn = ⊥-elim (tf (trans (sym (lt-ltb (slt m₁))) qb))
      held-by eE ι p n eN ky rN r0 r1 e hws gt vh slt (inj₂ m₂) qb hn =
        C.held-word e rn₀ hws TR.b₀ (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1)) (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.H fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1) gt vh (proj₂ (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1))) m₂ hn

      module S1 (Gt : Gates1) (aEq : proj₂ (layIn G 0) ≡ TR.a₀) (eE : MV E) where
        open Gates1 Gt
        open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE using (nodeSyms; kidsN)

        -- ★ child 1 a node: from block 3 to block 5
        stage1c : ∀ mE stF xw (θ : Id → ℕ) {ι p} (N : NodeV {G} (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) ι p xw) n
          → C.FG.CellsO mE θ (mmu ι (minr p))
          → C.NRG.KidsIH fG p
          → {avN : List (Σ LTy MV)} (eN : Mts (nodeSyms p n) nodes avN) (ky : Keyed (nodeSyms p n)) (rN : splitOK TR.const TR.early nodes ≡ true)
            (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
          → ∀ {cw j q} → proj₁ (Two.vn₁ fG FI eE own g i l k2 p n) ≡ mmu j (minr q)
          → VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n)) (cw ∷ [])
          → ∀ {m₁ m} (e : Env) → Freed mE m₁ (C.FG.frees θ (proj₁ (Two.vn₀ fG FI eE own g i l k2 p n)))
          → Freed m₁ m (Data.Bool.Base.if own then place θ ι ∷ [] else [])
          → e x ≡ just xw → C.CCm.LdPre fG C.ansW own g e m (TR.sym + l) x (cellOff wC l) cw (Data.Bool.Base.not own)
          → ∀ {hws} → gets e rn₀ ≡ just hws → VWs (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1)) hws
          → AtJ (vstate frF blF (bodyAt 3) e m stF) (bodyAt 5) stF xw m (C.FG.frees θ (proj₁ (Two.vn₁ fG FI eE own g i l k2 p n))) t1
                (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))))
        stage1c mE stF xw θ {ι} {p} N n C ih eN ky rN r0 r1 {cw} {j} {q} ev vv1′ {m₁} {m} e fd0 fd1 ex ek {hws} gt vh =
          subst (λ v → AtJ (vstate frF blF (bodyAt 3) e m stF) (bodyAt 5) stF xw m (C.FG.frees θ v) t1 avs₁) (sym ev) AT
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
            v₁ : MV (μt (Kone ⊕f G))
            v₁ = proj₁ (Two.vn₁ fG FI eE own g i l k2 p n)
            n₁ : ℕ
            n₁ = proj₂ (Two.vn₁ fG FI eE own g i l k2 p n)
            C3 = Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs.cells3O fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI eE own g i l k2 p n own θ ι C

            vvm : VV (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) v₁ (cw ∷ [])
            vvm = Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs.vv1O fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI eE own g i l k2 p n own C3 vv1′ fd0 fd1

            Cm : C.FG.CellsO m θ v₁
            Cm = Once.LinCore.VCode.Arm.Recursion.NodeCells.NCs.keep1O fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI eE own g i l k2 p n own C3 fd0 fd1

            -- child 1's answer
            kidA : ∀ {b h} → (TR.a₀ + 1 , (b , h)) ∈ ss → wordOf h ≡ C.ansW eE (mmu j (minr q)) n₁
            kidA {b} {h} mA = by (∈-++⁻ (nodeSyms p n) mA)
              where
                by : ((TR.a₀ + 1 , (b , h)) ∈ nodeSyms p n) Data.Sum.Base.⊎ ((TR.a₀ + 1 , (b , h)) ∈ cutSyms TR.b₀ Hs) → wordOf h ≡ C.ansW eE (mmu j (minr q)) n₁
                by (inj₁ m₁′) =
                  let (cn , v , nc , ek′ , nk , wh) = NF.kid fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw m₁′ (ltb-f (Data.Nat.Properties.m≤m+n TR.a₀ 1))
                      c1 = add1 TR.a₀ cn ek′
                      vq = just-inj (trans (sym (subst (λ c′ → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (kidsN fG p n) c′ ≡ just (v , nc)) c1 nk))
                                           (cong (λ ks → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw ks 1) (Two.ek fG FI eE own g i l k2 p n)))
                  in trans wh (trans (cong (λ vn → wordOf {int} (er (FoldI.ansF FI eE (proj₁ vn) (proj₂ vn)))) vq)
                                     (trans (cong (λ v′ → wordOf {int} (er (FoldI.ansF FI eE v′ n₁))) ev)
                                            (sym (ansW-fold eE (mmu j (minr q)) n₁))))
                by (inj₂ m₂) = ⊥-elim (Data.Nat.Properties.≤⇒≯ (cut-in TR.b₀ Hs m₂) (Data.Nat.Properties.+-monoʳ-< TR.a₀ (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s Data.Nat.Base.z≤n))))

            AT : AtJ (vstate frF blF (bodyAt 3) e m stF) (bodyAt 5) stF xw m (C.FG.frees θ (mmu j (minr q))) t1 avs₁
            -- (the call block is `ChildCall`'s, `code3`: in either mode)
            AT = subst (λ cd → AtJ (vstate frF blF cd e m stF) (bodyAt 5) stF xw m (C.FG.frees θ (mmu j (minr q))) t1 avs₁)
                   (sym (Once.LinCore.VCode.Arm.Recursion.Body2C1.B2C1.CallP1.code3 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
                          (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ ci (NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw) [] ss Rd1))
                 (Once.LinCore.VCode.Arm.Recursion.Body2C1.B2C1.CallP1.callRun1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
                   (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ ci (NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw) [] ss Rd1 stF xw cw θ eE j q n₁ avs₁ hws e m
                   ex (NodeV.ex N) ek gt
                   (kids-ih fG FI eE own g fG p n ih (Two.in₁ fG FI eE own g i l k2 p n) ev)
                   (subst (λ v → VV (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) v (cw ∷ [])) ev vvm)
                   (subst (λ v → C.FG.CellsO m θ v) ev Cm)
                   (Freed.f-hlt fd1) (λ ()) (λ _ rk lt → rdF rk lt) rdK kidA
                   (λ mk _ _ qb hn → held-by eE ι p n eN ky rN r0 r1 e hws gt vh (NF.sym-lt fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw k2) (∈-++⁻ (nodeSyms p n) mk) qb hn) symF
                   (Once.LinCore.VCode.Arm.Recursion.Body2Val.mts-map fmt ans bw TR.fieldsLast (λ d → Once.LinCore.VCode.Arm.Recursion.Last.FL.fl-mt fmt ans bw (σS ss) U ncty own x wC 1 (i ∷ l ∷ []) g nils nodes d)
                      (proj₁ (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))))))
                   pes res1 ok len xt)
