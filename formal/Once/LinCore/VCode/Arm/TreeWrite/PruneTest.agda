-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneTest — plan 0.159, the other tree walks, prune B: ★ A NODE'S TEST. Its block
-- (`Lowering.TreeWrite.Prune.tests`, then the branch `way`): the fields the test reads loaded (`Arm.TreeWalk.Loads`), its
-- code run at those fields' symbols (`Arm.Recursion.Expr.EX.Run.xrun`, as a term's in `Arm.TreeWalk.TermRun`), the
-- branch on its tag (`Arm.Recursion.TagWord`: `inl` 0, `inr` 1) to the first label at `inl`, the second at `inr`. The
-- fields loaded stay loaded: the node's block after a kept test reads them where the writes need them.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
import Data.Unit.Base
import Data.Maybe.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; SV-Tag)

module Once.LinCore.VCode.Arm.TreeWrite.PruneTest (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; _⊕t_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; minl; minr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own; has)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; brt; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (keepS; mt-keep)
open import Once.LinCore.VCode.Arm.TreeWalk.Env fmt bw using (envB; below-envB; module EC)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.TagWord
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Machine.LoadCell

-- ★ a test's side: `inl` false, `inr` true
data Side {A B : LTy} : MV (A ⊕t B) → Bool → Set where
  sl : ∀ {a} → Side (minl {B = B} a) false
  sr : ∀ {b} → Side (minr {A = A} b) true

module PT {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept; kept-trans; brt-step; jump-eq)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (plainE; BelowE; EnvS; XOut; module XOut; gets-inv; OpC; module Run)
  open Once.LinCore.VCode.Arm.Recursion.TagWord.TG fmt ans bw {FS} U ncty wordOf ldConst fr P using (hd-l; hd-r)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC; module Loads)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (OwnF; own-lt; reads-ownF; reads-eq; module FieldsAt)
  open Lowering U ncty using (svCE; envF; readsF; seqI; cellOff)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open EC U ncty using (svCE-own)

  -- (a one-name read: its word)
  gets1 : ∀ (e : Env) g {ws} → gets e (g ∷ []) ≡ just ws → Σ W λ w → (ws ≡ w ∷ []) × (e g ≡ just w)
  gets1 e g q = let (w , ws′ , eg , g0 , eq) = gets-inv e g [] q in w , trans eq (cong (w ∷_) (sym (just-inj g0))) , eg
    where
      just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
      just-inj refl = refl

  -- (a test's word: its side's tag)
  side-tag : ∀ {A B} {v : MV (A ⊕t B)} {b ws w} → Side v b → (∀ {rd} → VW rd v ws) → ws ≡ w ∷ [] → w ≡ SV-Tag (if b then 1 else 0)
  side-tag sl V eq = hd-l (V {λ _ → Data.Maybe.Base.nothing}) eq
  side-tag sr V eq = hd-r (V {λ _ → Data.Maybe.Base.nothing}) eq

  -- `xN` the node, `i` its cell, `fl` the fields' names, `n` the node's fields, `ks` its children, `H` the cell's words
  module Test (lok : LitOK) (oV : OpC)
              (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN fl wC n : ℕ) (ks : List ℕ) (i : Id) (H : ℕ → W)
              (xlt : xN < fl) where
    open Loads frm bl st xN fl wC i H xlt using (LOut; module LOut; loads-run; keep)

    HeapO : Mem → Set
    HeapO m = ∀ {j} → OwnF ks n j → LocState.heapMem (Mem.loc m) (cellLoc i (cellOff wC j)) ≡ just (H j)

    -- (the branch on a side's tag: the first label at `inl`, the second at `inr`)
    brt-side : ∀ b (e : Env) m g l₀ l₁ {w B₀ B₁} → e g ≡ just w → w ≡ SV-Tag (if b then 1 else 0)
             → LocState.halted (Mem.loc m) ≡ false → Data.Maybe.Base.Maybe.just (vblock [] B₀) ≡ Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr bl l₀
             → just (vblock [] B₁) ≡ Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr bl l₁
             → stepS P (vstate frm bl (brt g l₀ [] l₁ []) e m st) ≡ vstate frm bl (if b then B₁ else B₀) e m st
    brt-side false e m g l₀ l₁ eg refl h b0 b1 =
      trans (brt-step frm bl st g l₀ [] l₁ [] e m eg refl h) (jump-eq (vstate frm bl (brt g l₀ [] l₁ []) e m st) l₀ [] (sym b0) refl)
    brt-side true  e m g l₀ l₁ eg refl h b0 b1 =
      trans (brt-step frm bl st g l₀ [] l₁ [] e m eg refl h) (jump-eq (vstate frm bl (brt g l₀ [] l₁ []) e m st) l₁ [] (sym b1) refl)

    -- ★ what a test's run gives
    record TOut (R : List ℕ) (ts : List (VIns ℕ)) (g l₀ l₁ : ℕ) (B : VCode ℕ) (e₀ : Env) (m₀ : Mem) (c c′ : ℕ) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl (ldsC xN fl wC R (seqI ts (brt g l₀ [] l₁ []))) e₀ m₀ st) ≡ vstate frm bl B e′ m′ st
        keepE : ∀ y → y < fl → e′ y ≡ e₀ y
        got   : ∀ {j} → j ∈ R → e′ (fl + j) ≡ just (H j)
        kept  : Kept m₀ m′
        stk   : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m₀) f j
        tr    : Tr N (vstate frm bl (ldsC xN fl wC R (seqI ts (brt g l₀ [] l₁ []))) e₀ m₀ st)
        up    : c ≤ c′

    -- ★★ THE TEST'S RUN
    test-run : ∀ (ss : Syms) (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h)
             → ∀ e {A B} {v : MV (A ⊕t B)} {sd} → Mt (σS ss) e (A ⊕t B) v → Side v sd → own ks n e ≡ true → plainE e ≡ true
             → ∀ c {ts g c′} → svCE e (envF fl) c ≡ just (ts , g ∷ [] , c′) → fl + n ≤ c
             → ∀ l₀ l₁ {B₀ B₁} → just (vblock [] B₀) ≡ Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr bl l₀
             → just (vblock [] B₁) ≡ Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr bl l₁
             → ∀ (e₀ : Env) m → e₀ xN ≡ just (cellPtr i) → HeapO m → LocState.halted (Mem.loc m) ≡ false
             → TOut (readsF e []) ts g l₀ l₁ (if sd then B₁ else B₀) e₀ m c c′
    test-run ss sym-ok e {A} {B} {v} {sd} mt sd′ ow pl c {ts} {g} {c′} eqC flc l₀ l₁ {B₀} {B₁} b0 b1 e₀ m ex hO hm = record
      { N = LOut.N O + (XOut.N X + 1) ; e′ = XOut.e′ X ; m′ = XOut.m′ X
      ; run = trans (steps-+ (LOut.N O) (XOut.N X + 1) σ₀) (trans (cong (stepsS P (XOut.N X + 1)) (LOut.run O))
                (trans (steps-+ (XOut.N X) 1 σ₁) (trans (cong (stepsS P 1) (XOut.run X)) BR)))
      ; keepE = λ y lt → trans (XOut.keep X y (lt-c lt)) (keep O y lt)
      ; got = λ {j} q → trans (XOut.keep X (fl + j) (fj-c (rown q))) (LOut.got O q)
      ; kept = kept-trans (LOut.kept O) (XOut.kept X)
      ; stk = λ f j → trans (XOut.stk X f j) (LOut.stk O f j)
      ; tr = tr-+ (LOut.tr O) (subst (Tr (XOut.N X + 1)) (sym (LOut.run O))
                  (tr-+ (XOut.tr X) (subst (Tr 1) (sym (XOut.run X)) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ())))))
      ; up = XOut.up X
      }
      where
        R = readsF e []
        Kb = brt g l₀ [] l₁ []
        σ₀ = vstate frm bl (ldsC xN fl wC R (seqI ts Kb)) e₀ m st
        rown : ∀ {k} → k ∈ R → OwnF ks n k
        rown = reads-ownF e ow
        O : LOut R (seqI ts Kb) e₀ m
        O = loads-run R (seqI ts Kb) e₀ m ex (λ q → hO (rown q)) hm
        σ₁ = vstate frm bl (seqI ts Kb) (LOut.e′ O) (LOut.m′ O) st
        lt-c : ∀ {y} → y < fl → y < c
        lt-c lt = Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n fl n) flc)
        fj-c : ∀ {j} → OwnF ks n j → fl + j < c
        fj-c {j} o = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< fl (own-lt {ks} {n} {j} o)) flc
        es : EnvS (keepS R ss) (envB n fl) (LOut.e′ O)
        es = FieldsAt.envS-of fl n ks H ss sym-ok R rown (LOut.e′ O) (LOut.got O)
        bel : BelowE (envB n fl) c
        bel en = Data.Nat.Properties.<-≤-trans (below-envB n fl en) flc
        mtK : Mt (σS (keepS R ss)) e (A ⊕t B) v
        mtK = mt-keep {ks} {n} {R} {ss} e [] (λ k q → subst (λ L → has L k ≡ true) (reads-eq e []) q) ow mt
        X : XOut frm bl Kb st (LOut.e′ O) (LOut.m′ O) c v ts (g ∷ []) c′
        X = Run.xrun lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (keepS R ss) mtK (envB n fl) c (trans (sym (svCE-own e fl c ow)) eqC) pl
              (λ {k} {b} {h′} {n′} → es {k} {b} {h′} {n′}) (λ {k} {n′} → bel {k} {n′}) frm bl Kb st (LOut.m′ O) (Kept.k-hlt (LOut.kept O))
        G1 = gets1 (XOut.e′ X) g (XOut.get X)
        BR : stepsS P 1 (vstate frm bl Kb (XOut.e′ X) (XOut.m′ X) st) ≡ vstate frm bl (if sd then B₁ else B₀) (XOut.e′ X) (XOut.m′ X) st
        BR = brt-side sd (XOut.e′ X) (XOut.m′ X) g l₀ l₁ (proj₂ (proj₂ G1)) (side-tag sd′ (XOut.val X) (proj₁ (proj₂ G1))) (Kept.k-hlt (XOut.kept X)) b0 b1
