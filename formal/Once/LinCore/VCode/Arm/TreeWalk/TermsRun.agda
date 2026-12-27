-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.TermsRun — plan 0.159, the other tree walks W6: ★ A NODE'S TERMS ADDED INTO THE SUM
-- (`Lowering.TreeSumCode.terms`), one after the other (`Arm.TreeWalk.TermRun.term-run`): the accumulator each term's
-- word added to it in turn (`accT`), every other name below the fields kept, the memory kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.TreeWalk.TermsRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Sig; Bt)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mbase)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; vop; vld; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (Vals; v[]; v∷)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (_⊕_)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Machine.LoadCell

-- the accumulator, each word added to it in turn
accT : List ⟦ int ⟧b → ⟦ int ⟧b → ⟦ int ⟧b
accT []       a = a
accT (t ∷ ts) a = accT ts (t ⊕ a)

private
  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true  e = refl
  ∧-l false ()

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true  e = e
  ∧-r false ()

module TS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept; kept-trans; kept-refl)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; OpC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF; module Term)
  open Lowering U ncty using (module TreeSumCode; module TreeNames; svCE; envF; readsF; seqI)

  -- ★ the terms' run's outcome, over the node's registers (`x`) alone
  module Out (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x : ℕ) where
    open TreeNames x using (acc; flds)

    -- ★ what a node's terms' run gives: `H` of the registers after (the carried part: the sum's accumulator, `AccH`;
    -- a walk with no terms carries none)
    record TsOut (cd K : VCode ℕ) (e₀ : Env) (m₀ : Mem) (H : Env → Set) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        run  : stepsS P N (vstate frm bl cd e₀ m₀ st) ≡ vstate frm bl K e′ m′ st
        hold : H e′
        keepE : ∀ y → y < flds → ¬ y ≡ acc → e′ y ≡ e₀ y
        kept : Kept m₀ m′
        stk  : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m₀) f j
        tr   : Tr N (vstate frm bl cd e₀ m₀ st)

    -- the sum's carried part: the accumulator holds `A`
    AccH : ⟦ int ⟧b → Env → Set
    AccH A e = e acc ≡ just (wordOf {int} A)

  -- `x` the node; `own` whether the walk owns the tree; `p`, `qs` its children's fields
  module Terms (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
               (own? : Bool) (x wC p : ℕ) (qs : List ℕ) (add : Sig) (addA : isAdd add ≡ true)
               (n : ℕ) (ks : List ℕ) (i : Id) (H : ℕ → W) where
    open TreeNames x using (acc; flds)
    open TreeSumCode own? x wC p qs add using (terms; termAt; loads)

    xlt : x < flds
    xlt = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n<1+n x) (Data.Nat.Properties.m≤n+m (suc x) 5)

    alt : acc < flds
    alt = Data.Nat.Properties.n≤1+n (5 + x)

    x≢acc : ¬ x ≡ acc
    x≢acc q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    open Term lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x flds wC n ks i H acc xlt alt add addA using (HeapO; TOut; module TOut; term-run)
    open Out frm bl st x using (TsOut; module TsOut; AccH)

    -- the code's loads are `ldsC`'s
    lds-eq : ∀ R K → loads R K ≡ ldsC x flds wC R K
    lds-eq []      K = refl
    lds-eq (j ∷ R) K = cong (vld (flds + j) x (Lowering.cellOff U ncty wC j) ⨾_) (lds-eq R K)
      where _ = 0

    -- ★ no terms: no step, whatever is carried kept
    terms-nil : ∀ c k {cd c″} → terms [] c k ≡ just (cd , c″) → ∀ (e₀ : Env) m (H : Env → Set) → H e₀
              → LocState.halted (Mem.loc m) ≡ false → TsOut cd (k c″) e₀ m H
    terms-nil c k refl e₀ m H h hm = record
      { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; hold = h ; keepE = λ _ _ _ → refl ; kept = kept-refl m hm ; stk = λ _ _ → refl ; tr = λ _ () }

    -- ★★ THE TERMS' RUN
    terms-run : ∀ (ss : Syms) (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h)
              → ∀ es {ts} → Vals (σS ss) es ts → all (own ks n) es ≡ true → all plainE es ≡ true
              → ∀ c k {cd c″} → terms es c k ≡ just (cd , c″) → flds + n ≤ c
              → ∀ (e₀ : Env) m {A} → e₀ x ≡ just (cellPtr i) → e₀ acc ≡ just (wordOf {int} A) → HeapO m
              → LocState.halted (Mem.loc m) ≡ false
              → TsOut cd (k c″) e₀ m (AccH (accT ts A))
    terms-run ss sym-ok [] v[] ow pl c k refl flc e₀ m ex ea hO hm = record
      { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; hold = ea ; keepE = λ _ _ _ → refl ; kept = kept-refl m hm ; stk = λ _ _ → refl ; tr = λ _ () }
    terms-run ss sym-ok (e ∷ es) {t ∷ ts} (v∷ {x = mbase .t} mt V) ow pl c k {cd} {c″} h flc e₀ m {A} ex ea hO hm =
      go (svCE e (envF flds) c) refl h
      where
        go : ∀ mc → svCE e (envF flds) c ≡ mc → termAt e es k mc ≡ just (cd , c″) → TsOut cd (k c″) e₀ m (AccH (accT (t ∷ ts) A))
        go (just (is , (v ∷ []) , c′)) eqC h′ = go2 (terms es c′ k) refl h′
          where
            T1 : ∀ K → TOut K is v e₀ m (readsF e []) t A c c′
            T1 K = term-run ss sym-ok e mt (∧-l (own ks n e) ow) (∧-l (plainE e) pl) c eqC flc K e₀ m ex ea hO hm
            go2 : ∀ r → terms es c′ k ≡ r
                → Data.Maybe.Base.map (λ q → loads (readsF e []) (seqI is (vop add (v ∷ acc ∷ []) (acc ∷ []) ⨾ proj₁ q)) , proj₂ q) r ≡ just (cd , c″)
                → TsOut cd (k c″) e₀ m (AccH (accT (t ∷ ts) A))
            go2 (just (cd′ , .c″)) eR refl = record
              { N = TOut.N O + TsOut.N O₂ ; e′ = TsOut.e′ O₂ ; m′ = TsOut.m′ O₂
              ; run = trans (cong (λ cd₀ → stepsS P (TOut.N O + TsOut.N O₂) (vstate frm bl cd₀ e₀ m st)) LE)
                        (trans (steps-+ (TOut.N O) (TsOut.N O₂) _) (trans (cong (stepsS P (TsOut.N O₂)) (TOut.run O)) (TsOut.run O₂)))
              ; hold = TsOut.hold O₂
              ; keepE = λ y lt ne → trans (TsOut.keepE O₂ y lt ne) (TOut.keepE O y lt ne)
              ; kept = kept-trans (TOut.kept O) (TsOut.kept O₂)
              ; stk = λ f j → trans (TsOut.stk O₂ f j) (TOut.stk O f j)
              ; tr = subst (λ cd₀ → Tr (TOut.N O + TsOut.N O₂) (vstate frm bl cd₀ e₀ m st)) (sym LE)
                       (tr-+ (TOut.tr O) (subst (Tr (TsOut.N O₂)) (sym (TOut.run O)) (TsOut.tr O₂)))
              }
              where
                O = T1 cd′
                LE : loads (readsF e []) (seqI is (vop add (v ∷ acc ∷ []) (acc ∷ []) ⨾ cd′))
                   ≡ ldsC x flds wC (readsF e []) (seqI is (vop add (v ∷ acc ∷ []) (acc ∷ []) ⨾ cd′))
                LE = lds-eq (readsF e []) _
                O₂ : TsOut cd′ (k c″) (TOut.e′ O) (TOut.m′ O) (AccH (accT ts (t ⊕ A)))
                O₂ = terms-run ss sym-ok es V (∧-r (own ks n e) ow) (∧-r (plainE e) pl) c′ k eR
                       (Data.Nat.Properties.≤-trans flc (TOut.up O)) (TOut.e′ O) (TOut.m′ O)
                       (trans (TOut.keepE O x xlt x≢acc) ex) (TOut.accE O)
                       (λ {j} q → trans (Kept.k-heap (TOut.kept O) _) (hO q)) (Kept.k-hlt (TOut.kept O))
            go2 nothing eR ()
        go nothing eqC ()
        go (just (is , [] , c′)) eqC ()
        go (just (is , (v ∷ w ∷ ws) , c′)) eqC ()
