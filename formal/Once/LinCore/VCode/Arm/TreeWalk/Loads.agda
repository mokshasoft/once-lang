-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Loads — plan 0.159, the other tree walks W6: ★ A NODE'S FIELDS LOADED. Before each
-- term the walk loads the fields it reads (`Lowering.TreeSumCode.loads`: field `j` from the node's cell at
-- `cellOff wC j` into the name `fl + j`); the run (`loads-run`): every field loaded holds the cell's word, every name
-- else unchanged, the memory kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_)
import Data.List.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (false)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.TreeWalk.Loads (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; vld; _⨾_; module Step; module Machine)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue

module LD {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ld-step; ldM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; Kept; module Kept; kept-ld; kept-trans; kept-refl)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; res-at)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (load-ok)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr P using (resL)
  open Lowering U ncty using (cellOff; seqI)

  -- ★ the loads of the fields `js` of the cell at `xN`, into the names from `fl`
  ldsC : ℕ → ℕ → ℕ → List ℕ → VCode ℕ → VCode ℕ
  ldsC xN fl wC []       k = k
  ldsC xN fl wC (j ∷ js) k = vld (fl + j) xN (cellOff wC j) ⨾ ldsC xN fl wC js k

  -- ★ an in-place write's code (`Lowering.TreeWrite.inPlace`, the reads `have` already loaded): the fields read loaded,
  -- the moved children's too, then the changed words written
  module InPlace (x wC p : ℕ) (qs : List ℕ) (fs : List SV) where
    open Lowering.TreeWrite U ncty x wC p qs fs using (loads; changed; moved; reads; missing; goW; inPlace)
    open Lowering.TreeNames U ncty x using (flds)

    seqI-++ : ∀ xs ys k → seqI (xs ++ ys) k ≡ seqI xs (seqI ys k)
    seqI-++ []       ys k = refl
    seqI-++ (i ∷ xs) ys k = cong (i ⨾_) (seqI-++ xs ys k)

    loads-eq : ∀ R k → seqI (loads R) k ≡ ldsC x flds wC R k
    loads-eq []      k = refl
    loads-eq (j ∷ R) k = cong (vld (flds + j) x (cellOff wC j) ⨾_) (loads-eq R k)

    inPlace-eq : ∀ have c {is c′} → inPlace have c ≡ just (is , c′)
               → Σ (List (VIns ℕ)) λ wcode → (goW changed c ≡ just (wcode , c′))
                                            × (∀ K → seqI is K ≡ ldsC x flds wC (missing have (reads changed) ++ moved) (seqI wcode K))
    inPlace-eq have c {is} {c′} q = by (goW changed c) refl q
      where
        by : ∀ r → goW changed c ≡ r → Data.Maybe.Base.map (λ q′ → loads (missing have (reads changed)) ++ loads moved ++ proj₁ q′ , proj₂ q′) r ≡ just (is , c′)
           → Σ (List (VIns ℕ)) λ wcode → (goW changed c ≡ just (wcode , c′))
                                        × (∀ K → seqI is K ≡ ldsC x flds wC (missing have (reads changed) ++ moved) (seqI wcode K))
        by (just (wcode , c″)) e refl = wcode , e , λ K →
          trans (cong (λ z → seqI z K)
                      (trans (sym (Data.List.Properties.++-assoc (loads (missing have (reads changed))) (loads moved) wcode))
                             (cong (_++ wcode) (sym (Data.List.Properties.map-++ (λ i → vld (flds + i) x (cellOff wC i)) (missing have (reads changed)) moved)))))
                (trans (seqI-++ (loads (missing have (reads changed) ++ moved)) wcode K) (loads-eq (missing have (reads changed) ++ moved) (seqI wcode K)))
        by nothing e ()

  module Loads (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN fl wC : ℕ) (i : Id) (H : ℕ → W) (xlt : xN < fl) where

    HeapH : List ℕ → Mem → Set
    HeapH js m = ∀ {j} → j ∈ js → LocState.heapMem (Mem.loc m) (cellLoc i (cellOff wC j)) ≡ just (H j)

    record LOut (js : List ℕ) (k : VCode ℕ) (e : Env) (m : Mem) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        run  : stepsS P N (vstate frm bl (ldsC xN fl wC js k) e m st) ≡ vstate frm bl k e′ m′ st
        kept : Kept m m′
        stk  : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m) f j
        tr   : Tr N (vstate frm bl (ldsC xN fl wC js k) e m st)
        got  : ∀ {j} → j ∈ js → e′ (fl + j) ≡ just (H j)
        oth  : ∀ y → (e′ y ≡ e y) ⊎ (Σ ℕ λ j → (j ∈ js) × (y ≡ fl + j) × (e′ y ≡ just (H j)))

    -- a name below the fields' is not a field's
    below-ne : ∀ {y} j → y < fl → ¬ y ≡ fl + j
    below-ne {y} j lt eq = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans lt (subst (fl ≤_) (sym eq) (Data.Nat.Properties.m≤m+n fl j)))

    -- …so it keeps its word
    keep : ∀ {js k e m} (O : LOut js k e m) → ∀ y → y < fl → LOut.e′ O y ≡ e y
    keep O y lt = by (LOut.oth O y)
      where
        by : (LOut.e′ O y ≡ _ ) ⊎ (Σ ℕ λ j → (j ∈ _) × (y ≡ fl + j) × (LOut.e′ O y ≡ just (H j))) → LOut.e′ O y ≡ _
        by (inj₁ q) = q
        by (inj₂ (j , _ , eq , _)) = Data.Empty.⊥-elim (below-ne j lt eq)
          where import Data.Empty

    -- ★★ THE LOADS' RUN
    loads-run : ∀ js k (e : Env) m → e xN ≡ just (cellPtr i) → HeapH js m → LocState.halted (Mem.loc m) ≡ false → LOut js k e m
    loads-run [] k e m ex hh hm = record
      { N = 0 ; e′ = e ; m′ = m ; run = refl ; kept = kept-refl m hm ; stk = λ _ _ → refl ; tr = λ _ () ; got = λ () ; oth = λ y → inj₁ refl }
    loads-run (j ∷ js) k e m ex hh hm = record
      { N = suc (LOut.N R) ; e′ = LOut.e′ R ; m′ = LOut.m′ R
      ; run = step+ (LOut.N R) σ₀ σ₁ L (LOut.run R)
      ; kept = kept-trans K₁ (LOut.kept R)
      ; stk = LOut.stk R
      ; tr = tr-step (λ _ → res-at σ₀ refl (resL (ldsC xN fl wC js k) (load-ok e m xN i (cellOff wC j) ex (hh (here refl)))))
                     (subst (Tr (LOut.N R)) (sym L) (LOut.tr R))
      ; got = gt
      ; oth = ot
      }
      where
        w = H j
        e₁ = set e (fl + j) w
        m₁ = ldM m (cellPtr i) w
        K₁ : Kept m m₁
        K₁ = kept-ld m (cellPtr i) w hm
        σ₀ = vstate frm bl (ldsC xN fl wC (j ∷ js) k) e m st
        σ₁ = vstate frm bl (ldsC xN fl wC js k) e₁ m₁ st
        L : stepS P σ₀ ≡ σ₁
        L = ld-step frm bl (ldsC xN fl wC js k) st (fl + j) xN (cellOff wC j) i e m ex (hh (here refl)) hm
        R : LOut js k e₁ m₁
        R = loads-run js k e₁ m₁ (trans (set-miss e (fl + j) w xN (below-ne j xlt)) ex)
              (λ {j′} q → trans (Kept.k-heap K₁ _) (hh (there q))) (Kept.k-hlt K₁)
        gt : ∀ {j′} → j′ ∈ j ∷ js → LOut.e′ R (fl + j′) ≡ just (H j′)
        gt (there q) = LOut.got R q
        gt (here refl) = by (LOut.oth R (fl + j))
          where
            by : (LOut.e′ R (fl + j) ≡ e₁ (fl + j)) ⊎ (Σ ℕ λ j″ → (j″ ∈ js) × (fl + j ≡ fl + j″) × (LOut.e′ R (fl + j) ≡ just (H j″)))
               → LOut.e′ R (fl + j) ≡ just (H j)
            by (inj₁ q) = trans q (set-hit e (fl + j) w)
            by (inj₂ (j″ , _ , eq , q)) = trans q (cong (λ z → just (H z)) (sym (Data.Nat.Properties.+-cancelˡ-≡ fl j j″ eq)))
        ot : ∀ y → (LOut.e′ R y ≡ e y) ⊎ (Σ ℕ λ j′ → (j′ ∈ j ∷ js) × (y ≡ fl + j′) × (LOut.e′ R y ≡ just (H j′)))
        ot y = by (LOut.oth R y)
          where
            at : LOut.e′ R y ≡ e₁ y → Dec (y ≡ fl + j)
               → (LOut.e′ R y ≡ e y) ⊎ (Σ ℕ λ j′ → (j′ ∈ j ∷ js) × (y ≡ fl + j′) × (LOut.e′ R y ≡ just (H j′)))
            at q (yes refl) = inj₂ (j , here refl , refl , trans q (set-hit e (fl + j) w))
            at q (no ne)    = inj₁ (trans q (set-miss e (fl + j) w y ne))
            by : (LOut.e′ R y ≡ e₁ y) ⊎ (Σ ℕ λ j′ → (j′ ∈ js) × (y ≡ fl + j′) × (LOut.e′ R y ≡ just (H j′)))
               → (LOut.e′ R y ≡ e y) ⊎ (Σ ℕ λ j′ → (j′ ∈ j ∷ js) × (y ≡ fl + j′) × (LOut.e′ R y ≡ just (H j′)))
            by (inj₁ q) = at q (y Data.Nat.≟ (fl + j))
            by (inj₂ (j′ , q , eq , ev)) = inj₂ (j′ , there q , eq , ev)
