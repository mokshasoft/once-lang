-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyRd — plan 0.159, the other tree walks, lent prune L3: ★ A LENT COPY'S CODE FROM
-- ITS READER. The facts a lent copy's loop code (`CopySetup.CSU.CCode`) takes from the reader of its kept node
-- (`CoverRead.CR.CovR`): the cell's words (`nE`, `wlen`), the children's fields apart and in the cell (`kU`, `kB`), the
-- sources a permutation (`perm`), the words in the cell (`wB`); `ccOf` the code, at what an instance chooses: its layer
-- meaning, its blocks, its node block's code (`is` from the fields `have` the visit loaded), its keep and its visit.
-- The lent map's (`CopyMeaning.CM.copyCode`) and the lent prune's (`PruneBCode`) are its instances.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Data.Bool.Base
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Arm.TreeWrite.CopyRd (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; wsz)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; VIns)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent fmt ans bw using (wsz-layIn)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (kids-in; kids-uniq; module CS)
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.MapFields
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.TermRun

-- (a field's offset in a cell of `w` words, inside it)
off-lt : ∀ {U : Univ} {ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U} {j w} → j < w → Lowering.cellOff U ncty w j < w
off-lt {U} {ncty} {j} {w} lt = by (suc j ≡ᵇ w) refl
  where
    by : ∀ b → (suc j ≡ᵇ w) ≡ b → (if b then 0 else suc j) < w
    by true  _ = Data.Nat.Properties.≤-trans (s≤s z≤n) lt
    by false q = Data.Nat.Properties.≤∧≢⇒< lt (λ eq → subst Data.Bool.Base.T q (Data.Nat.Properties.≡⇒≡ᵇ (suc j) w eq))

module RD (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) {G : LF} {x : ℕ} (C : CR.CovR U ncty G x) where
  open CR.CovR C using (fG; fs; p; qs; kE; wE; fsE)
  open Lowering U ncty using (module TreeWrite; module TreeNames; cellOff)

  wC : ℕ
  wC = wCT G

  nE : proj₂ (layIn G 0) ≡ wC
  nE = Data.Nat.Properties.≡ᵇ⇒≡ (proj₂ (layIn G 0)) wC (subst Data.Bool.Base.T (sym wE) tt)

  open TreeWrite x wC p qs fs using (words)
  open CS U ncty x wC p qs fs using (mem-words)
  module MDc = Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (perm)

  wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC
  wlen = trans (sym (wsz-layIn {G} fG 0)) nE

  kU : Unique (p ∷ qs)
  kU = subst Unique (sym kE) (kids-uniq G 0)

  kB : ∀ {q} → q ∈ p ∷ qs → cellOff wC q < wC
  kB {q} qm = off-lt {U} {ncty} (subst (q <_) nE (proj₂ (kids-in G 0 (subst (q ∈_) kE qm))))

  wB : ∀ {j e} → (j , e) ∈ words → cellOff wC j < wC
  wB m = off-lt {U} {ncty} (subst (_ <_) (trans (sym (Once.LinCore.VCode.Arm.TreeWrite.MapFields.fields-len fmt ans bw fG 0 _ fsE)) nE)
                              (proj₂ (proj₂ (mem-words m))))

  -- ★ the code, at an instance's choices
  module At {FS : FrameSemantics} (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr)
            (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
    open CSU {FS} U ncty wordOf ldConst fr P using (CCode)
    open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)

    ccOf : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P
         → Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P
         → SM.LayerSem fG → (popL takeL endL : ℕ)
         → (have : List ℕ) → (∀ {k} → k ∈ have → OwnF (kidsOf G 0) (proj₂ (layIn G 0)) k)
         → (is : List (VIns ℕ)) (cc c″ : ℕ) → TreeWrite.intoCopy x wC p qs fs have words cc ≡ just (is , c″)
         → TreeNames.flds x + proj₂ (layIn G 0) ≤ cc
         → (Id → MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → Bool) → VCode ℕ → (headL nodeL waitL : ℕ) → CCode
    ccOf lok oV LS popL takeL endL have hvO is cc c″ cpE flc keep visitC headL nodeL waitL = record
      { lok = lok ; oV = λ {s} {x′} {y₀} → oV {s} {x′} {y₀} ; G = G ; fG = fG ; LS = LS ; x = x ; wC = wC ; p = p ; qs = qs ; fs = fs
      ; kE = kE ; nE = nE ; wlen = wlen ; popL = popL ; takeL = takeL ; endL = endL
      ; ws = words ; is = is ; cc = cc ; c″ = c″ ; have = have ; hvO = hvO ; cpE = cpE ; flc = flc
      ; kU = kU ; perm = MDc.perm ; kB = kB ; wB = wB
      ; keep = keep ; visitC = visitC ; headL = headL ; nodeL = nodeL ; waitL = waitL }

    -- ★ an instance's choices, the reader's node aside: its blocks, the fields its visit loaded, the node block's code,
    -- which nodes it keeps and how it visits them
    record CcArgs : Set where
      field
        popL takeL endL : ℕ
        have   : List ℕ
        hvO    : ∀ {k} → k ∈ have → OwnF (kidsOf G 0) (proj₂ (layIn G 0)) k
        is     : List (VIns ℕ)
        cc c″  : ℕ
        cpE    : TreeWrite.intoCopy x wC p qs fs have words cc ≡ just (is , c″)
        flc    : TreeNames.flds x + proj₂ (layIn G 0) ≤ cc
        keep   : Id → MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → Bool
        visitC : VCode ℕ
        headL nodeL waitL : ℕ

    ccA : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P
        → Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P
        → SM.LayerSem fG → CcArgs → CCode
    ccA lok oV LS A = ccOf lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) LS popL takeL endL have hvO is cc c″ cpE flc keep visitC headL nodeL waitL
      where open CcArgs A
