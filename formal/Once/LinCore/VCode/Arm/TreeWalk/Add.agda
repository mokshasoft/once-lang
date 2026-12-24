-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Add — plan 0.159, the other tree walks W6: ★ THE SUM'S ADD AS A MACHINE OP. The
-- tree sum's code adds each term into its accumulator in place (`vop add (v ∷ acc ∷ []) (acc ∷ [])`); its op is an
-- integer add (`Rewrite.isAdd`, either operand order): a plain word op (`add-plain`), whose answer on two `Int`
-- words is their sum, a normalised word (`add-ret`), as `Arm.Recursion.Expr.EX.Run.op-run` takes it.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; ret)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.SigOp.Info using (SigOpSem; mk-info')
open import Once.Spec.Type using (b-Int; b-*)
import Once.Spec.Type

module Once.LinCore.VCode.Arm.TreeWalk.Add (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; sdom; scod; ⌜_⌝; toF; Bt; ⟦_⟧f)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mbase; mvF)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.Lower fmt bw using (cmpOf)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module PL; isW)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (_⊕_; norm)
import Data.Nat.Properties
import Data.Maybe.Base
import Data.Nat
import Once.LinCore.VCode.Syntax

module AD {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open PL {FS} ldConst using (plainS)
  open Once.LinCore.VCode.Syntax.Step fmt {FS} {ℕ} Data.Nat._≟_ ldConst using (pureW)

  -- ★ an add is a plain word op
  add-plain : ∀ (s : Sig) → isAdd s ≡ true → plainS s ≡ true
  add-plain (sig (mk-info' n e bA cB)) q = go e (isAdd-inv e q) bA cB
    where
      go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → (bA : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) (cB : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B)
         → plainS (sig (mk-info' n e bA cB)) ≡ true
      go _ add-01 (b-* b-Int b-Int) b-Int = refl
      go _ add-10 (b-* b-Int b-Int) b-Int = refl

  -- its parts, as `Arm.Recursion.Expr.EX.Run.op-run` takes them
  add-cmp : ∀ (s : Sig) → isAdd s ≡ true → cmpOf s ≡ Data.Maybe.Base.nothing
  add-cmp (sig (mk-info' n e bA cB)) q = go e (isAdd-inv e q) bA cB
    where
      go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → (bA : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) (cB : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B)
         → cmpOf (sig (mk-info' n e bA cB)) ≡ Data.Maybe.Base.nothing
      go _ add-01 (b-* b-Int b-Int) b-Int = refl
      go _ add-10 (b-* b-Int b-Int) b-Int = refl

  add-pure : ∀ (s : Sig) → isAdd s ≡ true → pureW s ≡ true
  add-pure (sig (mk-info' n e bA cB)) q = go e (isAdd-inv e q) bA cB
    where
      go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → (bA : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) (cB : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B)
         → pureW (sig (mk-info' n e bA cB)) ≡ true
      go _ add-01 (b-* b-Int b-Int) b-Int = refl
      go _ add-10 (b-* b-Int b-Int) b-Int = refl

module AR {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (VW; vpair; vbase)

  -- ★★ the add's answer on two `Int` words: their sum, the pair at the op's own domain
  add-ret : ∀ (s : Sig) → isAdd s ≡ true → ∀ (a b : ⟦ int ⟧b)
          → Σ (MV ⌜ sdom s ⌝) λ x → Σ ⟦ scod s ⟧f λ y₀ → (opF s (toF (sdom s) (er x)) ≡ ret y₀)
            × (∀ {rd} → VW rd x (wordOf {int} a ∷ wordOf {int} b ∷ [])) × (∀ {rd wy} → VW rd (mvF (scod s) y₀) wy → wy ≡ wordOf {int} (a ⊕ b) ∷ [])
  add-ret (sig (mk-info' n e bA cB)) q a b = go e (isAdd-inv e q) bA cB
    where
      go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → (bA : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) (cB : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B)
         → let s = sig (mk-info' n e bA cB) in
           Σ (MV ⌜ sdom s ⌝) λ x → Σ ⟦ scod s ⟧f λ y₀ → (opF s (toF (sdom s) (er x)) ≡ ret y₀)
            × (∀ {rd} → VW rd x (wordOf {int} a ∷ wordOf {int} b ∷ [])) × (∀ {rd wy} → VW rd (mvF (scod s) y₀) wy → wy ≡ wordOf {int} (a ⊕ b) ∷ [])
      go _ add-01 (b-* b-Int b-Int) b-Int = mpair (mbase {int} a) (mbase {int} b) , a ⊕ b , refl , vpair (vbase {b = int} {x = a}) (vbase {b = int} {x = b}) , yw
        where
          yw : ∀ {rd wy} → VW rd (mbase {int} (a ⊕ b)) wy → wy ≡ wordOf {int} (a ⊕ b) ∷ []
          yw vbase = refl
      go _ add-10 (b-* b-Int b-Int) b-Int = mpair (mbase {int} a) (mbase {int} b) , b ⊕ a , refl , vpair (vbase {b = int} {x = a}) (vbase {b = int} {x = b}) , yw
        where
          yw : ∀ {rd wy} → VW rd (mbase {int} (b ⊕ a)) wy → wy ≡ wordOf {int} (a ⊕ b) ∷ []
          yw vbase = cong (λ z → wordOf {int} z ∷ []) (cong norm (Data.Nat.Properties.+-comm b a))
