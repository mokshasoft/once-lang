-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLOp — plan 0.159, D743 item 4 (the lowering's Shape,
-- `allIF vopI`): ★ A SIGOP'S `vop` IS SHAPED when its argument and answer
-- names have their types' widths (`vop-ok`); a comparison's block sigop
-- too, its answer one word (`vop-cmp-ok`), and a comparison's own answer
-- (`Bool`) is one word (`cmp-w`). A width is the machine's `tsize`
-- (`tsize-wsz`), and a base type's kind fixes the rest.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤ᵇ_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLOp (fmt : TargetNum) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false; T)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Unit using (tt)
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr; module AbstractExec)
open import Once.LinCore.Flat using (Lit)
open import Once.Spec.Type using (Type; b-Unit; b-Void; b-Int; b-Float; b-*; b-+; b-var; ∅ₖ)
import Once.Spec.Type
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; SigOpSem; blockV; ffiV; callsV; emitsV; haltsV; primV)
open import Once.Arith.Prim using (p-add; p-sub; p-mul; p-div; p-mod; p-neg; p-fadd; p-fsub; p-fmul; p-fdiv; p-i2f; p-fneg; p-fcmp; p-cmp)
open import Once.Arith.SigOp.Compare using (CmpAt; cmp-of; cmp-block-info)
open import Once.LinCore.Core fmt using (Sig; sig; sdom; scod; ⌜_⌝; flat)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Lower fmt bw using (opSig; cmpOf)
import Once.LinCore.EmitVop
import Once.LinCore.EmitNames
open AbstractExec {FS} using (tsize)

private
  T→≡ : ∀ b → T b → b ≡ true
  T→≡ true _ = refl

  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a Data.Bool.∧ b ≡ true
  ∧-i refl e = e

-- a base type's width is the machine's size
tsize-wsz : ∀ {A} (b : Once.Spec.Type.Base ∅ₖ A) → tsize A ≡ wsz ⌜ flat b ⌝
tsize-wsz (b-var {i = ()} _)
tsize-wsz b-Unit    = refl
tsize-wsz b-Void    = refl
tsize-wsz b-Int     = refl
tsize-wsz b-Float   = refl
tsize-wsz (b-* a b) = cong₂ _+_ (tsize-wsz a) (tsize-wsz b)
tsize-wsz (b-+ a b) = cong suc (cong₂ Data.Nat._⊔_ (tsize-wsz a) (tsize-wsz b))

-- ★ a comparison answers one word
cmp-w : ∀ {A B} (sm : SigOpSem A B) (b : Once.Spec.Type.Base ∅ₖ B) {o} → cmp-of sm ≡ just o → wsz ⌜ flat b ⌝ ≡ 1
cmp-w (blockV e p q)      b ()
cmp-w ffiV                b ()
cmp-w callsV              b ()
cmp-w (emitsV p)          b ()
cmp-w (haltsV p)          b ()
cmp-w (primV p-add)       b ()
cmp-w (primV p-sub)       b ()
cmp-w (primV p-mul)       b ()
cmp-w (primV p-div)       b ()
cmp-w (primV p-mod)       b ()
cmp-w (primV p-neg)       b ()
cmp-w (primV p-fadd)      b ()
cmp-w (primV p-fsub)      b ()
cmp-w (primV p-fmul)      b ()
cmp-w (primV p-fdiv)      b ()
cmp-w (primV p-i2f)       b ()
cmp-w (primV p-fneg)      b ()
cmp-w (primV (p-fcmp h o)) (b-+ b-Unit b-Unit) e = refl
cmp-w (primV (p-cmp o))    (b-+ b-Unit b-Unit) e = refl

module Op (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Once.LinCore.EmitVop.VopShape fmt {FS} ldConst using (argOKb; ansOKb; vopOK; vopI)
  open Once.LinCore.EmitVop.VopShape.V fmt {FS} ldConst using (kind)

  argK : ∀ {A} (b b′ : Once.Spec.Type.Base ∅ₖ A) ns → length ns ≡ wsz ⌜ flat b ⌝ → argOKb A (kind b′) ns ≡ true
  argK b (b-var {i = ()} _) ns l
  argK b       b-Unit    ns l = refl
  argK b       b-Void    ns l = refl
  argK b-Int   b-Int     []       ()
  argK b-Int   b-Int     (x ∷ ns) l = refl
  argK b-Float b-Float   []       ()
  argK b-Float b-Float   (x ∷ ns) l = refl
  argK b (b-* x y) ns l = T→≡ _ (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-reflexive (trans (tsize-wsz b) (sym l))))
  argK b (b-+ x y) ns l = T→≡ _ (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-reflexive (trans (tsize-wsz b) (sym l))))

  ansK : ∀ {B} (b b′ : Once.Spec.Type.Base ∅ₖ B) rs → length rs ≡ wsz ⌜ flat b ⌝ → ansOKb B (kind b′) rs ≡ true
  ansK b (b-var {i = ()} _) rs l
  ansK b-Unit  b-Unit  []            l = refl
  ansK b-Unit  b-Unit  (x ∷ rs)      ()
  ansK b-Void  b-Void  []            l = refl
  ansK b-Void  b-Void  (x ∷ rs)      ()
  ansK b-Int   b-Int   []            ()
  ansK b-Int   b-Int   (x ∷ [])      l = refl
  ansK b-Int   b-Int   (x ∷ y ∷ rs)  ()
  ansK b-Float b-Float []            ()
  ansK b-Float b-Float (x ∷ [])      l = refl
  ansK b-Float b-Float (x ∷ y ∷ rs)  ()
  ansK {B} b (b-* x y) rs l = subst (λ n → (length rs ≡ᵇ n) ≡ true) (trans l (sym (tsize-wsz b))) (Once.LinCore.EmitNames.refl-ᵇ fmt (length rs))
  ansK {B} b (b-+ x y) rs l = subst (λ n → (length rs ≡ᵇ n) ≡ true) (trans l (sym (tsize-wsz b))) (Once.LinCore.EmitNames.refl-ᵇ fmt (length rs))

  -- ★ a sigop at its widths
  vop-ok : ∀ s ns rs → length ns ≡ wsz ⌜ sdom s ⌝ → length rs ≡ wsz ⌜ scod s ⌝ → vopOK s ns rs ≡ true
  vop-ok s ns rs la lr =
    ∧-i (argK (SigOpInfo.baseA (Sig.info s)) (SigOpInfo.baseA (Sig.info s)) ns la)
        (ansK (SigOpInfo.conB (Sig.info s)) (SigOpInfo.conB (Sig.info s)) rs lr)

  -- ★ a comparison's block sigop: the operands, one word answered
  vop-cmp-ok : ∀ s o ns a → length ns ≡ wsz ⌜ sdom s ⌝ → vopOK (opSig s (just o)) ns (a ∷ []) ≡ true
  vop-cmp-ok s o ns a la =
    ∧-i (argK (SigOpInfo.baseA (Sig.info s)) (SigOpInfo.baseA (cmp-block-info o)) ns la)
        (ansK b-Int (SigOpInfo.conB (cmp-block-info o)) (a ∷ []) refl)
