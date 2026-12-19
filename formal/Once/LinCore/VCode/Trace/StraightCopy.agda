-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.StraightCopy (was `VTrStr`, T4b) — plan 0.159 R4 (D744): straight stretches' traces
-- for the copy and reclose landings. Over `VCode.Trace.Residue.VR`:
--   * `tr-eq`, `tr-len`, `tr-run`: a trace moved along a state equation, a
--     step-count equation, and composed along a run's equation;
--   * `str-++`, `str-ldN`, `str-stN`: `Str` of the lowering's load and
--     store stretches (`VCode.Compile.Lower.ldN`/`stN`) and of an append;
--   * `code-pre`: a running state after a plain stretch is at its rest;
--   * ★ `tr-pre`: a plain stretch then a code owing nothing (a jump, a
--     branch), its trace from the code alone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; LocState; module LocState)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Trace.StraightCopy (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step; _⨾_; vmov; vld; vaddr; valloc; vfree; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallc; vfreec; vcallt; vpush; vpop; vpushz; vtake; vgive; vbump; vbumpt; vfits; vroom; vkeep)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; ldN; stN)
import Once.LinCore.VCode.Trace.Residue

module TS {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P
    using (Tr; VResR; ResC; running; pre; NotVop; PlainI; Str; tr-+; tr-1; tr-straight; res-code; frozens)

  ----------------------------------------------------------------------
  -- moving a trace
  ----------------------------------------------------------------------

  tr-eq : ∀ {N σ σ′} → σ ≡ σ′ → Tr N σ′ → Tr N σ
  tr-eq {N} e t = subst (Tr N) (sym e) t

  tr-len : ∀ {a b σ} → a ≡ b → Tr a σ → Tr b σ
  tr-len {σ = σ} e t = subst (λ n → Tr n σ) e t

  -- ★ two runs, the first's end named
  tr-run : ∀ {a b σ σ′} → Tr a σ → stepsS P a σ ≡ σ′ → Tr b σ′ → Tr (a + b) σ
  tr-run t₁ e t₂ = tr-+ t₁ (tr-eq e t₂)

  ----------------------------------------------------------------------
  -- plain stretches
  ----------------------------------------------------------------------

  pre-++ : ∀ as bs K → pre (as ++ bs) K ≡ pre as (pre bs K)
  pre-++ []       bs K = refl
  pre-++ (i ∷ as) bs K = cong (i ⨾_) (pre-++ as bs K)

  str-++ : ∀ as bs K → Str as (pre bs K) → Str bs K → Str (as ++ bs) K
  str-++ []       bs K _         s₂ = s₂
  str-++ (i ∷ as) bs K (p , s₁) s₂ = subst (PlainI i) (sym (pre-++ as bs K)) p , str-++ as bs K s₁ s₂

  -- the loads of a cell's words, before a code that is not a sigop
  str-ldN : ∀ p o (ns : Nm) K → NotVop K → Str (ldN p o ns) K
  str-ldN p o []           K nv = tt
  str-ldN p o (n ∷ [])     K nv = nv , tt
  str-ldN p o (n ∷ m ∷ ns) K nv = tt , str-ldN p (suc o) (m ∷ ns) K nv

  str-stN : ∀ p o (ns : Nm) K → Str (stN p o ns) K
  str-stN p o []       K = tt
  str-stN p o (n ∷ ns) K = tt , str-stN p (suc o) ns K

  len-ldN : ∀ p o (ns : Nm) → length (ldN p o ns) ≡ length ns
  len-ldN p o []       = refl
  len-ldN p o (n ∷ ns) = cong suc (len-ldN p (suc o) ns)

  len-stN : ∀ p o (ns : Nm) → length (stN p o ns) ≡ length ns
  len-stN p o []       = refl
  len-stN p o (n ∷ ns) = cong suc (len-stN p (suc o) ns)

  ----------------------------------------------------------------------
  -- ★ after a plain stretch, a running machine is at its rest
  ----------------------------------------------------------------------

  private
    step-if : ∀ {σ X : VState} → stepS P σ ≡ (if LocState.halted (Mem.loc (VState.vmem σ)) then σ else X)
            → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false → stepS P σ ≡ X
    step-if {σ} {X} e h = trans e (cong (λ b → if b then σ else X) h)

    pl-code : ∀ i c {frm bl e m st} → PlainI i c → LocState.halted (Mem.loc m) ≡ false
            → VState.code (stepS P (vstate frm bl (i ⨾ c) e m st)) ≡ c
    pl-code (vop _ _ _) c () h
    pl-code (vcall _ _ _) c () h
    pl-code (vcallc _ _ _ _) c () h
    pl-code (vld _ _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vmov _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vst _ _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vaddr _ _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (valloc _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vfree _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vlit _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vtag _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vcode _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vnz _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vz _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vfreec _ _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vcallt _ _ _) c () h
    pl-code (vpush _) c _ h = cong VState.code (step-if refl h)
    pl-code (vpop _) c _ h = cong VState.code (step-if refl h)
    pl-code (vpushz _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vtake _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vgive _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vbump _ _) c _ h = cong VState.code (step-if refl h)
    pl-code (vbumpt _ _) c _ h = cong VState.code (step-if refl h)
    pl-code vfits c _ h = cong VState.code (step-if refl h)
    pl-code (vroom _) c _ h = cong VState.code (step-if refl h)
    pl-code (vkeep _) c _ h = cong VState.code (step-if refl h)

    t≢f : true ≡ false → ⊥
    t≢f ()

    code-preS : ∀ is K frm bl e m st → Str is K → running (stepsS P (length is) (vstate frm bl (pre is K) e m st))
              → VState.code (stepsS P (length is) (vstate frm bl (pre is K) e m st)) ≡ K
    code-preB : ∀ i is K frm bl e m st → PlainI i (pre is K) → Str is K
              → (b : Bool) → LocState.halted (Mem.loc m) ≡ b
              → running (stepsS P (suc (length is)) (vstate frm bl (i ⨾ pre is K) e m st))
              → VState.code (stepsS P (suc (length is)) (vstate frm bl (i ⨾ pre is K) e m st)) ≡ K
    code-preS []       K frm bl e m st _          _ = refl
    code-preS (i ∷ is) K frm bl e m st (pl , str) r = code-preB i is K frm bl e m st pl str _ refl r

    code-preB i is K frm bl e m st pl str true h r =
      ⊥-elim (t≢f (trans (sym h) (trans (cong (λ τ → LocState.halted (Mem.loc (VState.vmem τ))) (sym (frozens (suc (length is)) σ h))) r)))
      where σ = vstate frm bl (i ⨾ pre is K) e m st
    code-preB i is K frm bl e m st pl str false h r =
      subst (λ τ → running (stepsS P (length is) τ) → VState.code (stepsS P (length is) τ) ≡ K) (sym σ′-eq)
            (code-preS is K (VState.frame σ′) (VState.blocks σ′) (VState.env σ′) (VState.vmem σ′) (VState.stack σ′) str) r
      where
        σ′ = stepS P (vstate frm bl (i ⨾ pre is K) e m st)
        σ′-eq : σ′ ≡ vstate (VState.frame σ′) (VState.blocks σ′) (pre is K) (VState.env σ′) (VState.vmem σ′) (VState.stack σ′)
        σ′-eq = cong (λ cd → vstate (VState.frame σ′) (VState.blocks σ′) cd (VState.env σ′) (VState.vmem σ′) (VState.stack σ′))
                     (pl-code i (pre is K) pl h)

  code-pre : ∀ is K σ → VState.code σ ≡ pre is K → Str is K → running (stepsS P (length is) σ)
           → VState.code (stepsS P (length is) σ) ≡ K
  code-pre is K (vstate frm bl _ e m st) refl str = code-preS is K frm bl e m st str

  -- ★★ a plain stretch, then a code owing nothing (a jump, a branch): its trace
  tr-pre : ∀ is K σ → VState.code σ ≡ pre is K → Str is K → (∀ e m → ResC K e m) → Tr (length is + 1) σ
  tr-pre is K σ ce str rk =
    tr-+ (tr-straight is K σ ce str)
         (tr-1 (λ r → res-code (stepsS P (length is) σ) (code-pre is K σ ce str r) (rk _ _)))
