-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.CellCall (was `VCallTr`, T4b) — plan 0.159 R4 (D745): ★ THE TRACE OF A CELL
-- CALL'S LANDING. A trampoline landing runs one `vcallc` (its residue
-- `CallOK`: the cell's code word, its block, the thunk, its arity and
-- return count) then the trampoline's prologue (`ldN` loads, perhaps a
-- `vfree`), every instruction of which is plain. Here, over abstract names
-- and codes only (D701):
--   * `tr-cell`: the call's step, then the callee's trace;
--   * `tr-ldN`, `tr-ldN-free`: a prologue's trace from its code;
--   * `callOK-cell`: `CallOK` from a cell call's premises (`VCode.Machine.CellCall`);
--   * `retF-of`, `retC-seqI`, `≡ᵇ-eq`, `gets-len`: the arity and the
--     return count of a trampoline.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _∸_; _≡ᵇ_; _<ᵇ_; s≤s; z≤n)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-identityʳ; m≤m+n)
open import Data.Bool.Base using (Bool; true; _∧_)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState; SV-Code; module ExecFinal)
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Label using (LabelId; e-thunk)
open import Once.Memory.HeapAddress using (heap-loc; mkHeapRef; offsetHL)

module Once.LinCore.VCode.Trace.CellCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial; hdr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; _⨾_; vfree; vcallc; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (ldN; module Lowering)
open import Once.LinCore.VCode.Check.Soundness fmt using (retC; retF)
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.ResidueLowering
import Once.LinCore.VCode.Sim.Names

module CT {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; findFn)
  open Lowering U ncty using (seqI)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; CallOK; pre; Str; NotVop; PlainI; tr-step; tr-straight)
  open Once.LinCore.VCode.Trace.ResidueLowering.SL fmt bw {FS} ldConst fr P U ncty using (seqI-pre)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷)

  ----------------------------------------------------------------------
  -- 1. ★ a prologue's trace: loads, then perhaps a free
  ----------------------------------------------------------------------

  pre-++ : ∀ a b K → pre (a ++ b) K ≡ pre a (pre b K)
  pre-++ []      b K = refl
  pre-++ (i ∷ a) b K = cong (i ⨾_) (pre-++ a b K)

  str-++ : ∀ a b K → Str a (pre b K) → Str b K → Str (a ++ b) K
  str-++ []      b K _        s′ = s′
  str-++ (i ∷ a) b K (pl , s) s′ = subst (PlainI i) (sym (pre-++ a b K)) pl , str-++ a b K s s′

  private
    nv-ldN : ∀ p o xs K → NotVop K → NotVop (pre (ldN p o xs) K)
    nv-ldN p o []       K nv = nv
    nv-ldN p o (x ∷ xs) K nv = tt

  str-ldN : ∀ p o xs K → NotVop K → Str (ldN p o xs) K
  str-ldN p o []       K nv = tt
  str-ldN p o (x ∷ xs) K nv = nv-ldN p (suc o) xs K nv , str-ldN p (suc o) xs K nv

  len-ldN : ∀ p o xs → length (ldN p o xs) ≡ length xs
  len-ldN p o []       = refl
  len-ldN p o (x ∷ xs) = cong suc (len-ldN p (suc o) xs)

  -- ★ the loads, before code that is not a sigop
  tr-ldN : ∀ p o xs K σ → VState.code σ ≡ seqI (ldN p o xs) K → NotVop K → Tr (length xs) σ
  tr-ldN p o xs K σ e nv =
    subst (λ n → Tr n σ) (len-ldN p o xs) (tr-straight (ldN p o xs) K σ (trans e (seqI-pre (ldN p o xs) K)) (str-ldN p o xs K nv))

  -- ★ the loads, then a free
  tr-ldN-free : ∀ p o xs q n K σ → VState.code σ ≡ seqI (ldN p o xs) (vfree q n ⨾ K) → Tr (length xs + 1) σ
  tr-ldN-free p o xs q n K σ e =
    subst (λ z → Tr z σ) LEN
      (tr-straight is K σ (trans e (trans (seqI-pre (ldN p o xs) (vfree q n ⨾ K)) (sym (pre-++ (ldN p o xs) (vfree q n ∷ []) K))))
                   (str-++ (ldN p o xs) (vfree q n ∷ []) K (str-ldN p o xs (vfree q n ⨾ K) tt) (tt , tt)))
    where
      is = ldN p o xs ++ vfree q n ∷ []
      LEN : length is ≡ length xs + 1
      LEN = trans (length-++ (ldN p o xs)) (cong (_+ 1) (len-ldN p o xs))

  ----------------------------------------------------------------------
  -- 2. ★ the cell call's step: its residue, then the callee's trace
  ----------------------------------------------------------------------

  tr-cell : ∀ fb bl c st (e : Env) m x w as rs {N σ₁}
          → stepS P (vstate fb bl (vcallc x w as rs ⨾ c) e m st) ≡ σ₁ → CallOK e m x w as rs → Tr N σ₁
          → Tr (suc N) (vstate fb bl (vcallc x w as rs ⨾ c) e m st)
  tr-cell fb bl c st e m x w as rs {N} eq ok t = tr-step (λ _ → ok) (subst (Tr N) (sym eq) t)

  -- (plan 0.159, ana Part B, B2) …at a code equal to it (a point's code, read through its walk: `At.Next.at`)
  tr-cellAt : ∀ fb bl c st (e : Env) m x w as rs {N σ₁ cd} → cd ≡ vcallc x w as rs ⨾ c
            → stepS P (vstate fb bl cd e m st) ≡ σ₁ → CallOK e m x w as rs → Tr N σ₁
            → Tr (suc N) (vstate fb bl cd e m st)
  tr-cellAt fb bl c st e m x w as rs refl eq ok t = tr-cell fb bl c st e m x w as rs eq ok t

  ----------------------------------------------------------------------
  -- 3. ★ CallOK from the cell call's premises
  ----------------------------------------------------------------------

  gets-len : ∀ (e : Env) as {ws} → gets e as ≡ just ws → length as ≡ length ws
  gets-len e []       refl = refl
  gets-len e (n ∷ ns) g =
    let (w , ws′ , eq , _ , g′) = gets-∷ e n ns g
    in trans (cong suc (gets-len e ns g′)) (cong length (sym eq))

  private
    <ᵇ-true : ∀ a b → a < b → (a <ᵇ b) ≡ true
    <ᵇ-true zero    (suc b) _        = refl
    <ᵇ-true (suc a) (suc b) (s≤s lt) = <ᵇ-true a b lt

    inblk : ∀ (bs : ℕ → ℕ) (ι : Id) w wX → 1 ≤ w → w ≤ hdr → bs (serial ι) ≡ hdr + wX
          → ExecFinal.in-block? {FS} bs (AtDynamic (offsetHL (cellLoc ι 0) (w ∸ 1))) ≡ true
    inblk bs ι (suc w′) wX (s≤s z≤n) le q =
      trans (cong (λ z → (w′ + 0) <ᵇ z) q)
            (<ᵇ-true (w′ + 0) (hdr + wX) (≤-trans (s≤s (≤-reflexive (+-identityʳ w′))) (≤-trans le (m≤m+n hdr wX))))

  callOK-cell : ∀ (e : Env) (m : Mem) x w as rs (ι : Id) (ℓ : LabelId) (g : VFun ℕ) wX ws
              → e x ≡ just (cellPtr ι) → 1 ≤ w → w ≤ hdr
              → LocState.heapMem (Mem.loc m) (cellLoc ι w) ≡ just (SV-Code ℓ)
              → AllocState.block-size (Mem.alloc m) (serial ι) ≡ hdr + wX
              → findFn P (e-thunk ℓ) ≡ just g
              → gets e as ≡ just ws → length ws ≡ length (VFun.params g)
              → retF (just (length rs)) g ≡ true
              → CallOK e m x w as rs
  callOK-cell e m x w as rs ι ℓ g wX ws ep one le hw bs fg ga ar rt =
    cellLoc ι 0 , ℓ , g , ep , one
    , subst (λ o → LocState.heapMem (Mem.loc m) (heap-loc (mkHeapRef (serial ι)) o) ≡ just (SV-Code ℓ)) (sym (+-identityʳ w)) hw
    , inblk (AllocState.block-size (Mem.alloc m)) ι w wX one le bs
    , fg , trans (gets-len e as ga) ar , rt

  ----------------------------------------------------------------------
  -- 4. ★ a trampoline's return count
  ----------------------------------------------------------------------

  retC-seqI : ∀ mn is c → retC mn (seqI is c) ≡ retC mn c
  retC-seqI mn []       c = refl
  retC-seqI mn (i ∷ is) c = retC-seqI mn is c

  retF-of : ∀ (g : VFun ℕ) n c → VFun.blocks g ≡ [] → VFun.entry g ≡ c → retC (just n) c ≡ true → retF (just n) g ≡ true
  retF-of g n c bq eq r =
    trans (cong₂ (λ a bs → retC (just n) a ∧ all (λ b → retC (just n) (VBlock.body b)) bs) eq bq) (cong (λ z → z ∧ true) r)

  ≡ᵇ-eq : ∀ a b → a ≡ b → (a ≡ᵇ b) ≡ true
  ≡ᵇ-eq zero    zero    _ = refl
  ≡ᵇ-eq (suc a) (suc b) q = ≡ᵇ-eq a b (Data.Nat.Properties.suc-injective q)
  ≡ᵇ-eq zero    (suc b) ()
  ≡ᵇ-eq (suc a) zero    ()
