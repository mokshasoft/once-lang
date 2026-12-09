-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShProg — plan 0.159, D743 item 4 (the lowering's half of
-- `pv`): ★ THE PROGRAM'S SHAPE FROM ITS KEYS'. `All Shape vprog` from each
-- block's function's and each trampoline's `Shape` (`all-shape`), the
-- walk of `ProgramV.funsOf` beside the keys' indices (as `ImageAll`'s
-- `blocks-ok`).
--
-- A direct call's check (`callsF`) reads its callee in the program: block
-- `idx p`'s name finds block `idx p`'s function (`VFind.find-block0`), so
-- a call of it passes when its arguments and results have the key's
-- widths and the callee is of them (`Callee`: its parameters the key's
-- argument words, every return the key's result words; `callOK-at`).
--
-- Per key (`VShBF`, over an abstract universe): the recognised fold's
-- schema (`sumFoldFun`) whole; the lowering's image code (`lowBlock`, every
-- other key) owes its `Shape` (`LowSh`) and its returns' widths (`LowRet`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShProg (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; T)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Integer using (ℤ; +_; -[1+_])
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
import Data.Nat
import Data.Nat.Properties
import Data.List.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode fmt using (VFun; module VFun)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VCheckSound fmt using (lookupF; lookupF-eq; callOK; retF)
import Once.LinCore.VFind
import Once.LinCore.VPvAll
import Once.LinCore.VPvFix
import Once.LinCore.VShBF
import Once.LinCore.VShTramp
open import Once.LinCore.VShBF fmt ans bw {FS} using (argW)

private
  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

  ≡ᵇ-of : ∀ {m n} → m ≡ n → (m ≡ᵇ n) ≡ true
  ≡ᵇ-of {m} refl = Once.LinCore.EmitNames.refl-ᵇ fmt m
    where import Once.LinCore.EmitNames

module G {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-all)
  open ProgramV ds f (univ ds f) refl using (funsOf)
  open Lowering U ncty using (blockFun; tramp)
  open In U using (BIn; lookupA)
  module FB = Once.LinCore.VFind.FB fmt ans bw ds f {FS} ldConst VFun.frame
  open Once.LinCore.VShBF.BFv fmt ans bw {FS} U ncty using (Callee; LowRet; callee-all; module Sh)
  open Sh ldConst k ro (funsOf (allK U) blocks-all 0) using (LowSh; block-shape)

  -- (D700: the program spelled once, as `VFind.find-block0` spells it: two spellings compared reduce
  -- the universe)
  open Once.LinCore.VPvAll.P fmt {FS} ldConst k ro (funsOf (allK U) blocks-all 0) (Once.LinCore.VPvFix.fix-ok fmt) using (Shape)

  -- block `idx p`'s name finds its function, in the program
  lookup-block : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U)
               → lookupF (funsOf (allK U) blocks-all 0) (e-fn (nameOf (idx p))) ≡ just (blockFun (idx p) κ (lookupA blocks-all p))
  lookup-block p = trans (sym (lookupF-eq {FS} Data.Nat._≟_ ldConst VFun.frame (funsOf (allK U) blocks-all 0) (e-fn (nameOf (idx p)))))
                         (FB.find-block0 (allK U) blocks-all p)

  -- ★ a direct call of block `idx p`, of the key's widths, passes the check
  callOK-at : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) → Callee (idx p) κ (lookupA blocks-all p)
            → ∀ as rs → length as ≡ argW σ → length rs ≡ wsz (BSig.cod σ) → callOK (funsOf (allK U) blocks-all 0) (nameOf (idx p)) as rs ≡ true
  callOK-at {σ} {κ} p (pl , rt) as rs la lr =
    subst (λ m → Data.Maybe.maybe′ (λ F → (length as ≡ᵇ length (VFun.params F)) ∧ retF (just (length rs)) F) false m ≡ true)
          (sym (lookup-block p))
          (∧-i (≡ᵇ-of (trans la (sym pl))) (subst (λ n → retF (just n) B ≡ true) (sym lr) rt))
    where
      B = blockFun (idx p) κ (lookupA blocks-all p)

  ----------------------------------------------------------------------
  -- ★★ THE PROGRAM: every block's function and every trampoline
  ----------------------------------------------------------------------

  all-shape′ : (BS : ∀ {σ} (κ : Key σ) (p : (σ , κ) ∈ allK U) e → Shape (blockFun (idx p) κ e))
            → (TS : ∀ {σ} (κ : Key σ) (p : (σ , κ) ∈ allK U) → All Shape (tramp (idx p) κ))
            → All Shape (funsOf (allK U) blocks-all 0)
  all-shape′ BS TS = go (allK U) blocks-all 0 (λ q → q , refl)
    where
      go : ∀ (ks : List AKey) (es : All BIn ks) j → (∀ {a} (q : a ∈ ks) → Σ (a ∈ allK U) λ p → idx p ≡ j + idx q)
         → All Shape (funsOf ks es j)
      go []             []       j at = []
      go ((σ , κ) ∷ ks) (e ∷ es) j at =
        subst (λ i → Shape (blockFun i κ e)) ep (BS κ p e)
        ∷ ++⁺ (subst (λ i → All Shape (tramp i κ)) ep (TS κ p)) (go ks es (suc j) at′)
        where
          p = proj₁ (at (here refl))
          ep : idx p ≡ j
          ep = trans (proj₂ (at (here refl))) (Data.Nat.Properties.+-identityʳ j)
          at′ : ∀ {a} (q : a ∈ ks) → Σ (a ∈ allK U) λ p → idx p ≡ suc j + idx q
          at′ q = proj₁ (at (there q)) , trans (proj₂ (at (there q))) (Data.Nat.Properties.+-suc j (idx q))

  ----------------------------------------------------------------------

  -- ★★ the program's shape: the image code's owed (`LowSh`), and every trampoline's
  all-shape : LowSh → (TS : ∀ {σ} (κ : Key σ) (p : (σ , κ) ∈ allK U) → All Shape (tramp (idx p) κ))
            → All Shape (funsOf (allK U) blocks-all 0)
  all-shape L TS = all-shape′ (λ κ p e → block-shape L (idx p) κ e) TS

  -- ★ every trampoline: its block's call passes, by the callee's widths
  tramps : LowRet → ∀ {σ} (κ : Key σ) (p : (σ , κ) ∈ allK U) → All Shape (tramp (idx p) κ)
  tramps R κ p = Once.LinCore.VShTramp.T.tr-shape fmt ans bw {FS} U ncty ldConst k ro (funsOf (allK U) blocks-all 0) (idx p) κ
                   (callOK-at p (callee-all R (idx p) κ (lookupA blocks-all p)))

  -- ★★★ `All Shape vprog`, from the image code's two obligations alone
  all-shape-of : LowSh → LowRet → All Shape (funsOf (allK U) blocks-all 0)
  all-shape-of L R = all-shape L (tramps R)
