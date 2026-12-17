-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.Program (was `VShProgE`, T4b) — plan 0.159, D743 items 4, 7: ★ `VShProg.G`
-- OVER ANY BLOCK EVIDENCE. The program `funsOf (allK U) es 0` for a
-- variable `es` (D700: the apex instance's program `VCode.Apex.Instance.I.Pv` is
-- `VCode.Sim.Owed.Function.F.Prog`, its evidence `blocks-all` spelled in `VCode.Sim.Owed.Function.F`'s module
-- copies; two copies of the evidence are compared only by evaluating it, so
-- the program's facts are stated over the evidence as a variable and
-- instantiated at the instance's own term, `VCode.Apex.LoweredFromObligations`). The rest as `VShProg`:
-- THE PROGRAM'S SHAPE FROM ITS KEYS'. `All Shape vprog` from each
-- block's function's and each trampoline's `Shape` (`all-shape`), the
-- walk of `ProgramV.funsOf` beside the keys' indices (as `ImageAll`'s
-- `blocks-ok`).
--
-- A direct call's check (`callsF`) reads its callee in the program: block
-- `idx p`'s name finds block `idx p`'s function (`VCode.Lowering.FindFunction.find-block0`), so
-- a call of it passes when its arguments and results have the key's
-- widths and the callee is of them (`Callee`: its parameters the key's
-- argument words, every return the key's result words; `callOK-at`).
--
-- Per key (`VCode.Shape.BlockFunction`, over an abstract universe): the recognised fold's
-- schema (`monoidFoldFun`) whole; the lowering's image code (`lowBlock`, every
-- other key) owes its `Shape` (`LowSh`) and its returns' widths (`LowRet`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Shape.Program (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool.Base using (true; false; _∧_; T)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Check.Soundness fmt using (lookupF; lookupF-eq; callOK; retF; allIF)
import Once.LinCore.VCode.Lowering.FindFunction
import Once.LinCore.VCode.Check.FromShape
import Once.LinCore.VCode.Check.LivenessConverges
import Once.LinCore.VCode.Shape.BlockFunction
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Shape.Trampolines
open import Once.LinCore.VCode.Shape.BlockFunction fmt ans bw {FS} using (argW)
open import Once.LinCore.VCode.Shape.Lowering fmt ans bw {FS} using (argWs; module L)

private
  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

  ≡ᵇ-of : ∀ {m n} → m ≡ n → (m ≡ᵇ n) ≡ true
  ≡ᵇ-of {m} refl = Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt m
    where import Once.LinCore.VCode.Emit.Names

-- the two spellings of a key's argument words agree
argW≡ : ∀ σ → argWs σ ≡ argW σ
argW≡ (bsig nothing  A B) = refl
argW≡ (bsig (just E) A B) = refl

module G {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
         (es₀ : All (In.BIn (univ ds f)) (allK (univ ds f))) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open ProgramV ds f (univ ds f) refl using (funsOf)
  open Lowering U ncty using (blockFun; tramp)
  open In U using (BIn; lookupA)
  module FB = Once.LinCore.VCode.Lowering.FindFunction.FB fmt ans bw ds f {FS} ldConst VFun.frame
  open Once.LinCore.VCode.Shape.BlockFunction.BFv fmt ans bw {FS} U ncty using (Callee; LowRet; ArmRet; callee-all; module Sh)

  -- the program, over the evidence `es₀`
  VP : List (VFun ℕ)
  VP = funsOf (allK U) es₀ 0

  open Sh ldConst k ro VP using (LowSh; ArmSh; block-shape)
  open L U ncty ldConst VP nothing using (CallH)

  open Once.LinCore.VCode.Check.FromShape.P fmt {FS} ldConst k ro VP (Once.LinCore.VCode.Check.LivenessConverges.fix-ok fmt) using (Shape; Pv; pv-of; pv-one)
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

  -- block `idx p`'s name finds its function, in the program
  lookup-block : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U)
               → lookupF VP (e-fn (nameOf (idx p))) ≡ just (blockFun (idx p) κ (lookupA es₀ p))
  lookup-block p = trans (sym (lookupF-eq {FS} Data.Nat._≟_ ldConst VFun.frame VP (e-fn (nameOf (idx p)))))
                         (FB.find-block0 (allK U) es₀ p)

  -- ★ a direct call of block `idx p`, of the key's widths, passes the check
  callOK-at : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) → Callee (idx p) κ (lookupA es₀ p)
            → ∀ as rs → length as ≡ argW σ → length rs ≡ wsz (BSig.cod σ) → callOK VP (nameOf (idx p)) as rs ≡ true
  callOK-at {σ} {κ} p (pl , rt) as rs la lr =
    subst (λ m → Data.Maybe.maybe′ (λ F → (length as ≡ᵇ length (VFun.params F)) ∧ retF (just (length rs)) F) false m ≡ true)
          (sym (lookup-block p))
          (∧-i (≡ᵇ-of (trans la (sym pl))) (subst (λ n → retF (just n) B ≡ true) (sym lr) rt))
    where
      B = blockFun (idx p) κ (lookupA es₀ p)

  ----------------------------------------------------------------------
  -- ★★ THE PROGRAM: every block's function and every trampoline
  ----------------------------------------------------------------------

  -- (plan 0.159) the program's instructions are the ones the proofs cover
  NoPush : List (VFun ℕ) → Set
  NoPush = All (λ g → allIF vopI g ≡ true)

  all-shape′ : (BS : ∀ {σ} (κ : Key σ) (p : (σ , κ) ∈ allK U) e → allIF vopI (blockFun (idx p) κ e) ≡ true → Shape (blockFun (idx p) κ e))
            → NoPush VP
            → (TS : ∀ {σ} (κ : Key σ) (p : (σ , κ) ∈ allK U) → All Shape (tramp (idx p) κ))
            → All Shape VP
  all-shape′ BS np TS = go (allK U) es₀ 0 (λ q → q , refl) np
    where
      go : ∀ (ks : List AKey) (es : All BIn ks) j → (∀ {a} (q : a ∈ ks) → Σ (a ∈ allK U) λ p → idx p ≡ j + idx q)
         → NoPush (funsOf ks es j) → All Shape (funsOf ks es j)
      go []             []       j at np = []
      go ((σ , κ) ∷ ks) (e ∷ es) j at (n ∷ np) =
        subst (λ i → Shape (blockFun i κ e)) ep (BS κ p e (subst (λ i → allIF vopI (blockFun i κ e) ≡ true) (sym ep) n))
        ∷ ++⁺ (subst (λ i → All Shape (tramp i κ)) ep (TS κ p)) (go ks es (suc j) at′ (++⁻ʳ (tramp j κ) np))
        where
          p = proj₁ (at (here refl))
          ep : idx p ≡ j
          ep = trans (proj₂ (at (here refl))) (Data.Nat.Properties.+-identityʳ j)
          at′ : ∀ {a} (q : a ∈ ks) → Σ (a ∈ allK U) λ p → idx p ≡ suc j + idx q
          at′ q = proj₁ (at (there q)) , trans (proj₂ (at (there q))) (Data.Nat.Properties.+-suc j (idx q))

  ----------------------------------------------------------------------

  -- ★ what the functions owe: the image code's shape, another arm's, the instructions covered; their returns
  LowShE : Set
  LowShE = LowSh × ArmSh × NoPush VP

  LowRetE : Set
  LowRetE = LowRet × ArmRet

  ShapeE : VFun ℕ → Set
  ShapeE = Shape

  -- ★ every direct call of a block passes the check, by its callee's widths
  callH-of : LowRetE → CallH
  callH-of R {σ} {κ} p as rs la lr = callOK-at {σ} {κ} p (callee-all R {σ} (idx p) κ (lookupA es₀ p)) as rs (trans la (argW≡ σ)) lr

  -- ★ every trampoline: its block's call passes
  tramps : LowRetE → ∀ {σ} (κ : Key σ) (p : (σ , κ) ∈ allK U) → All Shape (tramp (idx p) κ)
  tramps R κ p = Once.LinCore.VCode.Shape.Trampolines.T.tr-shape fmt ans bw {FS} U ncty ldConst k ro VP (idx p) κ
                   (callH-of R p) (λ {σ′} {κ′} → callH-of R {σ′} {κ′})

  -- ★★★ `All Shape VP`, from what the functions owe alone
  all-shape-of : LowShE → LowRetE → All Shape VP
  all-shape-of (L , A , np) R = all-shape′ (λ κ p e → block-shape (L , A) (idx p) κ e) np (tramps R)

  -- ★★★ `pv` (`VCode.Check.FromShape.P.pv-of`), and main's (`VShMain.M.MainFacts` but the no-parameters conjunct, `refl`)
  pv-all : LowShE → LowRetE → All Pv VP
  pv-all L R = pv-of (all-shape-of L R)

  main-at : ∀ g → Shape g → retF nothing g ≡ true → Pv g × retF nothing g ≡ true
  main-at g sh rt = pv-one g sh , rt
