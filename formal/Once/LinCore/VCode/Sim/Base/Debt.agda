------------------------------------------------------------------------
-- (plan 0.159, ana Part B, B3 CREDIT DECIDED) THE ROUND'S DEBT: the base relation the dispatcher
-- reads, a `BaseR` and whether a round is owed. A while's round enters with no control step (its
-- code is its test's) and pays at its test's `brt`: between, the simulation owes one. So the
-- framework's credit is the base's plus one, less the debt: `paid` at `suc k` (a `BaseR` at `k`),
-- or `owing` at `k`, only at a point in a while's test (`InT`), whose code is a test's quiet rest
-- (`test-ok`, `test-quiet`: no round starts, and no code of its own runs, before the `brt`).
-- A step from an owing point lands owing at a test point, or pays (`Pays`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
open import Data.Bool.Base using (true; false; _∧_)
open import Data.List.Base using (List; _∷_)
open import Data.Sum.Base using (_⊎_)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Base.Debt
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Insᴵ; _⨾_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (Cfg)
open import Once.LinCore.Image.Simulation fmt ans bw using (isLoop)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrls)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Compile.While fmt bw using (RoundV; rnd; rno; consR; roundV; roundOK; quietI; quietPre)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md)
import Data.Nat
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation

∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧-l true  _  = refl
∧-l false ()

-- a round's instruction ahead of a quiet rest is quiet
quiet-cons : ∀ {sh sh′ T} (i : Insᴵ sh sh′) {c : Codeᴵ sh′ T} (v : RoundV c) → roundOK (consR i v) ≡ true → quietI i ≡ true
quiet-cons i (rnd p c₁ c₂) o = ∧-l (quietI i) (∧-l (quietI i ∧ quietPre p) o)
quiet-cons i rno ()

module DB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; module VRelated; T₀; VPnt; vp-low; vp-disp; vp-halt; InT; PlainP)
  open At U ncty using (vlow)
  open Md U ncty using (mK; mT₁; mT₂; mArm)
  open Lowering U ncty using (canWhile)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; module Land)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState)

  -- ★ a point in a while's test: its code a test's rest, every instruction of it quiet
  test-ok : ∀ {sh U′} {c : Codeᴵ sh U′} (p : VPnt c) → InT p → canWhile c ≡ true
  test-ok (vp-low ρ (vlow nm ev (mT₁ x xg cR evR nC) ok σ fi)) _ = proj₁ ok
  test-ok (vp-low ρ (vlow nm ev (mT₂ l₁ l₂ _) ok σ fi))       _ = proj₁ ok
  test-ok (vp-low ρ (vlow nm ev (mK k kg) ok σ fi))           ()
  test-ok (vp-low ρ (vlow nm ev (mArm l₁ l₂ x xg cR evR nC) ok σ fi)) ()
  test-ok (vp-disp ρ L pl nT) ()
  test-ok vp-halt ()

  -- (plan 0.159, ana Part B, B3) a round's test lowers each instruction as itself
  test-plain : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ U′} (p : VPnt (i ⨾ c)) → InT p → PlainP p
  test-plain (vp-low ρ (vlow nm ev (mT₁ x xg cR evR nC) ok σ fi)) _ = refl
  test-plain (vp-low ρ (vlow nm ev (mT₂ l₁ l₂ _) ok σ fi))       _ = refl
  test-plain (vp-low ρ (vlow nm ev (mK k kg) ok σ fi))           ()
  test-plain (vp-low ρ (vlow nm ev (mArm l₁ l₂ x xg cR evR nC) ok σ fi)) ()

  test-quiet : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ U′} (p : VPnt (i ⨾ c)) → InT p → quietI i ≡ true
  test-quiet {i = i} {c} p t = quiet-cons i (roundV c) (test-ok p t)

  -- a base point in a while's test
  TestB : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n σ k} → BaseR c r m n σ k → Set
  TestB b = InT (VRelated.v-pt (BaseR.rel b))

  -- ★ THE DEBT: paid, a round's credit held beside the base's; or owing, in a while's test
  data DebtR {sh U′} (c : Codeᴵ sh U′) (r : Ret U′ T₀) (m : Cfg sh) (n : ℕ) (σ : VState) : ℕ → Set where
    paid  : ∀ {k} → BaseR c r m n σ k → DebtR c r m n σ (suc k)
    owing : ∀ {k} (b : BaseR c r m n σ k) → TestB b → DebtR c r m n σ k

  -- the base relation reads no credit
  rek : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n σ k k′} → BaseR c r m n σ k → BaseR c r m n σ k′
  rek (base a b c d e) = base a b c d e

  under : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n σ k} → DebtR c r m n σ k → BaseR c r m n σ k
  under (paid b)    = rek b
  under (owing b _) = b

  -- ★ a step from an owing point: it lands in the test, or a control step pays the round
  Pays : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′}
           {st : StepI c r m n t c′ r′ m′ n′} {σ k} → Land st σ k → Set
  Pays {st = st} {σ} {k} La =
    TestB (Land.base′ La) ⊎ suc (isLoop st + Land.k′ La) ≤ vctrls {FS} ldConst fr Pv (Land.N La) σ + k
