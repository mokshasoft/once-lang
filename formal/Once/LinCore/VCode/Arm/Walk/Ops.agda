-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.Ops — plan 0.159 arm 3 (foldl) B: ★ A COVERED LIST WALK'S FUNCTION WRITES ONLY THE
-- UNIVERSE'S OPS (`Image.Ops.OpIn`), owned or lent: what `Passes.OpsKept` narrows `Image.ProgramOps.AccOps` by.
--
-- The walk (`Lowering.AccWalkCode.listOwn`/`listLent`, the key's entry by `CoverFacts.accO`/`accB`) writes an op only
-- in its step's code (`svCE` of the reader's step `bx`); its loads and moves, the tests, the splice and the return are
-- none. The step's ops are `bx`'s (`Recursion.Ops.RO.svCE-ok`). `bx` is what the cons layer's closure answers, called
-- owned (`Read.ListRead.consO`): the closure is the algebra's normal form, which the key's block holds
-- (`AddInUniverse.nf-ops`, the block's evidence `kin`), and its owned body is a block of the universe (`ok-lamω`'s), so
-- its answer's ops are the universe's (`nf-ops` again): `ok-opsV`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_; _++_; map; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)

module Once.LinCore.VCode.Arm.Walk.Ops (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (ownω; LTy; Defs; Tm; LF∙; μt; Bt; Fn; many; lentOn; shapeF; _⊗t_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Normalise fmt
  using (SV; normal; nf; cap; envOf; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ;
         sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (callSV)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw using (Key; kfold; kbfold; blockᴵ; compᴵ)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; AKey; allK; module In)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VIns; VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.Read fmt using (ListRead; module ListRead)
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Arm.Monoid.AddInUniverse
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Walk.CoverRev
import Once.LinCore.VCode.Arm.Walk.CoverTree

module WO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Lowering U ncty using (accFn₀; accNamed; accMore; sinkS; svCE; readsF; seqI)
  open In U using (CIn; BIn)
  open Once.LinCore.VCode.Image.Ops fmt bw {FS} using (OpIn)
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllF; AllC)
  open Once.LinCore.VCode.Arm.Monoid.AddInUniverse.S fmt bw U kin
    using (OkV; RunOK; nf-ops; envOf-ok; ok-unit; ok-pair; ok-inl; ok-inr; ok-var; ok-hidden; ok-app; ok-lit; ok-op; ok-lam1; ok-lamω;
           ok-lamωᶜ; ok-ct; ok-in; ok-cond)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO fmt bw {FS} U ncty using (OpsV; OkM; svCE-ok)
  open Once.LinCore.VCode.Arm.Walk.CoverFacts.CF fmt ans bw {FS} U ncty ldConst using (CovO; module CovO; module Code; accO; accB; CovK; cov-f; cov-b; cov-r; cov-rb; cov-t; cov-tb; Cov)
  open Once.LinCore.VCode.Arm.Walk.CoverRev.CR fmt bw U ncty using (module CodeR; accR; accRB)
  open Once.LinCore.VCode.Arm.Walk.CoverTree.CT fmt bw U ncty using (walkTB; accTB′; walkTO; accTO′)

  OI : VIns ℕ → Set
  OI = OpIn U

  ------------------------------------------------------------------------
  -- 1. The step's answer's ops are the universe's
  ------------------------------------------------------------------------

  -- a value of the universe's ops has every op the universe's
  ok-opsV : ∀ {v A} → OkV v A → OpsV v
  ok-opsV (ok-op _ m oa)  = m , ok-opsV oa
  ok-opsV (ok-pair oa ob) = ok-opsV oa , ok-opsV ob
  ok-opsV ok-unit         = tt
  ok-opsV (ok-inl _)      = tt
  ok-opsV (ok-inr _)      = tt
  ok-opsV ok-var          = tt
  ok-opsV ok-hidden       = tt
  ok-opsV (ok-app _)      = tt
  ok-opsV ok-lit          = tt
  ok-opsV (ok-lam1 _ _)   = tt
  ok-opsV (ok-lamω _ _ _) = tt
  ok-opsV (ok-lamωᶜ _ _ _) = tt
  ok-opsV (ok-ct _)       = tt
  ok-opsV (ok-in _)       = tt
  ok-opsV (ok-cond oc oa ob) = ok-opsV oc , ok-opsV oa , ok-opsV ob

  private
    run-ok : ∀ {B y} (m : Maybe (ℕ × SV)) → Data.Maybe.Base.map proj₂ m ≡ just y → RunOK m B → OkV y B
    run-ok (just (_ , y)) refl o = o

    app-ok : ∀ {B k a} → OkV (sv-app k a) B → Σ LTy (OkV a)
    app-ok (ok-app oa) = _ , oa

  -- the closure's owned call answers a call of the tail at `bx`: `bx` of the universe's ops
  call-ok : ∀ {fc g A B} → OkV fc (Fn many g A B) → ∀ {bx} → callSV fc (sv-var 2) ≡ just (sv-app 1 bx) → OpsV bx
  call-ok {B = B} (ok-lamω {ds = ds} {b = b} {c = c} _ bi oc) {bx} e =
    ok-opsV (proj₂ (app-ok (run-ok (nf cap ds (ownω b) sv-unit (sv-pair c (sv-var 2)) cap) e
      (nf-ops cap ds (ownω b) (proj₂ bi) cap ok-unit (ok-pair oc ok-var)))))
  call-ok {B = B} (ok-lamωᶜ {ds = ds} {b = b} {c = c} _ bi oc) {bx} e =
    ok-opsV (proj₂ (app-ok (run-ok (nf cap ds b sv-unit (sv-pair c (sv-var 2)) cap) e
      (nf-ops cap ds b (proj₂ bi) cap ok-unit (ok-pair oc ok-var)))))
  call-ok ok-var          ()
  call-ok ok-hidden       ()
  call-ok (ok-app _)      ()
  call-ok (ok-op _ _ _)   ()
  call-ok (ok-cond _ _ _) ()

  -- ★ the reader's step, of an algebra whose code is the universe's, has only the universe's ops
  bx-ops : ∀ {Γ′} {ds′ : Defs Γ′} {E X g b} {alg : Tm Γ′ E X (Fn many g (Bt b) (Bt b))} {Es S T} {k : _}
         → CIn (compᴵ ds′ alg {Es = Es} {S = S} {T = T} k)
         → OkV (sv-inr (sv-pair (sv-var 0) (sv-var 1))) X → (R : ListRead ds′ alg) → OpsV (ListRead.bx R)
  bx-ops {ds′ = ds′} {E} {alg = alg} ci ox R =
    call-ok (run-ok (nf cap ds′ alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) cap) (ListRead.consA R)
              (nf-ops cap ds′ alg ci cap (envOf-ok E) ox))
            (ListRead.consO R)

  ------------------------------------------------------------------------
  -- 2. The walk's code
  ------------------------------------------------------------------------

  private
    filter-ok : ∀ {P : VIns ℕ → Set} (p : VIns ℕ → Bool) xs → All P xs → All P (filterᵇ p xs)
    filter-ok p xs a = Data.List.Relation.Unary.All.Properties.filter⁺ _ a

  sink-ok : ∀ {P : VIns ℕ → Set} ls is → All P ls → All P is → All P (sinkS ls is)
  sink-ok ls []       al ai       = al
  sink-ok ls (i ∷ is) al (pi ∷ ai) =
    Data.List.Relation.Unary.All.Properties.++⁺ (filter-ok _ ls al)
      (pi ∷ sink-ok (filterᵇ _ ls) is (filter-ok _ ls al) ai)

  seqI-ok : ∀ is c → All OI is → AllC OI c → AllC OI (seqI is c)
  seqI-ok []       c []        oc = oc
  seqI-ok (i ∷ is) c (oi ∷ os) oc = oi , seqI-ok is c os oc

  -- the step's code: the loads (no op), the expression's code, the move
  step-ok : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E X g} {own} {alg : Tm Γ′ E X (Fn many g (Bt b) (Bt b))} {xN}
          → (C : CovO ds′ {b₁} own alg xN) → OpsV (ListRead.bx (CovO.R C)) → All OI (CovO.stepCode C)
  step-ok {b₁ = b₁} {b} {own = own} {xN = xN} C ob =
    Data.List.Relation.Unary.All.Properties.++⁺
      (sink-ok _ (CovO.is C) (loads-ok (Data.List.filterᵇ _ (readsF (ListRead.bx (CovO.R C)) [])))
         (subst OkM (CovO.eqC C) (svCE-ok (ListRead.bx (CovO.R C)) ob K.AW.envW K.c)))
      (tt ∷ [])
    where
      module K = Code {b₁} {b} own xN (ListRead.bx (CovO.R C))
      loads-ok : ∀ ys → All OI (map K.AW.ldA ys)
      loads-ok []       = []
      loads-ok (y ∷ ys) = tt ∷ loads-ok ys

  -- ★★ the walk's function writes only the universe's ops
  walkO-ok : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E X g} {alg : Tm Γ′ E X (Fn many g (Bt b) (Bt b))} {xN}
           → (C : CovO ds′ {b₁} true alg xN) → OpsV (ListRead.bx (CovO.R C)) → ∀ j → AllF OI (accNamed j (CovO.walkO C))
  walkO-ok C ob j = tt , (tt , tt) ∷ seqI-ok (CovO.stepCode C) _ (step-ok C ob) (tt , tt , tt) ∷ (tt , tt) ∷ tt ∷ []

  walkB-ok : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E X g} {alg : Tm Γ′ E X (Fn many g (Bt b) (Bt b))} {xN}
           → (C : CovO ds′ {b₁} false alg xN) → OpsV (ListRead.bx (CovO.R C)) → ∀ j → AllF OI (accNamed j (CovO.walkB C))
  walkB-ok C ob j = tt , seqI-ok (CovO.stepCode C) _ (step-ok C ob) (tt , tt , tt) ∷ tt ∷ []

  -- ★ (plan 0.159 arm 4, rev) the reusing walk writes no op: loads, a store, moves, tests, the return
  walkR-ok : ∀ b xN j → AllF OI (accNamed j (CodeR.walkR b true xN))
  walkR-ok b xN j = tt , (tt , tt , tt , tt , tt) ∷ tt ∷ []

  -- …and the lent one: an allocation, loads, stores, moves, tests, the return
  walkRB-ok : ∀ b xN j → AllF OI (accNamed j (CodeR.walkRB b false xN))
  walkRB-ok b xN j = tt , (tt , tt , tt , tt , tt , tt , tt , tt) ∷ tt ∷ []

  -- …and (flatten) the lent tree walk: the marker's tag and push, pushes, pops, an allocation, loads, stores, moves,
  -- tests, the frontier's check, the return
  walkTO-ok : ∀ xN j → AllF OI (accNamed j (walkTO xN))
  walkTO-ok xN j = tt , (tt , tt , tt) ∷ (tt , tt , tt) ∷ (tt , tt) ∷ (tt , tt , tt , tt , tt , tt , tt , tt , tt) ∷ (tt , tt) ∷ []

  walkTB-ok : ∀ xN j → AllF OI (accNamed j (walkTB xN))
  walkTB-ok xN j = tt , (tt , tt , tt) ∷ (tt , tt , tt) ∷ (tt , tt) ∷ (tt , tt , tt , tt , tt , tt , tt , tt) ∷ (tt , tt) ∷ []

  ------------------------------------------------------------------------
  -- 3. ★★ A covered key's entries write only the universe's ops (`Image.ProgramOps.AccOps`)
  ------------------------------------------------------------------------

  private
    more-just : ∀ {σ} (κ : Key σ) {g} → accFn₀ κ ≡ just g → ∀ j → AllF OI (accNamed j g) → All (AllF OI) (accMore j κ)
    more-just κ e j o = subst (λ m → All (AllF OI) (maybe′ (λ g → accNamed j g ∷ []) [] m)) (sym e) (o ∷ [])

    more-none : ∀ {σ} (κ : Key σ) → Data.Maybe.Base.is-just (accFn₀ κ) ≡ false → ∀ j → All (AllF OI) (accMore j κ)
    more-none κ e j = go (accFn₀ κ) e
      where
        go : ∀ m → Data.Maybe.Base.is-just m ≡ false → All (AllF OI) (maybe′ (λ g → accNamed j g ∷ []) [] m)
        go nothing q = []


  acc-ops : ∀ (a : AKey) → a ∈ allK U → Cov a → ∀ j → All (AllF OI) (accMore j (proj₂ a))
  acc-ops (σ , κ) p (inj₁ ne) j = more-none κ ne j
  acc-ops (σ , kfold {at = pa} ds′ _ alg) p (inj₂ (cov-f C)) j =
    more-just (kfold {at = pa} ds′ _ alg) (accO {pa = pa} C) j (walkO-ok C (bx-ops (algC (kin p)) (ok-inr (ok-pair ok-var ok-var)) (CovO.R C)) j)
    where
      algC : CIn (blockᴵ (kfold {at = pa} ds′ _ alg)) → _
      algC (_ , _ , _ , _ , _ , _ , _ , c) = c
  acc-ops (σ , kbfold {at = pa} ds′ _ p′ alg) p (inj₂ (cov-b C)) j =
    more-just (kbfold {at = pa} ds′ _ p′ alg) (accB {pa = pa} {p = p′} C) j (walkB-ok C (bx-ops (algC (kin p)) (ok-inr (ok-pair ok-var ok-var)) (CovO.R C)) j)
    where
      algC : CIn (blockᴵ (kbfold {at = pa} ds′ _ p′ alg)) → _
      algC (_ , _ , (_ , _ , _ , _ , c) , _) = c
  acc-ops (σ , kfold {at = pa} ds′ _ alg) p (inj₂ (cov-r {b = b} {E = E} C)) j =
    more-just (kfold {at = pa} ds′ _ alg) (accR {pa = pa} C) j (walkR-ok b (wsz E) j)
  acc-ops (σ , kbfold {at = pa} ds′ _ p′ alg) p (inj₂ (cov-rb {b = b} {E = E} C)) j =
    more-just (kbfold {at = pa} ds′ _ p′ alg) (accRB {pa = pa} {p = p′} C) j (walkRB-ok b (wsz E) j)
  acc-ops (σ , kfold {at = pa} ds′ _ alg) p (inj₂ (cov-t {E = E} C)) j =
    more-just (kfold {at = pa} ds′ _ alg) (accTO′ {pa = pa} C) j (walkTO-ok (wsz E) j)
  acc-ops (σ , kbfold {at = pa} ds′ _ p′ alg) p (inj₂ (cov-tb {E = E} C)) j =
    more-just (kbfold {at = pa} ds′ _ p′ alg) (accTB′ {pa = pa} {p = p′} C) j (walkTB-ok (wsz E) j)
