-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.Cover — plan 0.159 arm 3 (foldl) B: ★★ WHAT AN ACCUMULATOR SITE OWES, PROVED WHERE THE
-- KEY IS A COVERED LIST WALK (`Sim.Base.AccSite.SiteOwed`). A key is covered (`CovK`) where its fold is a list's into an
-- `Int` function, owned or lent, and the walk's facts hold: the reader's (`Arm.Walk.Read.ListRead`) and the code's
-- (`CovO`: the cell two words, the step compiled, plain, the head's field at most read). `covK?` decides it per key
-- (sound: each fact computed, with its equation); `siteOwed`/`siteOwedB` build what the site owes from it: the core's
-- run (`Arm.Walk.FnRun.orunF`), the machine's call (`Sim.Step.WalkSite.walk-call`, over `walkFnRun`), no cell answered.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.DecPropositional
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; is-just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.Walk.Cover (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Fn; many; owns; borrows; lentOn; shapeF; _⊗t_; Kone; _⊕f_; Kb; _⊗f_; Idf)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw using (Key; kfold; kbfold; bsig)
open import Once.LinCore.Image.Universe fmt bw using (AKey; allK; univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; module Machine)
open import Once.LinCore.Lower fmt bw using (nameA; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.Read fmt using (ListRead; module ListRead; listRead?)
import Once.LinCore.VCode.Arm.Walk.FnRun
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.WalkSite
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.Base.AccSite

module CV {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (accFn₀; accNamed; svCE; readsF)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Walk.FnRun.FN fmt ans bw {FS} ds f ldConst fr wordOf Pv using (wCL; module Code; orunF; orunB; module Owned; module Lent)
  open Once.LinCore.VCode.Sim.Step.WalkSite.WS fmt ans bw {FS} ds f ldConst fr wordOf Pv using (walk-call; walk-callB)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (ow-int)
  open Once.LinCore.VCode.Sim.Base.AccSite.SA fmt ans bw {FS} ds f ldConst fr wordOf Pv using (SiteOwed)

  -- ★ the code's facts of a list walk (`own`: the owned walk's code, else the lent's), at the reader's step
  record CovO {Γ′} (ds′ : Defs Γ′) {b₁ E X g} (own : Bool) (alg : Tm Γ′ E X (Fn many g (Bt int) (Bt int))) (xN : ℕ) : Set where
    field
      R    : ListRead ds′ alg
    open Code {b₁} {int} own xN (ListRead.bx R)
    field
      w2   : wCL b₁ ≡ 2
      is   : List (VIns ℕ)
      v c′ : ℕ
      eqC  : svCE (ListRead.bx R) AW.envW c ≡ just (is , v ∷ [] , c′)
      pl   : plainE (ListRead.bx R) ≡ true
      ls0  : ∀ {j} → j ∈ ls → j ≡ 0
      in0  : 0 ∈ readsF (ListRead.bx R) [] → 0 ∈ ls

  -- ★ a covered key: a list's fold into an `Int` function, owned or lent, its walk's facts holding
  data CovK : ∀ {σ} → Key σ → Set where
    cov-f : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ E g} {pa : SrcPath}
              {alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (Bt int) (Bt int))) (Fn many g (Bt int) (Bt int))}
          → CovO ds′ {b₁} true alg (wsz E) → CovK (kfold {at = pa} ds′ (LIST b₁) alg)
    cov-b : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ E g} {pa : SrcPath} {p : lentOn ≡ true}
              {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (shapeF (LIST b₁)) (Fn many g (Bt int) (Bt int))) (Fn many g (Bt int) (Bt int))}
          → CovO ds′ {b₁} false alg (wsz E) → CovK (kbfold {at = pa} ds′ (LIST b₁) p alg)

  ------------------------------------------------------------------------
  -- deciding it
  ------------------------------------------------------------------------

  private
    dm : ∀ {A : Set} → Dec A → Maybe A
    dm (yes a) = just a
    dm (no _)  = nothing

    one3 : ∀ (m : Maybe (List (VIns ℕ) × List ℕ × ℕ))
         → Maybe (Σ (List (VIns ℕ)) λ is → Σ ℕ λ v → Σ ℕ λ c′ → m ≡ just (is , v ∷ [] , c′))
    one3 (just (is , v ∷ [] , c′)) = just (is , v , c′ , refl)
    {-# CATCHALL #-}
    one3 m                         = nothing

    _∈?_ = Data.List.Membership.DecPropositional._∈?_ Data.Nat._≟_

    imp? : ∀ {A B : Set} → Dec A → Dec B → Maybe (A → B)
    imp? (no ¬a) _       = just λ a → ⊥-elim (¬a a)
    imp? (yes a) (yes b) = just λ _ → b
    imp? (yes a) (no _)  = nothing

  covO? : ∀ {Γ′} (ds′ : Defs Γ′) {b₁ E X g} (own : Bool) (alg : Tm Γ′ E X (Fn many g (Bt int) (Bt int))) (xN : ℕ)
        → Maybe (CovO ds′ {b₁} own alg xN)
  covO? ds′ {b₁} own alg xN =
    listRead? ds′ alg >>= λ R → let open Code {b₁} {int} own xN (ListRead.bx R) in
    dm (Data.Nat._≟_ (wCL b₁) 2) >>= λ w2 →
    one3 (svCE (ListRead.bx R) AW.envW c) >>= λ E3 →
    dm (Data.Bool.Properties._≟_ (plainE (ListRead.bx R)) true) >>= λ pl →
    dm (Data.List.Relation.Unary.All.all? (λ j → Data.Nat._≟_ j 0) ls) >>= λ L0 →
    imp? (0 ∈? readsF (ListRead.bx R) []) (0 ∈? ls) >>= λ i0 →
    just (record { R = R ; w2 = w2 ; is = proj₁ E3 ; v = proj₁ (proj₂ E3) ; c′ = proj₁ (proj₂ (proj₂ E3))
                 ; eqC = proj₂ (proj₂ (proj₂ E3)) ; pl = pl ; ls0 = Data.List.Relation.Unary.All.lookup L0 ; in0 = i0 })

  covK? : ∀ {σ} (κ : Key σ) → Maybe (CovK κ)
  covK? (kfold ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) {E} {Fn many g (Bt int) (Bt int)} alg) =
    covO? ds′ true alg (wsz E) >>= λ c → just (cov-f c)
  covK? (kbfold ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) {E} {Fn many g (Bt int) (Bt int)} p alg) =
    covO? ds′ false alg (wsz E) >>= λ c → just (cov-b c)
  {-# CATCHALL #-}
  covK? κ = nothing

  -- ★ a key is covered: it has no entry, or it is a covered walk
  Cov : AKey → Set
  Cov (σ , κ) = (is-just (accFn₀ κ) ≡ false) ⊎ CovK κ

  cov? : ∀ a → Maybe (Cov a)
  cov? (σ , κ) = by (Data.Bool.Properties._≟_ (is-just (accFn₀ κ)) false)
    where
      by : Dec (is-just (accFn₀ κ) ≡ false) → Maybe (Cov (σ , κ))
      by (yes ne) = just (inj₁ ne)
      by (no _)   = covK? κ >>= λ c → just (inj₂ c)

  allM : ∀ {A : Set} {P : A → Set} → (∀ a → Maybe (P a)) → ∀ xs → Maybe (All P xs)
  allM d []       = just Data.List.Relation.Unary.All.[]
  allM d (x ∷ xs) = d x >>= λ p → allM d xs >>= λ ps → just (p Data.List.Relation.Unary.All.∷ ps)

  ------------------------------------------------------------------------
  -- ★★ what a covered key owes, proved
  ------------------------------------------------------------------------

  module Owe (lok : LitOK) (oV : OpC)
             (fPa : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                  → findFn Pv (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)) where
    open Owned lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) fPa using (walkFnRun)
    open Lent lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) fPa using (walkFnRunB)

    siteOwed : ∀ {Γ′} {ds′ : Defs Γ′} {F E g B R} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F (Fn many g B R)) (Fn many g B R)}
             → (bsig (just E) (μt F) (Fn many g B R) , kfold {at = pa} ds′ F alg) ∈ allK U
             → is-just (accFn₀ (kfold {at = pa} ds′ F alg)) ≡ true
             → CovK (kfold {at = pa} ds′ F alg) → SiteOwed ds′ pa owns alg
    siteOwed {alg = alg} p ej (cov-f C) = record
      { o-c0   = λ { (mbase x) i → refl }
      ; o-run  = orunF R
      ; o-call = λ V inv inj _ → walk-call ow-int (orunF R) (λ p′ → walkFnRun p′ R w2 eqC pl ls0 in0) ej V inv inj }
      where open CovO C

    siteOwedB : ∀ {Γ′} {ds′ : Defs Γ′} {F E g B R} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) (Fn many g B R)) (Fn many g B R)}
              → (bsig (just (μt F ⊗t E)) One (Fn many g B R) , kbfold {at = pa} ds′ F p alg) ∈ allK U
              → is-just (accFn₀ (kbfold {at = pa} ds′ F p alg)) ≡ true
              → CovK (kbfold {at = pa} ds′ F p alg) → SiteOwed ds′ pa (borrows p) alg
    siteOwedB {alg = alg} q ej (cov-b C) = record
      { o-c0   = λ { (mbase x) i → refl }
      ; o-run  = orunB R
      ; o-call = λ V inv inj _ → walk-callB ow-int (orunB R) (λ q′ → walkFnRunB q′ R w2 eqC pl ls0 in0) ej V inv inj }
      where open CovO C
