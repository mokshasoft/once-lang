-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.CoverFacts — plan 0.159 arm 3 (foldl) B: ★ A COVERED LIST WALK'S FACTS, DECIDED, over
-- the universe alone (no machine parameter: one type for every proof that reads them — the site's call
-- `Arm.Walk.Cover`, the ops `Arm.Walk.Ops`, the report `Passes.Decided`).
--
-- A key is covered (`CovK`) where its fold is a list's into an `Int` function, owned or lent, and the walk's facts hold
-- (or, plan 0.159 arm 4, into an `Int`-list function, its step the push: `Arm.Walk.CoverRev.CovR`, `cov-r`/`cov-rb`)
-- (`CovO`): the reader's (`Arm.Walk.Read.ListRead`), the cell two words, the step compiled (`svCE`) at the walk's
-- names (`Code`), plain (`Expr.PL.plainE`), reading the head's field at most. Then the key's entry is the walk at
-- that step (`accO`, `accB`). `covK?` decides it per key (sound: each fact computed with its equation), `cov?`/`allM`
-- over the keys (a key with no entry is covered).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; upTo; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.DecPropositional
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; is-just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
import Data.Bool.Properties
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)

module Once.LinCore.VCode.Arm.Walk.CoverFacts (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Bt; Fn; many; lentOn; shapeF; _⊗t_; Kone; _⊕f_; Kb; _⊗f_; Idf)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (accum; word)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw using (Key; kfold; kbfold)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; AKey)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vmov)
open import Once.LinCore.Lower fmt bw using (nameA)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.VCode.Arm.Walk.Read fmt using (ListRead; module ListRead; listRead?; accum-read; bind-eq)
import Once.LinCore.VCode.Arm.Recursion.Expr
open import Once.LinCore.VCode.Arm.Walk.CoverRev fmt bw using (pushRead?)
import Once.LinCore.VCode.Arm.Walk.CoverRev
open import Once.LinCore.VCode.Arm.Walk.CoverTree fmt bw using (TREE; pushReadT?)
import Once.LinCore.VCode.Arm.Walk.CoverTree

module CF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Lowering U ncty using (accFn₀; module AccWalkCode; svCE; readsF; sinkS; accOf)
  open Once.LinCore.VCode.Arm.Recursion.Expr.PL fmt ans bw {FS} ldConst using (plainE)
  open Once.LinCore.VCode.Arm.Walk.CoverRev.CR fmt bw U ncty using (CovR)

  -- the names' arithmetic: each `x + k`
  lift : ∀ a x b → a + (x + b) ≡ x + (a + b)
  lift a x b = trans (sym (Data.Nat.Properties.+-assoc a x b))
                     (trans (cong (_+ b) (Data.Nat.Properties.+-comm a x)) (Data.Nat.Properties.+-assoc x a b))

  dist : ∀ x {a b i j} → a ≡ x + i → b ≡ x + j → ¬ i ≡ j → ¬ a ≡ b
  dist x pa pb ne q = ne (Data.Nat.Properties.+-cancelˡ-≡ x _ _ (trans (sym pa) (trans q pb)))

  less : ∀ x {a b i j} → a ≡ x + i → b ≡ x + j → i < j → a < b
  less x pa pb lt = subst (_< _) (sym pa) (subst (_ <_) (sym pb) (Data.Nat.Properties.+-monoʳ-< x lt))

  x0 : ∀ x → x ≡ x + 0
  x0 x = sym (Data.Nat.Properties.+-identityʳ x)

  private
    j≢n : ∀ {A : Set} {a : A} → nothing ≡ just a → ∀ {B : Set} → B
    j≢n ()

  -- a list's cell width, as the code reads it
  wCL : Base → ℕ
  wCL b₁ = cellW (muLay (LIST b₁)) (wsz (LF∙ (LIST b₁) (μt (LIST b₁))))

  -- ★ THE WALK'S NAMES at the node's `xN` and the step `bx` (`own`: the owned walk's code, else the lent's)
  module Code {b₁ b : Base} (own : Bool) (xN : ℕ) (bx : SV) where
    module AW = AccWalkCode own xN (wCL b₁) 2 (Bt b) (accum nothing 1 (word bx))
    c : ℕ
    c = 3 + AW.acc
    ls : List ℕ
    ls = filterᵇ (λ i → not (AW.has (2 ∷ []) i)) (readsF bx [])
    psA : List ℕ
    psA = upTo xN ++ xN ∷ []

    -- (the names, as `xN + k`)
    pfb : AW.flds + 0 ≡ xN + 3
    pfb = lift 3 xN 0
    pac : AW.acc ≡ xN + 5
    pac = lift 3 xN 2
    pf : suc AW.acc ≡ xN + 6
    pf = lift 4 xN 2
    pl′ : 2 + AW.acc ≡ xN + 7
    pl′ = lift 5 xN 2
    pc : c ≡ xN + 8
    pc = lift 6 xN 2

    en0 : AW.envW 0 ≡ just (AW.flds + 0)
    en0 = refl
    en2 : AW.envW 2 ≡ just AW.acc
    en2 = refl
    -- (`Expr.EX.BelowE AW.envW c`)
    bel : ∀ {k x} → AW.envW k ≡ just x → x < c
    bel {0} refl = less xN (lift 3 xN 0) pc (s≤s (s≤s (s≤s (s≤s z≤n))))
    bel {1} refl = less xN (lift 3 xN 1) pc (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
    bel {2} refl = less xN (lift 3 xN 2) pc (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
    bel {suc (suc (suc k))} q = j≢n q

  -- ★ the code's facts of a list walk, at the reader's step
  record CovO {Γ′} (ds′ : Defs Γ′) {b₁ b E X g} (own : Bool) (alg : Tm Γ′ E X (Fn many g (Bt b) (Bt b))) (xN : ℕ) : Set where
    field
      R    : ListRead ds′ alg
    open Code {b₁} {b} own xN (ListRead.bx R)
    field
      w2   : wCL b₁ ≡ 2
      is   : List (VIns ℕ)
      v c′ : ℕ
      eqC  : svCE (ListRead.bx R) AW.envW c ≡ just (is , v ∷ [] , c′)
      pl   : plainE (ListRead.bx R) ≡ true
      ls0  : ∀ {j} → j ∈ ls → j ≡ 0
      in0  : 0 ∈ readsF (ListRead.bx R) [] → 0 ∈ ls

    -- the step's code, as the lowering writes it
    stepCode : List (VIns ℕ)
    stepCode = sinkS (AW.loads [] (readsF (ListRead.bx R) [])) is ++ vmov AW.acc v ∷ []

    step-eq : AW.step (word (ListRead.bx R)) c ≡ just (stepCode , c′)
    step-eq = bind-eq eqC

    -- the walk's function, owned and lent
    walkO walkB : VFun ℕ
    walkO = AW.listOwn (nameA 0) psA (stepCode , c′)
    walkB = AW.listLent (nameA 0) (xN ∷ upTo xN) (stepCode , c′)


  -- ★ the key's entry is the walk at the reader's step
  accO : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E g} {pa : SrcPath}
           {alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b))} (C : CovO ds′ {b₁} true alg (wsz E))
       → accFn₀ (kfold {at = pa} ds′ (LIST b₁) alg) ≡ just (CovO.walkO C)
  accO {b₁ = b₁} {b} {E} {g} C =
    trans (cong (accOf (nameA 0) true (wsz E) K.psA (LIST b₁) (Fn many g (Bt b) (Bt b))) (accum-read {b₁ = b₁} (CovO.R C)))
      (trans (cong (λ t → if t then K.AW.fn (nameA 0) K.psA else nothing) (cong (2 ≡ᵇ_) (CovO.w2 C)))
             (cong (λ m → m >>= λ q′ → just (K.AW.listOwn (nameA 0) K.psA q′)) (CovO.step-eq C)))
    where module K = Code {b₁} {b} true (wsz E) (ListRead.bx (CovO.R C))

  accB : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E g} {pa : SrcPath} {p : lentOn ≡ true}
           {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (shapeF (LIST b₁)) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b))}
           (C : CovO ds′ {b₁} false alg (wsz E))
       → accFn₀ (kbfold {at = pa} ds′ (LIST b₁) p alg) ≡ just (CovO.walkB C)
  accB {b₁ = b₁} {b} {E} {g} C =
    trans (cong (accOf (nameA 0) false (wsz E) (wsz E ∷ upTo (wsz E)) (LIST b₁) (Fn many g (Bt b) (Bt b))) (accum-read {b₁ = b₁} (CovO.R C)))
      (trans (cong (λ t → if t then K.AW.fn (nameA 0) (wsz E ∷ upTo (wsz E)) else nothing) (cong (2 ≡ᵇ_) (CovO.w2 C)))
             (cong (λ m → m >>= λ q′ → just (K.AW.listLent (nameA 0) (wsz E ∷ upTo (wsz E)) q′)) (CovO.step-eq C)))
    where module K = Code {b₁} {b} false (wsz E) (ListRead.bx (CovO.R C))

  -- ★ a covered key: a list's fold into an `Int` function, owned or lent, its walk's facts holding
  data CovK : ∀ {σ} → Key σ → Set where
    cov-f : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ E g} {pa : SrcPath}
              {alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (Bt int) (Bt int))) (Fn many g (Bt int) (Bt int))}
          → CovO ds′ {b₁} true alg (wsz E) → CovK (kfold {at = pa} ds′ (LIST b₁) alg)
    cov-b : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ E g} {pa : SrcPath} {p : lentOn ≡ true}
              {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (shapeF (LIST b₁)) (Fn many g (Bt int) (Bt int))) (Fn many g (Bt int) (Bt int))}
          → CovO ds′ {b₁} false alg (wsz E) → CovK (kbfold {at = pa} ds′ (LIST b₁) p alg)
    -- (plan 0.159 arm 4, rev) a list's owned fold into a list function, its step the push
    cov-r : ∀ {Γ′} {ds′ : Defs Γ′} {b E g} {pa : SrcPath}
              {alg : Tm Γ′ E (LF∙ (LIST b) (Fn many g (μt (LIST b)) (μt (LIST b)))) (Fn many g (μt (LIST b)) (μt (LIST b)))}
          → CovR ds′ alg → CovK (kfold {at = pa} ds′ (LIST b) alg)
    cov-rb : ∀ {Γ′} {ds′ : Defs Γ′} {b E g} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (shapeF (LIST b)) (Fn many g (μt (LIST b)) (μt (LIST b)))) (Fn many g (μt (LIST b)) (μt (LIST b)))}
           → CovR ds′ alg → CovK (kbfold {at = pa} ds′ (LIST b) p alg)
    -- (plan 0.159, flatten) a tree's owned fold into an `Int`-list function, its node the push, each node freed
    cov-t : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath}
              {alg : Tm Γ′ E (LF∙ (TREE int) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
          → Once.LinCore.VCode.Arm.Walk.CoverTree.CT.CovT fmt bw U ncty ds′ alg → CovK (kfold {at = pa} ds′ (TREE int) alg)
    -- (plan 0.159, flatten) a tree's lent fold into an `Int`-list function, its node the push (`CoverTree.CT.CovT`)
    cov-tb : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (TREE int) (μt (TREE int)) ⊗t E) (LF∙ (shapeF (TREE int)) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
           → Once.LinCore.VCode.Arm.Walk.CoverTree.CT.CovT fmt bw U ncty ds′ alg → CovK (kbfold {at = pa} ds′ (TREE int) p alg)

  -- ★ a key is covered: it has no entry, or it is a covered walk
  Cov : AKey → Set
  Cov (σ , κ) = (is-just (accFn₀ κ) ≡ false) ⊎ CovK κ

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

  covO? : ∀ {Γ′} (ds′ : Defs Γ′) {b₁ b E X g} (own : Bool) (alg : Tm Γ′ E X (Fn many g (Bt b) (Bt b))) (xN : ℕ)
        → Maybe (CovO ds′ {b₁} own alg xN)
  covO? ds′ {b₁} {b} own alg xN =
    listRead? ds′ alg >>= λ R → let open Code {b₁} {b} own xN (ListRead.bx R) in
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
  covK? (kfold ds′ (Kone ⊕f (Kb int ⊗f Idf)) {E} {Fn many g (μt (Kone ⊕f (Kb int ⊗f Idf))) (μt (Kone ⊕f (Kb int ⊗f Idf)))} alg) =
    pushRead? ds′ alg >>= λ R → just (cov-r (record { R = R }))
  covK? (kbfold ds′ (Kone ⊕f (Kb int ⊗f Idf)) {E} {Fn many g (μt (Kone ⊕f (Kb int ⊗f Idf))) (μt (Kone ⊕f (Kb int ⊗f Idf)))} p alg) =
    pushRead? ds′ alg >>= λ R → just (cov-rb (record { R = R }))
  covK? (kfold ds′ (Kone ⊕f (Idf ⊗f (Kb int ⊗f Idf))) {E} {Fn many g (μt (Kone ⊕f (Kb int ⊗f Idf))) (μt (Kone ⊕f (Kb int ⊗f Idf)))} alg) =
    pushReadT? ds′ alg >>= λ R → just (cov-t (record { R = R }))
  covK? (kbfold ds′ (Kone ⊕f (Idf ⊗f (Kb int ⊗f Idf))) {E} {Fn many g (μt (Kone ⊕f (Kb int ⊗f Idf))) (μt (Kone ⊕f (Kb int ⊗f Idf)))} p alg) =
    pushReadT? ds′ alg >>= λ R → just (cov-tb (record { R = R }))
  {-# CATCHALL #-}
  covK? κ = nothing

  cov? : ∀ a → Maybe (Cov a)
  cov? (σ , κ) = by (Data.Bool.Properties._≟_ (is-just (accFn₀ κ)) false)
    where
      by : Dec (is-just (accFn₀ κ) ≡ false) → Maybe (Cov (σ , κ))
      by (yes ne) = just (inj₁ ne)
      by (no _)   = covK? κ >>= λ c → just (inj₂ c)

  allM : ∀ {A : Set} {P : A → Set} → (∀ a → Maybe (P a)) → ∀ xs → Maybe (All P xs)
  allM d []       = just Data.List.Relation.Unary.All.[]
  allM d (x ∷ xs) = d x >>= λ p → allM d xs >>= λ ps → just (p Data.List.Relation.Unary.All.∷ ps)
