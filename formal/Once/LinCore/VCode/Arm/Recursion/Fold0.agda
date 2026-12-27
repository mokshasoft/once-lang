-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Fold0 — plan 0.159 arm 2 B (R4c): ★ D822'S NIL FOLD KEEPS THE VALUE
-- (`TreeRecCode.fold0`): an integer add with a literal 0 operand is the other operand, a multiply with one is the
-- literal 0. The multiply's fold is exact (0 · x = 0); the add's needs the other operand a word (`Range.InR`), which
-- `RngD` gives (at each op, its operands' values words where they are integers).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Nat.Properties
import Data.Maybe.Base
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; T; ret)
open import Once.LinCore.Core.FlatTypes using (Base; int; float; Lit)
open import Once.SigOp.Info using (SigOpSem; mk-info')
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Fold0 (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; sdom; scod; ⌜_⌝; toF; LTy; Bt; _⊗t_)
open import Once.Spec.Type using (b-Int; b-*; b-+; b-Unit)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mbase; mvF)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; Asg; m-unit; m-pair; m-inl; m-inr; m-var; m-hidden; m-app; m-lit; m-op;
  m-lam1; m-lamω; m-lamωᶜ; m-ct; m-in; m-condˡ; m-condʳ)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.CoreOpt.IsMul fmt using (IsMul; mul-01; mul-10; isMul-inv)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAddSem; isMulSem)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Range fmt ans using (InR; zero-inR; module W; IsBin; binView; binS; binW; binW-range; bin-ret; IsCmp; is-cmp; cmpView; cmpS; rngS)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (fromℤ-normed)

------------------------------------------------------------------------
-- 1. The words a value's integers are
------------------------------------------------------------------------

RV : (A : LTy) → MV A → Set
RV (Bt int) (mbase u) = InR u
RV (A ⊗t B) (mpair a b) = RV A a × RV B b
{-# CATCHALL #-}
RV A v = ⊤

private
  ret-inj : ∀ {X : Set} {a b : X} → ret a ≡ ret b → a ≡ b
  ret-inj refl = refl

-- an expression of symbols, literals, pairs and binary word ops, a comparison of such (plan 0.159 height B H6: a
-- truth, no integer of its own), a test's either side (the side taken: its range)
rngE : SV → Bool
rngE (sv-var _)    = true
rngE (sv-lit _)    = true
rngE sv-unit       = true
rngE (sv-pair a b) = rngE a ∧ rngE b
rngE (sv-op s a)   = rngS s ∧ rngE a
rngE (sv-cond _ a b) = rngE a ∧ rngE b
{-# CATCHALL #-}
rngE e             = false

-- (H6) ★ a WORD expression: symbols, literals, pairs and binary word ops alone (what a cut may hold: a word's entry)
wordE : SV → Bool
wordE (sv-var _)    = true
wordE (sv-lit _)    = true
wordE sv-unit       = true
wordE (sv-pair a b) = wordE a ∧ wordE b
wordE (sv-op s a)   = binS s ∧ wordE a
{-# CATCHALL #-}
wordE e             = false

∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧₁ true _ = refl
∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
∧₂ true q = q

private
  ∧-in : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-in refl q = q

  ∨-l : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  ∨-l b refl = refl

-- a word expression's integers are words
wordE-rng : ∀ e → wordE e ≡ true → rngE e ≡ true
wordE-rng (sv-var _) _ = refl
wordE-rng (sv-lit _) _ = refl
wordE-rng sv-unit _ = refl
wordE-rng (sv-pair a b) q = ∧-in (wordE-rng a (∧₁ (wordE a) q)) (wordE-rng b (∧₂ (wordE a) q))
wordE-rng (sv-op s a) q = ∧-in (∨-l (cmpS s) (∧₁ (binS s) q)) (wordE-rng a (∧₂ (binS s) q))

module F0 (σ : Asg) where

  -- the symbols' integers words
  RS : Set
  RS = ∀ {j A} {v : MV A} → Asg.at σ j A v → RV A v

  -- at each op of the derivation, its operands' integers words
  RngD : ∀ {e A v} → Mt σ e A v → Set
  RngD (m-pair a b) = RngD a × RngD b
  RngD (m-op {s = s} {x = x} eB ma eo ew) = RV ⌜ sdom s ⌝ x × RngD ma
  {-# CATCHALL #-}
  RngD d = ⊤

  ------------------------------------------------------------------------
  -- 2. The four folds
  ------------------------------------------------------------------------

  -- an add with a zero first: the second
  addL : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsAdd e → ∀ {b x y B′} {w : MV B′}
       → Mt σ (sv-pair (sv-lit {int} (+ 0)) b) ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x → RV ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x
       → opF (sig (mk-info' n e bA cB)) (toF (sdom (sig (mk-info' n e bA cB))) (er x)) ≡ ret y
       → (eB : ⌜ scod (sig (mk-info' n e bA cB)) ⌝ ≡ B′) → er w ≡ er (subst MV eB (mvF (scod (sig (mk-info' n e bA cB))) y)) → Mt σ b B′ w
  addL n e (b-* b-Int b-Int) {b-Int} add-01 {w = mbase u′} (m-pair {y = mbase u} m-lit mb) (_ , ru) eo refl ew =
    subst (λ t → Mt σ _ (Bt int) (mbase t)) (trans (sym ru) (trans (sym (cong (λ z → W.norm (z + u)) zero-inR)) (trans (ret-inj eo) (sym ew)))) mb
  addL n e (b-* b-Int b-Int) {b-Int} add-10 {w = mbase u′} (m-pair {y = mbase u} m-lit mb) (_ , ru) eo refl ew =
    subst (λ t → Mt σ _ (Bt int) (mbase t))
      (trans (sym ru) (trans (sym (trans (cong (λ z → W.norm (u + z)) zero-inR) (cong W.norm (Data.Nat.Properties.+-identityʳ u))))
             (trans (ret-inj eo) (sym ew)))) mb

  -- an add with a zero second: the first
  addR : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsAdd e → ∀ {a x y B′} {w : MV B′}
       → Mt σ (sv-pair a (sv-lit {int} (+ 0))) ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x → RV ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x
       → opF (sig (mk-info' n e bA cB)) (toF (sdom (sig (mk-info' n e bA cB))) (er x)) ≡ ret y
       → (eB : ⌜ scod (sig (mk-info' n e bA cB)) ⌝ ≡ B′) → er w ≡ er (subst MV eB (mvF (scod (sig (mk-info' n e bA cB))) y)) → Mt σ a B′ w
  addR n e (b-* b-Int b-Int) {b-Int} add-01 {w = mbase u′} (m-pair {x = mbase u} ma m-lit) (ru , _) eo refl ew =
    subst (λ t → Mt σ _ (Bt int) (mbase t))
      (trans (sym ru) (trans (sym (trans (cong (λ z → W.norm (u + z)) zero-inR) (cong W.norm (Data.Nat.Properties.+-identityʳ u))))
             (trans (ret-inj eo) (sym ew)))) ma
  addR n e (b-* b-Int b-Int) {b-Int} add-10 {w = mbase u′} (m-pair {x = mbase u} ma m-lit) (ru , _) eo refl ew =
    subst (λ t → Mt σ _ (Bt int) (mbase t)) (trans (sym ru) (trans (sym (cong (λ z → W.norm (z + u)) zero-inR)) (trans (ret-inj eo) (sym ew)))) ma

  -- a multiply with a zero first: the literal 0
  mulL : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsMul e → ∀ {b x y B′} {w : MV B′}
       → Mt σ (sv-pair (sv-lit {int} (+ 0)) b) ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x
       → opF (sig (mk-info' n e bA cB)) (toF (sdom (sig (mk-info' n e bA cB))) (er x)) ≡ ret y
       → (eB : ⌜ scod (sig (mk-info' n e bA cB)) ⌝ ≡ B′) → er w ≡ er (subst MV eB (mvF (scod (sig (mk-info' n e bA cB))) y)) → Mt σ (sv-lit {int} (+ 0)) B′ w
  mulL n e (b-* b-Int b-Int) {b-Int} mul-01 {w = mbase u′} (m-pair {y = mbase u} m-lit mb) eo refl ew =
    subst (λ t → Mt σ (sv-lit {int} (+ 0)) (Bt int) (mbase t)) (sym (trans ew (trans (sym (ret-inj eo)) (cong (λ z → W.norm (z * u)) zero-inR)))) m-lit
  mulL n e (b-* b-Int b-Int) {b-Int} mul-10 {w = mbase u′} (m-pair {y = mbase u} m-lit mb) eo refl ew =
    subst (λ t → Mt σ (sv-lit {int} (+ 0)) (Bt int) (mbase t))
      (sym (trans ew (trans (sym (ret-inj eo)) (trans (cong (λ z → W.norm (u * z)) zero-inR) (cong W.norm (Data.Nat.Properties.*-zeroʳ u)))))) m-lit

  -- a multiply with a zero second: the literal 0
  mulR : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsMul e → ∀ {a x y B′} {w : MV B′}
       → Mt σ (sv-pair a (sv-lit {int} (+ 0))) ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x
       → opF (sig (mk-info' n e bA cB)) (toF (sdom (sig (mk-info' n e bA cB))) (er x)) ≡ ret y
       → (eB : ⌜ scod (sig (mk-info' n e bA cB)) ⌝ ≡ B′) → er w ≡ er (subst MV eB (mvF (scod (sig (mk-info' n e bA cB))) y)) → Mt σ (sv-lit {int} (+ 0)) B′ w
  mulR n e (b-* b-Int b-Int) {b-Int} mul-01 {w = mbase u′} (m-pair {x = mbase u} ma m-lit) eo refl ew =
    subst (λ t → Mt σ (sv-lit {int} (+ 0)) (Bt int) (mbase t))
      (sym (trans ew (trans (sym (ret-inj eo)) (trans (cong (λ z → W.norm (u * z)) zero-inR) (cong W.norm (Data.Nat.Properties.*-zeroʳ u)))))) m-lit
  mulR n e (b-* b-Int b-Int) {b-Int} mul-10 {w = mbase u′} (m-pair {x = mbase u} ma m-lit) eo refl ew =
    subst (λ t → Mt σ (sv-lit {int} (+ 0)) (Bt int) (mbase t)) (sym (trans ew (trans (sym (ret-inj eo)) (cong (λ z → W.norm (z * u)) zero-inR)))) m-lit

  ------------------------------------------------------------------------
  -- 2½. Every integer a word: the symbols', the literals', the binary word ops' answers
  ------------------------------------------------------------------------

  -- a binary word op's answer is a word when its operands are
  op-range : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsBin e → ∀ {x y B′} {w : MV B′}
           → RV ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x
           → opF (sig (mk-info' n e bA cB)) (toF (sdom (sig (mk-info' n e bA cB))) (er x)) ≡ ret y
           → (eB : ⌜ scod (sig (mk-info' n e bA cB)) ⌝ ≡ B′) → er w ≡ er (subst MV eB (mvF (scod (sig (mk-info' n e bA cB))) y)) → RV B′ w
  op-range n e (b-* b-Int b-Int) {b-Int} ib {x = mpair (mbase a) (mbase b)} {w = mbase u′} (ra , rb) eo refl ew =
    subst InR (sym (trans ew (sym (ret-inj (trans (sym (bin-ret n e ib a b)) eo))))) (binW-range ib a b ra rb)

  -- (H6) a comparison's answer: a truth, no integer of its own
  cmp-rv : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsCmp e → ∀ {B′} (w : MV B′) (eB : ⌜ scod (sig (mk-info' n e bA cB)) ⌝ ≡ B′) → RV B′ w
  cmp-rv n _ bA {b-+ b-Unit b-Unit} (is-cmp o) w refl = tt

  -- ★ every integer of such an expression's derivation a word
  rng-of : ∀ {e A v} (d : Mt σ e A v) → RS → rngE e ≡ true → RV A v × RngD d
  rng-of (m-var sv) rs _ = rs sv , tt
  rng-of (m-lit {int} {z}) rs _ = fromℤ-normed z , tt
  rng-of (m-lit {float}) rs _ = tt , tt
  rng-of m-unit rs _ = tt , tt
  rng-of (m-pair {a = a} da db) rs q =
    let (ra , ga) = rng-of da rs (∧₁ (rngE a) q) ; (rb , gb) = rng-of db rs (∧₂ (rngE a) q) in (ra , rb) , (ga , gb)
  rng-of {A = A} {v} (m-op {s = sig (mk-info' n e bA cB)} {sx = sx} {x = x} eB ma eo ew) rs q = by (binView e) refl
    where
      by : ∀ m → binView e ≡ m → RV A v × (RV ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x × RngD ma)
      qx = ∧₂ (rngS (sig (mk-info' n e bA cB))) q
      by (just ib) _ = let (rx , gx) = rng-of ma rs qx in op-range n e bA ib rx eo eB ew , (rx , gx)
      by nothing eq = byC (cmpView e) refl
        where
          byC : ∀ m → cmpView e ≡ m → RV A v × (RV ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x × RngD ma)
          byC (just ic) _ = let (rx , gx) = rng-of ma rs qx in cmp-rv n e bA ic v eB , (rx , gx)
          byC nothing eqc = absurd (trans (sym (Relation.Binary.PropositionalEquality.Core.cong₂ (λ m m′ → Data.Maybe.Base.is-just m ∨ Data.Maybe.Base.is-just m′) eq eqc))
                                         (∧₁ (rngS (sig (mk-info' n e bA cB))) q))
            where absurd : false ≡ true → RV A v × (RV ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x × RngD ma)
                  absurd ()
  rng-of (m-inl _) rs ()
  rng-of (m-inr _) rs ()
  rng-of m-hidden rs ()
  rng-of (m-app _ _ _) rs ()
  rng-of (m-lam1 _) rs ()
  rng-of (m-lamω _) rs ()
  rng-of (m-lamωᶜ _) rs ()
  rng-of (m-ct _) rs ()
  rng-of (m-in _) rs ()
  rng-of (m-condˡ {a = a} _ da) rs q = proj₁ (rng-of da rs (∧₁ (rngE a) q)) , tt
  rng-of (m-condʳ {a = a} _ db) rs q = proj₁ (rng-of db rs (∧₂ (rngE a) q)) , tt

  ------------------------------------------------------------------------
  -- 3. ★ The fold keeps the value
  ------------------------------------------------------------------------

  module Fold (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
              (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV) where
    open Lowering U ncty using (module TreeRecCode)
    module TR = TreeRecCode own xT wC w ks g nils nodes

    zero-inv : ∀ e → TR.zero? e ≡ true → e ≡ sv-lit {int} (+ 0)
    zero-inv (sv-lit {int} (+ 0)) q = refl
    zero-inv (sv-lit {int} (+ suc n)) ()
    zero-inv (sv-lit {int} -[1+ n ]) ()
    zero-inv (sv-lit {float} d) ()
    zero-inv sv-unit ()
    zero-inv (sv-pair _ _) ()
    zero-inv (sv-inl _) ()
    zero-inv (sv-inr _) ()
    zero-inv (sv-var _) ()
    zero-inv sv-hidden ()
    zero-inv (sv-op _ _) ()
    zero-inv (sv-lam1 _ _ _) ()
    zero-inv (sv-lamω _ _ _) ()
    zero-inv (sv-lamωᶜ _ _ _) ()
    zero-inv (sv-ct _) ()
    zero-inv (sv-in _) ()
    zero-inv (sv-cond _ _ _) ()
    zero-inv (sv-app _ _) ()

    -- an op over operands already folded
    op-mt : ∀ s {a′ x y B′} {w : MV B′} (eB : ⌜ scod s ⌝ ≡ B′) → Mt σ a′ ⌜ sdom s ⌝ x → RV ⌜ sdom s ⌝ x
          → opF s (toF (sdom s) (er x)) ≡ ret y → er w ≡ er (subst MV eB (mvF (scod s) y)) → Mt σ (TR.foldOp s a′) B′ w
    op-mt (sig (mk-info' n e bA cB)) {sv-pair a b} {x} {y} {B′} {w} eB mf rv eo ew =
      chain (isAddSem e) refl (TR.zero? a) refl (TR.zero? b) refl (isMulSem e) refl
      where
        s = sig (mk-info' n e bA cB)
        chain : ∀ ad → isAddSem e ≡ ad → ∀ za → TR.zero? a ≡ za → ∀ zb → TR.zero? b ≡ zb → ∀ ml → isMulSem e ≡ ml
              → Mt σ (if ad ∧ za then b else (if ad ∧ zb then a else (if ml ∧ (za ∨ zb) then sv-lit {int} (+ 0) else sv-op s (sv-pair a b)))) B′ w
        chain true  qa true  qz zb qb ml qm =
          addL n e bA (isAdd-inv e qa) (subst (λ t → Mt σ (sv-pair t b) ⌜ sdom s ⌝ x) (zero-inv a qz) mf) rv eo eB ew
        chain true  qa false qz true  qb ml qm =
          addR n e bA (isAdd-inv e qa) (subst (λ t → Mt σ (sv-pair a t) ⌜ sdom s ⌝ x) (zero-inv b qb) mf) rv eo eB ew
        chain true  qa false qz false qb true  qm = m-op eB mf eo ew
        chain true  qa false qz false qb false qm = m-op eB mf eo ew
        chain false qa true  qz zb qb true  qm =
          mulL n e bA (isMul-inv e qm) (subst (λ t → Mt σ (sv-pair t b) ⌜ sdom s ⌝ x) (zero-inv a qz) mf) eo eB ew
        chain false qa false qz true  qb true  qm =
          mulR n e bA (isMul-inv e qm) (subst (λ t → Mt σ (sv-pair a t) ⌜ sdom s ⌝ x) (zero-inv b qb) mf) eo eB ew
        chain false qa false qz false qb true  qm = m-op eB mf eo ew
        chain false qa true  qz zb    qb false qm = m-op eB mf eo ew
        chain false qa false qz true  qb false qm = m-op eB mf eo ew
        chain false qa false qz false qb false qm = m-op eB mf eo ew
    op-mt s {sv-unit} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-inl _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-inr _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-var _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-hidden} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-lit _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-op _ _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-lam1 _ _ _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-lamω _ _ _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-lamωᶜ _ _ _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-ct _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-in _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-cond _ _ _} eB mf rv eo ew = m-op eB mf eo ew
    op-mt s {sv-app _ _} eB mf rv eo ew = m-op eB mf eo ew

    -- ★★ the fold keeps the value
    fold-mt : ∀ {e A v} (d : Mt σ e A v) → RngD d → Mt σ (TR.fold0 e) A v
    fold-mt (m-pair a b) (ra , rb) = m-pair (fold-mt a ra) (fold-mt b rb)
    fold-mt (m-op {s = s} eB ma eo ew) (rx , rma) = op-mt s eB (fold-mt ma rma) rx eo ew
    fold-mt m-unit _ = m-unit
    fold-mt d@(m-inl _) _ = d
    fold-mt d@(m-inr _) _ = d
    fold-mt d@(m-var _) _ = d
    fold-mt m-hidden _ = m-hidden
    fold-mt m-lit _ = m-lit
    fold-mt d@(m-lam1 _) _ = d
    fold-mt d@(m-lamω _) _ = d
    fold-mt d@(m-lamωᶜ _) _ = d
    fold-mt d@(m-ct _) _ = d
    fold-mt d@(m-in _) _ = d
    fold-mt d@(m-condˡ _ _) _ = d
    fold-mt d@(m-condʳ _ _) _ = d
    fold-mt d@(m-app _ _ _) _ = d

    -- ★ child `k`'s answer replaced by nil's words: the value kept where those stand for the answer
    subK-mt : ∀ k {e A v} → Mt σ e A v
            → (∀ {j B} {u : MV B} → TR.ofK k j ≡ true → Asg.at σ j B u → Mt σ (TR.nilW (j ∸ (TR.a₀ + k * w))) B u)
            → Mt σ (TR.subK k e) A v
    subK-mt k {A = A} {v} (m-var {k = j} sv) h = by (TR.ofK k j) refl
      where
        by : ∀ b → TR.ofK k j ≡ b → Mt σ (if b then TR.nilW (j ∸ (TR.a₀ + k * w)) else sv-var j) A v
        by true  q = h q sv
        by false q = m-var sv
    subK-mt k (m-pair a b) h = m-pair (subK-mt k a h) (subK-mt k b h)
    subK-mt k (m-op eB ma eo ew) h = m-op eB (subK-mt k ma h) eo ew
    subK-mt k m-unit h = m-unit
    subK-mt k d@(m-inl _) h = d
    subK-mt k d@(m-inr _) h = d
    subK-mt k m-hidden h = m-hidden
    subK-mt k m-lit h = m-lit
    subK-mt k d@(m-lam1 _) h = d
    subK-mt k d@(m-lamω _) h = d
    subK-mt k d@(m-lamωᶜ _) h = d
    subK-mt k d@(m-ct _) h = d
    subK-mt k d@(m-in _) h = d
    subK-mt k d@(m-condˡ _ _) h = d
    subK-mt k d@(m-condʳ _ _) h = d
    subK-mt k d@(m-app _ _ _) h = d

    -- ★★ D822's nil path: an expression with child `k` null, its value kept (its integers words)
    nilOf-mt : ∀ k {e A v} → Mt σ e A v
             → (∀ {j B} {u : MV B} → TR.ofK k j ≡ true → Asg.at σ j B u → Mt σ (TR.nilW (j ∸ (TR.a₀ + k * w))) B u)
             → RS → rngE (TR.subK k e) ≡ true → Mt σ (TR.nilOf k e) A v
    nilOf-mt k d h rs re = fold-mt (subK-mt k d h) (proj₂ (rng-of (subK-mt k d h) rs re))
