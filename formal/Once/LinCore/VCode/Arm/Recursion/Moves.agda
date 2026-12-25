-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Moves — plan 0.159 arm 2 B (R4c): ★ A JOIN'S MOVES. Each path into a child's
-- join moves its cuts' names to the join's (`TreeRecCode.moves′ t c`: a `vmov` per name that differs). The moves run
-- one after another; where the names moved to are distinct and none is a name moved from (`movOK`, decided on the
-- names), they are the parallel move: every join name holds its path name's word (`moves-gets`), every other name
-- is kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.List.Properties
import Data.Bool.Properties
import Relation.Nullary
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; zip; zipWith; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Membership.Propositional.Properties
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Recursion.Moves (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; VIns; _⨾_; vmov; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (rets)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Sim.Names

------------------------------------------------------------------------
-- 1. The decided condition
------------------------------------------------------------------------

memᵇ : ℕ → List ℕ → Bool
memᵇ n ns = any (n ≡ᵇ_) ns

uniqᵇ : List ℕ → Bool
uniqᵇ []       = true
uniqᵇ (n ∷ ns) = not (memᵇ n ns) ∧ uniqᵇ ns

disjᵇ : List ℕ → List ℕ → Bool
disjᵇ []       ys = true
disjᵇ (x ∷ xs) ys = not (memᵇ x ys) ∧ disjᵇ xs ys

-- the pairs that move
moved : List ℕ → List ℕ → List (ℕ × ℕ)
moved ds ss = filterᵇ (λ p → not (proj₁ p ≡ᵇ proj₂ p)) (zip ds ss)

-- ★ the moves are a parallel move: the names moved to distinct, none a name moved from
movOK : List ℕ → List ℕ → Bool
movOK ds ss = uniqᵇ (map proj₁ (moved ds ss)) ∧ disjᵇ (map proj₁ (moved ds ss)) ss

private
  ∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧₁ true  q = refl
  ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧₂ true  q = q
  ∧₂ false ()

  ≡ᵇ-sound : ∀ m n → (m ≡ᵇ n) ≡ true → m ≡ n
  ≡ᵇ-sound m n q = Data.Nat.Properties.≡ᵇ⇒≡ m n (subst T (sym q) tt)

  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  not-t : ∀ b → not b ≡ true → b ≡ false
  not-t false _ = refl

mem-false : ∀ n ns → memᵇ n ns ≡ false → ¬ (n ∈ ns)
mem-false n (x ∷ xs) q (here refl) = by (n ≡ᵇ n) refl q
  where
    by : ∀ t → (n ≡ᵇ n) ≡ t → t ∨ any (n ≡ᵇ_) xs ≡ false → ⊥
    by true  _ ()
    by false e _ = absurd (trans (sym (≡ᵇ-refl n)) e)
      where absurd : true ≡ false → ⊥
            absurd ()
mem-false n (x ∷ xs) q (there m) = mem-false n xs (or-r (n ≡ᵇ x) q) m
  where
    or-r : ∀ a {b} → a ∨ b ≡ false → b ≡ false
    or-r false q = q
    or-r true  ()

disj-sound : ∀ xs ys → disjᵇ xs ys ≡ true → ∀ {x} → x ∈ xs → ¬ (x ∈ ys)
disj-sound (x ∷ xs) ys q (here refl) = mem-false x ys (not-t _ (∧₁ (not (memᵇ x ys)) q))
disj-sound (x ∷ xs) ys q (there m)   = disj-sound xs ys (∧₂ (not (memᵇ x ys)) q) m

uniq-head : ∀ x xs → uniqᵇ (x ∷ xs) ≡ true → ¬ (x ∈ xs)
uniq-head x xs q = mem-false x xs (not-t _ (∧₁ (not (memᵇ x xs)) q))

uniq-tail : ∀ x xs → uniqᵇ (x ∷ xs) ≡ true → uniqᵇ xs ≡ true
uniq-tail x xs q = ∧₂ (not (memᵇ x xs)) q

------------------------------------------------------------------------
-- 2. ★ The run
------------------------------------------------------------------------

module MV {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS; stepsS)
  open Lowering U ncty using (seqI; module TreeRecCode)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (mov-step)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0; tr-step)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)

  W : Set
  W = StoredValue FS

  movC : List (ℕ × ℕ) → List (VIns ℕ)
  movC ps = map (λ p → vmov (proj₁ p) (proj₂ p)) ps

  -- `moves′`'s code, as the moved pairs'
  moves′-eq : ∀ own x wC w ks g nils nodes ds ss → TreeRecCode.moves′ own x wC w ks g nils nodes rets ds ss ≡ movC (moved ds ss)
  moves′-eq own x wC w ks g nils nodes ds ss = go (moved ds ss)
    where
      go : ∀ ps → zipWith vmov (map proj₁ ps) (map proj₂ ps) ≡ movC ps
      go []       = refl
      go (p ∷ ps) = cong (vmov (proj₁ p) (proj₂ p) ∷_) (go ps)

  record MovOut (frm : ℕ) bl (k : VCode ℕ) st (e : Env) (m : Mem) (ps : List (ℕ × ℕ)) : Set where
    field
      e′   : Env
      run  : stepsS Pv (length ps) (vstate frm bl (seqI (movC ps) k) e m st) ≡ vstate frm bl k e′ m st
      miss : ∀ n → ¬ (n ∈ map proj₁ ps) → e′ n ≡ e n
      hit  : ∀ {d s} → (d , s) ∈ ps → e′ d ≡ e s
      tr   : Tr (length ps) (vstate frm bl (seqI (movC ps) k) e m st)

  -- ★ the moved pairs run: each name moved to holds its source's word
  movesRun : ∀ frm bl k st (e : Env) m ps → LocState.halted (Mem.loc m) ≡ false
           → uniqᵇ (map proj₁ ps) ≡ true → (∀ {d} → d ∈ map proj₁ ps → ∀ {s} → s ∈ map proj₂ ps → d ≢ s)
           → (∀ {s} → s ∈ map proj₂ ps → Σ W λ w → e s ≡ just w)
           → MovOut frm bl k st e m ps
  movesRun frm bl k st e m [] h u dj df = record { e′ = e ; run = refl ; miss = λ _ _ → refl ; hit = λ () ; tr = tr-0 }
  movesRun frm bl k st e m ((d , s) ∷ ps) h u dj df = record
    { e′ = MovOut.e′ R
    ; run = trans (cong (stepsS Pv (length ps)) MS) (MovOut.run R)
    ; miss = λ n nm → trans (MovOut.miss R n (λ q → nm (there q))) (set-miss e d w n (λ eq → nm (here eq)))
    ; hit = hit′
    ; tr = tr-step (λ _ → tt) (subst (Tr (length ps)) (sym MS) (MovOut.tr R)) }
    where
      w = proj₁ (df (here refl))
      MS = mov-step frm bl (seqI (movC ps) k) st d s e m (proj₂ (df (here refl))) h
      R = movesRun frm bl k st (set e d w) m ps h (uniq-tail d (map proj₁ ps) u) (λ dm sm → dj (there dm) (there sm))
            (λ {s′} sm → proj₁ (df (there sm)) , trans (set-miss e d w s′ (λ eq → dj (here refl) (there sm) (sym eq))) (proj₂ (df (there sm))))
      hit′ : ∀ {d′ s′} → (d′ , s′) ∈ ((d , s) ∷ ps) → MovOut.e′ R d′ ≡ e s′
      hit′ (here refl) = trans (MovOut.miss R d (uniq-head d (map proj₁ ps) u)) (trans (set-hit e d w) (sym (proj₂ (df (here refl)))))
      hit′ {d′} {s′} (there mp) = trans (MovOut.hit R mp) (set-miss e d w s′ (λ eq → dj (here refl) (there (Data.List.Membership.Propositional.Properties.∈-map⁺ proj₂ mp)) (sym eq)))

  private
    filt-∷ : ∀ {A : Set} (p : A → Bool) x xs → filterᵇ p (x ∷ xs) ≡ (if p x then x ∷ filterᵇ p xs else filterᵇ p xs)
    filt-∷ p x xs = by (p x) refl
      where
        by : ∀ t → p x ≡ t → filterᵇ p (x ∷ xs) ≡ (if t then x ∷ filterᵇ p xs else filterᵇ p xs)
        by true  e = Data.List.Properties.filter-accept (λ y → Data.Bool.Properties.T? (p y)) (subst T (sym e) tt)
        by false e = Data.List.Properties.filter-reject (λ y → Data.Bool.Properties.T? (p y)) (λ q → subst T e q)

    filt-in : ∀ {A : Set} {x : A} (p : A → Bool) {xs} → x ∈ xs → p x ≡ true → x ∈ filterᵇ p xs
    filt-in p {y ∷ ys} (here refl) q = subst (_ ∈_) (sym (filt-∷ p y ys)) (subst (λ t → _ ∈ (if t then y ∷ filterᵇ p ys else filterᵇ p ys)) (sym q) (here refl))
    filt-in p {y ∷ ys} (there m) q = subst (_ ∈_) (sym (filt-∷ p y ys)) (by (p y))
      where
        by : ∀ t → _ ∈ (if t then y ∷ filterᵇ p ys else filterᵇ p ys)
        by true  = there (filt-in p m q)
        by false = filt-in p m q

    filt-sub : ∀ {A : Set} {x : A} (p : A → Bool) xs → x ∈ filterᵇ p xs → x ∈ xs
    filt-sub p (y ∷ ys) m = by (p y) (subst (_ ∈_) (filt-∷ p y ys) m)
      where
        by : ∀ t → _ ∈ (if t then y ∷ filterᵇ p ys else filterᵇ p ys) → _ ∈ y ∷ ys
        by true  (here q)  = here q
        by true  (there m′) = there (filt-sub p ys m′)
        by false m′        = there (filt-sub p ys m′)

    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

    zip-r : ∀ {d s : ℕ} (ds ss : List ℕ) → (d , s) ∈ zip ds ss → s ∈ ss
    zip-r (d′ ∷ ds) (s′ ∷ ss) (here refl) = here refl
    zip-r (d′ ∷ ds) (s′ ∷ ss) (there m)   = there (zip-r ds ss m)

    ne-ᵇ : ∀ d s → (d ≡ s → ⊥) → not (d ≡ᵇ s) ≡ true
    ne-ᵇ d s ne = by (d ≡ᵇ s) refl
      where
        by : ∀ t → (d ≡ᵇ s) ≡ t → not t ≡ true
        by false _ = refl
        by true  e = ⊥-elim (ne (≡ᵇ-sound d s e))

    gets-cons : ∀ (e : Env) x xs {w ws} → e x ≡ just w → gets e xs ≡ just ws → gets e (x ∷ xs) ≡ just (w ∷ ws)
    gets-cons e x xs ex eg = trans (cong (maybe′ (λ w′ → maybe′ (λ ws → just (w′ ∷ ws)) nothing (gets e xs)) nothing) ex)
                                   (cong (maybe′ (λ ws → just (_ ∷ ws)) nothing) eg)

    gets-def : ∀ (e : Env) xs {ws} → gets e xs ≡ just ws → ∀ {s} → s ∈ xs → Σ W λ w → e s ≡ just w
    gets-def e (x ∷ xs) q (here refl) = by (e x) refl (gets e xs) q
      where
        by : ∀ mv → e x ≡ mv → ∀ mg {ws} → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing mg) nothing mv ≡ just ws → Σ W λ w → e x ≡ just w
        by (just w) ex mg _ = w , ex
        by nothing ex mg ()
    gets-def e (x ∷ xs) q {s} (there m) = by (e x) (gets e xs) refl q
      where
        by : ∀ mv mg → gets e xs ≡ mg → ∀ {ws} → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing mg) nothing mv ≡ just ws → Σ W λ w → e s ≡ just w
        by (just w) (just ws′) eg _ = gets-def e xs eg m
        by (just w) nothing eg ()
        by nothing mg eg ()

  -- ★★ a join's moves: every join name holds its path name's word
  record MovesOut (frm : ℕ) bl (k : VCode ℕ) st (e : Env) (m : Mem) (ds ss : List ℕ) (ws : List W) : Set where
    field
      N    : ℕ
      e′   : Env
      run  : stepsS Pv N (vstate frm bl (seqI (movC (moved ds ss)) k) e m st) ≡ vstate frm bl k e′ m st
      get  : gets e′ ds ≡ just ws
      miss : ∀ n → ¬ (n ∈ ds) → e′ n ≡ e n
      tr   : Tr N (vstate frm bl (seqI (movC (moved ds ss)) k) e m st)

  moves-run : ∀ frm bl k st (e : Env) m ds ss {ws} → LocState.halted (Mem.loc m) ≡ false → movOK ds ss ≡ true
            → length ds ≡ length ss → gets e ss ≡ just ws → MovesOut frm bl k st e m ds ss ws
  moves-run frm bl k st e m ds ss {ws} h ok ld eg = record
    { N = length (moved ds ss)
    ; e′ = MovOut.e′ R
    ; run = MovOut.run R
    ; get = go ds ss ws ld eg (λ p → p)
    ; miss = λ n nd → MovOut.miss R n (λ q → nd (dsub q))
    ; tr = MovOut.tr R }
    where
      P = moved ds ss
      u : uniqᵇ (map proj₁ P) ≡ true
      u = ∧₁ (uniqᵇ (map proj₁ P)) ok
      dsj : ∀ {d} → d ∈ map proj₁ P → ¬ (d ∈ ss)
      dsj = disj-sound (map proj₁ P) ss (∧₂ (uniqᵇ (map proj₁ P)) ok)
      inP : ∀ {p} → p ∈ P → p ∈ zip ds ss
      inP = filt-sub (λ p → not (proj₁ p ≡ᵇ proj₂ p)) (zip ds ss)
      srcs : ∀ {s} → s ∈ map proj₂ P → s ∈ ss
      srcs m = let (p , mp , eq) = Data.List.Membership.Propositional.Properties.∈-map⁻ proj₂ m
               in subst (_∈ ss) (sym eq) (zip-r ds ss (inP mp))
      dsub : ∀ {n} → n ∈ map proj₁ P → n ∈ ds
      dsub m = let (p , mp , eq) = Data.List.Membership.Propositional.Properties.∈-map⁻ proj₁ m
               in subst (_∈ ds) (sym eq) (zip-l ds ss (inP mp))
        where
          zip-l : ∀ {d s : ℕ} (ds ss : List ℕ) → (d , s) ∈ zip ds ss → d ∈ ds
          zip-l (d′ ∷ ds) (s′ ∷ ss) (here refl) = here refl
          zip-l (d′ ∷ ds) (s′ ∷ ss) (there m)   = there (zip-l ds ss m)
      R = movesRun frm bl k st e m P h u (λ dm sm eq → dsj dm (subst (_∈ ss) (sym eq) (srcs sm))) (λ sm → gets-def e ss eg (srcs sm))
      pair : ∀ {d s} → (d , s) ∈ zip ds ss → MovOut.e′ R d ≡ e s
      pair {d} {s} m = by (d Data.Nat.≟ s)
        where
          by : Relation.Nullary.Dec (d ≡ s) → MovOut.e′ R d ≡ e s
          by (Relation.Nullary.yes refl) = MovOut.miss R d (λ dm → dsj dm (zip-r ds ss m))
          by (Relation.Nullary.no ne)    = MovOut.hit R (filt-in (λ p → not (proj₁ p ≡ᵇ proj₂ p)) m (ne-ᵇ d s ne))
      go : ∀ ds′ ss′ ws′ → length ds′ ≡ length ss′ → gets e ss′ ≡ just ws′ → (∀ {p} → p ∈ zip ds′ ss′ → p ∈ zip ds ss)
         → gets (MovOut.e′ R) ds′ ≡ just ws′
      go [] [] [] _ _ _ = refl
      go [] [] (w ∷ ws′) _ () _
      go (d ∷ ds′) (s ∷ ss′) ws′ ld′ eg′ sub = by ws′ eg′
        where
          by : ∀ ws′ → gets e (s ∷ ss′) ≡ just ws′ → gets (MovOut.e′ R) (d ∷ ds′) ≡ just ws′
          by ws′ q = byW (gets-def e (s ∷ ss′) q (here refl)) (gets e ss′) refl q
            where
              byW : (Σ W λ w → e s ≡ just w) → ∀ mg → gets e ss′ ≡ mg → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing mg) nothing (e s) ≡ just ws′
                  → gets (MovOut.e′ R) (d ∷ ds′) ≡ just ws′
              byW (w , es) (just ws″) eg″ q′ =
                trans (gets-cons (MovOut.e′ R) d ds′ (trans (pair (sub (here refl))) es)
                        (go ds′ ss′ ws″ (Data.Nat.Properties.suc-injective ld′) eg″ (λ mp → sub (there mp))))
                      (trans (sym (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (just ws″)) nothing) es)) q′)
              byW (w , es) nothing eg″ q′ = ⊥-elim (absurd (trans (sym (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing nothing) nothing) es)) q′))
                where absurd : nothing ≡ just ws′ → ⊥
                      absurd ()
