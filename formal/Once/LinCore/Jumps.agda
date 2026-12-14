-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Jumps — plan 0.146 B1.7 step 3 (D466): ★ EVERY JUMP OF THE
-- IMAGE NAMES A LABEL THE IMAGE DEFINES (what the file's well-formedness
-- reads of its local symbols, `AsmWF.resolved`).
--
-- Only a `case`, an `ecase` and a loop jump (`c-branch-tag-zero`, `c-jmp`),
-- each to a label it defines itself — the loop's round ends in the jump back
-- to its dispatch, which the loop defines. Every other lowering is JUMP-FREE
-- (`NoJ`, as `Labels.NoLabels` is label-free: each proof the same `refl`).
-- So a code's jumps name its own labels or its `fin`'s (`Cov`). (The slot
-- lowering's per-code proofs, `Free` and `Closed.C`, went with it, plan 0.159 T5.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _⊔_)
open import Data.Bool using (true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (LabelId)

module Once.LinCore.Jumps
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.LabelsC fmt ans bw using (module LabsC)

------------------------------------------------------------------------
-- 1. THE LABEL A JUMP NAMES.
------------------------------------------------------------------------

jump-of : AbstractInstr → Maybe LabelId
jump-of (instr-ctrl (c-jmp l))             = just l
jump-of (instr-ctrl (c-branch-tag-zero l)) = just l
-- (D629: the register branch's target too)
jump-of (instr-ctrl (c-branch-reg _ _ l))  = just l
{-# CATCHALL #-}
jump-of _                                  = nothing

jmp : Maybe LabelId → List LabelId → List LabelId
jmp (just l) r = l ∷ r
jmp nothing  r = r

Jmps : AbstractTrace → List LabelId
Jmps []       = []
Jmps (x ∷ xs) = jmp (jump-of x) (Jmps xs)

Jmps-++ : ∀ xs ys → Jmps (xs ++ ys) ≡ Jmps xs ++ Jmps ys
Jmps-++ []       ys = refl
Jmps-++ (x ∷ xs) ys = go (jump-of x)
  where
    go : ∀ mo → jmp mo (Jmps (xs ++ ys)) ≡ jmp mo (Jmps xs) ++ Jmps ys
    go (just l) = cong (l ∷_) (Jmps-++ xs ys)
    go nothing  = Jmps-++ xs ys

-- code that jumps nowhere
NoJ : AbstractTrace → Set
NoJ = All (λ x → jump-of x ≡ nothing)

nj : ∀ xs {ys} → NoJ xs → NoJ ys → NoJ (xs ++ ys)
nj xs p q = ++⁺ p q

Jmps-nj : ∀ {xs} → NoJ xs → Jmps xs ≡ []
Jmps-nj {[]}     []      = refl
Jmps-nj {x ∷ xs} (e ∷ p) = go (jump-of x) e
  where
    go : ∀ mo → mo ≡ nothing → jmp mo (Jmps xs) ≡ []
    go nothing refl = Jmps-nj p

------------------------------------------------------------------------
-- 3. ★ A CODE'S JUMPS NAME ITS OWN LABELS OR ITS `fin`'s.
------------------------------------------------------------------------

module Closed {FS : FrameSemantics} where
  open LabsC {FS} using (Labs; Labs-++)

  -- every jump of `xs` names a label of `L` or one of `E`
  Cov : List LabelId → List LabelId → AbstractTrace → Set
  Cov L E xs = All (λ l → l ∈ L ⊎ l ∈ E) (Jmps xs)

  cov-nj : ∀ {L E xs} → NoJ xs → Cov L E xs
  cov-nj {L} {E} {xs} p = subst (All (λ l → l ∈ L ⊎ l ∈ E)) (sym (Jmps-nj p)) []

  -- more labels cover as much
  widenL : ∀ {L L′ E : List LabelId} → (∀ {l} → l ∈ L → l ∈ L′) → ∀ {ls : List LabelId} → All (λ l → l ∈ L ⊎ l ∈ E) ls → All (λ l → l ∈ L′ ⊎ l ∈ E) ls
  widenL sub = Data.List.Relation.Unary.All.map (λ { (inj₁ p) → inj₁ (sub p) ; (inj₂ q) → inj₂ q })

  -- one stretch, then the next: each covered by its own labels
  cov-++ : ∀ {E} xs ys → Cov (Labs xs) E xs → Cov (Labs ys) E ys → Cov (Labs (xs ++ ys)) E (xs ++ ys)
  cov-++ {E} xs ys cx cy =
    subst (All (λ l → l ∈ Labs (xs ++ ys) ⊎ l ∈ E)) (sym (Jmps-++ xs ys))
      (++⁺ (widenL (λ {l} p → subst (l ∈_) (sym (Labs-++ xs ys)) (∈-++⁺ˡ p)) cx)
           (widenL (λ {l} p → subst (l ∈_) (sym (Labs-++ xs ys)) (∈-++⁺ʳ (Labs xs) p)) cy))

  -- two stretches covered by the same labels
  cov-app : ∀ {L E} xs ys → Cov L E xs → Cov L E ys → Cov L E (xs ++ ys)
  cov-app {L} {E} xs ys cx cy = subst (All (λ l → l ∈ L ⊎ l ∈ E)) (sym (Jmps-++ xs ys)) (++⁺ cx cy)

  -- a stretch's labels are its whole's
  in-pre : ∀ xs ys {l} → l ∈ Labs xs → l ∈ Labs (xs ++ ys)
  in-pre xs ys {l} p = subst (l ∈_) (sym (Labs-++ xs ys)) (∈-++⁺ˡ p)

  in-suf : ∀ xs ys {l} → l ∈ Labs ys → l ∈ Labs (xs ++ ys)
  in-suf xs ys {l} p = subst (l ∈_) (sym (Labs-++ xs ys)) (∈-++⁺ʳ (Labs xs) p)
