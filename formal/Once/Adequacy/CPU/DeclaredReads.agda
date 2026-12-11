{-# OPTIONS --guardedness #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.DeclaredReads (plan 0.111 S4 (c)) — what the compiler's
-- interpretation answers at a DECLARED op: the Spec Interpretation's meaning of
-- that declaration. (`SpecInterp.toInterp` finds a declaration by its rendered
-- name; `SpecSig` pins the reading to it when no two render alike, `uniq`.)
------------------------------------------------------------------------

open import Data.List.Base using (map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Once.Name using (showCanonical)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.Spec.Signature using (Signature; WellFormed; module Decl)
import Once.Spec.Observation as Obs

module Once.Adequacy.CPU.DeclaredReads
  (Sg : Signature) (wf : WellFormed Sg) (J : Obs.Interp Sg)
  (uniq : Unique (map (λ d → showCanonical (Decl.name d)) Sg)) (tn : TargetNum) where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Spec.Word using (Carrier)
import Once.IR.Semantics.Value Carrier Carrier as MV
open import Once.Res using (Res; returns)
import Once.Spec.Type as T
open import Once.Contract using (Key; key; valueKeys; answerKeys; _∈K?_; contractOf; answers; value; contract-eff; module Key)
open import Once.ContractLaws using (value-∈; answer-∈; base-contract)
open import Once.Core.Decl using (toISig; ∈-toISig; ⌜⌝-base)
open import Once.IR.Semantics.Event using (SigOpEvent; toEvent)
open import Once.IR.Semantics.Trace using (Interp; pures; calls; pureHalf; pureHalf-at; pure; answer; callOp; callKey)
import Once.Spec.Grade as G
import Once.Spec.Signature as S
open S using (_∶_; constant; operation; argAt; NotEmpty; notEmpty?; op)
open import Once.Spec.Core.Program Sg using (noVars)
open import Once.Type.Core using (isVoid?; isUnit?)
open Obs Sg using (Model; World; module Model; module World)
import Once.Adequacy.SpecInterp as SI
open SI using (⌞_⌟; toInterp; fromB; toB)
import Once.Adequacy.SpecSig as SSg
private
  module R = SSg Sg wf J uniq tn noVars using (Fn; pure-G; pure-const; pure-value; ans-G; ans-op)
open Obs.Interp J using (model; world)
open Model model using (constantᵐ; valueᵐ)

ι : Interp
ι = toInterp tn Sg wf J

-- a constant, read
constant-read : ∀ {c b} (m : (c ∶ constant b) ∈ Sg) → pureHalf ι c T.Unit ⌞ b ⌟ tt ≡ returns (fromB tn b (constantᵐ m))
constant-read {c} {b} m = go (key (showCanonical c) T.Unit ⌞ b ⌟ ∈K? pures ι)
  where
    go : (d : Dec (key (showCanonical c) T.Unit ⌞ b ⌟ ∈ pures ι)) → pureHalf-at ι (key (showCanonical c) T.Unit ⌞ b ⌟) d tt ≡ returns (fromB tn b (constantᵐ m))
    go (yes p) = cong returns (cong (λ f → f tt) (R.pure-const (R.pure-G Sg (λ x → x) _ p) m refl))
    go (no ¬p) = ⊥-elim (¬p (value-∈ (∈-toISig m) (base-contract (showCanonical c) (⌜⌝-base b))))

-- a pure function, applied
value-key : ∀ c a q b → contractOf (showCanonical c) S.⌜ S.value a q b ⌝ᵈ ≡ value (key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟)
value-key c a G.Zero b = refl
value-key c a G.One  b = refl
value-key c a G.Many b = refl

value-read : ∀ {c a q b} (m : (c ∶ S.value a q b) ∈ Sg) x
           → pureHalf ι c ⌞ argAt q a ⌟ ⌞ b ⌟ x ≡ returns (fromB tn b (valueᵐ m (toB tn (argAt q a) x)))
value-read {c} {a} {q} {b} m x = go (key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟ ∈K? pures ι)
  where
    go : (d : Dec (key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟ ∈ pures ι))
       → pureHalf-at ι (key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟) d x ≡ returns (fromB tn b (valueᵐ m (toB tn (argAt q a) x)))
    go (yes p) = cong returns (cong (λ f → f x) (R.pure-value (R.pure-G Sg (λ y → y) _ p) m refl))
    go (no ¬p) = ⊥-elim (¬p (value-∈ (∈-toISig m) (value-key c a q b)))

-- an operation that answers is one of the interpretation's calls…
private
  both-no : ∀ s A B → B ≢ T.Void → B ≢ T.Unit → (dv : Dec (B ≡ T.Void)) (du : Dec (B ≡ T.Unit)) → contract-eff s A B dv du ≡ answers (key s A B)
  both-no s A B ¬v ¬u (yes e) _       = ⊥-elim (¬v e)
  both-no s A B ¬v ¬u (no _)  (yes e) = ⊥-elim (¬u e)
  both-no s A B ¬v ¬u (no _)  (no _)  = refl

op-key : ∀ c a q b → ⌞ b ⌟ ≢ T.Void → ⌞ b ⌟ ≢ T.Unit
       → contractOf (showCanonical c) S.⌜ operation a q b ⌝ᵈ ≡ answers (key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟)
op-key c a G.Zero b ¬v ¬u = both-no _ _ _ ¬v ¬u (isVoid? ⌞ b ⌟) (isUnit? ⌞ b ⌟)
op-key c a G.One  b ¬v ¬u = both-no _ _ _ ¬v ¬u (isVoid? ⌞ b ⌟) (isUnit? ⌞ b ⌟)
op-key c a G.Many b ¬v ¬u = both-no _ _ _ ¬v ¬u (isVoid? ⌞ b ⌟) (isUnit? ⌞ b ⌟)

operation-call : ∀ {c a q b} → (c ∶ operation a q b) ∈ Sg → ⌞ b ⌟ ≢ T.Void → ⌞ b ⌟ ≢ T.Unit
               → key (showCanonical c) ⌞ argAt q a ⌟ ⌞ b ⌟ ∈ calls ι
operation-call {c} {a} {q} {b} m ¬v ¬u = answer-∈ (∈-toISig m) (op-key c a q b ¬v ¬u)

-- …and its answer is the world's
operation-read : ∀ {c a q b} (m : (c ∶ operation a q b) ∈ Sg) (h : List SigOpEvent) bA p x ne → notEmpty? b ≡ yes ne
               → answer ι h (callOp c ⌞ argAt q a ⌟ bA ⌞ b ⌟) p x
                 ≡ fromB tn b (World.answer world (op m) (map (toEvent (TargetNum.float-format tn)) h) (toB tn (argAt q a) x) ne)
operation-read {c} m h bA p x ne e = R.ans-op (R.ans-G Sg (λ y → y) wf h _ p) m refl ne e x
