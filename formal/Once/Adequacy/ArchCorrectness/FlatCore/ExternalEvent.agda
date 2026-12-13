-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalEvent (plan 0.111 S4 (b))
--
-- THE EVENT OF AN EXTERNAL CALL: what the machine is observed to call
-- (`CPU.Observed`) is what the abstract machine logs, at a declared op whose
-- argument the machine holds.
------------------------------------------------------------------------

open import Data.List.Base using (map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Data.List.Relation.Unary.All using (All)
open import Once.Name using (showCanonical; WordName)
open import Once.Spec.ABI using (Machine; Convention; module Machine)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Signature using (Signature; WellFormed; module Decl)
import Once.Spec.ABI.Conform as Conform
import Once.Spec.Observation as Obs
open import Once.Adequacy.SpecInterp using (toInterp)

open import Data.Nat.Base using (ℕ; _+_; _≤_)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Codegen.StackDepth using (callee-window-words)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalEvent
  (FS : FrameSemantics) {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum)
  (num-eq : fs-numerics FS ≡ tn)
  (Sg : Signature) (wf : WellFormed Sg) (J : Obs.Interp Sg)
  (uniq : Unique (map (λ d → showCanonical (Decl.name d)) Sg)) (words : All (λ d → WordName (Decl.name d)) Sg)
  (at-meaning : FrameSemantics.fs-interp FS ≡ toInterp tn Sg wf J)
  (cs : Conform.Callees Sg M κ tn) (conforms : Conform.Conforms Sg M κ tn J cs)
  (needs : CanonicalName → ℕ) (within : Conform.Within Sg M κ tn cs needs)
  (reserved : ∀ n → Convention.call-words κ + needs n ≤ callee-window-words)
  where

open import Data.Bool.Base using (true)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (_∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup)
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.List.Relation.Unary.AllPairs.Properties as AllPairs
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just)
open import Data.String using (_≟_)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Once.Arith.SigOp.Builders using (arrow-sem-eff)
open import Once.CCC.Machine.SMCore using (LocState; module LocState; Input1; readReg; module AbstractExec; module ExecFinal)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; mk-info')
import Once.Spec.Signature as S
open S using (Decl; _∶_; operation; argAt)
open import Once.Spec.Type using (Base; ∅ₖ; Void; Unit)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.SymbolInjective using (once-symbol-path-injective)
open import Once.Type.Core using (isVoid?; isUnit?)
open import Once.Adequacy.CPU.Callees using (implCallees)
open import Once.Adequacy.CPU.Observed M κ using (ty; argument; call-of; decl-events; observe; named; observed)
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalDeclared FS M κ tn num-eq Sg wf J uniq words at-meaning cs conforms needs within reserved
  using (Declared; d-constant; d-value; d-operation)
open LocState using (regs)
open AbstractExec {FS} using (decode-at; arg-words; sigop-events; events-at-arg)
open ExecFinal {FS} using (range-ok)
open Machine M using (State)

private
  hit : ∀ d ds {sym} s (x : Dec (once-symbol-path (Decl.name d) ≡ sym)) → once-symbol-path (Decl.name d) ≡ sym → named d ds sym s x ≡ decl-events d s
  hit d ds s (yes _) e = refl
  hit d ds s (no n)  e = ⊥-elim (n e)

  miss : ∀ d ds {sym} s (x : Dec (once-symbol-path (Decl.name d) ≡ sym)) → ¬ once-symbol-path (Decl.name d) ≡ sym → named d ds sym s x ≡ observe ds sym s
  miss d ds s (yes e) n = ⊥-elim (n e)
  miss d ds s (no _)  n = refl

  in-list : ∀ ds → Unique (map Decl.name ds) → ∀ {d} s → d ∈ ds → observe ds (once-symbol-path (Decl.name d)) s ≡ decl-events d s
  in-list (d ∷ ds) u s (here refl) = hit d ds s (once-symbol-path (Decl.name d) ≟ _) refl
  in-list (x ∷ ds) (nx AllPairs.∷ u) {d} s (there m) =
    trans (miss x ds s (once-symbol-path (Decl.name x) ≟ _) (λ same → lookup nx (∈-map⁺ Decl.name m) (once-symbol-path-injective (Decl.name x) (Decl.name d) same)))
      (in-list ds u s m)

  -- a declaration's symbol is observed as that declaration
  at-decl : ∀ {d} s → d ∈ Sg → observed (implCallees Sg cs) (once-symbol-path (Decl.name d)) s ≡ decl-events d s
  at-decl s m = in-list Sg (AllPairs.map⁺ (AllPairs.map (λ ne e → ne (cong showCanonical e)) (AllPairs.map⁻ uniq))) s m

module _ {ls : LocState FS} {s₁ : State} {fr}
         -- the machine holds the arguments the abstract machine reads
         (held : ∀ a (bt : Base ∅ₖ (ty a)) {x} → range-ok fr (arg-words bt) (readReg (regs ls) Input1) ≡ true
               → decode-at bt (readReg (regs ls) Input1) ls ≡ just x → argument a s₁ ≡ just x) where
  private
    I = readReg (regs ls) Input1

    -- an operation's events are its call, whatever it answers
    logged : ∀ {c a B} {bA : Base ∅ₖ (ty a)} {cB : Base ∅ₖ B} {x} (dv : Dec (B ≡ Void)) (du : Dec (B ≡ Unit))
           → decode-at bA I ls ≡ just x → sigop-events (mk-info' c (arrow-sem-eff dv du) bA cB) ls ≡ call-of c a (just x)
    logged {c} {a} {bA = bA} {cB} (yes refl) du         d = cong (events-at-arg (mk-info' c (arrow-sem-eff (yes refl) du) bA cB)) d
    logged {c} {a} {bA = bA} {cB} (no n)     (yes refl) d = cong (events-at-arg (mk-info' c (arrow-sem-eff (no n) (yes refl)) bA cB)) d
    logged {c} {a} {bA = bA} {cB} (no n)     (no m)     d = cong (events-at-arg (mk-info' c (arrow-sem-eff (no n) (no m)) bA cB)) d

  -- ★ the event observed at the call is the abstract machine's
  declared-event : ∀ {A B} (si : SigOpInfo A B) → Declared si
                 → range-ok fr (arg-words (SigOpInfo.baseA si)) I ≡ true → ∀ {x} → decode-at (SigOpInfo.baseA si) I ls ≡ just x
                 → observed (implCallees Sg cs) (once-symbol-path (SigOpInfo.name si)) s₁ ≡ sigop-events si ls
  declared-event (mk-info' c _ bA cB) (d-constant m refl e refl) g d = at-decl s₁ m
  declared-event (mk-info' c _ bA cB) (d-value m refl e refl)    g d = at-decl s₁ m
  declared-event {B = B} (mk-info' c _ bA cB) (d-operation {a} {q} m refl e refl) g d =
    trans (at-decl s₁ m) (trans (cong (call-of c (argAt q a)) (held (argAt q a) bA g d)) (sym (logged {a = argAt q a} (isVoid? B) (isUnit? B) d)))
