-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.Observed (plan 0.111 S4 (b))
--
-- WHAT IS OBSERVED OF AN EXTERNAL CALL (D383): the operation its symbol names
-- in the signature, at the argument the machine holds at the call, read off
-- the convention's argument place (`Spec.ABI.place`, the flat `Layout`). A
-- function's or a constant's call is not an event. The callee does not choose
-- what is observed.
--
-- The argument's words are kept as they are (a float's word, not yet the value
-- it decodes to): `IR.Semantics.Event.toEvent` is the Spec's event.
------------------------------------------------------------------------

open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention)

module Once.Adequacy.CPU.Observed {Reg : Set} (M : Machine Reg) (κ : Convention Reg) where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; map)
open import Data.Nat.Base using (zero; suc; _+_; _*_)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base using (String)
open import Data.String using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Core.Decl using (⌜⌝-base)
open import Once.IR.Semantics.Event using (SigOpEvent; mk-event)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.Spec.ABI.Layout using (words)
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.Numerics using (TargetNum)
import Once.Spec.Signature as S
open S using (BTy; Signature; Decl; _∶_; operation; argAt; module Decl)
open import Once.Spec.Type using (Type)
open import Once.Spec.Word using (Carrier)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Adequacy.CPU.Callees using (ImplCallees; module ImplCallees)
open Machine M using (State; reg; load)
open Convention κ using (word-bytes; arg)

ty : BTy → Type
ty = S.⌜_⌝ {0}

pair : ∀ {A B : Set} → Maybe A → Maybe B → Maybe (A × B)
pair (just x) (just y) = just (x , y)
pair (just x) nothing  = nothing
pair nothing  _        = nothing

tagged : ∀ {A B : Set} → Maybe Carrier → Maybe A → Maybe B → Maybe (A ⊎ B)
tagged nothing              l r = nothing
tagged (just zero)          l r = map inj₁ l
tagged (just (suc zero))    l r = map inj₂ r
tagged (just (suc (suc _))) l r = nothing

-- the value laid out in memory from the address `x` up (`Spec.ABI.Layout`)
stored : (b : BTy) → State → Carrier → Maybe ⟦ ty b ⟧
stored S.unit    s x = just tt
stored S.void    s x = nothing
stored S.int     s x = load s x
stored S.float   s x = load s x
stored (a S.* b) s x = pair (stored a s x) (stored b s (x + words a * word-bytes))
stored (a S.+ b) s x = tagged (load s x) (stored a s (x + word-bytes)) (stored b s (x + word-bytes))

-- the argument, at its place (`Spec.ABI.place`)
argument : (a : BTy) → State → Maybe ⟦ ty a ⟧
argument S.unit    s = just tt
argument S.void    s = nothing
argument S.int     s = just (reg s arg)
argument S.float   s = just (reg s arg)
argument (a S.* b) s = stored (a S.* b) s (reg s arg)
argument (a S.+ b) s = stored (a S.+ b) s (reg s arg)

call-of : CanonicalName → (a : BTy) → Maybe ⟦ ty a ⟧ → List SigOpEvent
call-of c a (just x) = mk-event c (ty a) (⌜⌝-base a) x ∷ []
call-of c a nothing  = []

decl-events : Decl → State → List SigOpEvent
decl-events (c ∶ operation a q b) s = call-of c (argAt q a) (argument (argAt q a) s)
decl-events (c ∶ S.constant b)    s = []
decl-events (c ∶ S.value a q b)   s = []

observe : List Decl → String → State → List SigOpEvent
named   : (d : Decl) → List Decl → (sym : String) → State → Dec (once-symbol-path (Decl.name d) ≡ sym) → List SigOpEvent
observe []       sym s = []
observe (d ∷ ds) sym s = named d ds sym s (once-symbol-path (Decl.name d) ≟ sym)
named d ds sym s (yes _) = decl-events d s
named d ds sym s (no _)  = observe ds sym s

observed : ∀ {tn : TargetNum} → ImplCallees M κ tn → String → State → List SigOpEvent
observed cs = observe (ImplCallees.signature cs)
