-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.ABI.Window — plan 0.111 W (D776, D797): the room the emitter
-- keeps below the stack pointer at an external call holds what each target's
-- call instruction writes (`Spec.ABI.Convention.call-words`) and the callee's
-- own words (`Spec.ABI.Call.Callee.stack`), as its stub file declares them:
-- a line `#once stack <name> <words>` beside the code it bounds (D061: declared
-- data; that the stub keeps to it is the author's premise, as conformance is,
-- `CPU.Implements.within`). The CLI reads the lines (`needs-of`); the room
-- checks run at `rooms-of arch needs`.
------------------------------------------------------------------------

module Once.Target.ABI.Window where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; _+_; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base using (String)
open import Relation.Nullary.Decidable.Core using (does)
open import Once.Spec.Name using (CanonicalName; canonical)
open import Once.Spec.ABI using (module Convention)
open import Once.Target.Arch using (Arch)
open import Once.Target.ABI using (convention)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
import Data.List.Properties
import Data.String.Properties

-- a name's declared words, by its stub line (the first line naming it). A name with no line
-- gets 0: the CLI refuses a program that can link a stub without its line, so such a name has no
-- code (calling it fails to link)
needs-of : List (List String × ℕ) → CanonicalName → ℕ
needs-of []              _ = 0
needs-of ((p , w) ∷ ls) (canonical q) =
  if does (Data.List.Properties.≡-dec Data.String.Properties._≟_ p q) then w else needs-of ls (canonical q)

-- the room at a call of the name: what the call writes, then the callee's words
rooms-of : Arch → (CanonicalName → ℕ) → CanonicalName → ℕ
rooms-of arch needs n = Convention.call-words (convention arch) + needs n

-- the room holds what the call writes and the name's need, at the rooms the checks ran at
reserved-at : ∀ arch (needs rooms : CanonicalName → ℕ) → rooms ≡ rooms-of arch needs
            → ∀ n → Convention.call-words (convention arch) + needs n ≤ rooms n
reserved-at arch needs _ refl n = ≤-refl
