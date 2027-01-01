-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Mates — plan 0.159 step 4a (3e): TWO PROGRAMS, INSTRUCTION FOR INSTRUCTION THE SAME LABELS AND
-- ENTRIES (the plain program and the one emitted through the frame registers): a jump's label and a call's entry are found at
-- the same pc in both.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Emit.Mates {FS : FrameSemantics} where

open import Data.Nat.Base using (suc)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.CCC.Label using (LabelId; _≡ᵇᴵ_; _≡ᵇᴱ_)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; instr-ctrl; c-jmp; c-branch-tag-zero; c-branch-reg)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (find-label; fl-go; fl-at; label-of?; find-entry; ft-go; ft-at; entry-of?)

-- the label an instruction may jump to
goes : AbstractInstr → Maybe LabelId
goes (instr-ctrl (c-jmp l))             = just l
goes (instr-ctrl (c-branch-tag-zero l)) = just l
goes (instr-ctrl (c-branch-reg _ _ l))  = just l
{-# CATCHALL #-}
goes _                                  = nothing

data Mates : AbstractTrace → AbstractTrace → Set where
  []  : Mates [] []
  _∷_ : ∀ {i i′ P R} → (label-of? i′ ≡ label-of? i) × (entry-of? i′ ≡ entry-of? i) → Mates P R → Mates (i ∷ P) (i′ ∷ R)

mates-refl : ∀ t → Mates t t
mates-refl []      = []
mates-refl (i ∷ t) = (refl , refl) ∷ mates-refl t

mates-++ : ∀ {P R Q S} → Mates P R → Mates Q S → Mates (P ++ Q) (R ++ S)
mates-++ []       n = n
mates-++ (e ∷ m) n = e ∷ mates-++ m n

scan-eq : ∀ {P R} → Mates P R → ∀ l n → fl-go R l n ≡ fl-go P l n
scan-eq []                          l n = refl
scan-eq (_∷_ {i} {i′} {P} {R} (e , _) m) l n = trans (cong (λ x → fl-at x R l n) e) (at (label-of? i))
  where
    at : ∀ x → fl-at x R l n ≡ fl-at x P l n
    at (just h) = match (h ≡ᵇᴵ l)
      where
        match : ∀ b → FlatMachine.fl-label-match {FS} b R l n ≡ FlatMachine.fl-label-match {FS} b P l n
        match true  = refl
        match false = scan-eq m l (suc n)
    at nothing  = scan-eq m l (suc n)

find-eq : ∀ {P R} → Mates P R → ∀ l → find-label R l ≡ find-label P l
find-eq m l = scan-eq m l 0

-- (the entries, as `scan-eq`)
entries-eq : ∀ {P R} → Mates P R → ∀ e n → ft-go R e n ≡ ft-go P e n
entries-eq []                               e n = refl
entries-eq (_∷_ {i} {i′} {P} {R} (_ , q) m) e n = trans (cong (λ x → ft-at x R e n) q) (at (entry-of? i))
  where
    at : ∀ x → ft-at x R e n ≡ ft-at x P e n
    at (just h) = match (h ≡ᵇᴱ e)
      where
        match : ∀ b → FlatMachine.ft-match {FS} b R e n ≡ FlatMachine.ft-match {FS} b P e n
        match true  = refl
        match false = entries-eq m e (suc n)
    at nothing  = entries-eq m e (suc n)

entry-eq : ∀ {P R} → Mates P R → ∀ e → find-entry R e ≡ find-entry P e
entry-eq m e = entries-eq m e 0

-- as many instructions
mates-len : ∀ {P R} → Mates P R → length R ≡ length P
mates-len []      = refl
mates-len (_ ∷ m) = cong suc (mates-len m)
