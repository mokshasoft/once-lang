-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedCheck — plan 0.159 step 4a (x86-32's tree walks): ★ THE CODE OF A FUNCTION THAT PUSHES AND
-- HAS A FRAME, CHECKED ON THE CODE EMITTED (as `Emit.EmitAt.bareAt` checks a function that reaches no slot): `oneB` says an
-- instruction is one of `FramedCode.One`, so a checked stretch is of them (`ones`) and runs as the plain code does.
-- Of the state, a stretch that reads and writes through no pointer asks nothing (`free-sides`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _<ᵇ_; _∸_)
open import Data.Nat.Properties using (<ᵇ⇒<)
open import Data.Bool.Base using (Bool; false; true; _∧_; T)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedCheck (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                           (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (FR : ℕ) where

open import Once.LinCore.VCode.Emit.FramedCode fmt {FS} ldConst k ro H FR
open FlatMachine {FS} using (FlatState; flat-step-straight)

-- a register below the frame's, or a role
lowB : AbstractReg → Bool
lowB Input1 = true
lowB Output = true
lowB (Gp i) = i <ᵇ k ∸ 1

low : ∀ r → lowB r ≡ true → Low r
low Input1 e = tt
low Output e = tt
low (Gp i) e = <ᵇ⇒< i (k ∸ 1) (subst T (sym e) tt)

oneB : AbstractInstr → Bool
oneB (instr-load (s-word (p-slot j)) r)   = (j <ᵇ FR) ∧ lowB r
oneB (instr-load (s-word (p-at r′ j)) r)  = lowB r
oneB (instr-load (s-word (p-rec j)) r)    = false
oneB (instr-load (s-reg r′) r)            = lowB r
oneB (instr-load (s-tag n) r)             = lowB r
oneB (instr-load (s-const p v) r)         = lowB r
oneB (instr-load (s-code ℓ) r)            = lowB r
oneB (instr-load (s-addr-at r′ j) r)      = lowB r
oneB (instr-store r (p-slot j))           = j <ᵇ FR
oneB (instr-store r (p-at r′ j))          = true
oneB (instr-alloc-heap r n)               = lowB r
oneB (instr-list (l-bumpt r n))           = lowB r
oneB (instr-free-chain n f l)             = true
oneB (instr-reg-op out-z)                 = true
oneB (instr-reg-op (r-bit d))             = lowB d
oneB (instr-reg-op (r-sigop si as d))     = lowB d
{-# CATCHALL #-}
oneB i                                    = false

private
  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true e = refl

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true e = e

one-ok : ∀ i → oneB i ≡ true → One i
one-ok (instr-load (s-word (p-slot j)) r)   e = o-get j r (∧-l (j <ᵇ FR) e) (low r (∧-r (j <ᵇ FR) e))
one-ok (instr-load (s-word (p-at r′ j)) r)  e = o-ld r′ j r (low r e)
one-ok (instr-load (s-reg r′) r)            e = o-reg r′ r (low r e)
one-ok (instr-load (s-tag n) r)             e = o-tag n r (low r e)
one-ok (instr-load (s-const p v) r)         e = o-const p v r (low r e)
one-ok (instr-load (s-code ℓ) r)            e = o-code ℓ r (low r e)
one-ok (instr-load (s-addr-at r′ j) r)      e = o-addr r′ j r (low r e)
one-ok (instr-store r (p-slot j))           e = o-put r j e
one-ok (instr-store r (p-at r′ j))          e = o-st r r′ j
one-ok (instr-alloc-heap r n)               e = o-alloc r n (low r e)
one-ok (instr-list (l-bumpt r n))           e = o-bumpt r n (low r e)
one-ok (instr-free-chain n f l)             e = o-chain n f l
one-ok (instr-reg-op out-z)                 e = o-z
one-ok (instr-reg-op (r-bit d))             e = o-bit d (low d e)
one-ok (instr-reg-op (r-sigop si as d))     e = o-sig si as d (low d e)
-- (the forms refused: the check is false)
one-ok (instr-store r (p-rec j))            ()

ones : ∀ {t} → All (λ i → oneB i ≡ true) t → All One t
ones []       = []
ones (e ∷ es) = one-ok _ e ∷ ones es

-- ★ through no pointer
Off : ∀ {i} → One i → Set
Off (o-ld _ _ _ _)  = ⊥
Off (o-st _ _ _)    = ⊥
Off (o-sig _ _ _ _) = ⊥
{-# CATCHALL #-}
Off o               = ⊤

off-side : ∀ {i} (o : One i) → Off o → ∀ fs → Side o fs
off-side (o-get _ _ _ _)   n fs = tt
off-side (o-put _ _ _)     n fs = tt
off-side (o-reg _ _ _)     n fs = tt
off-side (o-tag _ _ _)     n fs = tt
off-side (o-const _ _ _ _) n fs = tt
off-side (o-code _ _ _)    n fs = tt
off-side (o-addr _ _ _ _)  n fs = tt
off-side (o-ld _ _ _ _)    () fs
off-side (o-st _ _ _)      () fs
off-side (o-alloc _ _ _)   n fs = tt
off-side (o-bumpt _ _ _)   n fs = tt
off-side (o-chain _ _ _)   n fs = tt
off-side o-z               n fs = tt
off-side (o-bit _ _)       n fs = tt
off-side (o-sig _ _ _ _)   () fs

data Offs : ∀ {t} → All One t → Set where
  []  : Offs []
  _∷_ : ∀ {i t} {o : One i} {os : All One t} → Off o → Offs os → Offs (o ∷ os)

free-sides : ∀ {t} {os : All One t} → Offs os → ∀ fs → Sides os fs
free-sides []                                 fs = tt
free-sides (_∷_ {i} {t} {o} {os} n ns)        fs = λ _ → off-side o n fs , free-sides ns (flat-step-straight i fs)
