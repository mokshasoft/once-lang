-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Sunk — plan 0.159, ana Part B, B4: ★ A CODE AND ITS SUNK CODE, BY THE INSTRUCTIONS PENDING.
-- `Sk D c c′`: a machine at the unsunk code `c` has run `D` (oldest first), one at the sunk code `c′` not yet. A pure
-- instruction met in `c` is pushed; one met in `c′` is popped, past the ones pending before it; any other is run by
-- both, each pending one passing it (`Compile.Sink.passK`); a load only with nothing pending, the same instruction next
-- in both (the load rule: its residue reads it); a control instruction with nothing pending.
-- ★ `sinkC-sk`: the sinking gives such a pair, whatever its constants `ks`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List.Base
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Passes.Sunk (fmt : TargetNum) where

open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; _⨾_; vroom; jmp; brt; ret; leave; VBlock; vblock)
open import Once.LinCore.VCode.Compile.Sink fmt
  using (Kind; k-pure; k-no; kindI; loadI; passK; hops; place; placeIf; sinkC; sinkT; anyIn; constI; callI; trades)
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI)

private
  t≢f : true ≡ false → ⊥
  t≢f ()

  ∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧₁ true  e = refl
  ∧₁ false e = e

  ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧₂ true  e = e
  ∧₂ false ()

------------------------------------------------------------------------
-- 1. ★ THE RELATION
------------------------------------------------------------------------

-- a pending instruction passes `j`
Past : VIns ℕ → VIns ℕ → Set
Past i j = passK (kindI i) i j ≡ true

-- the code's control instruction
data Ctl : VCode ℕ → Set where
  c-jmp   : ∀ {l as} → Ctl (jmp l as)
  c-brt   : ∀ {t l₀ a₀ l₁ a₁} → Ctl (brt t l₀ a₀ l₁ a₁)
  c-ret   : ∀ {xs} → Ctl (ret xs)
  c-leave : Ctl leave

-- the same instruction next in both
data Next : VCode ℕ → VCode ℕ → Set where
  n-ins : ∀ {j c c′} → Next (j ⨾ c) (j ⨾ c′)
  n-ctl : ∀ {c} → Ctl c → Next c c
  -- (plan 0.159 step 4a) a room check put there (`Compile.CallRoom`): it owes nothing
  n-room : ∀ {n c c′} → Next c (vroom n ⨾ c′)

data Sk : List (VIns ℕ) → VCode ℕ → VCode ℕ → Set where
  ctl  : ∀ {c} → Ctl c → Sk [] c c
  push : ∀ {D i c c′} → kindI i ≡ k-pure → Sk (D ++ i ∷ []) c c′ → Sk D (i ⨾ c) c′
  pop  : ∀ D₁ {D₂ i c c′} → All (λ d → Past d i) D₁ → Sk (D₁ ++ D₂) c c′ → Sk (D₁ ++ i ∷ D₂) c (i ⨾ c′)
  step : ∀ {D j c c′} → loadI j ≡ false → All (λ d → Past d j) D → Sk D c c′ → Sk D (j ⨾ c) (j ⨾ c′)
  load : ∀ {j c c′} → loadI j ≡ true → Next c c′ → Sk [] c c′ → Sk [] (j ⨾ c) (j ⨾ c′)
  -- (plan 0.159 step 4a) a room check put in the second (`Compile.CallRoom`), anywhere: it moves no name and no memory
  room : ∀ {D n c c′} → Sk D c c′ → Sk D c (vroom n ⨾ c′)

------------------------------------------------------------------------
-- 2. ★ AN INSTRUCTION PLACED DOWN A CODE: before it, or past its first instruction
------------------------------------------------------------------------

data Placed (i : VIns ℕ) : VCode ℕ → VCode ℕ → Set where
  here : ∀ {c} → Placed i c (i ⨾ c)
  past : ∀ {j c r} → Past i j → Placed i c r → Placed i (j ⨾ c) (j ⨾ r)

private
  ifP : ∀ {A : Set} (P : A → Set) b {x y} → (b ≡ true → P x) → (b ≡ false → P y) → P (if b then x else y)
  ifP P true  t f = t refl
  ifP P false t f = f refl

  placeIf-placed : ∀ ks b i j c → (b ≡ true → Past i j) → Placed i c (place ks i c) → Placed i (j ⨾ c) (placeIf ks b i j c)
  placeIf-placed ks true  i j c p r = past (p refl) r
  placeIf-placed ks false i j c p r = here

place-placed : ∀ ks i c → Placed i c (place ks i c)
place-placed ks i (j ⨾ (j′ ⨾ c)) =
  ifP (Placed i (j ⨾ (j′ ⨾ c))) (hops ks i j j′)
    (λ h → let q = ∧₂ (anyIn (constI j) (useI j′)) (∧₂ (trades ks i ∨ not (Data.List.Base.null (constI i))) h) in past (∧₁ (passK (kindI i) i j) q) (past (∧₂ (passK (kindI i) i j) q) (place-placed ks i c)))
    (λ _ → placeIf-placed ks _ i j (j′ ⨾ c) (∧₁ (passK (kindI i) i j)) (place-placed ks i (j′ ⨾ c)))
place-placed ks i (j ⨾ jmp l as)            = placeIf-placed ks _ i j _ (∧₁ (passK (kindI i) i j)) here
place-placed ks i (j ⨾ brt t l₀ a₀ l₁ a₁)   = placeIf-placed ks _ i j _ (∧₁ (passK (kindI i) i j)) here
place-placed ks i (j ⨾ ret xs)              = placeIf-placed ks _ i j _ (∧₁ (passK (kindI i) i j)) here
place-placed ks i (j ⨾ leave)               = placeIf-placed ks _ i j _ (∧₁ (passK (kindI i) i j)) here
place-placed ks i (jmp l as)                = here
place-placed ks i (brt t l₀ a₀ l₁ a₁)       = here
place-placed ks i (ret xs)                  = here
place-placed ks i leave                     = here

------------------------------------------------------------------------
-- 3. ★ PLACED, IT IS PENDING, the oldest, until its place
------------------------------------------------------------------------

private
  -- nothing pending passes a load
  past-load : ∀ i j → Past i j → loadI j ≡ true → ⊥
  past-load i j p l = go (kindI i) p
    where
      go : ∀ k → passK k i j ≡ true → ⊥
      go k-pure q = t≢f (trans (sym (∧₂ (not (callI j ∧ Data.List.Base.null (constI i)))
                              (∧₂ (not (anyIn (defI j) (defI i))) (∧₂ (not (anyIn (defI j) (useI i))) (∧₂ (not (anyIn (defI i) (useI j))) q))))) (cong not l))
      go k-no   ()

placed-sk : ∀ {i D c c′ r} → Sk D c c′ → Placed i c′ r → Sk (i ∷ D) c r
placed-sk {i} s                here       = pop [] [] s
placed-sk (push k s)           (past q p) = push k (placed-sk s (past q p))
placed-sk (pop D₁ ps s)        (past q p) = pop (_ ∷ D₁) (q ∷ ps) (placed-sk s p)
placed-sk (step l ps s)        (past q p) = step l (q ∷ ps) (placed-sk s p)
placed-sk {i} (load {j} l n s) (past q p) = ⊥-elim (past-load i j q l)
placed-sk (room s)             (past q p) = room (placed-sk s p)

------------------------------------------------------------------------
-- 4. ★★ THE SINKING
------------------------------------------------------------------------

private
  -- an instruction that does not sink is placed where it was
  place-no : ∀ {i c c′ r} → kindI i ≡ k-no → loadI i ≡ false → Sk [] c c′ → Placed i c′ r → Sk [] (i ⨾ c) r
  place-no         k l s here               = step l [] s
  place-no {i}     k l s (past {j} q p)     = ⊥-elim (t≢f (sym (trans (cong (λ z → passK z i j) (sym k)) q)))

  sink1 : ∀ {i c c′ r} k → kindI i ≡ k → loadI i ≡ false → Sk [] c c′ → Placed i c′ r → Sk [] (i ⨾ c) r
  sink1 k-pure e l s p = push e (placed-sk s p)
  sink1 k-no   e l s p = place-no e l s p

sinkC-sk : ∀ ks c → Sk [] c (sinkC ks c)
sinkT-sk : ∀ ks c → Sk [] c (sinkT ks c)
sinkT-next : ∀ ks c → Next c (sinkT ks c)

sinkC-sk ks (i ⨾ c) =
  ifP (Sk [] (i ⨾ c)) (loadI i) (λ l → load l (sinkT-next ks c) (sinkT-sk ks c))
      (λ l → sink1 (kindI i) refl l (sinkC-sk ks c) (place-placed ks i (sinkC ks c)))
sinkC-sk ks (jmp l as)          = ctl c-jmp
sinkC-sk ks (brt t l₀ a₀ l₁ a₁) = ctl c-brt
sinkC-sk ks (ret xs)            = ctl c-ret
sinkC-sk ks leave               = ctl c-leave

sinkT-sk ks (i ⨾ c) = go (loadI i) refl
  where
    go : ∀ b → loadI i ≡ b → Sk [] (i ⨾ c) (i ⨾ (if b then sinkT ks c else sinkC ks c))
    go true  l = load l (sinkT-next ks c) (sinkT-sk ks c)
    go false l = step l [] (sinkC-sk ks c)
sinkT-sk ks (jmp l as)          = ctl c-jmp
sinkT-sk ks (brt t l₀ a₀ l₁ a₁) = ctl c-brt
sinkT-sk ks (ret xs)            = ctl c-ret
sinkT-sk ks leave               = ctl c-leave

sinkT-next ks (i ⨾ c)             = n-ins
sinkT-next ks (jmp l as)          = n-ctl c-jmp
sinkT-next ks (brt t l₀ a₀ l₁ a₁) = n-ctl c-brt
sinkT-next ks (ret xs)            = n-ctl c-ret
sinkT-next ks leave               = n-ctl c-leave

------------------------------------------------------------------------
-- 5. ★ BLOCKS
------------------------------------------------------------------------

data BlkR : VBlock ℕ → VBlock ℕ → Set where
  blkR : ∀ {ps c c′} → Sk [] c c′ → BlkR (vblock ps c) (vblock ps c′)

Blks : List (VBlock ℕ) → List (VBlock ℕ) → Set
Blks = Pointwise BlkR

-- a code as it is
refl-sk : ∀ c → Sk [] c c
refl-sk (i ⨾ c)             = go (loadI i) refl
  where
    nx : ∀ c → Next c c
    nx (i ⨾ c)             = n-ins
    nx (jmp l as)          = n-ctl c-jmp
    nx (brt t l₀ a₀ l₁ a₁) = n-ctl c-brt
    nx (ret xs)            = n-ctl c-ret
    nx leave               = n-ctl c-leave
    go : ∀ b → loadI i ≡ b → Sk [] (i ⨾ c) (i ⨾ c)
    go true  l = load l (nx c) (refl-sk c)
    go false l = step l [] (refl-sk c)
refl-sk (jmp l as)          = ctl c-jmp
refl-sk (brt t l₀ a₀ l₁ a₁) = ctl c-brt
refl-sk (ret xs)            = ctl c-ret
refl-sk leave               = ctl c-leave
