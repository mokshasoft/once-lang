-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.LiveFunctions — plan 0.159, before P1 (unproved): ONLY THE FUNCTIONS `main` REACHES.
--
-- The image has a function per key of its universe (`Lower.ProgramV.vprog`), and once a fold is its own loop
-- (`Emit.pickLoops`) most of them are called by nothing: the algebras, the copies and frees a loop does itself.
-- `liveFns mainF fs` keeps, in their order, those reached from `mainF`. A function is named in three instructions
-- only: a call (`vcall`, `vcallt`) and a code address (`vcode`, a closure's words). No instruction of a function
-- that stays changes.
--
-- As `FreeFunctions`: a search, then a CHECK of what it found (`closed`: no function that stays names one
-- dropped); if it fails, every function stays. A proof reads the check only.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.LiveFunctions (fmt : TargetNum) where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap; filterᵇ; length; map)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk; LabelId; module LabelId)
open import Once.Spec.Name using (CanonicalName; canonical)
open import Once.LinCore.VCode.Compile.FreeFunctions fmt using (eqStrs)
open import Once.LinCore.VCode.Syntax fmt
  using (VFun; module VFun; VBlock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave; vcall; vcallt; vcode)

-- the functions an instruction names
refsI : VIns ℕ → List EntryId
refsI (vcall g _ _)  = e-fn g ∷ []
refsI (vcallt g _ _) = e-fn g ∷ []
refsI (vcode _ ℓ)    = e-thunk ℓ ∷ []
{-# CATCHALL #-}
refsI _              = []

refsC : VCode ℕ → List EntryId
refsC (i ⨾ c)         = refsI i ++ refsC c
refsC (jmp _ _)       = []
refsC (brt _ _ _ _ _) = []
refsC (ret _)         = []
refsC leave           = []

refsF : VFun ℕ → List EntryId
refsF f = refsC (VFun.entry f) ++ concatMap (λ b → refsC (VBlock.body b)) (VFun.blocks f)

-- names compared by the strings' primitive equality (`FreeFunctions.eqStrs`)
eqNats : List ℕ → List ℕ → Bool
eqNats []       []       = true
eqNats (m ∷ ms) (n ∷ ns) = (m ≡ᵇ n) ∧ eqNats ms ns
eqNats []       (_ ∷ _)  = false
eqNats (_ ∷ _)  []       = false

eqCanon : CanonicalName → CanonicalName → Bool
eqCanon (canonical ps) (canonical qs) = eqStrs ps qs

eqRef : EntryId → EntryId → Bool
eqRef (e-fn f)    (e-fn g)    = eqCanon f g
eqRef (e-thunk a) (e-thunk b) = (LabelId.idx a ≡ᵇ LabelId.idx b) ∧ eqNats (LabelId.path a) (LabelId.path b)
                                ∧ eqCanon (LabelId.owner a) (LabelId.owner b)
eqRef (e-fn _)    (e-thunk _) = false
eqRef (e-thunk _) (e-fn _)    = false

-- a function, and whether it is reached
Mark : Set
Mark = Bool × VFun ℕ

hit : EntryId → Mark → Bool
hit r (b , f) = not b ∧ eqRef r (VFun.name f)

-- the search: a name to visit marks its functions and adds the names they hold
visit : ℕ → List EntryId → List Mark → List Mark
visit zero    rs       ms = ms
visit (suc n) []       ms = ms
visit (suc n) (r ∷ rs) ms =
  visit n (concatMap (λ m → refsF (proj₂ m)) (filterᵇ (hit r) ms) ++ rs) (map (λ m → (proj₁ m ∨ hit r m) , proj₂ m) ms)

-- each function's names are added once, so as many steps as there are names, and one
marks : VFun ℕ → List (VFun ℕ) → List Mark
marks mainF fs = visit (suc (length (concatMap refsF (mainF ∷ fs)))) (refsF mainF) (map (λ f → false , f) fs)

kept dropped : List Mark → List (VFun ℕ)
kept ms    = map proj₂ (filterᵇ proj₁ ms)
dropped ms = map proj₂ (filterᵇ (λ m → not (proj₁ m)) ms)

-- ★ the check: no function that stays names one dropped
closed : List EntryId → List (VFun ℕ) → Bool
closed rs ds = not (any (λ d → any (eqRef (VFun.name d)) rs) ds)

checked : VFun ℕ → List (VFun ℕ) → List Mark → List (VFun ℕ)
checked mainF fs ms = if closed (concatMap refsF (mainF ∷ kept ms)) (dropped ms) then kept ms else fs

-- ★★ the functions `mainF` reaches
liveFns : VFun ℕ → List (VFun ℕ) → List (VFun ℕ)
liveFns mainF fs = checked mainF fs (marks mainF fs)
