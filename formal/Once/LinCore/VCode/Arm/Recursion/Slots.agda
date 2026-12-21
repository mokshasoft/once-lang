-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Slots — plan 0.159 arm 2 B (R4c): ★ A NODE'S LAYER AS ITS FIELDS. A layer of a
-- flat `G` (`CoreRun.Flat`) is a row of fields, each a word (`sb`) or a child (`sk`) (`slots`), numbered as
-- `Recursion.Layer.layer` numbers them; its words (`VV`) are its fields' (`vv-slots`). Its cell (`vcons`: the last
-- word first, `Sim.Words.ordW`) holds field `j`'s word at `Lower.cellOff wC j` (`at-ord`), where the node function
-- loads it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥)
import Data.Bool.Base
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.Recursion.Slots (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mpair; mbase; mone)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW; lastW; initW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellLink)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)

------------------------------------------------------------------------
-- 1. A list's `j`th element
------------------------------------------------------------------------

nth : ∀ {X : Set} → List X → ℕ → Maybe X
nth []       j       = nothing
nth (x ∷ xs) zero    = just x
nth (x ∷ xs) (suc j) = nth xs j

nth-last : ∀ {X : Set} (x : X) xs → nth (x ∷ xs) (length xs) ≡ just (lastW x xs)
nth-last x []       = refl
nth-last x (y ∷ ys) = nth-last y ys

nth-init : ∀ {X : Set} (x : X) xs j → j < length xs → nth (initW x xs) j ≡ nth (x ∷ xs) j
nth-init x (y ∷ ys) zero    _         = refl
nth-init x (y ∷ ys) (suc j) (s≤s lt)  = nth-init y ys j lt

nth-++ˡ : ∀ {X : Set} (xs ys : List X) j → j < length xs → nth (xs ++ ys) j ≡ nth xs j
nth-++ˡ (x ∷ xs) ys zero    _        = refl
nth-++ˡ (x ∷ xs) ys (suc j) (s≤s lt) = nth-++ˡ xs ys j lt

nth-++ʳ : ∀ {X : Set} (xs ys : List X) j → nth (xs ++ ys) (length xs + j) ≡ nth ys j
nth-++ʳ []       ys j = refl
nth-++ʳ (x ∷ xs) ys j = nth-++ʳ xs ys j

nth-len : ∀ {X : Set} (xs : List X) {j x} → nth xs j ≡ just x → j < length xs
nth-len (y ∷ ys) {zero}  _ = s≤s z≤n
nth-len (y ∷ ys) {suc j} q = s≤s (nth-len ys q)

------------------------------------------------------------------------
-- 2. ★ A cell's words at their offsets
------------------------------------------------------------------------

module CellAt {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
              (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; At; cellLoc)
  open Lowering U ncty using (cellOff)

  at-get : ∀ {hp : HeapLocation → Maybe W} {c o} ws {k w} → At hp c o ws → nth ws k ≡ just w → hp (cellLoc c (o + k)) ≡ just w
  at-get {hp} {c} {o} (x ∷ xs) {zero}  (h , _) refl = subst (λ q → hp (cellLoc c q) ≡ just x) (sym (Data.Nat.Properties.+-identityʳ o)) h
  at-get {hp} {c} {o} (x ∷ xs) {suc k} {w} (_ , a) q =
    subst (λ q′ → hp (cellLoc c q′) ≡ just w) (sym (Data.Nat.Properties.+-suc o k)) (at-get {o = suc o} xs a q)

  private
    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

  -- ★ field `j` of a cell of the words `ws` (the last first), at `cellOff (length ws) j`
  at-ord : ∀ {hp : HeapLocation → Maybe W} {c} ws {j w} → At hp c 0 (ordW ws) → nth ws j ≡ just w → hp (cellLoc c (cellOff (length ws) j)) ≡ just w
  at-ord {hp} {c} (x ∷ xs) {j} {w} a q = by (suc j ≡ᵇ suc (length xs)) refl
    where
      lt : j < suc (length xs)
      lt = nth-len (x ∷ xs) q
      by : ∀ t → (suc j ≡ᵇ suc (length xs)) ≡ t → hp (cellLoc c (if t then cellLink else suc j)) ≡ just w
      by true  e = at-get (lastW x xs ∷ initW x xs) {zero} a (cong just (just-inj (trans (sym (nth-last x xs)) (subst (λ k → nth (x ∷ xs) k ≡ just w) jl q))))
        where
          jl : j ≡ length xs
          jl = Data.Nat.Properties.suc-injective (Data.Nat.Properties.≡ᵇ⇒≡ (suc j) (suc (length xs)) (subst Data.Bool.Base.T (sym e) _))
      by false e = at-get (lastW x xs ∷ initW x xs) {suc j} a (trans (nth-init x xs j jlt) q)
        where
          jne : ¬ (j ≡ length xs)
          jne eq = absurd (trans (sym (rf j)) (subst (λ k → (suc j ≡ᵇ suc k) ≡ false) (sym eq) e))
            where
              absurd : true ≡ false → ⊥
              absurd ()
              rf : ∀ n → (n ≡ᵇ n) ≡ true
              rf zero    = refl
              rf (suc n) = rf n
          jlt : j < length xs
          jlt = Data.Nat.Properties.≤∧≢⇒< (Data.Nat.Properties.≤-pred lt) jne

------------------------------------------------------------------------
-- 3. ★ A layer's fields: a word or a child each
------------------------------------------------------------------------

module SlotsOf {G : LF} where
  T : LTy
  T = μt (Kone ⊕f G)

  data Slot : Set where
    sb : ∀ {b} → ⟦ b ⟧b → Slot
    sk : MV T → Slot

  slots : ∀ {H} → Flat H → MV (LF∙ H T) → List Slot
  slots f-id v                    = sk v ∷ []
  slots f-one v                   = []
  slots f-b (mbase h)             = sb h ∷ []
  slots (f-pair fa fb) (mpair x y) = slots fa x ++ slots fb y

module View {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) {G : LF} (fG : Flat G) where
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; Rd; vone; vpair; vbase; vv-len)
  open SlotsOf {G}

  -- a field's word
  SW : Rd → Slot → W → Set
  SW R (sb h) w = w ≡ wordOf h
  SW R (sk v) w = VV R v (w ∷ [])

  data SWs (R : Rd) : List Slot → List W → Set where
    []  : SWs R [] []
    _∷_ : ∀ {s ss w ws} → SW R s w → SWs R ss ws → SWs R (s ∷ ss) (w ∷ ws)

  sws-++ : ∀ {R ss ws ss′ ws′} → SWs R ss ws → SWs R ss′ ws′ → SWs R (ss ++ ss′) (ws ++ ws′)
  sws-++ []       q = q
  sws-++ (s ∷ p) q = s ∷ sws-++ p q

  private
    one-word : ∀ {R} {v : MV T} {ws} → VV R v ws → Σ W λ w → ws ≡ w ∷ []
    one-word {ws = ws} vv = by ws (vv-len vv)
      where
        by : ∀ ws′ → length ws′ ≡ 1 → Σ W λ w → ws′ ≡ w ∷ []
        by (w ∷ []) _ = w , refl

  -- ★ a layer's words are its fields'
  vv-slots : ∀ {R H} (fH : Flat H) {x : MV (LF∙ H T)} {ws} → VV R x ws → SWs R (slots fH x) ws
  vv-slots {R} f-id {x} {ws} vv = by (one-word vv)
    where
      by : (Σ W λ w → ws ≡ w ∷ []) → SWs R (sk x ∷ []) ws
      by (w , e) = subst (SWs R (sk x ∷ [])) (sym e) (subst (VV R x) e vv ∷ [])
  vv-slots f-one vone = []
  vv-slots f-b vbase = refl ∷ []
  vv-slots (f-pair fa fb) (vpair p q) = sws-++ (vv-slots fa p) (vv-slots fb q)

  -- ★ field `j`'s word
  sws-nth : ∀ {R ss ws j s} → SWs R ss ws → nth ss j ≡ just s → Σ W λ w → (nth ws j ≡ just w) × SW R s w
  sws-nth {j = zero}  (p ∷ _)  refl = _ , refl , p
  sws-nth {j = suc j} (_ ∷ ps) q    = sws-nth ps q

  sws-len : ∀ {R ss ws} → SWs R ss ws → length ws ≡ length ss
  sws-len []       = refl
  sws-len (_ ∷ ps) = cong suc (sws-len ps)
