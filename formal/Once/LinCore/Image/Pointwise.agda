-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.Pointwise (was `PwImage`, T4b) — ★ D510 (b): a pointwise predicate on values
-- (`Core.Values.Pw` of a `PwAt`), lifted to the image's slots, stack,
-- configuration and saved frames: the value half of an image invariant.
-- `pw-shuffle` is the image's `pw-mv`: a shuffle keeps every such predicate.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.Image.Pointwise
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (_∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (MV; Pw; PwAt; module PwAt)
open import Once.LinCore.Image.Configurations fmt bw using (Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; see; tailˢ; seeAt; Cfg; _∥_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.Any as Any
open import Once.LinCore.Image.Machine fmt bw using (Insᴵ)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ; frm; _∷ⁱ_; Shuffle; sh-unpair; sh-pair; sh-swap; sh-unit; sh-untag; sh-untag₁; sh-tag₁; sh-elend; sh-eunlend; sh-elift; sh-epair; sh-efst; sh-esnd; sh-eout; sh-eoutq; sh-eapp; sh-epop; sh-eword; sh-openω; sh-copen; sh-copenν)

module _ (N : PwAt) where

  PwS : ∀ {S} → Stk S → Set
  PwS []ˢ       = ⊤
  PwS (v ∷ˢ os) = Pw N v × PwS os

  PwE : ∀ {Es} → Slots Es → Set
  PwE []ᵉ         = ⊤
  PwE (vw e es)   = Pw N e × PwE es
  PwE (ln e x es) = Pw N e × Pw N x × PwE es

  PwC : ∀ {sh} → Cfg sh → Set
  PwC (es ∥ os) = PwE es × PwS os

  -- a saved frame's values (its code is the invariant's code half)
  PwR : ∀ {U T} → Ret U T → Set
  PwR []ʳ             = ⊤
  PwR (frm k es os r) = PwE es × PwS os × PwR r
  PwR (k ∷ⁱ r)        = PwR r

  pw-see : ∀ {E Es} (es : Slots (E ∷ Es)) → PwE es → Pw N (see es)
  pw-see (vw e es)   (p , _)     = p
  pw-see (ln e x es) (p , q , _) = p , q

  pw-seen : ∀ {E Es} {es : Slots (E ∷ Es)} {v : MV E} → see es ≡ v → PwE es → Pw N v
  pw-seen {es = es} refl P = pw-see es P

  -- ★ a shuffle keeps the predicate: it only moves values, or views a part
  -- (a viewed cell's contents: `PwAt.unμ`/`unfn`/`unν`)
  pw-tail : ∀ {E Es} (es : Slots (E ∷ Es)) → PwE es → PwE (tailˢ es)
  pw-tail (vw _ es)   (_ , E)     = E
  pw-tail (ln _ _ es) (_ , _ , E) = E

  pw-seeAt : ∀ {T Es} (q : T ∈ Es) (es : Slots Es) → PwE es → Pw N (seeAt q es)
  pw-seeAt (Any.here refl) es E = pw-see es E
  pw-seeAt (Any.there q) (vw e es) E = pw-seeAt q es (pw-tail (vw e es) E)
  pw-seeAt (Any.there q) (ln e x es) E = pw-seeAt q es (pw-tail (ln e x es) E)

  pw-shuffle : ∀ {sh sh′} {ins : Insᴵ sh sh′} {m m′ t₀} → Shuffle ins m m′ t₀ → PwC m → PwC m′
  pw-shuffle sh-unpair (E , (a , b) , os) = E , a , b , os
  pw-shuffle sh-pair (E , a , b , os) = E , (a , b) , os
  pw-shuffle sh-swap (E , a , b , os) = E , b , a , os
  pw-shuffle sh-unit (E , os) = E , tt , os
  pw-shuffle sh-untag (E , xa , os) = E , xa , os
  pw-shuffle sh-untag₁ (E , x , os) = E , x , os
  pw-shuffle sh-tag₁ (E , x , os) = E , x , os
  pw-shuffle (sh-elend {es = es}) (E , (x , a) , os) = (pw-see es E , x , E) , a , os
  pw-shuffle sh-eunlend ((_ , x , E) , w , os) = E , (x , w) , os
  pw-shuffle sh-elift (E , os) = (tt , E) , os
  pw-shuffle (sh-epair {q = q} {es = es} eq) (E , os) =
    ((pw-see es E , proj₂ (subst (Pw N) eq (pw-seeAt q (tailˢ es) (pw-tail es E)))) , E) , os
  pw-shuffle (sh-efst eq) (E , os) = (proj₁ (pw-seen eq E) , E) , os
  pw-shuffle (sh-esnd eq) (E , os) = (proj₂ (pw-seen eq E) , E) , os
  pw-shuffle (sh-eout eq) (E , os) = (PwAt.unμ N (pw-seen eq E) , E) , os
  pw-shuffle (sh-eoutq eq) (E , os) = (PwAt.unμ N (pw-seen eq E) , E) , os
  pw-shuffle (sh-eapp eq) (E , os) = (pw-seen eq E , E) , os
  pw-shuffle sh-epop ((_ , E) , os) = E , os
  pw-shuffle (sh-eword eq) (E , _ , os) = E , pw-seen eq E , os
  pw-shuffle (sh-openω eq) (E , os) = (PwAt.unfn N (pw-seen eq E) , E) , os
  pw-shuffle (sh-copen eq) (E , os) = (PwAt.unfn N (pw-seen eq E) , E) , os
  pw-shuffle (sh-copenν eq) (E , os) = (PwAt.unν N (pw-seen eq E) , E) , os
