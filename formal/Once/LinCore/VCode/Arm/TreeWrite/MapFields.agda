-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapFields — plan 0.159, the other tree walks, map B14a: ★ A WRITTEN LAYER, FIELD
-- BY FIELD. Where a layer's normal form has fields (`Recognise.Tree.fieldsOf`), what it stands for is a layer whose
-- every field stands for that field's term (`mt-fields`, over the layer's slots `Recursion.Slots.SlotsOf.slots`): a
-- word field the term's word, a child field the term's tree. Read at a field's number (`fmts-nth`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Membership.Propositional.Properties
import Data.Nat.Properties
import Data.List.Properties
import Once.LinCore.VCode.Arm.TreeWalk.Fields
import Data.Nat
import Data.Empty
import Data.Product.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.TreeWrite.MapFields (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; Bt; μt; Kone; _⊕f_; ⟦_⟧)
open import Once.LinCore.Core.FlatTypes using (int)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-pair; sv-var; sv-unit; sv-inl; sv-inr; sv-hidden; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (fieldsOf; kidsOf; has; layIn)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; Mt; m-pair; m-var; m-hidden; m-op; m-condˡ; m-condʳ; m-app)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mbase)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS₀; σS; atW)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (layInSyms)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (layInT; σT₀; σT)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL; nth-++ˡ; nth-++ʳ)

private
  -- (two independent reads, then their join)
  bind2 : ∀ {A : Set} (ma : Maybe (List A)) (mb : Maybe (List A)) {c : List A}
        → (ma >>= λ as → mb >>= λ bs → just (as ++ bs)) ≡ just c
        → Σ (List A) λ as → Σ (List A) λ bs → (ma ≡ just as) × (mb ≡ just bs) × (c ≡ as ++ bs)
  bind2 (just as) (just bs) refl = as , bs , refl , refl , refl
  bind2 (just as) nothing ()
  bind2 nothing mb ()

  ∨-l : ∀ {a b} → a ∨ b ≡ false → a ≡ false
  ∨-l {false} _ = refl

  ∨-r : ∀ {a b} → a ∨ b ≡ false → b ≡ false
  ∨-r {false} e = e

  -- (a list's `has` over a join)
  has-++ : ∀ (xs ys : List ℕ) k → has (xs ++ ys) k ≡ false → (has xs k ≡ false) × (has ys k ≡ false)
  has-++ []       ys k e = refl , e
  has-++ (x ∷ xs) ys k e = by (Data.Nat._≡ᵇ_ k x) refl
    where
      by : ∀ b → Data.Nat._≡ᵇ_ k x ≡ b → (has (x ∷ xs) k ≡ false) × (has ys k ≡ false)
      by false q = let r = has-++ xs ys k (∨-r {Data.Nat._≡ᵇ_ k x} e) in trans (cong (_∨ has xs k) q) (Data.Product.Base.proj₁ r) , proj₂ r
      by true  q = Data.Empty.⊥-elim (t≢f (trans (sym q) (∨-l {Data.Nat._≡ᵇ_ k x} e)))
        where
          t≢f : true ≡ false → Data.Empty.⊥
          t≢f ()

  ≡ᵇ-refl : ∀ k → Data.Nat._≡ᵇ_ k k ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc k) = ≡ᵇ-refl k

  has-++ˡ′ : ∀ (xs ys : List ℕ) k → has xs k ≡ true → has (xs ++ ys) k ≡ true
  has-++ˡ′ (x ∷ xs) ys k h = by (Data.Nat._≡ᵇ_ k x) h
    where
      by : ∀ b → b ∨ has xs k ≡ true → b ∨ has (xs ++ ys) k ≡ true
      by true  _ = refl
      by false h′ = has-++ˡ′ xs ys k h′

  has-++ʳ′ : ∀ (xs ys : List ℕ) k → has ys k ≡ true → has (xs ++ ys) k ≡ true
  has-++ʳ′ []       ys k h = h
  has-++ʳ′ (x ∷ xs) ys k h = by (Data.Nat._≡ᵇ_ k x)
    where
      by : ∀ b → b ∨ has (xs ++ ys) k ≡ true
      by true  = refl
      by false = has-++ʳ′ xs ys k h

-- ★ a layer's fields: as many as its numbering's
fields-len : ∀ {H} (fH : Flat H) i (y : SV) {fs : List SV} → fieldsOf H y ≡ just fs → proj₂ (layIn H i) ≡ i + length fs
fields-len f-id i y refl = sym (Data.Nat.Properties.+-comm i 1)
fields-len f-one i y refl = sym (Data.Nat.Properties.+-identityʳ i)
fields-len f-b i y refl = sym (Data.Nat.Properties.+-comm i 1)
fields-len (f-pair {G₁} {H₁} fa fb) i (sv-pair a c) {fs} eq = by (bind2 (fieldsOf G₁ a) (fieldsOf H₁ c) eq)
  where
    by : (Σ (List SV) λ as → Σ (List SV) λ bs → (fieldsOf G₁ a ≡ just as) × (fieldsOf H₁ c ≡ just bs) × (fs ≡ as ++ bs))
       → proj₂ (layIn H₁ (proj₂ (layIn G₁ i))) ≡ i + length fs
    by (as , bs , ea , eb , refl) =
      trans (fields-len fb (proj₂ (layIn G₁ i)) c eb)
        (trans (cong (_+ length bs) (fields-len fa i a ea))
          (trans (Data.Nat.Properties.+-assoc i (length as) (length bs)) (cong (i +_) (sym (Data.List.Properties.length-++ as)))))
fields-len (f-pair fa fb) i sv-unit ()
fields-len (f-pair fa fb) i (sv-inl _) ()
fields-len (f-pair fa fb) i (sv-inr _) ()
fields-len (f-pair fa fb) i (sv-var _) ()
fields-len (f-pair fa fb) i sv-hidden ()
fields-len (f-pair fa fb) i (sv-lit _) ()
fields-len (f-pair fa fb) i (sv-op _ _) ()
fields-len (f-pair fa fb) i (sv-lam1 _ _ _) ()
fields-len (f-pair fa fb) i (sv-lamω _ _ _) ()
fields-len (f-pair fa fb) i (sv-lamωᶜ _ _ _) ()
fields-len (f-pair fa fb) i (sv-ct _) ()
fields-len (f-pair fa fb) i (sv-in _) ()
fields-len (f-pair fa fb) i (sv-cond _ _ _) ()
fields-len (f-pair fa fb) i (sv-app _ _) ()

module MF {G : LF} where
  open SlotsOf {G} using (T; Slot; sb; sk; slots)

  -- a field's term and its slot
  FMt : Asg → SV → Slot → Set
  FMt σ e (sb {b} h) = Mt σ e (Bt b) (mbase h)
  FMt σ e (sk v)     = Mt σ e T v

  data FMts (σ : Asg) : List SV → List Slot → Set where
    []  : FMts σ [] []
    _∷_ : ∀ {e es s ss} → FMt σ e s → FMts σ es ss → FMts σ (e ∷ es) (s ∷ ss)

  fmts-++ : ∀ {σ es ss es′ ss′} → FMts σ es ss → FMts σ es′ ss′ → FMts σ (es ++ es′) (ss ++ ss′)
  fmts-++ []       q = q
  fmts-++ (m ∷ ms) q = m ∷ fmts-++ ms q

  -- ★ a layer whose normal form has fields: each field stands for its term
  mt-fields : ∀ {σ H} (fH : Flat H) {y : SV} {fs : List SV} {p : MV (LF∙ H T)}
            → fieldsOf H y ≡ just fs → Mt σ y (LF∙ H T) p → FMts σ fs (slots fH p)
  mt-fields f-id refl m = m ∷ []
  mt-fields f-one refl m = []
  mt-fields (f-b {b}) {p = mbase h} refl m = m ∷ []
  mt-fields {H = _} (f-pair {G₁} {H₁} fa fb) {sv-pair a c} {fs} {mpair x z} eq (m-pair ma mc) = by (bind2 (fieldsOf G₁ a) (fieldsOf H₁ c) eq)
    where
      by : (Σ (List SV) λ as → Σ (List SV) λ bs → (fieldsOf G₁ a ≡ just as) × (fieldsOf H₁ c ≡ just bs) × (fs ≡ as ++ bs))
         → FMts _ fs (slots fa x ++ slots fb z)
      by (as , bs , ea , eb , refl) = fmts-++ (mt-fields fa ea ma) (mt-fields fb eb mc)
  mt-fields (f-pair fa fb) () (m-var _)
  mt-fields (f-pair fa fb) () m-hidden
  mt-fields (f-pair fa fb) () (m-op _ _ _ _)
  mt-fields (f-pair fa fb) () (m-condˡ _ _)
  mt-fields (f-pair fa fb) () (m-condʳ _ _)
  mt-fields (f-pair fa fb) () (m-app _ _ _)

  -- ★ field `j`'s term stands for field `j`
  fmts-nth : ∀ {σ es ss j e s} → FMts σ es ss → nth es j ≡ just e → nth ss j ≡ just s → FMt σ e s
  fmts-nth {j = zero}  (m ∷ _)  refl refl = m
  fmts-nth {j = suc j} (_ ∷ ms) p    q    = fmts-nth ms p q

  -- two layers' words the same (their children any)
  SameB : ∀ {H} → Flat H → MV (LF∙ H T) → MV (LF∙ H (Bt int)) → Set
  SameB f-id _ _                           = ⊤
  SameB f-one _ _                          = ⊤
  SameB f-b (mbase h) (mbase h′)           = h ≡ h′
  SameB (f-pair fa fb) (mpair x y) (mpair x′ y′) = SameB fa x x′ × SameB fb y y′

  -- ★ a word field's symbol, as the core numbers a layer, is the machine's for a layer of the same words
  own-tr : ∀ {H} (fH : Flat H) i (yT : MV (LF∙ H T)) (yS : MV (LF∙ H (Bt int))) → SameB fH yT yS
         → ∀ {k A d} → (k , (A , d)) ∈ layInT fH i yT → has (kidsOf H i) k ≡ false → σS₀ (layInSyms fH i yS) k A d
  own-tr f-id i yT yS _ (here refl) hk = Data.Empty.⊥-elim (t≢f (trans (sym (cong (_∨ false) (≡ᵇ-refl i))) hk))
    where
      t≢f : true ≡ false → Data.Empty.⊥
      t≢f ()
  own-tr f-id i yT yS _ (there ()) hk
  own-tr f-one i yT yS _ () hk
  own-tr (f-b {b}) i (mbase h) (mbase h′) refl (here refl) hk = 0 , (b , h) , here refl , refl
  own-tr (f-b {b}) i (mbase h) (mbase h′) refl (there ()) hk
  own-tr (f-pair {G₁} {H₁} fa fb) i (mpair x y) (mpair x′ y′) (sx , sy) {k} m hk =
    by (Data.List.Membership.Propositional.Properties.∈-++⁻ (layInT fa i x) m) (has-++ (kidsOf G₁ i) (kidsOf H₁ (proj₂ (layIn G₁ i))) k hk)
    where
      by : _ → _ → σS₀ (layInSyms fa i x′ ++ layInSyms fb (proj₂ (layIn G₁ i)) y′) k _ _
      by (inj₁ mx) (hx , hy) = let (z , bh , mm , aw) = own-tr fa i x x′ sx mx hx
                                             in z , bh , Data.List.Membership.Propositional.Properties.∈-++⁺ˡ mm , aw
      by (inj₂ my) (hx , hy) = let (z , bh , mm , aw) = own-tr fb (proj₂ (layIn G₁ i)) y y′ sy my hy
                                             in z , bh , Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (layInSyms fa i x′) mm , aw

  -- ★ a child's symbol, as the core numbers a layer: its field's slot, the symbol that slot's tree
  kid-entry : ∀ {H} (fH : Flat H) i (y : MV (LF∙ H T)) {k d} → (k , (T , d)) ∈ layInT fH i y
            → Σ ℕ λ j → (k ≡ i + j) × (Σ (MV T) λ v → (nth (slots fH y) j ≡ just (sk v)) × (d ≡ er v))
  kid-entry f-id i y (here refl) = 0 , sym (Data.Nat.Properties.+-identityʳ i) , y , refl , refl
  kid-entry f-id i y (there ())
  kid-entry f-one i y ()
  kid-entry f-b i (mbase h) (here ())
  kid-entry f-b i (mbase h) (there ())
  kid-entry (f-pair {G₁} fa fb) i (mpair x z) {k} m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (layInT fa i x) m)
    where
      by : _ → Σ ℕ λ j → (k ≡ i + j) × (Σ (MV T) λ v → (nth (slots fa x ++ slots fb z) j ≡ just (sk v)) × (_ ≡ er v))
      by (inj₁ mx) = let (j , e , v , nv , dv) = kid-entry fa i x mx in j , e , v , nth-++ˡ (slots fa x) (slots fb z) nv , dv
      by (inj₂ mz) =
        let (j , e , v , nv , dv) = kid-entry fb (proj₂ (layIn G₁ i)) z mz
            L = length (slots fa x)
        in L + j
         , trans e (trans (cong (_+ j) (FL.layIn-len fa i x)) (Data.Nat.Properties.+-assoc i L j))
         , v , trans (nth-++ʳ (slots fa x) (slots fb z) j) nv , dv

  -- ★ a word's symbol in the layer's numbering: at a word's slot, its word
  own-entry : ∀ {H} (fH : Flat H) i (y : MV (LF∙ H T)) {k b d} → (k , (Bt b , d)) ∈ layInT fH i y
            → Σ ℕ λ j → (k ≡ i + j) × (Σ ⟦ b ⟧b λ h → (nth (slots fH y) j ≡ just (sb {b} h)) × (d ≡ h))
  own-entry f-id i y (here ())
  own-entry f-id i y (there ())
  own-entry f-one i y ()
  own-entry f-b i (mbase h) (here refl) = 0 , sym (Data.Nat.Properties.+-identityʳ i) , h , refl , refl
  own-entry f-b i (mbase h) (there ())
  own-entry (f-pair {G₁} fa fb) i (mpair x z) {k} {b} m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (layInT fa i x) m)
    where
      by : _ → Σ ℕ λ j → (k ≡ i + j) × (Σ ⟦ b ⟧b λ h → (nth (slots fa x ++ slots fb z) j ≡ just (sb {b} h)) × (_ ≡ h))
      by (inj₁ mx) = let (j , e , h , nh , dh) = own-entry fa i x mx in j , e , h , nth-++ˡ (slots fa x) (slots fb z) nh , dh
      by (inj₂ mz) =
        let (j , e , h , nh , dh) = own-entry fb (proj₂ (layIn G₁ i)) z mz
            L = length (slots fa x)
        in L + j
         , trans e (trans (cong (_+ j) (FL.layIn-len fa i x)) (Data.Nat.Properties.+-assoc i L j))
         , h , trans (nth-++ʳ (slots fa x) (slots fb z) j) nh , dh

  fmts-len : ∀ {σ es ss} → FMts σ es ss → length es ≡ length ss
  fmts-len []       = refl
  fmts-len (_ ∷ ms) = cong suc (fmts-len ms)

  -- ★ a tree's slot is at a child's number
  sk-kid : ∀ {H} (fH : Flat H) i (x : MV (LF∙ H T)) {j v} → nth (slots fH x) j ≡ just (sk v) → has (kidsOf H i) (i + j) ≡ true
  sk-kid f-id i x {zero} refl = subst (λ z → (z Data.Nat.≡ᵇ i) ∨ false ≡ true) (sym (Data.Nat.Properties.+-identityʳ i)) (cong (_∨ false) (≡ᵇ-refl i))
  sk-kid f-id i x {suc j} ()
  sk-kid f-one i x ()
  sk-kid f-b i (mbase h) {zero} ()
  sk-kid f-b i (mbase h) {suc j} ()
  sk-kid (f-pair {G₁} {H₁} fa fb) i (mpair x z) {j} q =
    by (Once.LinCore.VCode.Arm.TreeWalk.Fields.nth-++⁻ fmt ans bw (slots fa x) (slots fb z) j q)
    where
      by : _ → has (kidsOf G₁ i ++ kidsOf H₁ (proj₂ (layIn G₁ i))) (i + j) ≡ true
      by (inj₁ a) = has-++ˡ′ (kidsOf G₁ i) _ (i + j) (sk-kid fa i x a)
      by (inj₂ (j′ , e , b)) =
        has-++ʳ′ (kidsOf G₁ i) _ (i + j)
          (subst (λ w → has (kidsOf H₁ (proj₂ (layIn G₁ i))) w ≡ true)
                 (trans (cong (_+ j′) (FL.layIn-len fa i x)) (trans (Data.Nat.Properties.+-assoc i _ j′) (cong (i +_) (sym e))))
                 (sk-kid fb (proj₂ (layIn G₁ i)) z b))
