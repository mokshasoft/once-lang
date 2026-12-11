-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocOutlineLeaves — THE LEAF POINTS OF AN OUTLINED PROGRAM
-- (`CCC.Machine.LeafPoints`, plan 0.111 S4) are its routines' points: the
-- allocation routines reserve no slot, call nothing, jump nowhere and end in a
-- return (`AllocExpand.outline`). Every other entry is the program's own, whose
-- frames are rounded.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocOutlineLeaves {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Properties using (length-++)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (<⇒<ᵇ; +-suc; +-assoc; +-comm)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch; find-label; find-label-sound)
open import Once.CCC.Codegen.AllocExpand using (site-call; prim-routines)
open import Once.CCC.Codegen.AllocOutline {FS}
  using (RouI; ri-ae; ri-a; ri-r; ri-fe; ri-f; rou; site-same; module Out)
open import Once.CCC.Machine.LeafPoints {FS} using (Multiple; Falls; Leaves; Rounded; module Rounded)

private
  just-of : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
  just-of refl = refl

  fetch-< : ∀ (xs : AbstractTrace) r {j} → fetch xs r ≡ just j → r < length xs
  fetch-< []       r       ()
  fetch-< (x ∷ xs) zero    e = s≤s z≤n
  fetch-< (x ∷ xs) (suc r) e = s≤s (fetch-< xs r e)

  <ᵇ-true : ∀ {r n} → r < n → (r <ᵇ n) ≡ true
  <ᵇ-true {r} {n} lt = go (r <ᵇ n) (<⇒<ᵇ lt)
    where go : ∀ b → T b → b ≡ true
          go true _ = refl

  <ᵇ-past : ∀ n m → (n + m <ᵇ n) ≡ false
  <ᵇ-past zero    m = refl
  <ᵇ-past (suc n) m = <ᵇ-past n m

  -- a routine's instruction that falls through is not the routines' last
  rou-next : ∀ ks j {i} → fetch (prim-routines ks) j ≡ just i → Falls i → suc j < length (prim-routines ks)
  rou-next []       j () fa
  rou-next (k ∷ ks) zero refl fa = s≤s (s≤s z≤n)
  rou-next (k ∷ ks) (suc zero) refl fa = s≤s (s≤s (s≤s z≤n))
  rou-next (k ∷ ks) (suc (suc zero)) refl fa = ⊥-elim (proj₁ (proj₂ fa) 0 refl)
  rou-next (k ∷ ks) (suc (suc (suc zero))) refl fa = s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))
  rou-next (k ∷ ks) (suc (suc (suc (suc zero)))) refl fa = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
  rou-next (k ∷ ks) (suc (suc (suc (suc (suc zero))))) refl fa = ⊥-elim (proj₁ (proj₂ fa) 0 refl)
  rou-next (k ∷ ks) (suc (suc (suc (suc (suc (suc j)))))) e fa = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (rou-next ks j e fa))))))

module _ (ks : List ℕ) (b₀ rsv : ℕ) (T₀ : AbstractTrace) where
  open Out ks b₀ rsv T₀

  private
    size = length (prim-routines ks)

    lf : ℕ → Bool
    lf zero          = false
    lf (suc zero)    = false
    lf (suc (suc j)) = j <ᵇ size

    -- past the routines
    out : ∀ m → lf (suc (suc (size + m))) ≡ false
    out m = <ᵇ-past size m

    own-at : ∀ q → Σ ℕ λ m → d + suc q ≡ suc (suc (size + m))
    own-at q = suc q , eq
      where
        eq : d + suc q ≡ suc (suc (size + suc q))
        eq = trans (cong (λ z → suc z + suc q) (length-++ (prim-routines ks))) (cong suc (trans (+-assoc size 1 (suc q)) (+-suc size (suc q))))

    own-lf : ∀ q → lf (d + suc q) ≡ false
    own-lf q = let (m , e) = own-at q in trans (cong lf e) (out m)

    own-lf′ : ∀ q → lf (suc (d + suc q)) ≡ false
    own-lf′ q = trans (cong lf (sym (+-suc d (suc q)))) (own-lf (suc q))

    lab-lf : lf (suc (suc size)) ≡ false
    lab-lf = trans (cong (λ z → lf (suc (suc z))) (sym (+-comm size 0))) (out 0)

    lab-lf′ : lf (suc (suc (suc size))) ≡ false
    lab-lf′ = trans (cong (λ z → lf (suc (suc z))) (+-comm 1 size)) (out 1)

    -- a point off the routines, and the next
    off-rou : ∀ {p i} → WhereP′ p i → (∀ j → p ≡ suc (suc j) → fetch (prim-routines ks) j ≡ just i → ⊥) → lf p ≡ false
    off-rou (w-start refl _)        nr = refl
    off-rou (w-jmp refl _)          nr = refl
    off-rou (w-rou j e f)           nr = ⊥-elim (nr j e f)
    off-rou (w-lab refl _)          nr = lab-lf
    off-rou (w-own q i′ refl _ _)   nr = own-lf q

    no-call : ∀ {i} → RouI ks i → CallI i → ⊥
    no-call (ri-ae _ _) ()
    no-call (ri-a _ _)  ()
    no-call ri-r        ()
    no-call (ri-fe _ _) ()
    no-call (ri-f _ _)  ()

    no-sigop : ∀ {X Y} {si : SigOpInfo X Y} → RouI ks (instr-sigop si) → ⊥
    no-sigop ()

    no-label : ∀ {i l} → RouI ks i → once-label-of i ≡ just l → ⊥
    no-label (ri-ae _ _) ()
    no-label (ri-a _ _)  ()
    no-label ri-r        ()
    no-label (ri-fe _ _) ()
    no-label (ri-f _ _)  ()

  -- ★ the outlined program's leaf points
  leaves : ∀ {A} → Rounded A P → Leaves A P′
  leaves {A} R = record
    { leaf     = lf
    ; lf-entry = λ k m b e l → entry k (where-P′ k _ e) m b refl l
    ; lf-start = λ k b r e → start k (where-P′ k _ e) b r refl
    ; lf-clos  = λ k e → off-rou (where-P′ k _ e) (λ j _ f → no-call (rou ks j _ f) tt)
    ; lf-fn    = λ k g j e l _ → ⊥-elim (t≢f (trans (sym l) (off-rou (where-P′ k _ e) (λ q _ f → no-call (rou ks q _ f) tt))))
    ; lf-sigop = λ k si _ e → off-rou (where-P′ k _ e) (λ j _ f → no-sigop (rou ks j _ f))
    ; lf-fall  = λ k i e fa → fall k i (where-P′ k i e) fa
    ; lf-jump  = λ k i l j e lb fl →
        trans (off-rou (where-P′ j _ (find-label-sound P′ l j fl)) (λ q _ f → no-label (rou ks q _ f) refl))
              (sym (off-rou (where-P′ k i e) (λ q _ f → no-label (rou ks q i f) lb))) }
    where
      t≢f : true ≡ false → ⊥
      t≢f ()
      entry : ∀ k {i} → WhereP′ k i → ∀ m b → i ≡ instr-ctrl (c-entry m b) → lf k ≡ false → Multiple (suc A) (suc b)
      entry k (w-start _ refl)     m b () l
      entry k (w-jmp _ refl)       m b () l
      entry k (w-rou j refl f)     m b refl l = ⊥-elim (t≢f (trans (sym (<ᵇ-true (fetch-< (prim-routines ks) j f))) l))
      entry k (w-lab _ refl)       m b () l
      entry k (w-own q i′ _ ft ei) m b refl l = Rounded.r-entry R (suc q) m b (trans ft (cong just (site-same ei (λ f ()))))
      start : ∀ k {i} → WhereP′ k i → ∀ b r → i ≡ instr-ctrl (c-start b r) → (lf k ≡ false) × Multiple (suc A) b
      start k (w-start refl e)     b r e′ = refl , Rounded.r-start R 0 b r (cong just (trans (sym e) e′))
      start k (w-jmp _ refl)       b r ()
      start k (w-rou j _ f)        b r refl = ⊥-elim (no-start (rou ks j _ f))
        where no-start : ∀ {b r} → RouI ks (instr-ctrl (c-start b r)) → ⊥
              no-start ()
      start k (w-lab _ refl)       b r ()
      start k (w-own q i′ e ft ei) b r refl = trans (cong lf e) (own-lf q) , Rounded.r-start R (suc q) b r (trans ft (cong just (site-same ei (λ f ()))))
      fall : ∀ k i → WhereP′ k i → Falls i → lf (suc k) ≡ lf k
      fall k i (w-start refl _)      fa = refl
      fall k i (w-jmp _ refl)        fa = ⊥-elim (proj₁ fa _ refl)
      fall k i (w-rou j refl f)      fa = trans (<ᵇ-true (rou-next ks j f fa)) (sym (<ᵇ-true (fetch-< (prim-routines ks) j f)))
      fall k i (w-lab refl _)        fa = trans lab-lf′ (sym lab-lf)
      fall k i (w-own q i′ refl _ _) fa = trans (own-lf′ q) (sym (own-lf q))
