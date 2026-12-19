------------------------------------------------------------------------
-- (plan 0.165 C1 / plan 0.159) A comparison read off a flags machine's `cmp a, b`: its equal flag
-- (`a ≡ᵇ b`, ZF) and its signed-less flag (`a <ˢ b`, SF ≠ OF). On the words of the width the greater
-- is neither (`gt-flags`), so each `cmp-word` is a Boolean of the two flags, which is how an arch's
-- condition codes read it.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _≡ᵇ_; zero; suc)

module Once.Arith.Machine.CmpFlags (bits : ℕ) where

open import Data.Bool.Base using (Bool; true; false; not; _∨_; T)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Nat.Properties using (≡⇒≡ᵇ; ≡ᵇ⇒≡; <⇒≤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
import Once.Word
open import Once.Spec.Word using (module Width)
open import Once.Spec.Theory using (module Laws)
open import Once.Metatheory.Numbers.Int bits using (V; orderLaws)

open Width bits using (_<ˢ_; _⊖_; _⊕_)
open Laws V using (module OrderLaws)

private
  ≡T : ∀ {b} → b ≡ true → T b
  ≡T refl = tt

  T≡ : ∀ {b} → T b → b ≡ true
  T≡ {true} _ = refl

  ¬≡ : ∀ {b} → (b ≡ true → ⊥) → b ≡ false
  ¬≡ {true}  n = ⊥-elim (n refl)
  ¬≡ {false} _ = refl

  f≢t : false ≡ true → ⊥
  f≢t ()

  -- exactly one of the three, as Booleans
  one-of : ∀ L E G → (L ≡ true → G ≡ false) → (E ≡ true → G ≡ false) → (L ≡ false → E ≡ false → G ≡ true)
         → G ≡ not (L ∨ E)
  one-of true  E     G l e n = l refl
  one-of false true  G l e n = e refl
  one-of false false G l e n = n refl refl

  lt-not-gt : ∀ a b → V a → V b → (a <ˢ b) ≡ true → (b <ˢ a) ≡ false
  lt-not-gt a b va vb l =
    ¬≡ (λ g → OrderLaws.irrefl orderLaws va (OrderLaws.trans orderLaws va vb va (≡T l) (≡T g)))

  eq-not-gt : ∀ a b → V a → (a ≡ᵇ b) ≡ true → (b <ˢ a) ≡ false
  eq-not-gt a b va e =
    ¬≡ (λ g → OrderLaws.irrefl orderLaws va (subst (λ y → T (y <ˢ a)) (sym (≡ᵇ⇒≡ a b (≡T e))) (≡T g)))

  neither-gt : ∀ a b → (a <ˢ b) ≡ false → (a ≡ᵇ b) ≡ false → T (a <ˢ b) ⊎ (a ≡ b ⊎ T (b <ˢ a)) → (b <ˢ a) ≡ true
  neither-gt a b l e (inj₁ p)        = ⊥-elim (f≢t (trans (sym l) (T≡ p)))
  neither-gt a b l e (inj₂ (inj₁ q)) = ⊥-elim (f≢t (trans (sym e) (T≡ (≡⇒≡ᵇ a b q))))
  neither-gt a b l e (inj₂ (inj₂ g)) = T≡ g

-- the greater: neither less nor equal
gt-flags : ∀ a b → V a → V b → (b <ˢ a) ≡ not ((a <ˢ b) ∨ (a ≡ᵇ b))
gt-flags a b va vb =
  one-of (a <ˢ b) (a ≡ᵇ b) (b <ˢ a) (lt-not-gt a b va vb) (eq-not-gt a b va)
         (λ l e → neither-gt a b l e (OrderLaws.total orderLaws va vb))

-- (plan 0.159) the difference of two words is zero exactly where they are equal: a machine that compares
-- by subtracting (riscv64's `sub; seqz`, `sub; snez`) reads `a ≡ᵇ b` so
private
  sz-f : ∀ a b → V a → V b → (a ≡ᵇ b) ≡ false → ∀ d → a ⊖ b ≡ d → (d ≡ᵇ 0) ≡ false
  sz-f a b va vb e (suc k) _ = refl
  sz-f a b va vb e zero    p =
    ⊥-elim (f≢t (trans (sym e) (T≡ (≡⇒≡ᵇ a b
      (trans (sym (Once.Word.WidthLaws.⊖⊕-cancel bits a b va (<⇒≤ vb)))
             (trans (cong (_⊕ b) p) (Once.Word.WidthLaws.norm-id bits vb)))))))

  sz : ∀ a b → V a → V b → ∀ x → (a ≡ᵇ b) ≡ x → ((a ⊖ b) ≡ᵇ 0) ≡ x
  sz a b va vb true  e = cong (_≡ᵇ 0) (trans (cong (a ⊖_) (sym (≡ᵇ⇒≡ a b (≡T e)))) (Once.Word.WidthLaws.⊖-self bits a va))
  sz a b va vb false e = sz-f a b va vb e (a ⊖ b) refl

sub-zero : ∀ a b → V a → V b → ((a ⊖ b) ≡ᵇ 0) ≡ (a ≡ᵇ b)
sub-zero a b va vb = sz a b va vb (a ≡ᵇ b) refl
