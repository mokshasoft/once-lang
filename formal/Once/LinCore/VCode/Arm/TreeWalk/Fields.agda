-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Fields — plan 0.159, the other tree walks W6: ★ THE WALK'S SYMBOLS AS THE NODE'S
-- FIELDS. The walk's layer symbols (`Arm.TreeWalk.CoreRun.layInSyms`, field `i` on, at the children's answers) name
-- the node's fields (`Arm.Recursion.Slots.SlotsOf.slots`) at the walk reader's numbering (`Recognise.Tree.layIn`):
-- a symbol not a child's (`kidsOf`) is a word field's value (`sym-own`); the `c`th child field is the `c`th child
-- (`kid-slot`, `NodeVal.NVG.kidsN`).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≡ᵇ_)
import Data.Nat.Base
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int)

module Once.LinCore.VCode.Arm.TreeWalk.Fields (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mbase)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; has)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (layInSyms)
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.Recursion.Slots

-- (lists)
nth-++ˡ : ∀ {X : Set} (xs ys : List X) {j x} → nth xs j ≡ just x → nth (xs ++ ys) j ≡ just x
nth-++ˡ (x ∷ xs) ys {zero}  q = q
nth-++ˡ (x ∷ xs) ys {suc j} q = nth-++ˡ xs ys q

nth-++ʳ : ∀ {X : Set} (xs ys : List X) j → nth (xs ++ ys) (length xs + j) ≡ nth ys j
nth-++ʳ []       ys j = refl
nth-++ʳ (x ∷ xs) ys j = nth-++ʳ xs ys j

nth-++⁻ : ∀ {X : Set} (xs ys : List X) j {x} → nth (xs ++ ys) j ≡ just x
        → (nth xs j ≡ just x) ⊎ (Σ ℕ λ j′ → (j ≡ length xs + j′) × (nth ys j′ ≡ just x))
nth-++⁻ []       ys j       q = inj₂ (j , refl , q)
nth-++⁻ (y ∷ xs) ys zero    q = inj₁ q
nth-++⁻ (y ∷ xs) ys (suc j) q = sp (nth-++⁻ xs ys j q)
  where
    sp : _ → _
    sp (inj₁ a) = inj₁ a
    sp (inj₂ (j′ , e , b)) = inj₂ (j′ , cong suc e , b)

private
  has-++ : ∀ xs ys k → has (xs ++ ys) k ≡ false → (has xs k ≡ false) × (has ys k ≡ false)
  has-++ []       ys k h = refl , h
  has-++ (x ∷ xs) ys k h = by (k ≡ᵇ x) h
    where
      by : ∀ b → b ∨ any (k ≡ᵇ_) (xs ++ ys) ≡ false → (b ∨ any (k ≡ᵇ_) xs ≡ false) × (has ys k ≡ false)
      by false h′ = has-++ xs ys k h′
      by true  ()

  eqb : ∀ n → (n ≡ᵇ n) ≡ true
  eqb zero    = refl
  eqb (suc n) = eqb n

module FL {G : LF} where
  open SlotsOf {G} using (T; Slot; sb; sk; slots)

  -- ★ a layer at the children's answers, its words the layer's
  data Mapped : ∀ {H} → Flat H → MV (LF∙ H T) → MV (LF∙ H (Bt int)) → Set where
    md-id   : ∀ {v y} → Mapped f-id v y
    md-one  : ∀ {x y} → Mapped f-one x y
    md-b    : ∀ {b} {x} → Mapped (f-b {b}) x x
    md-pair : ∀ {H K} {fa : Flat H} {fb : Flat K} {xa xb ya yb} → Mapped fa xa ya → Mapped fb xb yb → Mapped (f-pair fa fb) (mpair xa xb) (mpair ya yb)

  -- the layer's fields: `layIn`'s numbering
  layIn-len : ∀ {H} (fH : Flat H) i (x : MV (LF∙ H T)) → proj₂ (layIn H i) ≡ i + length (slots fH x)
  layIn-len f-id i x = sym (Data.Nat.Properties.+-comm i 1)
  layIn-len f-one i x = sym (Data.Nat.Properties.+-identityʳ i)
  layIn-len f-b i (mbase h) = sym (Data.Nat.Properties.+-comm i 1)
  layIn-len {H} (f-pair {A} {B} fa fb) i (mpair xa xb) =
    trans (layIn-len fb (proj₂ (layIn A i)) xb)
          (trans (cong (_+ length (slots fb xb)) (layIn-len fa i xa))
                 (trans (Data.Nat.Properties.+-assoc i _ _) (cong (i +_) (sym (Data.List.Properties.length-++ (slots fa xa))))))

  -- ★★ a symbol not a child's: a word field, its value
  sym-own : ∀ {H} (fH : Flat H) i {x : MV (LF∙ H T)} {y} → Mapped fH x y → ∀ {k b h} → (k , (b , h)) ∈ layInSyms fH i y
          → has (kidsOf H i) k ≡ false → Σ ℕ λ j → (k ≡ i + j) × (nth (slots fH x) j ≡ just (sb {b} h))
  sym-own f-id i {y = mbase h′} md-id (here refl) hk = ⊥-elim (tf (trans (sym (cong (_∨ false) (eqb i))) hk))
    where
      tf : true ≡ false → Data.Empty.⊥
      tf ()
  sym-own f-id i {y = mbase h′} md-id (there ()) hk
  sym-own f-one i md-one () hk
  sym-own (f-b {b}) i {x = mbase h₀} md-b (here refl) hk = 0 , sym (Data.Nat.Properties.+-identityʳ i) , refl
  sym-own (f-b {b}) i {x = mbase h₀} md-b (there ()) hk
  sym-own (f-pair {A} {B} fa fb) i {mpair xa xb} {mpair ya yb} (md-pair ma mb) {k} m hk =
    sp (∈-++⁻ (layInSyms fa i ya) m)
    where
      hs = has-++ (kidsOf A i) (kidsOf B (proj₂ (layIn A i))) k hk
      sp : _ → Σ ℕ λ j → (k ≡ i + j) × (nth (slots fa xa ++ slots fb xb) j ≡ just (sb _))
      sp (inj₁ ma′) = let (j , e , n) = sym-own fa i ma ma′ (proj₁ hs) in j , e , nth-++ˡ (slots fa xa) (slots fb xb) n
      sp (inj₂ mb′) =
        let (j , e , n) = sym-own fb (proj₂ (layIn A i)) mb mb′ (proj₂ hs)
        in length (slots fa xa) + j
           , trans e (trans (cong (_+ j) (layIn-len fa i xa)) (Data.Nat.Properties.+-assoc i _ j))
           , trans (nth-++ʳ (slots fa xa) (slots fb xb) j) n

module FK {G E} (fG : Flat G) (ansF : MV E → MV (μt (Kone ⊕f G)) → ℕ → MV (Bt int)) (cntF : MV E → MV (μt (Kone ⊕f G)) → ℕ → ℕ)
          (e : MV E) where
  open SlotsOf {G} using (T; Slot; sb; sk; slots)
  open FL {G} using (Mapped; md-id; md-one; md-b; md-pair)
  open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG ansF cntF e using (mapY; mapN; kidsN)

  -- the children's answers' layer is a mapped one
  mapped : ∀ {H} (fH : Flat H) x n → Mapped fH x (mapY fH x n)
  mapped f-id v n = md-id
  mapped f-one x n = md-one
  mapped f-b x n = md-b
  mapped (f-pair fa fb) (mpair xa xb) n = md-pair (mapped fa xa n) (mapped fb xb (mapN fa xa n))

  -- as many child fields as children
  kids-len : ∀ {H} (fH : Flat H) i x n → length (kidsOf H i) ≡ length (kidsN fH x n)
  kids-len f-id i v n = refl
  kids-len f-one i x n = refl
  kids-len f-b i x n = refl
  kids-len (f-pair {A} {B} fa fb) i (mpair xa xb) n =
    trans (Data.List.Properties.length-++ (kidsOf A i))
          (trans (cong₂ _+_ (kids-len fa i xa n) (kids-len fb (proj₂ (layIn A i)) xb (mapN fa xa n)))
                 (sym (Data.List.Properties.length-++ (kidsN fa xa n))))
    where
      _ = 0

  private
    nth-len′ : ∀ {X : Set} (xs : List X) {j x} → nth xs j ≡ just x → j < length xs
    nth-len′ = Once.LinCore.VCode.Arm.Recursion.Slots.nth-len fmt ans bw

    lt-not : ∀ a j → a + j < a → Data.Empty.⊥
    lt-not a j lt = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.≤-trans (Data.Nat.Base.s≤s (Data.Nat.Properties.m≤m+n a j)) lt)

  -- ★★ the `c`th child field holds the `c`th child
  kid-slot : ∀ {H} (fH : Flat H) i x n {c q v nc} → nth (kidsOf H i) c ≡ just q → nth (kidsN fH x n) c ≡ just (v , nc)
           → Σ ℕ λ j → (q ≡ i + j) × (nth (slots fH x) j ≡ just (sk v))
  kid-slot f-id i v n {zero} refl refl = 0 , sym (Data.Nat.Properties.+-identityʳ i) , refl
  kid-slot f-id i v n {suc c} () _
  kid-slot f-one i x n () _
  kid-slot f-b i x n () _
  kid-slot (f-pair {A} {B} fa fb) i (mpair xa xb) n {c} {q} {v} {nc} kq kv =
    sp (nth-++⁻ (kidsOf A i) (kidsOf B m) c kq) (nth-++⁻ (kidsN fa xa n) (kidsN fb xb (mapN fa xa n)) c kv)
    where
      m = proj₂ (layIn A i)
      LA = kids-len fa i xa n
      sp : _ → _ → Σ ℕ λ j → (q ≡ i + j) × (nth (slots fa xa ++ slots fb xb) j ≡ just (sk v))
      sp (inj₁ a) (inj₁ b) = let (j , e′ , s) = kid-slot fa i xa n a b in j , e′ , nth-++ˡ (slots fa xa) (slots fb xb) s
      sp (inj₁ a) (inj₂ (j′ , ce , b)) = ⊥-elim (lt-not _ j′ (subst (_< length (kidsN fa xa n)) ce (subst (c <_) LA (nth-len′ (kidsOf A i) a))))
      sp (inj₂ (j′ , ce , a)) (inj₁ b) =
        ⊥-elim (lt-not _ j′ (subst (_< length (kidsOf A i)) ce (subst (c <_) (sym LA) (nth-len′ (kidsN fa xa n) b))))
      sp (inj₂ (j′ , ce , a)) (inj₂ (j″ , ce′ , b)) =
        let jj = Data.Nat.Properties.+-cancelˡ-≡ (length (kidsOf A i)) j′ j″ (trans (sym ce) (trans ce′ (cong (_+ j″) (sym LA))))
            (j , e′ , s) = kid-slot fb m xb (mapN fa xa n) a (subst (λ z → nth (kidsN fb xb (mapN fa xa n)) z ≡ just (v , nc)) (sym jj) b)
        in length (slots fa xa) + j
           , trans e′ (trans (cong (_+ j) (layIn-len′ fa i xa)) (Data.Nat.Properties.+-assoc i _ j))
           , trans (nth-++ʳ (slots fa xa) (slots fb xb) j) s
        where
          layIn-len′ = FL.layIn-len {G}
