-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.SinkScope — plan 0.159, ana Part B: ★ THE SINKING KEEPS A CODE'S SCOPE AND ITS CONTROL
-- (for `VCode.Shape.Lowering`'s good code, `GoodC`). The while's lowering sinks each arm's block (`Compile.Sink.sinkC`):
-- an instruction moves down past one that does not read what it defines (`passK`'s first condition), so every read is
-- still after its definition (`Sc`, `sinkC-sc`); its control is the code's (`codeT`, `retC`: `sinkC-codeT`,
-- `sinkC-retC`); its instructions are the code's, reordered (a check of every instruction: `Image.SinkEvery`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Shape.SinkScope (fmt : TargetNum) where

open import Data.Nat using (ℕ; _≡ᵇ_)
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.LinCore.VCode.Syntax fmt using (VBlock; VIns; VCode; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; defI)
open import Once.LinCore.VCode.Compile.Sink fmt using (Kind; k-pure; k-load; k-no; kindI; passK; anyIn; hops; place; placeIf; sinkC; keeps; trades; constI)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Sub)
open import Once.LinCore.VCode.Check.Valid fmt using (mem-++ˡ; mem-++ʳ)
open import Once.LinCore.VCode.Check.Soundness fmt using (codeT; retC; callsC; callI; allI)
open import Once.LinCore.VCode.Shape.Scope fmt using (Sc; _⊆_; ⟨_⟩; sc-weak; mem-++′)

------------------------------------------------------------------------
-- booleans
------------------------------------------------------------------------

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  not-t : ∀ {a} → not a ≡ true → a ≡ false
  not-t {false} _ = refl

  ∨-l-f : ∀ {a b} → a ∨ b ≡ false → a ≡ false
  ∨-l-f {false} _ = refl

  ∨-r-f : ∀ {a b} → a ∨ b ≡ false → b ≡ false
  ∨-r-f {false} e = e

  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

-- a test, either way, with what it says
ite-split : ∀ {A : Set} (P : A → Set) b {x y : A} → (b ≡ true → P x) → (b ≡ false → P y) → P (if b then x else y)
ite-split P true  pt pf = pt refl
ite-split P false pt pf = pf refl

------------------------------------------------------------------------
-- ★ names that `passK` keeps apart
------------------------------------------------------------------------

-- `X` read by none of `Y`: a name of `Y` is not in `X`
anyIn-out : ∀ X Y n → anyIn X Y ≡ false → memN n Y ≡ true → memN n X ≡ false
anyIn-out []      Y n e m = refl
anyIn-out (x ∷ X) Y n e m = go (n ≡ᵇ x) refl
  where
    go : ∀ b → (n ≡ᵇ x) ≡ b → b ∨ memN n X ≡ false
    go true  q = t≢f (trans (sym (subst (λ z → memN z Y ≡ true) (Data.Nat.Properties.≡ᵇ⇒≡ n x (subst T (sym q) tt)) m))
                            (∨-l-f {memN x Y} e))
    go false q = anyIn-out X Y n (∨-r-f {memN x Y} e) m

-- what a code may read past an instruction that does not define it
drop-mid : ∀ A X D Y → anyIn X Y ≡ false → Y ⊆ (A ++ X ++ D) → Y ⊆ (A ++ D)
drop-mid A X D Y e ⟨ s ⟩ = ⟨ (λ n m → go n m (mem-++′ n A (X ++ D) (s n m))) ⟩
  where
    go : ∀ n → memN n Y ≡ true → (memN n A ≡ true) ⊎ (memN n (X ++ D) ≡ true) → memN n (A ++ D) ≡ true
    go n m (inj₁ a) = mem-++ˡ n A D a
    go n m (inj₂ q) = go′ (mem-++′ n X D q)
      where
        go′ : (memN n X ≡ true) ⊎ (memN n D ≡ true) → memN n (A ++ D) ≡ true
        go′ (inj₁ x) = t≢f (trans (sym x) (anyIn-out X Y n e m))
        go′ (inj₂ d) = mem-++ʳ n A D d

-- `passK`'s first condition, from any kind that passes
pass-read : ∀ k i j → passK k i j ≡ true → anyIn (defI i) (useI j) ≡ false
pass-read k-pure i j e = not-t (∧-l {not (anyIn (defI i) (useI j))} e)
pass-read k-load i j e = pass-read k-pure i j (∧-l {passK k-pure i j} e)
pass-read k-no   i j ()

------------------------------------------------------------------------
-- reordered definitions: the same names
------------------------------------------------------------------------

private
  -- two definitions swapped
  sub-swap : ∀ X Y D → Sub (X ++ Y ++ D) (Y ++ X ++ D)
  sub-swap X Y D n m = go (mem-++′ n X (Y ++ D) m)
    where
      go : (memN n X ≡ true) ⊎ (memN n (Y ++ D) ≡ true) → memN n (Y ++ X ++ D) ≡ true
      go (inj₁ x) = mem-++ʳ n Y (X ++ D) (mem-++ˡ n X D x)
      go (inj₂ q) = go′ (mem-++′ n Y D q)
        where
          go′ : (memN n Y ≡ true) ⊎ (memN n D ≡ true) → memN n (Y ++ X ++ D) ≡ true
          go′ (inj₁ y) = mem-++ˡ n Y (X ++ D) y
          go′ (inj₂ d) = mem-++ʳ n Y (X ++ D) (mem-++ʳ n X D d)

  -- one moved past two
  sub-rot : ∀ X Y Z D → Sub (Z ++ Y ++ X ++ D) (X ++ Z ++ Y ++ D)
  sub-rot X Y Z D n m = go (mem-++′ n Z (Y ++ X ++ D) m)
    where
      go : (memN n Z ≡ true) ⊎ (memN n (Y ++ X ++ D) ≡ true) → memN n (X ++ Z ++ Y ++ D) ≡ true
      go (inj₁ z) = mem-++ʳ n X (Z ++ Y ++ D) (mem-++ˡ n Z (Y ++ D) z)
      go (inj₂ q) = mem-++′-sw (sub-swap Y X D n q)
        where
          mem-++′-sw : memN n (X ++ Y ++ D) ≡ true → memN n (X ++ Z ++ Y ++ D) ≡ true
          mem-++′-sw q′ = go′ (mem-++′ n X (Y ++ D) q′)
            where
              go′ : (memN n X ≡ true) ⊎ (memN n (Y ++ D) ≡ true) → memN n (X ++ Z ++ Y ++ D) ≡ true
              go′ (inj₁ x) = mem-++ˡ n X (Z ++ Y ++ D) x
              go′ (inj₂ y) = mem-++ʳ n X (Z ++ Y ++ D) (mem-++ʳ n Z (Y ++ D) y)

  ⊆-wk : ∀ {xs D D′} → Sub D D′ → xs ⊆ D → xs ⊆ D′
  ⊆-wk w ⟨ s ⟩ = ⟨ (λ n m → w n (s n m)) ⟩

  sub-pre : ∀ X D → Sub D (X ++ D)
  sub-pre X D n m = mem-++ʳ n X D m

------------------------------------------------------------------------
-- ★ the scope: every read still after its definition
------------------------------------------------------------------------

place-sc : ∀ {S} ks i c D → useI i ⊆ D → Sc S (defI i ++ D) c → Sc S D (place ks i c)
placeIf-sc : ∀ {S} ks b i j c D → (b ≡ true → passK k-pure i j ≡ true) → useI i ⊆ D → Sc S (defI i ++ D) (j ⨾ c)
           → Sc S D (placeIf ks b i j c)

-- (the test `place` makes before `placeIf`: its first conjunct a pass, from any kind)
private
  cond-pass : ∀ ks i j c → (passK (kindI i) i j ∧ (keeps ks i j c ∨ trades ks i) ∧ Data.List.null (constI j)) ≡ true
            → passK k-pure i j ≡ true
  cond-pass ks i j c e = kp (kindI i) (∧-l {passK (kindI i) i j} e)
    where
      kp : ∀ k → passK k i j ≡ true → passK k-pure i j ≡ true
      kp k-pure q = q
      kp k-load q = ∧-l {passK k-pure i j} q
      kp k-no   ()

place-sc {S} ks i (j ⨾ (j′ ⨾ c)) D ui (uj , (uj′ , sc)) =
  ite-split (Sc S D) (hops ks i j j′)
    (λ h → let pj  = ∧-r {anyIn (constI j) (useI j′)} (∧-r {trades ks i ∨ not (Data.List.null (constI i))} h)
               pj′ = ∧-r {passK k-pure i j} pj
               pj₀ = ∧-l {passK k-pure i j} pj
           in drop-mid [] (defI i) D (useI j) (pass-read k-pure i j pj₀) uj
            , (drop-mid (defI j) (defI i) D (useI j′) (pass-read k-pure i j′ pj′) uj′
            , place-sc ks i c (defI j′ ++ defI j ++ D) (⊆-wk (λ n m → sub-pre (defI j′) (defI j ++ D) n (sub-pre (defI j) D n m)) ui)
                (sc-weak S c (sub-rot (defI i) (defI j) (defI j′) D) sc)))
    (λ _ → placeIf-sc ks _ i j (j′ ⨾ c) D (cond-pass ks i j (j′ ⨾ c)) ui (uj , (uj′ , sc)))
place-sc ks i (j ⨾ jmp l as)          D ui sc = placeIf-sc ks _ i j (jmp l as) D (cond-pass ks i j (jmp l as)) ui sc
place-sc ks i (j ⨾ brt t l₀ a₀ l₁ a₁) D ui sc = placeIf-sc ks _ i j (brt t l₀ a₀ l₁ a₁) D (cond-pass ks i j (brt t l₀ a₀ l₁ a₁)) ui sc
place-sc ks i (j ⨾ ret xs)            D ui sc = placeIf-sc ks _ i j (ret xs) D (cond-pass ks i j (ret xs)) ui sc
place-sc ks i (j ⨾ leave)             D ui sc = placeIf-sc ks _ i j leave D (cond-pass ks i j leave) ui sc
place-sc ks i (jmp l as)          D ui sc = ui , sc
place-sc ks i (brt t l₀ a₀ l₁ a₁) D ui sc = ui , sc
place-sc ks i (ret xs)            D ui sc = ui , sc
place-sc ks i leave               D ui sc = ui , sc

placeIf-sc {S} ks true  i j c D bp ui (uj , sc) =
  drop-mid [] (defI i) D (useI j) (pass-read k-pure i j (bp refl)) uj
  , place-sc ks i c (defI j ++ D) (⊆-wk (sub-pre (defI j) D) ui) (sc-weak S c (sub-swap (defI j) (defI i) D) sc)
placeIf-sc ks false i j c D bp ui sc = ui , sc

sinkC-sc : ∀ {S} ks c D → Sc S D c → Sc S D (sinkC ks c)
sinkC-sc ks (i ⨾ c)             D (ui , sc) = place-sc ks i (sinkC ks c) D ui (sinkC-sc ks c (defI i ++ D) sc)
sinkC-sc ks (jmp l as)          D sc = sc
sinkC-sc ks (brt t l₀ a₀ l₁ a₁) D sc = sc
sinkC-sc ks (ret xs)            D sc = sc
sinkC-sc ks leave               D sc = sc

------------------------------------------------------------------------
-- ★ the control: the code's own
------------------------------------------------------------------------

-- a check of the control only (`codeT`, `retC` read through instructions)
module Ctl (ck : VCode ℕ → Bool) (thru : ∀ i c → ck (i ⨾ c) ≡ ck c) where

  place-ck : ∀ ks i c → ck (place ks i c) ≡ ck c
  placeIf-ck : ∀ ks b i j c → ck (placeIf ks b i j c) ≡ ck c
  place-ck ks i (j ⨾ (j′ ⨾ c)) =
    ite-split (λ z → ck z ≡ ck (j ⨾ (j′ ⨾ c))) (hops ks i j j′)
      (λ _ → trans (thru j (j′ ⨾ place ks i c)) (trans (thru j′ (place ks i c))
               (trans (place-ck ks i c) (sym (trans (thru j (j′ ⨾ c)) (thru j′ c))))))
      (λ _ → trans (placeIf-ck ks _ i j (j′ ⨾ c)) (sym (thru j (j′ ⨾ c))))
  place-ck ks i (j ⨾ jmp l as)          = trans (placeIf-ck ks _ i j (jmp l as)) (sym (thru j (jmp l as)))
  place-ck ks i (j ⨾ brt t l₀ a₀ l₁ a₁) = trans (placeIf-ck ks _ i j (brt t l₀ a₀ l₁ a₁)) (sym (thru j (brt t l₀ a₀ l₁ a₁)))
  place-ck ks i (j ⨾ ret xs)            = trans (placeIf-ck ks _ i j (ret xs)) (sym (thru j (ret xs)))
  place-ck ks i (j ⨾ leave)             = trans (placeIf-ck ks _ i j leave) (sym (thru j leave))
  place-ck ks i (jmp l as)          = thru i (jmp l as)
  place-ck ks i (brt t l₀ a₀ l₁ a₁) = thru i (brt t l₀ a₀ l₁ a₁)
  place-ck ks i (ret xs)            = thru i (ret xs)
  place-ck ks i leave               = thru i leave
  placeIf-ck ks true  i j c = trans (thru j (place ks i c)) (place-ck ks i c)
  placeIf-ck ks false i j c = trans (thru i (j ⨾ c)) (thru j c)

  sinkC-ck : ∀ ks c → ck (sinkC ks c) ≡ ck c
  sinkC-ck ks (i ⨾ c)             = trans (place-ck ks i (sinkC ks c)) (trans (sinkC-ck ks c) (sym (thru i c)))
  sinkC-ck ks (jmp l as)          = refl
  sinkC-ck ks (brt t l₀ a₀ l₁ a₁) = refl
  sinkC-ck ks (ret xs)            = refl
  sinkC-ck ks leave               = refl

sinkC-codeT : ∀ bs ks c → codeT bs (sinkC ks c) ≡ codeT bs c
sinkC-codeT bs = Ctl.sinkC-ck (codeT bs) (λ i c → refl)

sinkC-retC : ∀ mr ks c → retC mr (sinkC ks c) ≡ retC mr c
sinkC-retC mr = Ctl.sinkC-ck (retC mr) (λ i c → refl)

------------------------------------------------------------------------
-- ★ a check of every instruction (`callsC`, `allI`): the code's instructions, reordered
------------------------------------------------------------------------

module Every (p : VIns ℕ → Bool) (A : VCode ℕ → Bool) (thru : ∀ i c → A (i ⨾ c) ≡ p i ∧ A c)
             (tj : ∀ l as → A (jmp l as) ≡ true) (tb : ∀ t l₀ a₀ l₁ a₁ → A (brt t l₀ a₀ l₁ a₁) ≡ true)
             (tr : ∀ xs → A (ret xs) ≡ true) (tl : A leave ≡ true) where

  private
    split : ∀ i c → A (i ⨾ c) ≡ true → p i ≡ true × A c ≡ true
    split i c e = ∧-l {p i} (trans (sym (thru i c)) e) , ∧-r {p i} (trans (sym (thru i c)) e)

    join : ∀ i c → p i ≡ true → A c ≡ true → A (i ⨾ c) ≡ true
    join i c pi ac = trans (thru i c) (both pi ac)
      where
        both : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
        both refl refl = refl

  place-A : ∀ ks i c → p i ≡ true → A c ≡ true → A (place ks i c) ≡ true
  placeIf-A : ∀ ks b i j c → p i ≡ true → A (j ⨾ c) ≡ true → A (placeIf ks b i j c) ≡ true
  place-A ks i (j ⨾ (j′ ⨾ c)) pi ac =
    ite-split (λ z → A z ≡ true) (hops ks i j j′)
      (λ _ → join j (j′ ⨾ place ks i c) (proj₁ (split j (j′ ⨾ c) ac))
               (join j′ (place ks i c) (proj₁ (split j′ c (proj₂ (split j (j′ ⨾ c) ac))))
                 (place-A ks i c pi (proj₂ (split j′ c (proj₂ (split j (j′ ⨾ c) ac)))))))
      (λ _ → placeIf-A ks _ i j (j′ ⨾ c) pi ac)
  place-A ks i (j ⨾ jmp l as)          pi ac = placeIf-A ks _ i j (jmp l as) pi ac
  place-A ks i (j ⨾ brt t l₀ a₀ l₁ a₁) pi ac = placeIf-A ks _ i j (brt t l₀ a₀ l₁ a₁) pi ac
  place-A ks i (j ⨾ ret xs)            pi ac = placeIf-A ks _ i j (ret xs) pi ac
  place-A ks i (j ⨾ leave)             pi ac = placeIf-A ks _ i j leave pi ac
  place-A ks i (jmp l as)          pi ac = join i (jmp l as) pi ac
  place-A ks i (brt t l₀ a₀ l₁ a₁) pi ac = join i (brt t l₀ a₀ l₁ a₁) pi ac
  place-A ks i (ret xs)            pi ac = join i (ret xs) pi ac
  place-A ks i leave               pi ac = join i leave pi ac
  placeIf-A ks true  i j c pi ac = join j (place ks i c) (proj₁ (split j c ac)) (place-A ks i c pi (proj₂ (split j c ac)))
  placeIf-A ks false i j c pi ac = join i (j ⨾ c) pi ac

  sinkC-A : ∀ ks c → A c ≡ true → A (sinkC ks c) ≡ true
  sinkC-A ks (i ⨾ c)             ac = place-A ks i (sinkC ks c) (proj₁ (split i c ac)) (sinkC-A ks c (proj₂ (split i c ac)))
  sinkC-A ks (jmp l as)          ac = ac
  sinkC-A ks (brt t l₀ a₀ l₁ a₁) ac = ac
  sinkC-A ks (ret xs)            ac = ac
  sinkC-A ks leave               ac = ac

sinkC-calls : ∀ VP ks c → callsC VP c ≡ true → callsC VP (sinkC ks c) ≡ true
sinkC-calls VP = Every.sinkC-A (callI VP) (callsC VP) (λ i c → refl) (λ l as → refl) (λ t l₀ a₀ l₁ a₁ → refl) (λ xs → refl) refl

sinkC-allI : ∀ p ks c → allI p c ≡ true → allI p (sinkC ks c) ≡ true
sinkC-allI p = Every.sinkC-A p (allI p) (λ i c → refl) (λ l as → refl) (λ t l₀ a₀ l₁ a₁ → refl) (λ xs → refl) refl
