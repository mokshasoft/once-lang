-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.PickCode — plan 0.159, the other tree walks, height B, H5: ★ A PICK NODE'S
-- LAST JOIN, FROM ITS CODE. `lastOf pick j₀` (`NodeCode.NCG`) is `sidesT` of `joinP` over the last child's cuts: their
-- three results `a ∷ b ∷ c ∷ []` (`pickParts`' order), the join over the test `c` alone (`joinC` over `c ∷ []` and
-- the same cuts — `J₁ (cutP j₀) j₀`, the join Body2's stages run), then each side's words in a block of its own,
-- side a's from the fresh name past the join, side b's from a's last (`sideW`). `pickJ` reads them off the code: the
-- block 5 end and blocks 6 and 7 Body2Pick runs.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.Bool.Base using (Bool)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.PickCode (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Syntax fmt using (VCode; VIns; ret)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (pick)
import Once.LinCore.VCode.Arm.Recursion.NodeCode

module PC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (own : Bool) (x wC w i l : ℕ) (g : CanonicalName) (nils nodes : List SV) where
  open Lowering U ncty using (seqI)
  module N2 = Once.LinCore.VCode.Arm.Recursion.NodeCode.NCG fmt bw U ncty own x wC w i l g nils nodes pick
  open N2 using (J; T; J₁; lastOf; module TR)

  W3 : Set
  W3 = List (VIns ℕ) × List ℕ × ℕ

  -- child 0's join's held names and next fresh name; the last child's cuts (three results, the shared cuts)
  rn₀ : J → List ℕ
  rn₀ j₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))
  fr₁ : J → ℕ
  fr₁ j₀ = proj₂ (proj₂ (proj₂ (proj₂ j₀)))
  cutX : J → List SV × List SV
  cutX j₀ = TR.cutsX 1 (TR.b₀ + length (rn₀ j₀)) (proj₁ TR.split) []

  -- ★ the test's cut alone, over the shared cuts (`pickParts`' test the third)
  testOf : List SV → List SV
  testOf (_ ∷ _ ∷ c ∷ []) = c ∷ []
  {-# CATCHALL #-}
  testOf _                = []

  cutP : J → List SV × List SV
  cutP j₀ = testOf (proj₁ (cutX j₀)) , proj₂ (cutX j₀)

  -- ★★ a pick node's last join and its two sides, from its code
  record PickJ (j₀ : J) (jt : J × T) : Set where
    field
      a b c : SV
      cs : List SV
      er : cutX j₀ ≡ (a ∷ b ∷ c ∷ [] , cs)
      ccW ncW : List (VIns ℕ)
      cN nN   : List ℕ
      frc frn : ℕ
      eC : TR.words TR.sym (TR.freshL (fr₁ j₀) (length (rn₀ j₀))) [] (map TR.fieldsLast cs) (fr₁ j₀ + length (rn₀ j₀)) ≡ just (ccW , cN , frc)
      eN : TR.words frc (rn₀ j₀) [] (map (TR.nilOf 1) cs) (frc + wC) ≡ just (ncW , nN , frn)
      j₁ : J
      eJ : J₁ (cutP j₀) j₀ ≡ just j₁
      isA isB : List (VIns ℕ)
      rsA rsB : List ℕ
      frA frB : ℕ
      eA : TR.words TR.sym (rn₀ j₀ ++ TR.joinN (rn₀ j₀) cN nN) [] (a ∷ []) (suc (proj₂ (proj₂ (proj₂ (proj₂ j₁))))) ≡ just (isA , rsA , frA)
      eB : TR.words TR.sym (rn₀ j₀ ++ TR.joinN (rn₀ j₀) cN nN) [] (b ∷ []) frA ≡ just (isB , rsB , frB)
      eT : jt ≡ (j₁ , TR.brtOn 1 (proj₁ (proj₂ (proj₂ (proj₂ j₁)))) , seqI isA (ret rsA) ∷ seqI isB (ret rsB) ∷ [] , frB)

  private
    bind-inv : ∀ {X Y : Set} (m : Maybe X) {k : X → Maybe Y} {y} → (m Data.Maybe.Base.>>= k) ≡ just y → Σ X λ v → m ≡ just v
    bind-inv (just v) q = v , refl
    bind-inv nothing ()

    bind-k : ∀ {X Y : Set} (m : Maybe X) {v} {k : X → Maybe Y} {y} → m ≡ just v → (m Data.Maybe.Base.>>= k) ≡ just y → k v ≡ just y
    bind-k (just v) refl q = q

    bind-eq : ∀ {X Y : Set} (m : Maybe X) {v} (k : X → Maybe Y) → m ≡ just v → (m Data.Maybe.Base.>>= k) ≡ k v
    bind-eq (just v) k refl = refl

    -- (a side's words, from its block)
    side-inv : ∀ ns e fr {S} → TR.sideW ns e fr ≡ just S
             → Σ W3 λ r → (TR.words TR.sym ns [] (e ∷ []) fr ≡ just r) × (S ≡ (seqI (proj₁ r) (ret (proj₁ (proj₂ r))) , proj₂ (proj₂ r)))
    side-inv ns e fr {S} q = by (TR.words TR.sym ns [] (e ∷ []) fr) refl q
      where
        by : ∀ m → TR.words TR.sym ns [] (e ∷ []) fr ≡ m
           → Data.Maybe.Base.map (λ v → seqI (proj₁ v) (ret (proj₁ (proj₂ v))) , proj₂ (proj₂ v)) m ≡ just S
           → Σ W3 λ r → (TR.words TR.sym ns [] (e ∷ []) fr ≡ just r) × (S ≡ (seqI (proj₁ r) (ret (proj₁ (proj₂ r))) , proj₂ (proj₂ r)))
        by (just r) em refl = r , em , refl
        by nothing  em ()

    blocks≡ : ∀ (j₁ : J) {A B : VCode ℕ × ℕ} {rA rB : W3}
            → A ≡ (seqI (proj₁ rA) (ret (proj₁ (proj₂ rA))) , proj₂ (proj₂ rA))
            → B ≡ (seqI (proj₁ rB) (ret (proj₁ (proj₂ rB))) , proj₂ (proj₂ rB))
            → _≡_ {A = J × T} (j₁ , TR.brtOn 1 (proj₁ (proj₂ (proj₂ (proj₂ j₁)))) , proj₁ A ∷ proj₁ B ∷ [] , proj₂ B)
                  (j₁ , TR.brtOn 1 (proj₁ (proj₂ (proj₂ (proj₂ j₁)))) , seqI (proj₁ rA) (ret (proj₁ (proj₂ rA))) ∷ seqI (proj₁ rB) (ret (proj₁ (proj₂ rB))) ∷ [] , proj₂ (proj₂ rB))
    blocks≡ j₁ refl refl = refl

  module _ (j₀ : J) {jt : J × T} where
    private
      hsC = TR.freshL (fr₁ j₀) (length (rn₀ j₀))
      fr₀ = fr₁ j₀ + length (rn₀ j₀)

    -- (the sides past the test's join)
    sides : ∀ a b c cs {ccW cN frc ncW nN frn}
          → cutX j₀ ≡ (a ∷ b ∷ c ∷ [] , cs)
          → TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr₀ ≡ just (ccW , cN , frc)
          → TR.words frc (rn₀ j₀) [] (map (TR.nilOf 1) cs) (frc + wC) ≡ just (ncW , nN , frn)
          → ∀ m → TR.joinW (rn₀ j₀) (c ∷ []) frn (TR.joinT (ccW , cN , frc) (ncW , nN , frn) (TR.joinN (rn₀ j₀) cN nN)) ≡ m
          → N2.sidesT (TR.sidesOf (rn₀ j₀ ++ TR.joinN (rn₀ j₀) cN nN) a b m) ≡ just jt
          → PickJ j₀ jt
    sides a b c cs {ccW} {cN} {frc} {ncW} {nN} {frn} er eC eN (just j₁) em q =
      byA (TR.sideW ns a (suc (proj₂ (proj₂ (proj₂ (proj₂ j₁)))))) refl q
      where
        ns = rn₀ j₀ ++ TR.joinN (rn₀ j₀) cN nN

        eJ : J₁ (cutP j₀) j₀ ≡ just j₁
        eJ = trans (cong (λ r → J₁ (testOf (proj₁ r) , proj₂ r) j₀) er)
               (trans (bind-eq (TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr₀) _ eC)
                 (trans (bind-eq (TR.words frc (rn₀ j₀) [] (map (TR.nilOf 1) cs) (frc + wC)) _ eN) em))

        byA : ∀ mA → TR.sideW ns a (suc (proj₂ (proj₂ (proj₂ (proj₂ j₁))))) ≡ mA
            → N2.sidesT (mA Data.Maybe.Base.>>= λ A → TR.sideW ns b (proj₂ A) Data.Maybe.Base.>>= λ B → just (j₁ , proj₁ A , proj₁ B , proj₂ B)) ≡ just jt
            → PickJ j₀ jt
        byA (just A) eA q′ = byB (TR.sideW ns b (proj₂ A)) refl q′
          where
            byB : ∀ mB → TR.sideW ns b (proj₂ A) ≡ mB
                → N2.sidesT (mB Data.Maybe.Base.>>= λ B → just (j₁ , proj₁ A , proj₁ B , proj₂ B)) ≡ just jt → PickJ j₀ jt
            byB (just B) eB refl =
              let (rA , wA , sA) = side-inv ns a _ eA
                  (rB , wB , sB) = side-inv ns b _ eB
                  wB′ = Relation.Binary.PropositionalEquality.Core.subst
                          (λ f → TR.words TR.sym ns [] (b ∷ []) f ≡ just rB) (cong proj₂ sA) wB
              in record { a = a ; b = b ; c = c ; cs = cs ; er = er ; ccW = ccW ; ncW = ncW ; cN = cN ; nN = nN ; frc = frc ; frn = frn
                        ; eC = eC ; eN = eN ; j₁ = j₁ ; eJ = eJ
                        ; isA = proj₁ rA ; isB = proj₁ rB ; rsA = proj₁ (proj₂ rA) ; rsB = proj₁ (proj₂ rB)
                        ; frA = proj₂ (proj₂ rA) ; frB = proj₂ (proj₂ rB) ; eA = wA ; eB = wB′
                        ; eT = blocks≡ j₁ sA sB }
            byB nothing eB ()
        byA nothing eA ()
    sides a b c cs er eC eN nothing em ()

  -- ★★ the pick's last join and sides, from `lastOf pick`
  pickJ : ∀ j₀ {jt} → lastOf pick j₀ ≡ just jt → PickJ j₀ jt
  pickJ j₀ {jt} q = by (cutX j₀) refl q
    where
      hsC = TR.freshL (fr₁ j₀) (length (rn₀ j₀))
      fr₀ = fr₁ j₀ + length (rn₀ j₀)
      by : ∀ r → cutX j₀ ≡ r → N2.sidesT (TR.joinP 1 hsC (rn₀ j₀) r fr₀) ≡ just jt → PickJ j₀ jt
      by (a ∷ b ∷ c ∷ [] , cs) er q′ = byS (TR.joinP 1 hsC (rn₀ j₀) (a ∷ b ∷ c ∷ [] , cs) fr₀) refl q′
        where
          byS : ∀ S → TR.joinP 1 hsC (rn₀ j₀) (a ∷ b ∷ c ∷ [] , cs) fr₀ ≡ S → N2.sidesT S ≡ just jt → PickJ j₀ jt
          byS (just s) eS q″ =
            let ((ccW , cN , frc) , eC) = bind-inv (TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr₀) eS
                q₁ = bind-k (TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr₀) eC eS
                ((ncW , nN , frn) , eN) = bind-inv (TR.words frc (rn₀ j₀) [] (map (TR.nilOf 1) cs) (frc + wC)) q₁
                q₂ = bind-k (TR.words frc (rn₀ j₀) [] (map (TR.nilOf 1) cs) (frc + wC)) eN q₁
            in sides j₀ a b c cs er eC eN _ refl (trans (cong N2.sidesT q₂) q″)
          byS nothing eS ()
      by ([] , cs) er ()
      by (_ ∷ [] , cs) er ()
      by (_ ∷ _ ∷ [] , cs) er ()
      by (_ ∷ _ ∷ _ ∷ _ ∷ _ , cs) er ()
