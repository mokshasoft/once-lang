-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeVal — plan 0.159 arm 2 B (R4c): ★ A NODE'S VALUE AT ITS SYMBOLS. R3's run
-- at a node (`CoreRun.Induction.fold`) is its normal form's value at the layer's symbols (`node-mt`): what the node
-- function's code computes. Those symbols (`layerSyms`) are each a field's word (`Slots.View.slots`, `sb`) or a
-- child's answer (`kidsN`: the children with the counters R3's map runs them at), `ls-in`; a child's field is its
-- slot (`kid-slot`), its cells a part of the node's (`tids-kids`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
import Data.Nat.Properties
import Data.List.Properties
import Data.Nat.Base
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length; concatMap; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int)

module Once.LinCore.VCode.Arm.Recursion.NodeVal (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Bt; Kone; _⊕f_; _⊗t_; shapeF; lentOn)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-inr; Out; module Out; normal-sound)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mpair; mbase; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (module Layer)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut; RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw
  using (Flat; f-id; f-one; f-b; f-pair; Words; w-bt; Syms; σS; noS; layerSyms; mt-layer; nodeIn; module Induction; module InductionB; layerSymsS; mt-layerS;
         RecInv; rinv; layered; nil-mt; nil-mtB)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)

-- ★ a layer's flatness is one
flat-uniq : ∀ {G} (a b : Flat G) → a ≡ b
flat-uniq f-id f-id = refl
flat-uniq f-one f-one = refl
flat-uniq f-b f-b = refl
flat-uniq (f-pair a b) (f-pair a′ b′) = cong₂ f-pair (flat-uniq a a′) (flat-uniq b b′)

-- ★ (L1) GENERIC IN THE FOLD: its answer at a tree and a counter (`ansF`) and the counter it leaves (`cntF`), owned
-- (`Induction.fold`) or lent (`InductionB.foldB`). The children's answers are the map's, run left to right
-- (`mapY`, `mapN`).
module NVG {G E} (fG : Flat G) (ansF : MV E → MV (μt (Kone ⊕f G)) → ℕ → MV (Bt int)) (cntF : MV E → MV (μt (Kone ⊕f G)) → ℕ → ℕ)
           (e : MV E) where
  open SlotsOf {G} using (T; Slot; sb; sk; slots)

  a₀ : ℕ
  a₀ = proj₂ (layIn G 0)

  -- the counter a layer's children leave, each run at the one the child before it left
  mapN : ∀ {H} → Flat H → MV (LF∙ H T) → ℕ → ℕ
  mapN f-id v n                    = cntF e v n
  mapN f-one x n                   = n
  mapN f-b x n                     = n
  mapN (f-pair fa fb) (mpair x y) n = mapN fb y (mapN fa x n)

  -- the layer of the children's answers
  mapY : ∀ {H} → Flat H → MV (LF∙ H T) → ℕ → MV (LF∙ H (Bt int))
  mapY f-id v n                    = ansF e v n
  mapY f-one x n                   = x
  mapY f-b x n                     = x
  mapY (f-pair fa fb) (mpair x y) n = mpair (mapY fa x n) (mapY fb y (mapN fa x n))

  -- the children, each with the counter the map runs it at
  kidsN : ∀ {H} → Flat H → MV (LF∙ H T) → ℕ → List (MV T × ℕ)
  kidsN f-id v n                    = (v , n) ∷ []
  kidsN f-one v n                   = []
  kidsN f-b v n                     = []
  kidsN (f-pair fa fb) (mpair x y) n = kidsN fa x n ++ kidsN fb y (mapN fa x n)

  -- ★ the node's symbols: the layer's, at the children's answers
  nodeSyms : MV (LF∙ G T) → ℕ → Syms
  nodeSyms p n = layerSyms w-bt fG 0 a₀ (mapY fG p n)

  ----------------------------------------------------------------------
  -- ★ the layer's symbols: a field's word or a child's answer
  ----------------------------------------------------------------------

  data LS {H} (fH : Flat H) (i a : ℕ) (x : MV (LF∙ H T)) (n : ℕ) (k : ℕ) : Σ Base ⟦_⟧b → Set where
    ls-field : ∀ j {b} (h : ⟦ b ⟧b) → k ≡ i + j → nth (slots fH x) j ≡ just (sb h) → LS fH i a x n k (b , h)
    ls-kid   : ∀ cn v nc → k ≡ a + cn → nth (kidsN fH x n) cn ≡ just (v , nc) → LS fH i a x n k (int , er (ansF e v nc))

  private
    mb-view : ∀ {b} (y : MV (Bt b)) → Σ ⟦ b ⟧b λ h → y ≡ mbase h
    mb-view (mbase h) = h , refl

    nth-++ˡ : ∀ {X : Set} (xs ys : List X) {j x} → nth xs j ≡ just x → nth (xs ++ ys) j ≡ just x
    nth-++ˡ (x ∷ xs) ys {zero}  q = q
    nth-++ˡ (x ∷ xs) ys {suc j} q = nth-++ˡ xs ys q

    nth-++ʳ : ∀ {X : Set} (xs ys : List X) {j x} → nth ys j ≡ just x → nth (xs ++ ys) (length xs + j) ≡ just x
    nth-++ʳ []       ys q = q
    nth-++ʳ (x ∷ xs) ys q = nth-++ʳ xs ys q

  -- (the field and answer numbers a layer takes)
  layer-i : ∀ {H} (fH : Flat H) i a (x : MV (LF∙ H T)) → proj₁ (proj₂ (Layer.layer (Bt int) H i a)) ≡ i + length (slots fH x)
  layer-i f-id i a x = sym (Data.Nat.Properties.+-comm i 1)
  layer-i f-one i a x = sym (Data.Nat.Properties.+-identityʳ i)
  layer-i f-b i a (mbase h) = sym (Data.Nat.Properties.+-comm i 1)
  layer-i (f-pair {G₁} fa fb) i a (mpair x y) =
    trans (layer-i fb (proj₁ (proj₂ (Layer.layer (Bt int) G₁ i a))) (proj₂ (proj₂ (Layer.layer (Bt int) G₁ i a))) y)
          (trans (cong (_+ length (slots fb y)) (layer-i fa i a x))
                 (trans (Data.Nat.Properties.+-assoc i (length (slots fa x)) (length (slots fb y)))
                        (cong (i +_) (sym (Data.List.Properties.length-++ (slots fa x))))))

  layer-a : ∀ {H} (fH : Flat H) i a (x : MV (LF∙ H T)) n → proj₂ (proj₂ (Layer.layer (Bt int) H i a)) ≡ a + length (kidsN fH x n)
  layer-a f-id i a x n = sym (Data.Nat.Properties.+-comm a 1)
  layer-a f-one i a x n = sym (Data.Nat.Properties.+-identityʳ a)
  layer-a f-b i a (mbase h) n = sym (Data.Nat.Properties.+-identityʳ a)
  layer-a (f-pair {G₁} fa fb) i a (mpair x y) n =
    trans (layer-a fb (proj₁ (proj₂ (Layer.layer (Bt int) G₁ i a))) (proj₂ (proj₂ (Layer.layer (Bt int) G₁ i a))) y (mapN fa x n))
          (trans (cong (_+ length (kidsN fb y (mapN fa x n))) (layer-a fa i a x n))
                 (trans (Data.Nat.Properties.+-assoc a (length (kidsN fa x n)) _)
                        (cong (a +_) (sym (Data.List.Properties.length-++ (kidsN fa x n))))))

  ls-in : ∀ {H} (fH : Flat H) i a (x : MV (LF∙ H T)) n {k bh} → (k , bh) ∈ layerSyms w-bt fH i a (mapY fH x n) → LS fH i a x n k bh
  ls-in f-id i a x n {k} {bh} m = by (mb-view (ansF e x n)) m
    where
      by : (Σ ⟦ int ⟧b λ h → ansF e x n ≡ mbase h) → (k , bh) ∈ layerSyms w-bt f-id i a (ansF e x n) → LS f-id i a x n k bh
      by (h , eq) m′ = byE (subst (λ y → (k , bh) ∈ layerSyms w-bt f-id i a y) eq m′)
        where
          byE : (k , bh) ∈ (a , (int , h)) ∷ [] → LS f-id i a x n k bh
          byE (here refl) = subst (LS f-id i a x n a) (cong (λ y → int , er y) eq)
                              (ls-kid 0 x n (sym (Data.Nat.Properties.+-identityʳ a)) refl)
  ls-in f-one i a x n ()
  ls-in f-b i a (mbase h) n (here refl) = ls-field 0 h (sym (Data.Nat.Properties.+-identityʳ i)) refl
  ls-in (f-pair {G₁} fa fb) i a (mpair x y) n {k} {bh} m = by (∈-++⁻ (layerSyms w-bt fa i a (mapY fa x n)) m)
    where
      i′ = proj₁ (proj₂ (Layer.layer (Bt int) G₁ i a))
      a′ = proj₂ (proj₂ (Layer.layer (Bt int) G₁ i a))
      n′ = mapN fa x n
      by : ((k , bh) ∈ layerSyms w-bt fa i a (mapY fa x n)) ⊎ ((k , bh) ∈ layerSyms w-bt fb i′ a′ (mapY fb y n′))
         → LS (f-pair fa fb) i a (mpair x y) n k bh
      by (inj₁ m₁) = byL (ls-in fa i a x n m₁)
        where
          byL : LS fa i a x n k bh → LS (f-pair fa fb) i a (mpair x y) n k bh
          byL (ls-field j h ek nj) = ls-field j h ek (nth-++ˡ (slots fa x) (slots fb y) nj)
          byL (ls-kid cn v nc ek nk) = ls-kid cn v nc ek (nth-++ˡ (kidsN fa x n) (kidsN fb y n′) nk)
      by (inj₂ m₂) = byR (ls-in fb i′ a′ y n′ m₂)
        where
          byR : LS fb i′ a′ y n′ k bh → LS (f-pair fa fb) i a (mpair x y) n k bh
          byR (ls-field j h ek nj) =
            ls-field (length (slots fa x) + j) h (trans ek (trans (cong (_+ j) (layer-i fa i a x)) (Data.Nat.Properties.+-assoc i _ j)))
                     (nth-++ʳ (slots fa x) (slots fb y) nj)
          byR (ls-kid cn v nc ek nk) =
            ls-kid (length (kidsN fa x n) + cn) v nc (trans ek (trans (cong (_+ cn) (layer-a fa i a x n)) (Data.Nat.Properties.+-assoc a _ cn)))
                   (nth-++ʳ (kidsN fa x n) (kidsN fb y n′) nk)

  ----------------------------------------------------------------------
  -- ★ a child's field: its slot
  ----------------------------------------------------------------------

  private
    nth-split : ∀ {X : Set} (xs ys : List X) cn {x} → nth (xs ++ ys) cn ≡ just x
              → (Data.Nat.Base._<_ cn (length xs) × nth xs cn ≡ just x) ⊎ (Σ ℕ λ c′ → (cn ≡ length xs + c′) × nth ys c′ ≡ just x)
    nth-split []       ys cn q = inj₂ (cn , refl , q)
    nth-split (x ∷ xs) ys zero q = inj₁ (Data.Nat.Base.s≤s Data.Nat.Base.z≤n , q)
    nth-split (x ∷ xs) ys (suc cn) q = by (nth-split xs ys cn q)
      where
        by : _ ⊎ _ → _
        by (inj₁ (lt , q′)) = inj₁ (Data.Nat.Base.s≤s lt , q′)
        by (inj₂ (c′ , e′ , q′)) = inj₂ (c′ , cong suc e′ , q′)

    nth-lt : ∀ {X : Set} (xs ys : List X) cn → Data.Nat.Base._<_ cn (length xs) → nth (xs ++ ys) cn ≡ nth xs cn
    nth-lt (x ∷ xs) ys zero _ = refl
    nth-lt (x ∷ xs) ys (suc cn) (Data.Nat.Base.s≤s lt) = nth-lt xs ys cn lt

    nth-ge : ∀ {X : Set} (xs ys : List X) c′ → nth (xs ++ ys) (length xs + c′) ≡ nth ys c′
    nth-ge []       ys c′ = refl
    nth-ge (x ∷ xs) ys c′ = nth-ge xs ys c′

  layIn-n : ∀ {H} (fH : Flat H) i (x : MV (LF∙ H T)) → proj₂ (layIn H i) ≡ i + length (slots fH x)
  layIn-n f-id i x = sym (Data.Nat.Properties.+-comm i 1)
  layIn-n f-one i x = sym (Data.Nat.Properties.+-identityʳ i)
  layIn-n f-b i (mbase h) = sym (Data.Nat.Properties.+-comm i 1)
  layIn-n (f-pair {G₁} fa fb) i (mpair x y) =
    trans (layIn-n fb (proj₂ (layIn G₁ i)) y)
          (trans (cong (_+ length (slots fb y)) (layIn-n fa i x))
                 (trans (Data.Nat.Properties.+-assoc i (length (slots fa x)) (length (slots fb y)))
                        (cong (i +_) (sym (Data.List.Properties.length-++ (slots fa x))))))

  kids-len : ∀ {H} (fH : Flat H) i (x : MV (LF∙ H T)) n → length (kidsOf H i) ≡ length (kidsN fH x n)
  kids-len f-id i x n = refl
  kids-len f-one i x n = refl
  kids-len f-b i x n = refl
  kids-len (f-pair {G₁} fa fb) i (mpair x y) n =
    trans (Data.List.Properties.length-++ (kidsOf G₁ i))
          (trans (cong₂ _+_ (kids-len fa i x n) (kids-len fb (proj₂ (layIn G₁ i)) y (mapN fa x n)))
                 (sym (Data.List.Properties.length-++ (kidsN fa x n))))

  kid-slot : ∀ {H} (fH : Flat H) i (x : MV (LF∙ H T)) n {cn f v nc} → nth (kidsOf H i) cn ≡ just f → nth (kidsN fH x n) cn ≡ just (v , nc)
           → Σ ℕ λ j → (f ≡ i + j) × (nth (slots fH x) j ≡ just (sk v))
  kid-slot f-id i x n {zero} refl refl = 0 , sym (Data.Nat.Properties.+-identityʳ i) , refl
  kid-slot f-id i x n {suc cn} () _
  kid-slot f-one i x n () _
  kid-slot f-b i x n () _
  kid-slot (f-pair {G₁} {H₁} fa fb) i (mpair x y) n {cn} {f} {v} {nc} qk qn = by (nth-split (kidsOf G₁ i) (kidsOf H₁ i′) cn qk)
    where
      i′ = proj₂ (layIn G₁ i)
      n′ = mapN fa x n
      by : _ ⊎ _ → Σ ℕ λ j → (f ≡ i + j) × (nth (slots fa x ++ slots fb y) j ≡ just (sk v))
      by (inj₁ (lt , qk′)) =
        let (j , ej , sj) = kid-slot fa i x n qk′ (trans (sym (nth-lt (kidsN fa x n) (kidsN fb y n′) cn (subst (Data.Nat.Base._<_ cn) (kids-len fa i x n) lt))) qn)
        in j , ej , nth-++ˡ (slots fa x) (slots fb y) sj
      by (inj₂ (c′ , ec , qk′)) =
        let qn′ = trans (sym (nth-ge (kidsN fa x n) (kidsN fb y n′) c′))
                        (subst (λ q → nth (kidsN fa x n ++ kidsN fb y n′) q ≡ just (v , nc)) (trans ec (cong (_+ c′) (kids-len fa i x n))) qn)
            (j , ej , sj) = kid-slot fb i′ y n′ qk′ qn′
        in length (slots fa x) + j
           , trans ej (trans (cong (_+ j) (layIn-n fa i x)) (Data.Nat.Properties.+-assoc i _ j))
           , trans (nth-ge (slots fa x) (slots fb y) j) sj

-- ★ the owned fold's (`Induction.fold`)
module NV {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
          (fG : Flat G) (kids : (1 Data.Nat.Base.<ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
          (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
          (nodeS : normal ds alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
  = NVG fG (λ e′ v n → RecOut.w (Induction.fold ds pa alg fG kids w-bt nilS nodeS e′ v n))
           (λ e′ v n → RecOut.n′ (Induction.fold ds pa alg fG kids w-bt nilS nodeS e′ v n))

module NVO {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (fG : Flat G) (kids : (1 Data.Nat.Base.<ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
           (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
           (nodeS : normal ds alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           (e : MV E) where
  open Induction ds pa alg fG kids w-bt nilS nodeS e
  open NV ds pa alg fG kids nilS nodeS e using (mapY; mapN; nodeSyms)
  open SlotsOf {G} using (T)

  -- the map's run's layer and counter: the recursion's
  map-eq : ∀ {H} (fH : Flat H) (x : MV (LF∙ H T)) n → (mapY fH x n ≡ MapOut.y (mapL fH x n)) × (mapN fH x n ≡ MapOut.n′ (mapL fH x n))
  map-eq f-id x n = refl , refl
  map-eq f-one x n = refl , refl
  map-eq f-b x n = refl , refl
  map-eq (f-pair fa fb) (mpair x y) n =
    let ea = map-eq fa x n
        eb = map-eq fb y (mapN fa x n)
    in cong₂ mpair (proj₁ ea) (trans (proj₁ eb) (cong (λ m → MapOut.y (mapL fb y m)) (proj₂ ea)))
       , trans (proj₂ eb) (cong (λ m → MapOut.n′ (mapL fb y m)) (proj₂ ea))

  -- ★ the node's normal form stands for its run's value, at the layer's symbols
  node-mt : ∀ i p n → Mt (σS (nodeSyms p n)) c (Bt int) (RecOut.w (fold (mmu i (minr p)) n))
  node-mt i p n =
    let mo = mapL fG p n
        ss = layerSyms w-bt fG 0 a₀ (MapOut.y mo)
    in subst (λ y → Mt (σS (layerSyms w-bt fG 0 a₀ y)) c (Bt int) (RecOut.w (fold (mmu i (minr p)) n))) (sym (proj₁ (map-eq fG p n)))
         (Out.mt (normal-sound {σS ss} (noS ss) alg (MapOut.n′ mo) nodeS (env-mt e) (m-inr (mt-layer w-bt fG 0 a₀ (MapOut.y mo) ss (λ m → m)))))

-- ★ (L1) the lent fold's (`InductionB.foldB`)
module NVB {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) {p : lentOn ≡ true}
           (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int))
           (fG : Flat G) {z c : SV}
           (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
           (nodeS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
  = NVG fG (λ e′ v n → RecOutW.w (InductionB.foldB ds pa {p} alg fG w-bt nilS nodeS e′ v n))
           (λ e′ v n → RecOutW.n′ (InductionB.foldB ds pa {p} alg fG w-bt nilS nodeS e′ v n))

module NVBO {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) {p : lentOn ≡ true}
            (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int))
            (fG : Flat G) {z c : SV}
            (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
            (nodeS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
            (e : MV E) where
  open InductionB ds pa {p} alg fG w-bt nilS nodeS e
  open NVB ds pa {p} alg fG nilS nodeS e using (mapY; mapN; nodeSyms)
  open SlotsOf {G} using (T)

  -- the lent map's run's symbols and counter: the recursion's (a flat layer's shape is its own, `shapeF`)
  map-eqB : ∀ {H} (fH : Flat H) i a (x : MV (LF∙ H T)) n
          → (layerSymsS w-bt fH i a (MapOutB.y (mapLB fH x n)) ≡ layerSyms w-bt fH i a (mapY fH x n)) × (MapOutB.n′ (mapLB fH x n) ≡ mapN fH x n)
  map-eqB f-id i a x n = refl , refl
  map-eqB f-one i a x n = refl , refl
  map-eqB f-b i a (mbase h) n = refl , refl
  map-eqB (f-pair {G₁} fa fb) i a (mpair x y) n =
    let ea = map-eqB fa i a x n
        i′ = proj₁ (proj₂ (Layer.layer (Bt int) G₁ i a))
        a′ = proj₂ (proj₂ (Layer.layer (Bt int) G₁ i a))
        eb = map-eqB fb i′ a′ y (MapOutB.n′ (mapLB fa x n))
    in cong₂ _++_ (proj₁ ea) (trans (proj₁ eb) (cong (λ m → layerSyms w-bt fb i′ a′ (mapY fb y m)) (proj₂ ea)))
       , trans (proj₂ eb) (cong (mapN fb y) (proj₂ ea))

  -- ★ the node's normal form stands for its lent run's value, at the layer's symbols
  node-mtB : ∀ i q n → Mt (σS (nodeSyms q n)) c (Bt int) (RecOutW.w (foldB (mmu i (minr q)) n))
  node-mtB i q n =
    let mo = mapLB fG q n
        ss = layerSymsS w-bt fG 0 a₀ (MapOutB.y mo)
    in subst (λ s′ → Mt (σS s′) c (Bt int) (RecOutW.w (foldB (mmu i (minr q)) n))) (proj₁ (map-eqB fG 0 a₀ q n))
         (Out.mt (normal-sound {σS ss} (noS ss) alg (MapOutB.n′ mo) nodeS (env-mt (mpair (minr q) e))
                    (m-inr (mt-layerS w-bt fG 0 a₀ (MapOutB.y mo) ss (λ m → m)))))

------------------------------------------------------------------------
-- ★★ (L1) WHAT THE NODE STEP READS OF A FOLD: its answer and counter at a tree, nil's and a node's normal forms, and
-- that they stand for the answer (at no symbol, at the node's). The owned fold's (`Induction.fold`) and the lent one's
-- (`InductionB.foldB`) are its instances; the body (`Body2*`) and the node step (`NodeStep`) are over it.
------------------------------------------------------------------------

record FoldI {G} (fG : Flat G) (E : LTy) : Set where
  field
    ansF : MV E → MV (μt (Kone ⊕f G)) → ℕ → MV (Bt int)
    cntF : MV E → MV (μt (Kone ⊕f G)) → ℕ → ℕ
    z c  : SV
    nil-mtI  : ∀ e j n → Mt (σS []) z (Bt int) (ansF e (mmu j (minl mone)) n)
    node-mtI : ∀ e i p n → Mt (σS (NVG.nodeSyms fG ansF cntF e p n)) c (Bt int) (ansF e (mmu i (minr p)) n)

foldI-own : ∀ {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
            (fG : Flat G) (kids : (1 Data.Nat.Base.<ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
            (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
            (nodeS : normal ds alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
          → FoldI fG E
foldI-own ds pa alg fG kids {z} {c} nilS nodeS = record
  { ansF = λ e v n → RecOut.w (Induction.fold ds pa alg fG kids w-bt nilS nodeS e v n)
  ; cntF = λ e v n → RecOut.n′ (Induction.fold ds pa alg fG kids w-bt nilS nodeS e v n)
  ; z = z ; c = c
  ; nil-mtI = λ e j n → nil-mt ds pa alg (rinv (layered fG kids) w-bt nilS nodeS) e j n
  ; node-mtI = λ e i p n → NVO.node-mt ds pa alg fG kids nilS nodeS e i p n }

foldI-lent : ∀ {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) {p : lentOn ≡ true}
             (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int))
             (fG : Flat G) (kids : (1 Data.Nat.Base.<ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
             (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
             (nodeS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           → FoldI fG E
foldI-lent ds pa {p} alg fG kids {z} {c} nilS nodeS = record
  { ansF = λ e v n → RecOutW.w (InductionB.foldB ds pa {p} alg fG w-bt nilS nodeS e v n)
  ; cntF = λ e v n → RecOutW.n′ (InductionB.foldB ds pa {p} alg fG w-bt nilS nodeS e v n)
  ; z = z ; c = c
  ; nil-mtI = λ e j n → nil-mtB ds pa {p} alg (rinv (layered fG kids) w-bt nilS nodeS) e j n
  ; node-mtI = λ e i q n → NVBO.node-mtB ds pa {p} alg fG nilS nodeS e i q n }
