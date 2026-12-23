-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.CoverB — plan 0.159 arm 6 (the lent list-map) B: ★ A COVERED LENT LIST MAP'S FACTS,
-- DECIDED, over the universe alone (`Arm.ListMap.Cover`'s form at a lent fold). The reader is the owned map's
-- (`Cover.MapRead`, at the lent pair's environment: `shapeF (LIST b) = LIST b`); with `h`'s code at the inner
-- environment's fields (`CovMB`), the lent key's list arm is the destination-passing loop of bench/cata/hand/list-map.s's
-- borrowed form (`freshFun`, `Lowering.ListWriteCode.plain`'s `freshF`), its round `h`'s code between the element's load
-- and its store into the fresh cell (`stepB`): `arm-mapB`, `block-mapB`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map; is-just; is-nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.ListMap.CoverB (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; _⊗t_; lentOn)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.Image.Machine fmt bw using (kbfold; blockᴵ)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vld; vst; vmov; vtag; valloc; jmp; brt; ret; vblock; _⨾_)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; listGate; listOn; genOf; verdictOf; recGate; cellLink; nullTag; st)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (general; forward-monoid; store-map)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (treeFold?)
open import Once.LinCore.VCode.Arm.ListMap.Cover fmt bw using (MapRead; module MapRead; mapRead?; lw-map; gate-map)
open import Once.SourcePath using (SrcPath)
open import Once.CCC.Label using (e-fn)
open import Data.List.Membership.Propositional using (_∈_)

module CMB (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (module ListWriteCode; lentListArm?; named; mkFun; svCE; envF; readsF; seqI; blockFun; lentArmOr; recWrap; recForm; recForm-off; listOr; lowBlock)
  open In U using (CIn)

  -- ★ the lent map's function at block `j` (`ListWriteCode.plain`'s `freshF`, a cell of two words): 0 the first fresh
  -- cell, the answer; 1 a later one, linked from the one before; 2 the round; 3 the end, the last link nil; 4 nil
  freshFun : ℕ → ℕ → List ℕ → List (VIns ℕ) → ℕ → VFun ℕ
  freshFun j x ps is fr = mkFun (e-fn (nameOf j)) ps
    (brt x 4 [] 0 [] , st fr (Data.List.map (vblock [])
       ( (valloc (2 + x) 2 ⨾ vmov (suc x) (2 + x) ⨾ jmp 2 [])
       ∷ (valloc (3 + x) 2 ⨾ vst (2 + x) cellLink (3 + x) ⨾ vmov (2 + x) (3 + x) ⨾ jmp 2 [])
       ∷ seqI is (brt x 3 [] 1 [])
       ∷ (vtag (3 + x) nullTag ⨾ vst (2 + x) cellLink (3 + x) ⨾ ret (suc x ∷ []))
       ∷ ret (x ∷ []) ∷ [])))

  -- ★ the round's step: the element's word loaded, `h`'s code, its word stored into the fresh cell, on to the next cell
  stepB : ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ)
  stepB x is v = (vld (6 + x + 0) x 1 ∷ is ++ vst (2 + x) 1 v ∷ []) ++ [] ++ vld x x cellLink ∷ []

  -- ★ the code's facts of a lent map: its reader, and `h`'s code at the element's word, the inner environment's fields
  record CovMB {Γ′} (ds′ : Defs Γ′) {E b₁ b₂} (alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))) : Set where
    field
      R      : MapRead ds′ alg
      hR     : readsF (MapRead.h R) [] ≡ 0 ∷ []
      is     : List (VIns ℕ)
      v fr′  : ℕ
      hC     : svCE (MapRead.h R) (envF (6 + wsz E)) (6 + wsz E + 2) ≡ just (is , v ∷ [] , fr′)

  private
    reads0 : (l : List ℕ) → Maybe (l ≡ 0 ∷ [])
    reads0 (zero ∷ []) = just refl
    {-# CATCHALL #-}
    reads0 l           = nothing

    oneC : (m : Maybe (List (VIns ℕ) × List ℕ × ℕ)) → Maybe (Σ (List (VIns ℕ)) λ is → Σ ℕ λ v → Σ ℕ λ fr → m ≡ just (is , v ∷ [] , fr))
    oneC (just (is , (v ∷ []) , fr)) = just (is , v , fr , refl)
    {-# CATCHALL #-}
    oneC m                           = nothing

    ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
    ≡ᵇ-refl zero    = refl
    ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

    map-cong : ∀ {X Y : Set} {f : X → Y} {m m′ : Maybe X} → m ≡ m′ → map f m ≡ map f m′
    map-cong refl = refl

    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  e = refl
    ∧-l false ()

  covMB? : ∀ {Γ′} (ds′ : Defs Γ′) {E b₁ b₂} (alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂)))
         → Maybe (CovMB ds′ alg)
  covMB? ds′ {E} alg =
    mapRead? ds′ alg >>= λ R →
    reads0 (readsF (MapRead.h R) []) >>= λ RS →
    oneC (svCE (MapRead.h R) (envF (6 + wsz E)) (6 + wsz E + 2)) >>= λ C →
    just (record { R = R ; hR = RS ; is = proj₁ C ; v = proj₁ (proj₂ C) ; fr′ = proj₁ (proj₂ (proj₂ C))
                 ; hC = proj₂ (proj₂ (proj₂ C)) })

  -- ★★ the lent key's list arm is the destination-passing loop, its round `stepB`
  arm-mapB : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
               (C : CovMB ds′ alg) j
           → lentListArm? ds′ j (LIST b₁) alg
             ≡ just (named j (freshFun j (wsz E) (wsz E ∷ upTo (wsz E)) (stepB (wsz E) (CovMB.is C) (CovMB.v C)) (CovMB.fr′ C)))
  arm-mapB {ds′ = ds′} {E} {b₁} {b₂} {alg} C j =
    trans (cong (λ b → if b then map (named j) (Lowering.listLoop U ncty false j x ps (LIST b₁) (μt (LIST b₂)) (listWrite? ds′ (LIST b₁) alg)) else nothing)
                (gate-map R))
   (trans (cong (λ w → map (named j) (Lowering.listLoop U ncty false j x ps (LIST b₁) (μt (LIST b₂)) w)) (lw-map R))
          (cong (map (named j)) (map-cong BODY)))
    where
      open CovMB C
      h = MapRead.h R
      x = wsz E
      ps = wsz E ∷ upTo (wsz E)
      module L = ListWriteCode false x 2 2
      PF : L.putF false L.m [] 0 (h ∷ []) (L.flds + 2) ≡ just (L.loads [] (readsF h []) ++ is ++ vst L.m 1 v ∷ [] , readsF h [] , fr′)
      PF = cong (L.putW false L.m [] 0 h []) hC
      KM : (if L.m ≡ᵇ L.m then [] else vmov L.m L.m ∷ []) ≡ []
      KM = cong (λ b → if b then [] else vmov L.m L.m ∷ []) (≡ᵇ-refl L.m)
      BODY : (L.putF false L.m [] 0 (h ∷ []) (L.flds + 2) >>= λ q →
                map (λ p → proj₁ q ++ proj₁ p ++ vld x x cellLink ∷ [] , proj₂ p)
                    (L.more (proj₁ (proj₂ q)) L.m [] (proj₂ (proj₂ q)) (λ l → if l ≡ᵇ L.m then [] else vmov L.m l ∷ [])))
             ≡ just (stepB x is v , fr′)
      BODY = trans (cong (λ m₀ → m₀ >>= λ q → map (λ p → proj₁ q ++ proj₁ p ++ vld x x cellLink ∷ [] , proj₂ p)
                                                 (L.more (proj₁ (proj₂ q)) L.m [] (proj₂ (proj₂ q)) (λ l → if l ≡ᵇ L.m then [] else vmov L.m l ∷ []))) PF)
              (trans (cong (λ ks → just ((L.loads [] (readsF h []) ++ is ++ vst L.m 1 v ∷ []) ++ ks ++ vld x x cellLink ∷ [] , fr′)) KM)
                     (cong (λ rs → just ((L.loads [] rs ++ is ++ vst L.m 1 v ∷ []) ++ [] ++ vld x x cellLink ∷ [] , fr′)) hR))

  -- ★★ the lent key's block, where the cover reads it and its list write is on: the destination-passing loop
  block-mapB : ∀ j {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
                 (ev : CIn (blockᴵ (kbfold {at = pa} ds′ (LIST b₁) p alg))) (C : CovMB ds′ alg)
             → listOn (kbfold {at = pa} ds′ (LIST b₁) p alg) ≡ true
             → blockFun j (kbfold {at = pa} ds′ (LIST b₁) p alg) ev
               ≡ named j (freshFun j (wsz E) (wsz E ∷ upTo (wsz E)) (stepB (wsz E) (CovMB.is C) (CovMB.v C)) (CovMB.fr′ C))
  block-mapB j {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} ev C l =
    go (verdictOf (kbfold {at = pa} ds′ (LIST b₁) p alg)) refl (∧-l (genOf (verdictOf (kbfold {at = pa} ds′ (LIST b₁) p alg))) l)
    where
      R = CovMB.R C
      shut : recGate ds′ (LIST b₁) alg ≡ false
      shut = cong₂ (λ t w → is-nothing t ∧ (is-nothing w ∧ is-just (recursion? ds′ (LIST b₁) alg))) (MapRead.noTree R) (lw-map R)
      go : ∀ m → verdictOf (kbfold {at = pa} ds′ (LIST b₁) p alg) ≡ m → genOf m ≡ true
         → lentArmOr ds′ j (LIST b₁) {pa = pa} p alg ev (verdictOf (kbfold {at = pa} ds′ (LIST b₁) p alg))
           ≡ named j (freshFun j (wsz E) (wsz E ∷ upTo (wsz E)) (stepB (wsz E) (CovMB.is C) (CovMB.v C)) (CovMB.fr′ C))
      go (just (general r)) q _ =
        trans (cong (lentArmOr ds′ j (LIST b₁) {pa = pa} p alg ev) q)
              (cong₂ (λ m g → recWrap j m (listOr j g (lowBlock j (kbfold {at = pa} ds′ (LIST b₁) p alg) ev)))
                     (recForm-off false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (LIST b₁) (μt (LIST b₂)) alg shut)
                     (arm-mapB C j))
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()
