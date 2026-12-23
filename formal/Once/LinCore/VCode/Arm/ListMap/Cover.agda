-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.Cover — plan 0.159 arm 5 (list-map) B2(d): ★ A COVERED LIST MAP'S FACTS, DECIDED, over
-- the universe alone (`Arm.Walk.CoverRev`'s form, the narrowed milestone: a list of words written in place, one word
-- an element, of the element's own word).
--
-- The reader (`MapRead`): the algebra's nil a nil, its cons a cell of one word `h` before the folded tail, `h` reading
-- the element's word alone, not that word itself. Then the list write's reader reads one cell of `h` (`lw-map`), its
-- gate is open (`gate-map`), and, with `h`'s code (`CovM`), the key's list arm is the in-place loop of
-- bench/cata/hand/list-map.s, its round `h`'s code between the element's load and its store (`arm-map`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map; is-just; is-nothing)
open import Data.Maybe using (_<∣>_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.ListMap.Cover (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Kb)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own; isNil; TreeFold; treeFold?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (ListWrite; lwrite; lwork; listWrite?; module Read)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-in)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.Image.Machine fmt bw using (kfold; blockᴵ)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; vld; vst; vmov; jmp; brt; ret; vblock; _⨾_)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; listGate; listOn; genOf; verdictOf; recGate; cellLink; st)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (general; forward-monoid; store-map)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.SourcePath using (SrcPath)
open import Once.CCC.Label using (e-fn)
open import Data.List.Membership.Propositional using (_∈_)

-- ★ THE MAP READER: nil a nil, cons one cell of `h` before the folded tail, `h` of the element's word alone
record MapRead {Γ E b₁ b₂} (ds : Defs Γ) (alg : Tm Γ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))) : Set where
  field
    zv h   : SV
    nilA   : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just (sv-in (sv-inl zv))
    consA  : normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just (sv-in (sv-inr (sv-pair h (sv-var 1))))
    hOwn   : own [] 1 h ≡ true
    noTree : treeFold? ds (LIST b₁) alg ≡ nothing

private
  got : ∀ {A : Set} (m : Maybe A) → Maybe (Σ A λ x → m ≡ just x)
  got (just x) = just (x , refl)
  got nothing  = nothing

  nilV : (m : Maybe SV) → Maybe (Σ SV λ v → m ≡ just (sv-in (sv-inl v)))
  nilV (just (sv-in (sv-inl v))) = just (v , refl)
  {-# CATCHALL #-}
  nilV m                         = nothing

  consV : (m : Maybe SV) → Maybe (Σ SV λ h → m ≡ just (sv-in (sv-inr (sv-pair h (sv-var 1)))))
  consV (just (sv-in (sv-inr (sv-pair h (sv-var (suc zero)))))) = just (h , refl)
  {-# CATCHALL #-}
  consV m                                                      = nothing

  isT : (b : Bool) → Maybe (b ≡ true)
  isT true  = just refl
  isT false = nothing

  none : ∀ {A : Set} (m : Maybe A) → Maybe (m ≡ nothing)
  none nothing  = just refl
  none (just _) = nothing

mapRead? : ∀ {Γ E b₁ b₂} (ds : Defs Γ) (alg : Tm Γ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))) → Maybe (MapRead ds alg)
mapRead? {E = E} {b₁} ds alg =
  nilV (normal ds alg (envOf E) (sv-inl sv-unit)) >>= λ Z →
  consV (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))) >>= λ C →
  isT (own [] 1 (proj₁ C)) >>= λ O →
  none (treeFold? ds (LIST b₁) alg) >>= λ T →
  just (record { zv = proj₁ Z ; h = proj₁ C ; nilA = proj₂ Z ; consA = proj₂ C ; hOwn = O ; noTree = T })

-- ★ the list write's reader reads one cell of `h`
lw-map : ∀ {Γ E b₁ b₂} {ds : Defs Γ} {alg : Tm Γ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))} (R : MapRead ds alg)
       → listWrite? ds (LIST b₁) alg ≡ just (lwrite nothing ((MapRead.h R ∷ []) ∷ []))
lw-map {E = E} {b₁} {b₂} {ds} {alg} R =
  trans (cong (λ m → m >>= λ z → normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) >>= λ c →
                       if isNil z then Read.consOf 1 (Kb b₂) c else nothing) nilA)
  (trans (cong (λ m → m >>= λ c → Read.consOf 1 (Kb b₂) c) consA)
         (cong (λ b → ((if b ∧ true then just ((h ∷ []) ∷ []) else nothing) >>= λ cs → just (lwrite nothing cs))
                      <∣> map lwork (Read.workOf 1 (Kb b₂) 3 (sv-in (sv-inr (sv-pair h (sv-var 1))))))
               hOwn))
  where
    open MapRead R

-- ★ …so the list write's gate is open
gate-map : ∀ {Γ E b₁ b₂} {ds : Defs Γ} {alg : Tm Γ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))} (R : MapRead ds alg)
         → listGate ds (LIST b₁) alg ≡ true
gate-map {b₁ = b₁} {ds = ds} {alg = alg} R =
  cong₂ (λ t w → is-nothing t ∧ is-just w) (MapRead.noTree R) (lw-map R)

module CM (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (module ListWriteCode; listArm?; named; mkFun; svCE; envF; readsF; isField; seqI; blockFun; armOr; recWrap; recForm; recForm-off; listOr; lowBlock)
  open In U using (CIn)

  -- ★ the in-place map's function at block `j` (`ListWriteCode.plain`'s `inPlaceF`): 0 the first cell kept, 1 the
  -- round, 2 the end, 3 nil
  inPlace : ℕ → ℕ → List ℕ → List (VIns ℕ) → ℕ → VFun ℕ
  inPlace j x ps is fr = mkFun (e-fn (nameOf j)) ps
    (brt x 3 [] 0 [] , st fr (Data.List.map (vblock [])
       ( (vmov (suc x) x ⨾ jmp 1 [])
       ∷ seqI is (brt x 2 [] 1 [])
       ∷ ret (suc x ∷ [])
       ∷ ret (x ∷ []) ∷ [])))

  -- ★ the round's step: the element's word loaded, `h`'s code, its word stored in place, on to the next cell
  stepM : ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ)
  stepM x is v = vld (6 + x + 0) x 1 ∷ ((is ++ vst x 1 v ∷ []) ++ vld x x cellLink ∷ [])

  -- ★ the code's facts of a map: its reader, and `h`'s code at the element's word
  record CovM {Γ′} (ds′ : Defs Γ′) {E b₁ b₂} (alg : Tm Γ′ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))) : Set where
    field
      R      : MapRead ds′ alg
      hF     : isField 0 (MapRead.h R) ≡ false
      hR     : readsF (MapRead.h R) [] ≡ 0 ∷ []
      is     : List (VIns ℕ)
      v fr′  : ℕ
      hC     : svCE (MapRead.h R) (envF (6 + wsz E)) (6 + wsz E + 2) ≡ just (is , v ∷ [] , fr′)

  private
    isF : (b : Bool) → Maybe (b ≡ false)
    isF false = just refl
    isF true  = nothing

    reads0 : (l : List ℕ) → Maybe (l ≡ 0 ∷ [])
    reads0 (zero ∷ []) = just refl
    {-# CATCHALL #-}
    reads0 l           = nothing

    oneC : (m : Maybe (List (VIns ℕ) × List ℕ × ℕ)) → Maybe (Σ (List (VIns ℕ)) λ is → Σ ℕ λ v → Σ ℕ λ fr → m ≡ just (is , v ∷ [] , fr))
    oneC (just (is , (v ∷ []) , fr)) = just (is , v , fr , refl)
    {-# CATCHALL #-}
    oneC m                           = nothing

  covM? : ∀ {Γ′} (ds′ : Defs Γ′) {E b₁ b₂} (alg : Tm Γ′ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))) → Maybe (CovM ds′ alg)
  covM? ds′ {E} alg =
    mapRead? ds′ alg >>= λ R →
    isF (isField 0 (MapRead.h R)) >>= λ F →
    reads0 (readsF (MapRead.h R) []) >>= λ RS →
    oneC (svCE (MapRead.h R) (envF (6 + wsz E)) (6 + wsz E + 2)) >>= λ C →
    just (record { R = R ; hF = F ; hR = RS ; is = proj₁ C ; v = proj₁ (proj₂ C) ; fr′ = proj₁ (proj₂ (proj₂ C))
                 ; hC = proj₂ (proj₂ (proj₂ C)) })

  private
    map-cong : ∀ {X Y : Set} {f : X → Y} {m m′ : Maybe X} → m ≡ m′ → map f m ≡ map f m′
    map-cong refl = refl

  -- ★★ the key's list arm is the in-place loop, its round `stepM`
  arm-map : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {alg : Tm Γ′ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))} (C : CovM ds′ alg) j
          → listArm? ds′ j (LIST b₁) alg
            ≡ just (named j (inPlace j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (stepM (wsz E) (CovM.is C) (CovM.v C)) (CovM.fr′ C)))
  arm-map {ds′ = ds′} {E} {b₁} {b₂} {alg} C j =
    trans (cong (λ b → if b then map (named j) (Lowering.listLoop U ncty true j x ps (LIST b₁) (μt (LIST b₂)) (listWrite? ds′ (LIST b₁) alg)) else nothing)
                (gate-map R))
   (trans (cong (λ w → map (named j) (Lowering.listLoop U ncty true j x ps (LIST b₁) (μt (LIST b₂)) w)) (lw-map R))
          (cong (map (named j)) (map-cong BODY)))
    where
      open CovM C
      h = MapRead.h R
      x = wsz E
      ps = upTo (wsz E) ++ wsz E ∷ []
      module L = ListWriteCode true x 2 2
      RA : List ℕ
      RA = if isField 0 h then [] else readsF h []
      RAe : RA ≡ 0 ∷ []
      RAe = trans (cong (λ b → if b then [] else readsF h []) hF) hR
      PF : L.putF true x RA 0 (h ∷ []) (L.flds + 2) ≡ just (L.loads RA (readsF h []) ++ is ++ vst x 1 v ∷ [] , RA ++ readsF h [] , fr′)
      PF = trans (cong (λ b → if b then L.putF true x RA 1 [] (L.flds + 2) else L.putW true x RA 0 h [] (svCE h (envF L.flds) (L.flds + 2))) hF)
                 (cong (L.putW true x RA 0 h []) hC)
      BODY : map (λ q → L.loads [] RA ++ proj₁ q ++ vld x x cellLink ∷ [] , proj₂ (proj₂ q)) (L.putF true x RA 0 (h ∷ []) (L.flds + 2))
             ≡ just (stepM x is v , fr′)
      BODY = trans (cong (map (λ q → L.loads [] RA ++ proj₁ q ++ vld x x cellLink ∷ [] , proj₂ (proj₂ q))) PF)
              (trans (cong (λ rs → just (L.loads [] rs ++ (L.loads rs (readsF h []) ++ is ++ vst x 1 v ∷ []) ++ vld x x cellLink ∷ [] , fr′)) RAe)
                     (cong (λ rs → just (vld (6 + x + 0) x 1 ∷ (L.loads (0 ∷ []) rs ++ is ++ vst x 1 v ∷ []) ++ vld x x cellLink ∷ [] , fr′)) hR))

  private
    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  e = refl
    ∧-l false ()

  -- ★★ the key's block, where the cover reads it and its list write is on: the in-place loop
  block-map : ∀ j {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
                (ev : CIn (blockᴵ (kfold {at = pa} ds′ (LIST b₁) alg))) (C : CovM ds′ alg)
            → listOn (kfold {at = pa} ds′ (LIST b₁) alg) ≡ true
            → blockFun j (kfold {at = pa} ds′ (LIST b₁) alg) ev
              ≡ named j (inPlace j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (stepM (wsz E) (CovM.is C) (CovM.v C)) (CovM.fr′ C))
  block-map j {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} ev C l =
    go (verdictOf (kfold {at = pa} ds′ (LIST b₁) alg)) refl (∧-l (genOf (verdictOf (kfold {at = pa} ds′ (LIST b₁) alg))) l)
    where
      R = CovM.R C
      shut : recGate ds′ (LIST b₁) alg ≡ false
      shut = cong₂ (λ t w → is-nothing t ∧ (is-nothing w ∧ is-just (recursion? ds′ (LIST b₁) alg))) (MapRead.noTree R) (lw-map R)
      go : ∀ m → verdictOf (kfold {at = pa} ds′ (LIST b₁) alg) ≡ m → genOf m ≡ true
         → armOr ds′ j (LIST b₁) {pa = pa} alg ev (verdictOf (kfold {at = pa} ds′ (LIST b₁) alg))
           ≡ named j (inPlace j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (stepM (wsz E) (CovM.is C) (CovM.v C)) (CovM.fr′ C))
      go (just (general r)) q _ =
        trans (cong (armOr ds′ j (LIST b₁) {pa = pa} alg ev) q)
              (cong₂ (λ m g → recWrap j m (listOr j g (lowBlock j (kfold {at = pa} ds′ (LIST b₁) alg) ev)))
                     (recForm-off true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (LIST b₁) (μt (LIST b₂)) alg shut)
                     (arm-map C j))
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()
