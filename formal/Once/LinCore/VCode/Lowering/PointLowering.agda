-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Lowering.PointLowering (was `VLowAt`, T4b) — plan 0.159 R2b (D611): ★ A POINT'S LOWERING,
-- INSIDE ITS FUNCTION'S (VLower's `LowAt.SubLow`).
--
-- `VLow F c`: how the code `c` at a point was lowered — its names, its
-- evidence, its continuation (which grows the blocks) and the builder's
-- state — with the blocks that lowering made reaching the function's final
-- state `F` (`Fin`). From a construct's point, its sub-points' lowerings
-- (a case's arms, a loop's body and exit) and the blocks the construct's code
-- jumps to, found in `F` with their content: what a jump there runs.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_; _<_)
open import Data.Nat.Properties using (≤-trans; ≤-refl; <-trans; <-≤-trans; <⇒≤; n<1+n; ≤-reflexive)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Maybe.Base using (just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Membership.Propositional using (_∈_)
import Data.Empty
import Data.Unit
open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; _∧_)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Lowering.PointLowering
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (vblock; VCode; VIns; brt; jmp; _⨾_; valloc; vtag; vcall)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw
open import Once.LinCore.Lower fmt bw using (idx; nameOf; nameA)
open import Once.LinCore.VCode.Compile.While fmt bw
  using (FinS; fin-l; fin-r; fin-o; finS; armV; armF; armOK; ArmV; aout; around; ano; consA; outP; roundP;
         RoundV; rnd; rno; consR; roundV; roundOK; quietI; quietPre; PopsV; pv; pvn; popsV; popsOK)

-- a reservation's index is past every earlier block
res-< : ∀ a → length (St.blks a) < length (St.blks (proj₂ (reserve a)))
res-< a = subst (length (St.blks a) <_) (sym (len-reserve a)) (n<1+n _)

-- (plan 0.159, ana Part B, G1) an instruction not fused with the code after it (`Lower.injV`: an injection then a case
-- or a roll is lowered as one)
module Fu (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (InjV; iv-l; iv-r; iv-in; iv-o; RollV; rv-in; rv-o; rollV)

  -- (B2) a roll lowered as the injection, then the roll: its node a tagged cell (`Lower.rollPick`'s `gen`)
  cellLay : MuLay → Bool
  cellLay lay-cell = true
  cellLay lay-null = false

  genRoll : ∀ {Γ X Y} {t : LTm Γ X Y} → RollV t → Bool
  genRoll (rv-in {F = F}) = cellLay (muLay F)
  genRoll rv-o            = true

  unfused : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} → InjV i c → Bool
  unfused iv-l              = false
  unfused iv-r              = false
  unfused (iv-in {t = t} _) = genRoll (rollV t)
  unfused iv-o              = true

----------------------------------------------------------------------
-- ★ (plan 0.159, ana Part B, B3) a code's suffix (`c` a suffix of `b`): where in a while's round a test point is. A
-- round's case is its one case-suffix (`suf-case`)
----------------------------------------------------------------------

data Suffix {T} : ∀ {sh₀} → Codeᴵ sh₀ T → ∀ {sh} → Codeᴵ sh T → Set where
  s-here : ∀ {sh} {c : Codeᴵ sh T} → Suffix c c
  s-cons : ∀ {sh₀ sh₁ sh} {i : Insᴵ sh₀ sh₁} {b : Codeᴵ sh₁ T} {c : Codeᴵ sh T} → Suffix b c → Suffix (i ⨾ b) c

suf-next : ∀ {T sh₀ sh sh′} {b : Codeᴵ sh₀ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} → Suffix b (i ⨾ c) → Suffix b c
suf-next s-here     = s-cons s-here
suf-next (s-cons s) = s-cons (suf-next s)

data CaseEq {T Es X Y S} (c₁ : Codeᴵ (Es ∣ X ∷ S) T) (c₂ : Codeᴵ (Es ∣ Y ∷ S) T)
  : ∀ {Es′ X′ Y′ S′} → Codeᴵ (Es′ ∣ X′ ∷ S′) T → Codeᴵ (Es′ ∣ Y′ ∷ S′) T → Set where
  case-eq : CaseEq c₁ c₂ c₁ c₂

suf-case : ∀ {T sh₀} {b : Codeᴵ sh₀ T} {Es X Y S} {c₁ : Codeᴵ (Es ∣ X ∷ S) T} {c₂ : Codeᴵ (Es ∣ Y ∷ S) T}
             {Es′ X′ Y′ S′} {d₁ : Codeᴵ (Es′ ∣ X′ ∷ S′) T} {d₂ : Codeᴵ (Es′ ∣ Y′ ∷ S′) T}
         → Suffix b (case c₁ c₂) → Suffix b (case d₁ d₂) → CaseEq c₁ c₂ d₁ d₂
suf-case s-here     s-here      = case-eq
suf-case (s-cons s) (s-cons s′) = suf-case s s′

----------------------------------------------------------------------
-- ★ (plan 0.159, ana Part B, B2) THE WALK A POINT IS LOWERED IN (`Mode`): the function's code walk (`lowC`, ending
-- in its continuation `k`), or one of a while's (`Lower.whileL`): the round before its test (`lowT₁`, `x` its exit),
-- the round again after an arm (`lowT₂`: the loop rotated, its test the branch to the arms' blocks `l₁ l₂`), an arm
-- before its injection (`lowArm`). A while's point's code is a suffix of its round (the test ahead) or of an arm (the
-- injection ahead): `okM`. An instruction lowered as itself, then the rest, in its walk (`plainB`): the code's
-- equation (`plain-eq`) and the rest's invariant (`plain-ok`).
----------------------------------------------------------------------

module Md (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty
  open Fu U ncty using (unfused; genRoll; cellLay)
  open G U ncty
  open In U using (CIn; IIn)

  data Mode : Sh → Set where
    mK   : ∀ {T} (k : Kont T) → KG k → Mode T
    mT₁  : ∀ {E Es A B S} (x : Kont (E ∷ Es ∣ B ∷ S)) → KG x → (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn cR
         → Nms (E ∷ Es ∣ A ∷ S) → Mode (E ∷ Es ∣ (B ⊕t A) ∷ S)
    mT₂  : ∀ {E Es A B S} → ℕ → ℕ → (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → Mode (E ∷ Es ∣ (B ⊕t A) ∷ S)
    mArm : ∀ {E Es A B S} → ℕ → ℕ → (x : Kont (E ∷ Es ∣ B ∷ S)) → KG x → (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S))
         → CIn cR → Nms (E ∷ Es ∣ A ∷ S) → Mode (E ∷ Es ∣ (B ⊕t A) ∷ S)

  -- the function's walk
  data IsK {T} : Mode T → Set where
    isK : ∀ {k kg} → IsK (mK k kg)

  -- a while's round (its test prefix and its case)
  IsT : ∀ {T} → Mode T → Set
  IsT (mK _ _)              = ⊥
  IsT (mT₁ _ _ _ _ _)       = ⊤
  IsT (mT₂ _ _ _)             = ⊤
  IsT (mArm _ _ _ _ _ _ _)  = ⊥

  -- a plain loop's round: ending in the dispatch (to the exit block `x`, else the head `h`)
  dispM : ∀ {E Es A B S} → ℕ → ℕ → Mode (E ∷ Es ∣ (B ⊕t A) ∷ S)
  dispM {A = A} {B = B} h x = mK (dispK {A = A} {B = B} h x) (dispK-g {A = A} {B = B} h x)

  lowM : ∀ {sh T} → Nms sh → (c : Codeᴵ sh T) → CIn c → Mode T → St → VCode ℕ × St
  lowM nm c ec (mK k _) σ                   = lowC nm c ec k σ
  lowM nm c ec (mT₁ x _ cR evR nC) σ        = lowT₁ x cR evR nC nm c ec σ
  lowM nm c ec (mT₂ l₁ l₂ _) σ                = lowT₂ l₁ l₂ nm c ec σ
  lowM nm c ec (mArm l₁ l₂ x _ cR evR nC) σ = lowArm l₁ l₂ x cR evR nC nm c ec σ

  lowM-g : ∀ {sh T} (nm : Nms sh) (c : Codeᴵ sh T) (ec : CIn c) (m : Mode T) σ → Grows σ (proj₂ (lowM nm c ec m σ))
  lowM-g nm c ec (mK k kg) σ                   = lowC-g nm c ec kg σ
  lowM-g nm c ec (mT₁ x xg cR evR nC) σ        = lowT₁-g xg cR evR nC nm c ec σ
  lowM-g nm c ec (mT₂ l₁ l₂ _) σ                 = lowT₂-g l₁ l₂ nm c ec σ
  lowM-g nm c ec (mArm l₁ l₂ x xg cR evR nC) σ = lowArm-g l₁ l₂ xg cR evR nC nm c ec σ

  okM : ∀ {sh T} → Mode T → Codeᴵ sh T → Bool
  okM (mK _ _) c             = true
  okM (mT₁ _ _ _ _ _) c      = canWhile c
  okM (mT₂ _ _ _) c            = canWhile c
  okM (mArm _ _ _ _ _ _ _) c = armOK (armV c)

  -- ★ (B3) a while's test point's place: its code a suffix of the round's body
  PosM : ∀ {sh T} → Mode T → Codeᴵ sh T → Set
  PosM (mK _ _) c              = ⊤
  PosM (mT₁ _ _ cR _ _) c      = Suffix cR c
  PosM (mT₂ _ _ cR) c          = Suffix cR c
  PosM (mArm _ _ _ _ _ _ _) c  = ⊤

  posNext : ∀ {sh sh′ T} (m : Mode T) {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} → PosM m (i ⨾ c) → PosM m c
  posNext (mK _ _) p             = tt
  posNext (mT₁ _ _ _ _ _) p      = suf-next p
  posNext (mT₂ _ _ _) p          = suf-next p
  posNext (mArm _ _ _ _ _ _ _) p = tt

  -- the code's place in its walk
  OkM : ∀ {sh T} → Mode T → Codeᴵ sh T → Set
  OkM m c = okM m c ≡ true × PosM m c

  -- an arm's instruction lowered as itself: not its last injection (only pops after it), nor rolled into a null-nil
  -- node (`Lower.lowArmJ`: an injection then a case is lowered as itself there)
  notIn : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} → InjV i c → Bool
  notIn iv-l              = true
  notIn iv-r              = true
  notIn (iv-in {t = t} _) = genRoll (rollV t)
  notIn iv-o              = true

  armPlain : ∀ {sh sh′ T} (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) → FinS i → Bool
  armPlain i c fin-l = not (isPops c) ∧ notIn (injV i c)
  armPlain i c fin-r = not (isPops c) ∧ notIn (injV i c)
  armPlain i c fin-o = true

  -- the function's walk: not an accumulator site's unpair, nor an injection lowered with what follows
  kPlain : ∀ {sh sh′ T} (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) → CIn c → UpV i → Bool
  kPlain _ c ec up-u = not (siteOn? c ec)
  kPlain i c ec up-o = unfused (injV i c)

  plainB : ∀ {sh sh′ T} → Mode T → (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) → CIn c → Bool
  plainB (mK _ _) i c ec             = kPlain i c ec (upV i)
  plainB (mT₁ _ _ _ _ _) i c ec      = true
  plainB (mT₂ _ _ _) i c ec            = true
  plainB (mArm _ _ _ _ _ _ _) i c ec = armPlain i c (finS i)

  not-t : ∀ b → not b ≡ true → b ≡ false
  not-t false _ = refl
  not-t true ()

  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true _ = refl
  ∧-l false ()

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true e = e
  ∧-r false ()

  ∧-in : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-in refl e = e

  -- a test decided
  if-false : ∀ {X : Set} b {x y : X} → b ≡ false → (if b then x else y) ≡ y
  if-false b refl = refl

  if-true : ∀ {X : Set} b {x y : X} → b ≡ true → (if b then x else y) ≡ x
  if-true b refl = refl

  -- ★ (plan 0.159 arm 3, foldl) the accumulator site off: its lowering is the default (the `unpair`'s renaming, then
  -- the rest), stage by stage over the views
  siteK-off : ∀ {Es X B S R T} (nm : Nms (Es ∣ (X ⊗t B) ∷ S)) ew j (c : Codeᴵ (Es ∣ R ∷ S) T) (ec : CIn c) k σ m d
            → Data.Maybe.Base.is-just m ≡ false → siteK nm ew j c ec k σ m d ≡ d
  siteK-off nm ew j c ec k σ nothing d e = refl

  isj-map : ∀ {A B : Set} (h : A → B) m → Data.Maybe.Base.is-just (Data.Maybe.Base.map h m) ≡ Data.Maybe.Base.is-just m
  isj-map h (just x) = refl
  isj-map h nothing  = refl

  siteCV-off : ∀ {Es X C B S T σ′} (nm : Nms (Es ∣ (X ⊗t B) ∷ S)) ew (κ : Key σ′) j (c : Codeᴵ (Es ∣ C ∷ B ∷ S) T) (ec : CIn c) k σ d
               (v : PoV c) → siteOnC j κ c v ≡ false → siteCV nm ew κ j c ec k σ d v ≡ d
  siteCV-off nm ew κ j _ ec k σ d (po-k c) e = siteK-off nm ew j c (proj₂ (proj₂ (proj₂ ec))) k σ (accFn j κ) d (trans (isj-map (accNamed j) (accFn₀ κ)) e)
  siteCV-off nm ew κ j c ec k σ d po-o     e = refl

  siteBV-off : ∀ {Es B S T σ′} (nm : Nms (BSig.top σ′ ⊳ Es ∣ _ ∷ S)) (κ : Key σ′) (κ∈ : (σ′ , κ) ∈ allK U)
               (c : Codeᴵ (BSig.top σ′ ⊳ Es ∣ BSig.cod σ′ ∷ B ∷ S) T) (ec : CIn c) k σ d (v : SgV σ′)
             → siteOnB κ κ∈ c v ≡ false → siteBV nm κ κ∈ c ec k σ d v ≡ d
  siteBV-off nm κ κ∈ c ec k σ d (sg-j E X C) e = siteCV-off nm (topE nm) κ (idx κ∈) c ec k σ d (poV c) e
  siteBV-off nm κ κ∈ c ec k σ d sg-o         e = refl

  siteAV-off : ∀ {Es A B S T} (nm : Nms (Es ∣ (A ⊗t B) ∷ S)) (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (ec : CIn c) k σ d (v : CaV c)
             → siteOnA c ec v ≡ false → siteAV nm c ec k σ d v ≡ d
  siteAV-off nm _ ec k σ d (ca-k {σ = s} κ c) e = siteBV-off nm κ (proj₁ ec) c (proj₂ ec) k σ d (sgV s) e
  siteAV-off nm c ec k σ d ca-o               e = refl

  -- a roll whose node is a tagged cell is the injection's code, then the roll's
  cellPick : ∀ l w s ns (kr : Nm → St → VCode ℕ × St) (gen : St → VCode ℕ × St) σ → cellLay l ≡ true → rollPick l w s ns kr gen σ ≡ gen σ
  cellPick lay-cell w s ns kr gen σ e = refl
  cellPick lay-null w s ns kr gen σ ()

  genRoll-eq : ∀ {Γ′ X Y} {t : LTm Γ′ X Y} (v : RollV t) s ns (kr : Nm → St → VCode ℕ × St) (gen : St → VCode ℕ × St) σ
             → genRoll v ≡ true → rollAt t v s ns kr gen σ ≡ gen σ
  genRoll-eq (rv-in {F = F}) s ns kr gen σ e = cellPick (muLay F) (wsz (LF∙ F (μt F))) s ns kr gen σ e
  genRoll-eq rv-o            s ns kr gen σ e = refl

  -- …is lowered as the instruction, then the rest
  lowSI-o : ∀ {sh sh′ T} (nm : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) ei ec k σ (v : InjV i c) → unfused v ≡ true
          → lowSI nm i c ei ec k σ v ≡ lowI nm i ei (λ nm′ σ′ → lowC nm′ c ec k σ′) σ
  lowSI-o nm i _ ei (et , ec) k σ (iv-in {s = s} {t = t} {c = c} _) u =
    genRoll-eq (rollV t) s (hdA (Nms.opdN nm)) (λ r σ′ → lowC (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec k σ′)
      (lowI nm i ei (λ nm′ σ′ → lowC nm′ (prim _ t ⨾ c) (et , ec) k σ′)) σ u
  lowSI-o nm i c ei ec k σ iv-o refl = refl

  kEq : ∀ {sh sh′ T} (nm : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ei : IIn i) (ec : CIn c) k σ (v : UpV i)
      → kPlain i c ec v ≡ true → lowSV nm i c ei ec k σ v ≡ lowI nm i ei (λ nm′ σ′ → lowC nm′ c ec k σ′) σ
  kEq nm _ c ei ec k σ up-u p = siteAV-off nm c ec k σ _ (caV c) (not-t (siteOn? c ec) p)
  kEq nm i c ei ec k σ up-o p = lowSI-o nm i c ei ec k σ (injV i c) p

  armJ : ∀ {E Es A B S sh sh′} (l₁ l₂ : ℕ) (x : Kont (E ∷ Es ∣ B ∷ S)) (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S))
           (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (n : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ (E ∷ Es ∣ (B ⊕t A) ∷ S))
           (ei : IIn i) (ec : CIn c) σ (v : InjV i c) → notIn v ≡ true
       → lowArmJ l₁ l₂ x cR evR nC n i c ei ec v σ ≡ lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ
  armJ l₁ l₂ x cR evR nC n i c ei ec σ iv-l      p = refl
  armJ l₁ l₂ x cR evR nC n i c ei ec σ iv-r      p = refl
  armJ l₁ l₂ x cR evR nC n i c ei ec σ iv-o      p = refl
  armJ l₁ l₂ x cR evR nC n i _ ei (et , ec′) σ (iv-in {s = s} {t = t} {c = c′} _) p =
    genRoll-eq (rollV t) s (hdA (Nms.opdN n)) (λ r σ′ → lowArm l₁ l₂ x cR evR nC (Nms.envN n ∥ₙ (r ∷ tlA (Nms.opdN n))) c′ ec′ σ′)
      (lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ (prim _ t ⨾ c′) (et , ec′) σ′)) σ p

  armEq : ∀ {E Es A B S sh sh′} (l₁ l₂ : ℕ) (x : Kont (E ∷ Es ∣ B ∷ S)) (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S))
            (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (n : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ (E ∷ Es ∣ (B ⊕t A) ∷ S))
            (ei : IIn i) (ec : CIn c) σ (f : FinS i) → armPlain i c f ≡ true
        → lowArmI l₁ l₂ x cR evR nC n i c ei ec f σ ≡ lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ
  armEq l₁ l₂ x cR evR nC n i c ei ec σ fin-l p =
    trans (if-false (isPops c) (not-t (isPops c) (∧-l (not (isPops c)) p)))
          (armJ l₁ l₂ x cR evR nC n i c ei ec σ (injV i c) (∧-r (not (isPops c)) p))
  armEq l₁ l₂ x cR evR nC n i c ei ec σ fin-r p =
    trans (if-false (isPops c) (not-t (isPops c) (∧-l (not (isPops c)) p)))
          (armJ l₁ l₂ x cR evR nC n i c ei ec σ (injV i c) (∧-r (not (isPops c)) p))
  armEq l₁ l₂ x cR evR nC n i c ei ec σ fin-o p = refl

  -- ★ a plain instruction: its code, then the rest's in the same walk
  plain-eq : ∀ {sh sh′ T} (m : Mode T) (nm : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ei : IIn i) (ec : CIn c) σ
           → plainB m i c ec ≡ true → lowM nm (i ⨾ c) (ei , ec) m σ ≡ lowI nm i ei (λ nm′ σ′ → lowM nm′ c ec m σ′) σ
  plain-eq (mK k kg) nm i c ei ec σ p                   = kEq nm i c ei ec k σ (upV i) p
  plain-eq (mT₁ x xg cR evR nC) nm i c ei ec σ p        = refl
  plain-eq (mT₂ l₁ l₂ _) nm i c ei ec σ p                 = refl
  plain-eq (mArm l₁ l₂ x xg cR evR nC) nm i c ei ec σ p = armEq l₁ l₂ x cR evR nC nm i c ei ec σ (finS i) p

  -- (B3) a quiet prefix's tail is quiet
  roundOK-cons : ∀ {sh sh′ T} (i : Insᴵ sh sh′) {c : Codeᴵ sh′ T} (v : RoundV c) → roundOK (consR i v) ≡ true → roundOK v ≡ true
  roundOK-cons i (rnd p c₁ c₂) o =
    ∧-in (∧-r (quietI i) (∧-l (quietI i ∧ quietPre p) o)) (∧-r (quietI i ∧ quietPre p) o)
  roundOK-cons i rno           ()

  armOK-cons : ∀ {sh sh′ T} (i : Insᴵ sh sh′) {c : Codeᴵ sh′ T} (a : ArmV c) → armOK (consA i a) ≡ armOK a
  armOK-cons i (aout q pp)   = refl
  armOK-cons i (around q pp) = refl
  armOK-cons i ano           = refl

  outOK : ∀ {Γ} {ds : Defs Γ} {Es L R S T} (c : Codeᴵ (Es ∣ (L ⊕t R) ∷ S) T) (v : PopsV c) (a : ArmV c) → popsOK v ≡ false
        → armOK (outP {ds = ds} c v a) ≡ armOK a
  outOK c (pv pp) a ()
  outOK c pvn     a e = armOK-cons _ a

  roundPOK : ∀ {Γ} {ds : Defs Γ} {Es L R S T} (c : Codeᴵ (Es ∣ (L ⊕t R) ∷ S) T) (v : PopsV c) (a : ArmV c) → popsOK v ≡ false
           → armOK (roundP {ds = ds} c v a) ≡ armOK a
  roundPOK c (pv pp) a ()
  roundPOK c pvn     a e = armOK-cons _ a

  armTail : ∀ {sh sh′ T} (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (f : FinS i) → armPlain i c f ≡ true
          → armOK (armF i c f) ≡ true → armOK (armV c) ≡ true
  armTail i c fin-l p o = trans (sym (outOK c (popsV c) (armV c) (not-t (isPops c) (∧-l (not (isPops c)) p)))) o
  armTail i c fin-r p o = trans (sym (roundPOK c (popsV c) (armV c) (not-t (isPops c) (∧-l (not (isPops c)) p)))) o
  armTail i c fin-o p o = trans (sym (armOK-cons i (armV c))) o

  plain-okB : ∀ {sh sh′ T} (m : Mode T) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ec : CIn c)
            → plainB m i c ec ≡ true → okM m (i ⨾ c) ≡ true → okM m c ≡ true
  plain-okB (mK _ _) i c ec p o             = refl
  plain-okB (mT₁ _ _ _ _ _) i c ec p o      = roundOK-cons i (roundV c) o
  plain-okB (mT₂ _ _ _) i c ec p o          = roundOK-cons i (roundV c) o
  plain-okB (mArm _ _ _ _ _ _ _) i c ec p o = armTail i c (finS i) p o

  plain-ok : ∀ {sh sh′ T} (m : Mode T) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ec : CIn c)
           → plainB m i c ec ≡ true → OkM m (i ⨾ c) → OkM m c
  plain-ok m i c ec p (o , q) = plain-okB m i c ec p o , posNext m q

  kPlain-o : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} {ec : CIn c} (v : UpV i) → v ≡ up-o → unfused (injV i c) ≡ true
           → kPlain i c ec v ≡ true
  kPlain-o up-u () u
  kPlain-o up-o refl u = u

  armPlain-o : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} (f : FinS i) → f ≡ fin-o → armPlain i c f ≡ true
  armPlain-o fin-l ()
  armPlain-o fin-r ()
  armPlain-o fin-o refl = refl

  -- an instruction never lowered with what follows (no unpair, no injection, fused with nothing) is plain in every walk
  plainNI : ∀ {sh sh′ T} (m : Mode T) {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} {ec : CIn c}
          → upV i ≡ up-o → finS i ≡ fin-o → unfused (injV i c) ≡ true → plainB m i c ec ≡ true
  plainNI (mK _ _) {i} {c} {ec} eu ef u      = kPlain-o {c = c} {ec = ec} (upV i) eu u
  plainNI (mT₁ _ _ _ _ _) eu ef u            = refl
  plainNI (mT₂ _ _ _) eu ef u                  = refl
  plainNI (mArm _ _ _ _ _ _ _) {i} {c} eu ef u = armPlain-o {c = c} (finS i) ef

module At (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (F : St) where
  open Lowering U ncty
  open Fu U ncty using (unfused)
  open G U ncty
  open In U using (CIn; PrimIn)
  open Md U ncty

  -- ★ a point's lowering, inside the function whose final builder state is `F`
  record VLow {sh T} (c : Codeᴵ sh T) : Set where
    constructor vlow
    field
      nm  : Nms sh
      ev  : CIn c
      -- (B2) the walk it is lowered in, and its code's place in it
      m   : Mode T
      ok  : OkM m c
      σ   : St
      vfin : Fin σ (proj₂ (lowM nm c ev m σ)) F

  -- the code at the point
  codeOf : ∀ {sh T} {c : Codeᴵ sh T} → VLow c → VCode ℕ
  codeOf {c = c} (vlow nm ev m _ σ _) = proj₁ (lowM nm c ev m σ)

  ----------------------------------------------------------------------
  -- ★ (D803) TWO ARMS (`arms`: a branch to two blocks of their own). The point's code tests `t` (the
  -- tag 0 / null: block `l₀`, else `l₁`); each arm's block holds its side's code, lowered at `σ₀`
  -- (`σ₁`), and the blocks that side made reach `F`.
  ----------------------------------------------------------------------

  record ArmsAt (t : ℕ) (f₀ f₁ : St → VCode ℕ × St) (σ : St) : Set where
    field
      l₀ l₁ : ℕ
      σ₀ σ₁ : St
      at   : proj₁ (arms t f₀ f₁ σ) ≡ brt t l₀ [] l₁ []
      blk₀ : bAt (St.blks F) l₀ ≡ just (vblock [] (proj₁ (f₀ σ₀)))
      blk₁ : bAt (St.blks F) l₁ ≡ just (vblock [] (proj₁ (f₁ σ₁)))
      fin₀ : Fin σ₀ (proj₂ (f₀ σ₀)) F
      fin₁ : Fin σ₁ (proj₂ (f₁ σ₁)) F
      -- the first side at the branch's two reservations; the second's counter past the first's
      σ₀≡  : σ₀ ≡ proj₂ (reserve (proj₂ (reserve σ)))
      fr₁  : St.fresh σ₀ ≤ St.fresh σ₁

  armsAt : ∀ t (f₀ f₁ : St → VCode ℕ × St) σ → (∀ σ′ → Grows σ′ (proj₂ (f₀ σ′))) → (∀ σ′ → Grows σ′ (proj₂ (f₁ σ′)))
         → Fin σ (proj₂ (arms t f₀ f₁ σ)) F → ArmsAt t f₀ f₁ σ
  armsAt t f₀ f₁ σ g₀ g₁ fi =
    let s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        a₁ = f₀ s₂
        b₁ = vblock [] (proj₁ a₁)
        σ₁ = fill (length (St.blks σ)) b₁ (proj₂ a₁)
        a₂ = f₁ σ₁
        b₂ = vblock [] (proj₁ a₂)
        σ<s₁ = res-< σ ; s₁<s₂ = res-< s₁ ; σ<s₂ = <-trans σ<s₁ s₁<s₂
        s₂≤a₁ : length (St.blks s₂) ≤ length (St.blks (proj₂ a₁))
        s₂≤a₁ = grows-len (g₀ s₂)
        s₂≤σ₁ = subst (length (St.blks s₂) ≤_) (sym (len-fill (length (St.blks σ)) b₁ (proj₂ a₁))) s₂≤a₁
        h₂ : Grows σ₁ (proj₂ a₂)
        h₂ = g₁ σ₁
        -- the first side: below it the second fill, the second side's growth, the first fill
        f₃ = fin-fillˡ {σ′ = s₂} (length (St.blks σ)) b₁ (fin-grow {σ′ = s₂} (fin-fillˡ {σ′ = s₂} (length (St.blks s₁)) b₂ fi (<⇒≤ σ<s₂) s₁<s₂) h₂ ≤-refl)
               ≤-refl σ<s₂
        -- the second side: below it the second fill
        f₄ = fin-fillˡ {σ′ = σ₁} (length (St.blks s₁)) b₂ fi (≤-trans (<⇒≤ σ<s₂) s₂≤σ₁) (<-≤-trans s₁<s₂ s₂≤σ₁)
        σ≢s₁ : length (St.blks σ) ≡ length (St.blks s₁) → Data.Empty.⊥
        σ≢s₁ e = Data.Nat.Properties.<-irrefl e σ<s₁
    in record
      { l₀ = length (St.blks σ) ; l₁ = length (St.blks s₁) ; σ₀ = s₂ ; σ₁ = σ₁ ; at = refl
      ; blk₀ = fill-final₂ (length (St.blks s₁)) b₂ (length (St.blks σ)) b₁ fi ≤-refl σ≢s₁ (<-≤-trans σ<s₂ s₂≤a₁) h₂
      ; blk₁ = fill-final (length (St.blks s₁)) b₂ {a = proj₂ a₂} fi (<⇒≤ σ<s₁) (<-≤-trans (<-≤-trans s₁<s₂ s₂≤σ₁) (grows-len h₂)) grows-refl
      ; fin₀ = f₃ ; fin₁ = f₄ ; σ₀≡ = refl ; fr₁ = Grows.fr (g₀ s₂) }

  ----------------------------------------------------------------------
  -- ★ a case: each arm a block, filled before the other's
  ----------------------------------------------------------------------

  record CaseAt {Es A B S T} {c₁ : Codeᴵ (Es ∣ A ∷ S) T} {c₂ : Codeᴵ (Es ∣ B ∷ S) T} (L : VLow (case c₁ c₂)) : Set where
    field
      L₁   : VLow c₁
      L₂   : VLow c₂
      l₁   : ℕ
      l₂   : ℕ
      at   : codeOf L ≡ brt (hd (topO (VLow.nm L))) l₁ [] l₂ []
      blk₁ : bAt (St.blks F) l₁ ≡ just (vblock [] (codeOf L₁))
      blk₂ : bAt (St.blks F) l₂ ≡ just (vblock [] (codeOf L₂))
      -- the arms' names: the payload's, past the tag
      nm₁  : VLow.nm L₁ ≡ withTop (VLow.nm L) (payload A (topO (VLow.nm L)))
      nm₂  : VLow.nm L₂ ≡ withTop (VLow.nm L) (payload B (topO (VLow.nm L)))
      -- the arms' builder states: the counter no lower (D711), the continuation the case's
      fr₁  : St.fresh (VLow.σ L) ≤ St.fresh (VLow.σ L₁)
      fr₂  : St.fresh (VLow.σ L) ≤ St.fresh (VLow.σ L₂)
      k₁   : VLow.m L₁ ≡ VLow.m L
      k₂   : VLow.m L₂ ≡ VLow.m L

  -- (B2) in the function's walk (a while's round's case is its test: `Sim.Step.While`)
  caseAt : ∀ {Es A B S T} {c₁ : Codeᴵ (Es ∣ A ∷ S) T} {c₂ : Codeᴵ (Es ∣ B ∷ S) T} (L : VLow (case c₁ c₂)) → IsK (VLow.m L)
         → CaseAt L
  caseAt (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) ()
  caseAt (vlow _ _ (mT₂ _ _ _) _ _ _) ()
  caseAt (vlow _ _ (mArm _ _ _ _ _ _ _) _ _ _) ()
  caseAt {A = A} {B} {c₁ = c₁} {c₂} (vlow nm (e₁ , e₂) (mK k kg) _ σ fi) isK =
    let ab = topO nm
        n₁ = withTop nm (payload A ab) ; n₂ = withTop nm (payload B ab)
        R = armsAt (hd ab) (lowC n₁ c₁ e₁ k) (lowC n₂ c₂ e₂ k) σ (lowC-g n₁ c₁ e₁ kg) (lowC-g n₂ c₂ e₂ kg) fi
    in record
      { L₁ = vlow n₁ e₁ (mK k kg) (refl , tt) (ArmsAt.σ₀ R) (ArmsAt.fin₀ R) ; L₂ = vlow n₂ e₂ (mK k kg) (refl , tt) (ArmsAt.σ₁ R) (ArmsAt.fin₁ R)
      ; l₁ = ArmsAt.l₀ R ; l₂ = ArmsAt.l₁ R ; at = ArmsAt.at R ; blk₁ = ArmsAt.blk₀ R ; blk₂ = ArmsAt.blk₁ R
      ; nm₁ = refl ; nm₂ = refl ; fr₁ = ≤-refl ; fr₂ = ArmsAt.fr₁ R ; k₁ = refl ; k₂ = refl }

  ----------------------------------------------------------------------
  -- ★ an environment case: the same, over the top entry
  ----------------------------------------------------------------------

  record ECaseAt {E₁ E₂ Es S T} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T}
                 (L : VLow (ecase c₁ c₂)) : Set where
    field
      L₁   : VLow c₁
      L₂   : VLow c₂
      l₁   : ℕ
      l₂   : ℕ
      at   : codeOf L ≡ brt (hd (topE (VLow.nm L))) l₁ [] l₂ []
      blk₁ : bAt (St.blks F) l₁ ≡ just (vblock [] (codeOf L₁))
      blk₂ : bAt (St.blks F) l₂ ≡ just (vblock [] (codeOf L₂))
      nm₁  : VLow.nm L₁ ≡ (payload E₁ (topE (VLow.nm L)) ∷ Nms.envN (VLow.nm L)) ∥ₙ Nms.opdN (VLow.nm L)
      nm₂  : VLow.nm L₂ ≡ (payload E₂ (topE (VLow.nm L)) ∷ Nms.envN (VLow.nm L)) ∥ₙ Nms.opdN (VLow.nm L)
      fr₁  : St.fresh (VLow.σ L) ≤ St.fresh (VLow.σ L₁)
      fr₂  : St.fresh (VLow.σ L) ≤ St.fresh (VLow.σ L₂)
      k₁   : VLow.m L₁ ≡ VLow.m L
      k₂   : VLow.m L₂ ≡ VLow.m L

  ecaseAt : ∀ {E₁ E₂ Es S T} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T}
            (L : VLow (ecase c₁ c₂)) → ECaseAt L
  ecaseAt (vlow _ _ (mT₁ _ _ _ _ _) (() , _) _ _)
  ecaseAt (vlow _ _ (mT₂ _ _ _) (() , _) _ _)
  ecaseAt (vlow _ _ (mArm _ _ _ _ _ _ _) (() , _) _ _)
  ecaseAt {E₁} {E₂} {c₁ = c₁} {c₂} (vlow nm (e₁ , e₂) (mK k kg) _ σ fi) =
    let e = topE nm
        n₁ = (payload E₁ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm
        n₂ = (payload E₂ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm
        R = armsAt (hd e) (lowC n₁ c₁ e₁ k) (lowC n₂ c₂ e₂ k) σ (lowC-g n₁ c₁ e₁ kg) (lowC-g n₂ c₂ e₂ kg) fi
    in record
      { L₁ = vlow n₁ e₁ (mK k kg) (refl , tt) (ArmsAt.σ₀ R) (ArmsAt.fin₀ R) ; L₂ = vlow n₂ e₂ (mK k kg) (refl , tt) (ArmsAt.σ₁ R) (ArmsAt.fin₁ R)
      ; l₁ = ArmsAt.l₀ R ; l₂ = ArmsAt.l₁ R ; at = ArmsAt.at R ; blk₁ = ArmsAt.blk₀ R ; blk₂ = ArmsAt.blk₁ R
      ; nm₁ = refl ; nm₂ = refl ; fr₁ = ≤-refl ; fr₂ = ArmsAt.fr₁ R ; k₁ = refl ; k₂ = refl }

  ----------------------------------------------------------------------
  -- ★ a loop: its head block (the round, over fresh names; its end the dispatch) and its exit block (what follows,
  -- over fresh names), entered by a jump on the operand's names
  ----------------------------------------------------------------------

  record LoopAt {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
                (L : VLow (loop {cnt = cnt} b ⨾ k′)) : Set where
    field
      Lb   : VLow b
      Lx   : VLow k′
      h    : ℕ
      x    : ℕ
      x≡   : x ≡ suc h
      at   : codeOf L ≡ jmp h (flatN (VLow.nm L))
      blkh : bAt (St.blks F) h ≡ just (vblock (flatN (VLow.nm Lb)) (codeOf Lb))
      blkx : bAt (St.blks F) x ≡ just (vblock (flatN (VLow.nm Lx)) (codeOf Lx))
      -- the round's end: the dispatch to the exit or the head
      kb   : VLow.m Lb ≡ dispM {A = A} {B = B} h (suc h)
      -- after the exit, what followed the loop, in the loop's walk
      kx   : VLow.m Lx ≡ VLow.m L
      -- (D720) the state the exit's fresh names are drawn from
      tx   : St

  -- (plan 0.159, ana Part B) the plain loop: its round no while (`Lower.canWhile`), or no `iter`
  loopAt : ∀ {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
           (L : VLow (loop {cnt = cnt} b ⨾ k′)) → (cnt Data.Bool.Base.∧ canWhile b) ≡ false → LoopAt L
  loopAt {E} {Es} {A} {B} {S} {cnt = cnt} {b = b} {k′} (vlow nm (eb , ek) m ok σ fi₀) pl =
    let pp  = plainNI m {i = loop {cnt = cnt} b} {c = k′} {ec = ek} refl refl refl
        eqP = trans (plain-eq m nm (loop {cnt = cnt} b) k′ eb ek σ pp)
                (if-false (cnt Data.Bool.Base.∧ canWhile b) {x = whileL nm b eb (λ nm′ σ′ → lowM nm′ k′ ek m σ′) σ}
                          {y = plainL nm b eb (λ nm′ σ′ → lowM nm′ k′ ek m σ′) σ} pl)
        fi = subst (λ q → Fin σ (proj₂ q) F) eqP fi₀
        s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        r₃ = freshS nm s₂ ; hn = proj₁ r₃
        r₄ = lowC hn b eb (dispK {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))) (proj₂ r₃)
        bh = vblock (flatN hn) (proj₁ r₄)
        σ₄ = fill (length (St.blks σ)) bh (proj₂ r₄)
        r₅ = freshS {E ∷ Es ∣ B ∷ S} (withTop hn (Data.List.replicate (wsz B) 0)) σ₄ ; xn = proj₁ r₅
        r₆ = lowM xn k′ ek m (proj₂ r₅)
        bx = vblock (flatN xn) (proj₁ r₆)
        σ<s₁ = res-< σ ; s₁<s₂ = res-< s₁ ; σ<s₂ = <-trans σ<s₁ s₁<s₂
        r₃≡ : length (St.blks (proj₂ r₃)) ≡ length (St.blks s₂)
        r₃≡ = cong length (freshS-blks nm s₂)
        s₂≤r₃ = ≤-reflexive (sym r₃≡)
        r₃≤r₄ : length (St.blks (proj₂ r₃)) ≤ length (St.blks (proj₂ r₄))
        r₃≤r₄ = grows-len (lowC-g hn b eb (dispK-g {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))) (proj₂ r₃))
        r₅≡ : length (St.blks (proj₂ r₅)) ≡ length (St.blks (proj₂ r₄))
        r₅≡ = trans (cong length (freshS-blks (withTop {B = B} hn (Data.List.replicate (wsz B) 0)) σ₄)) (len-fill (length (St.blks σ)) bh (proj₂ r₄))
        s₂≤r₅ : length (St.blks s₂) ≤ length (St.blks (proj₂ r₅))
        s₂≤r₅ = subst (length (St.blks s₂) ≤_) (sym r₅≡) (≤-trans s₂≤r₃ r₃≤r₄)
        g₆ : Grows σ₄ (proj₂ r₆)
        g₆ = grows-trans (grows-same (freshS-blks (withTop {B = B} hn (Data.List.replicate (wsz B) 0)) σ₄) (freshS-≤ (withTop {B = B} hn (Data.List.replicate (wsz B) 0)) σ₄)) (lowM-g xn k′ ek m (proj₂ r₅))
        -- the round: below it the exit's fill, the continuation's growth, the head's fill
        f₁ = fin-fillˡ {σ′ = proj₂ r₃} (length (St.blks s₁)) bx fi (≤-trans (<⇒≤ σ<s₂) s₂≤r₃) (<-≤-trans s₁<s₂ s₂≤r₃)
        f₂ = fin-grow {σ′ = proj₂ r₃} f₁ g₆ ≤-refl
        f₃ = fin-fillˡ {σ′ = proj₂ r₃} (length (St.blks σ)) bh f₂ ≤-refl (<-≤-trans σ<s₂ s₂≤r₃)
        -- the exit: below it the exit's fill
        f₄ = fin-fillˡ {σ′ = proj₂ r₅} (length (St.blks s₁)) bx fi (≤-trans (<⇒≤ σ<s₂) s₂≤r₅) (<-≤-trans s₁<s₂ s₂≤r₅)
        σ≢s₁ : length (St.blks σ) ≡ length (St.blks s₁) → Data.Empty.⊥
        σ≢s₁ eq = Data.Nat.Properties.<-irrefl eq σ<s₁
    in record
      { Lb = vlow hn eb (mK (dispK {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ))))
                  (dispK-g {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ))))) (refl , tt) (proj₂ r₃) f₃
      ; Lx = vlow xn ek m (plain-ok m (loop {cnt = cnt} b) k′ ek pp ok) (proj₂ r₅) f₄
      ; h = length (St.blks σ) ; x = length (St.blks s₁) ; x≡ = len-reserve σ ; at = cong proj₁ eqP
      ; blkh = fill-final₂ (length (St.blks s₁)) bx (length (St.blks σ)) bh fi ≤-refl σ≢s₁
                 (<-≤-trans (<-≤-trans σ<s₂ s₂≤r₃) r₃≤r₄) g₆
      ; blkx = fill-final (length (St.blks s₁)) bx {a = proj₂ r₆} fi (<⇒≤ σ<s₁)
                 (<-≤-trans (<-≤-trans s₁<s₂ s₂≤r₅) (grows-len (lowM-g xn k′ ek m (proj₂ r₅)))) grows-refl
      ; kb = refl ; kx = refl ; tx = σ₄ }

  ----------------------------------------------------------------------
  -- ★ (plan 0.159, ana Part B, B3) THE WHILE (`Lower.whileL`): its exit as `whileW` makes it (one arm out: what
  -- followed the loop, lowered in place; else a jump to the exit block `x`), the round's modes, its entry's test
  ----------------------------------------------------------------------

  exitW : ∀ {E Es B S T} (k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T) → CIn k′ → Mode T → ℕ → Bool → Kont (E ∷ Es ∣ B ∷ S)
  exitW k′ ek m x true  = λ nm′ σ′ → lowM nm′ k′ ek m σ′
  exitW k′ ek m x false = λ nB σ′ → jmp x (flatN nB) , σ′

  exitW-g : ∀ {E Es B S T} (k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T) (ek : CIn k′) (m : Mode T) x o → KG (exitW k′ ek m x o)
  exitW-g k′ ek m x true  = λ nm′ σ′ → lowM-g nm′ k′ ek m σ′
  exitW-g k′ ek m x false = λ nB σ′ → grows-refl

  -- the loop's names, its body's facts, the exit
  exitK : ∀ {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
        → VLow (loop {cnt = cnt} b ⨾ k′) → Kont (E ∷ Es ∣ B ∷ S)
  exitK {b = b} {k′} (vlow nm (eb , ek) m ok σ fi) = exitW k′ ek m (length (St.blks σ)) (outsC b Data.Nat.≡ᵇ 1)

  exitK-g : ∀ {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
          → (L : VLow (loop {cnt = cnt} b ⨾ k′)) → KG (exitK L)
  exitK-g {b = b} {k′} (vlow nm (eb , ek) m ok σ fi) = exitW-g k′ ek m (length (St.blks σ)) (outsC b Data.Nat.≡ᵇ 1)

  bodyEv : ∀ {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
         → VLow (loop {cnt = cnt} b ⨾ k′) → CIn b
  bodyEv (vlow nm (eb , ek) m ok σ fi) = eb

  -- ★ the entry: the loop's code is its test's (no step), at the loop's names, in the entry test's mode (the round's
  -- modes over the loop's point: `Sim.Relation.WhileM`)
  record WhileAt {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
                 (L : VLow (loop {cnt = cnt} b ⨾ k′)) : Set where
    field
      Lt   : VLow b
      at   : codeOf L ≡ codeOf Lt
      nmt  : VLow.nm Lt ≡ VLow.nm L
      frt  : St.fresh (VLow.σ Lt) ≡ St.fresh (VLow.σ L)
      mt   : VLow.m Lt ≡ mT₁ (exitK L) (exitK-g L) b (bodyEv L) (VLow.nm L)

  -- the entry's test at the loop's guard, for each value of `whileW`'s test (`outsC`)
  whileAtO : ∀ {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
             (L : VLow (loop {cnt = cnt} b ⨾ k′)) → (cnt ∧ canWhile b) ≡ true
           → ∀ o → (outsC b Data.Nat.≡ᵇ 1) ≡ o → WhileAt L
  whileAtO {E} {Es} {A} {B} {S} {cnt = cnt} {b = b} {k′} L@(vlow nm (eb , ek) m ok σ fi₀) wl true eo =
    let kk : Kont (E ∷ Es ∣ B ∷ S)
        kk nm′ σ′ = lowM nm′ k′ ek m σ′
        pp = plainNI m {i = loop {cnt = cnt} b} {c = k′} {ec = ek} refl refl refl
        eq = trans (plain-eq m nm (loop {cnt = cnt} b) k′ eb ek σ pp)
                   (trans (if-true (cnt ∧ canWhile b) {x = whileL nm b eb kk σ} {y = plainL nm b eb kk σ} wl)
                          (cong (whileW nm b eb kk σ) eo))
        fi = subst (λ q → Fin σ (proj₂ q) F) eq fi₀
    in record { Lt = vlow nm eb (mT₁ kk (λ nm′ σ′ → lowM-g nm′ k′ ek m σ′) b eb nm) (∧-r cnt wl , s-here) σ fi
              ; at = cong proj₁ eq ; nmt = refl ; frt = refl
              ; mt = sym (cong (λ o → mT₁ (exitW k′ ek m (length (St.blks σ)) o) (exitW-g k′ ek m (length (St.blks σ)) o) b eb nm) eo) }
  whileAtO {E} {Es} {A} {B} {S} {cnt = cnt} {b = b} {k′} L@(vlow nm (eb , ek) m ok σ fi₀) wl false eo =
    let kk : Kont (E ∷ Es ∣ B ∷ S)
        kk nm′ σ′ = lowM nm′ k′ ek m σ′
        pp = plainNI m {i = loop {cnt = cnt} b} {c = k′} {ec = ek} refl refl refl
        eq = trans (plain-eq m nm (loop {cnt = cnt} b) k′ eb ek σ pp)
                   (trans (if-true (cnt ∧ canWhile b) {x = whileL nm b eb kk σ} {y = plainL nm b eb kk σ} wl)
                          (cong (whileW nm b eb kk σ) eo))
        fi = subst (λ q → Fin σ (proj₂ q) F) eq fi₀
        s₁ = proj₂ (reserve σ) ; x = length (St.blks σ)
        jx : Kont (E ∷ Es ∣ B ∷ S)
        jx nB σ′ = jmp x (flatN nB) , σ′
        r₄ = lowT₁ jx b eb nm nm b eb s₁
        r₅ = freshS (withTop {B = B} nm (Data.List.replicate (wsz B) 0)) (proj₂ r₄) ; xn = proj₁ r₅
        r₆ = lowM xn k′ ek m (proj₂ r₅)
        bx = vblock (flatN xn) (proj₁ r₆)
        σ<s₁ = res-< σ
        f₁ = fin-fillˡ {σ′ = s₁} x bx fi (<⇒≤ σ<s₁) σ<s₁
        g₆ : Grows (proj₂ r₄) (proj₂ r₆)
        g₆ = grows-trans (grows-same (freshS-blks (withTop {B = B} nm (Data.List.replicate (wsz B) 0)) (proj₂ r₄))
                                     (freshS-≤ (withTop {B = B} nm (Data.List.replicate (wsz B) 0)) (proj₂ r₄)))
                         (lowM-g xn k′ ek m (proj₂ r₅))
    in record { Lt = vlow nm eb (mT₁ jx (λ nB σ′ → grows-refl) b eb nm) (∧-r cnt wl , s-here) s₁ (fin-grow {σ′ = s₁} f₁ g₆ ≤-refl)
              ; at = cong proj₁ eq ; nmt = refl ; frt = refl
              ; mt = sym (cong (λ o → mT₁ (exitW k′ ek m (length (St.blks σ)) o) (exitW-g k′ ek m (length (St.blks σ)) o) b eb nm) eo) }

  whileAt : ∀ {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
            (L : VLow (loop {cnt = cnt} b ⨾ k′)) → (cnt ∧ canWhile b) ≡ true → WhileAt L
  whileAt {b = b} L wl = whileAtO L wl (outsC b Data.Nat.≡ᵇ 1) refl

  ----------------------------------------------------------------------
  -- ★ (plan 0.159, ana Part B, B3) the entry test's case (`lowT₁`'s): each arm a block of its own, reserved here, its
  -- parameters its names (`armNames`: the payload's, or fresh), its code the arm lowered in the arm's mode
  ----------------------------------------------------------------------

  -- the arm's mode of the entry test's
  armM : ∀ {T} → Mode T → ℕ → ℕ → Mode T
  armM (mT₁ x xg cR evR nC) l₁ l₂ = mArm l₁ l₂ x xg cR evR nC
  {-# CATCHALL #-}
  armM m _ _ = m

  data IsT₁ : ∀ {T} → Mode T → Set where
    isT₁ : ∀ {E Es A B S} {x : Kont (E ∷ Es ∣ B ∷ S)} {xg : KG x} {cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
             {evR : CIn cR} {nC : Nms (E ∷ Es ∣ A ∷ S)} → IsT₁ (mT₁ x xg cR evR nC)

  record TestCaseAt {Es X Y S T} {c₁ : Codeᴵ (Es ∣ X ∷ S) T} {c₂ : Codeᴵ (Es ∣ Y ∷ S) T} (L : VLow (case c₁ c₂)) : Set where
    field
      L₁   : VLow c₁
      L₂   : VLow c₂
      l₁   : ℕ
      l₂   : ℕ
      at   : codeOf L ≡ brt (hd (topO (VLow.nm L))) l₁ (flatN (withTop {B = X} (VLow.nm L) (payload X (topO (VLow.nm L)))))
                                                      l₂ (flatN (withTop {B = Y} (VLow.nm L) (payload Y (topO (VLow.nm L)))))
      blk₁ : bAt (St.blks F) l₁ ≡ just (vblock (flatN (VLow.nm L₁)) (codeOf L₁))
      blk₂ : bAt (St.blks F) l₂ ≡ just (vblock (flatN (VLow.nm L₂)) (codeOf L₂))
      -- the arms' names, made at states past the case's
      t₁ t₂ : St
      ns₁  : (VLow.nm L₁ , VLow.σ L₁) ≡ armNames c₁ (withTop {B = X} (VLow.nm L) (payload X (topO (VLow.nm L)))) t₁
      ns₂  : (VLow.nm L₂ , VLow.σ L₂) ≡ armNames c₂ (withTop {B = Y} (VLow.nm L) (payload Y (topO (VLow.nm L)))) t₂
      fr₁  : St.fresh (VLow.σ L) ≤ St.fresh t₁
      fr₂  : St.fresh (VLow.σ L) ≤ St.fresh t₂
      md₁  : VLow.m L₁ ≡ armM (VLow.m L) l₁ l₂
      md₂  : VLow.m L₂ ≡ armM (VLow.m L) l₁ l₂

  private
    finA : ∀ {σ l bl r} → Fin σ (fillA l bl r) F → Fin σ (fill l bl r) F
    finA (fin f) = fin f

    growsA : ∀ {l bl a r} → Grows (fillA l bl a) r → Grows (fill l bl a) r
    growsA (grows e q f) = grows e q f

  testCaseAt : ∀ {Es X Y S T} {c₁ : Codeᴵ (Es ∣ X ∷ S) T} {c₂ : Codeᴵ (Es ∣ Y ∷ S) T} (L : VLow (case c₁ c₂)) → IsT₁ (VLow.m L)
             → TestCaseAt L
  testCaseAt {X = X} {Y} {c₁ = c₁} {c₂} (vlow nm (e₁ , e₂) (mT₁ x xg cR evR nC) ok σ fi) isT₁ =
    let s₁ = proj₂ (reserve σ) ; s₀ = proj₂ (reserve s₁)
        l₁ = length (St.blks σ) ; l₂ = length (St.blks s₁)
        p₁ = withTop {B = X} nm (payload X (topO nm)) ; p₂ = withTop {B = Y} nm (payload Y (topO nm))
        r₁ = armNames c₁ p₁ s₀ ; n₁ = proj₁ r₁
        b₁ = lowArm l₁ l₂ x cR evR nC n₁ c₁ e₁ (proj₂ r₁)
        bl₁ = vblock (flatN n₁) (proj₁ b₁)
        σ₁ = fillA l₁ bl₁ (proj₂ b₁)
        r₂ = armNames c₂ p₂ σ₁ ; n₂ = proj₁ r₂
        b₂ = lowArm l₁ l₂ x cR evR nC n₂ c₂ e₂ (proj₂ r₂)
        bl₂ = vblock (flatN n₂) (proj₁ b₂)
        a₁ : Grows s₀ (proj₂ r₁)
        a₁ = armNames-g c₁ p₁ s₀
        g₁ : Grows s₀ (proj₂ b₁)
        g₁ = grows-trans a₁ (lowArm-g l₁ l₂ xg cR evR nC n₁ c₁ e₁ (proj₂ r₁))
        a₂ : Grows σ₁ (proj₂ r₂)
        a₂ = armNames-g c₂ p₂ σ₁
        h₂ : Grows σ₁ (proj₂ b₂)
        h₂ = grows-trans a₂ (lowArm-g l₁ l₂ xg cR evR nC n₂ c₂ e₂ (proj₂ r₂))
        g₀ : Grows σ s₀
        g₀ = grows-trans (grows-reserve {σ}) (grows-reserve {s₁})
        G₁ : Grows σ σ₁
        G₁ = grows-fillA {s = σ} bl₁ (grows-refl {σ}) (grows-trans g₀ g₁)
        σ<s₁ = res-< σ ; s₁<s₂ = res-< s₁ ; σ<s₂ = <-trans σ<s₁ s₁<s₂
        s₂≤a₁ : length (St.blks s₀) ≤ length (St.blks (proj₂ b₁))
        s₂≤a₁ = grows-len g₁
        s₂≤σ₁ = subst (length (St.blks s₀) ≤_) (sym (len-fill l₁ bl₁ (proj₂ b₁))) s₂≤a₁
        rn₁ : length (St.blks s₀) ≤ length (St.blks (proj₂ r₁))
        rn₁ = grows-len a₁
        rn₂ : length (St.blks s₀) ≤ length (St.blks (proj₂ r₂))
        rn₂ = ≤-trans s₂≤σ₁ (grows-len a₂)
        fiF : Fin σ (fill l₂ bl₂ (proj₂ b₂)) F
        fiF = finA fi
        -- the first arm: below it the second fill, the second arm's growth, the first fill
        f₃ = fin-fillˡ {σ′ = proj₂ r₁} l₁ bl₁
               (finA (fin-grow {σ′ = proj₂ r₁}
                        (fin-fillˡ {σ′ = proj₂ r₁} l₂ bl₂ fiF (≤-trans (<⇒≤ σ<s₂) rn₁) (<-≤-trans s₁<s₂ rn₁)) h₂ ≤-refl))
               ≤-refl (<-≤-trans σ<s₂ rn₁)
        -- the second arm: below it the second fill
        f₄ = fin-fillˡ {σ′ = proj₂ r₂} l₂ bl₂ fiF (≤-trans (<⇒≤ σ<s₂) rn₂) (<-≤-trans s₁<s₂ rn₂)
        σ≢s₁ : l₁ ≡ l₂ → Data.Empty.⊥
        σ≢s₁ e = Data.Nat.Properties.<-irrefl e σ<s₁
    in record
      { L₁ = vlow n₁ e₁ (mArm l₁ l₂ x xg cR evR nC) (∧-l (armOK (armV c₁)) (proj₁ ok) , tt) (proj₂ r₁) f₃
      ; L₂ = vlow n₂ e₂ (mArm l₁ l₂ x xg cR evR nC) (∧-r (armOK (armV c₁)) (proj₁ ok) , tt) (proj₂ r₂) f₄
      ; l₁ = l₁ ; l₂ = l₂ ; at = refl
      ; blk₁ = fill-final₂ l₂ bl₂ l₁ bl₁ fiF ≤-refl σ≢s₁ (<-≤-trans σ<s₂ s₂≤a₁) (growsA h₂)
      ; blk₂ = fill-final l₂ bl₂ {a = proj₂ b₂} fiF (<⇒≤ σ<s₁) (<-≤-trans (<-≤-trans s₁<s₂ s₂≤σ₁) (grows-len h₂)) grows-refl
      ; t₁ = s₀ ; t₂ = σ₁ ; ns₁ = refl ; ns₂ = refl
      ; fr₁ = Grows.fr g₀ ; fr₂ = Grows.fr G₁ ; md₁ = refl ; md₂ = refl }

  ----------------------------------------------------------------------
  -- ★ a straight instruction: some code (none for plumbing), then the next point's
  ----------------------------------------------------------------------

  pre-fst : ∀ is (q : VCode ℕ × St) → proj₁ (pre is q) ≡ seqI is (proj₁ q)
  pre-fst []       q = refl
  pre-fst (i ∷ is) q = cong (λ (z : VCode ℕ) → i ⨾ z) (pre-fst is q)

  fin-pre : ∀ {σ F} is (q : VCode ℕ × St) → Fin σ (proj₂ (pre is q)) F → Fin σ (proj₂ q) F
  fin-pre {σ} {F} is q f = subst (λ z → Fin σ z F) (pre-snd is q) f

  -- a state with the same blocks (fresh names taken)
  fin-from : ∀ {σ σ′ r F} → St.blks σ′ ≡ St.blks σ → Fin σ r F → Fin σ′ r F
  fin-from {σ} {σ′} e (fin fn) = fin λ l le lt → fn l (subst (_≤ l) (cong length e) le) lt

  -- the instructions with a next point (the rest: a loop, a list's copy, a trampoline's cell part;
  -- (D741) not a copy's reclose: it builds a cell, a lowered instruction)
  Straight : ∀ {sh sh′} → Insᴵ sh sh′ → Set
  Straight (loop _)    = Data.Empty.⊥
  Straight (lcopy _)   = Data.Empty.⊥
  Straight open1       = Data.Empty.⊥
  Straight openω       = Data.Empty.⊥
  Straight nopen       = Data.Empty.⊥
  Straight copen       = Data.Empty.⊥
  Straight fopen       = Data.Empty.⊥
  Straight stuck       = Data.Empty.⊥
  -- (D621: a node built or read at a null-nil layout branches to a join block: `JoinAt`)
  Straight (prim ds (lIn {F = F₁}))   = muLay F₁ ≡ lay-cell
  Straight (prim ds (lOutμ {F = F₁})) = muLay F₁ ≡ lay-cell
  Straight (eout {F = F₁})            = muLay F₁ ≡ lay-cell
  Straight (eoutq {F = F₁})           = muLay F₁ ≡ lay-cell
  Straight (xchg {F = F₁} _)          = muLay F₁ ≡ lay-cell
  -- (plan 0.159 tree T4) a call whose key is tested at the call (a null-nil μ's copy or free) joins at a block
  Straight (call κ)                   = nullK κ ≡ false
  {-# CATCHALL #-}
  Straight _           = Data.Unit.⊤

  -- (plan 0.159 tree T4) a call that is not a flat copy or free is not tested at the call
  NK : ∀ {σ′} (κ : Key σ′) → Data.Maybe.Base.Maybe (FlatK κ) → Set
  NK κ (just _) = Data.Unit.⊤
  NK κ nothing  = nullK κ ≡ false

  nk-of : ∀ {σ′} {κ : Key σ′} m → nullK κ ≡ false → NK κ m
  nk-of (just _) _ = Data.Unit.tt
  nk-of nothing  e = e

  record Next {sh T} (q : VCode ℕ × St) (c : Codeᴵ sh T) (k : Mode T) : Set where
    field
      L′  : VLow c
      ins : List (VIns ℕ)
      at  : proj₁ q ≡ seqI ins (codeOf L′)
      kk  : VLow.m L′ ≡ k

  -- a point's next point through an equation of its code
  nextBy : ∀ {sh T} {c : Codeᴵ sh T} {k : Mode T} {σ} {X Y : VCode ℕ × St} → X ≡ Y → Fin σ (proj₂ X) F
         → (Fin σ (proj₂ Y) F → Next Y c k) → Next X c k
  nextBy {σ = σ} {X} {Y} e f h =
    let N = h (subst (λ q → Fin σ (proj₂ q) F) e f)
    in record { L′ = Next.L′ N ; ins = Next.ins N ; at = trans (cong proj₁ e) (Next.at N) ; kk = Next.kk N }

  -- some code, then a point lowered at a state with the same blocks
  preNext : ∀ {sh T} {c : Codeᴵ sh T} (m : Mode T) → OkM m c → ∀ is (nm′ : Nms sh) (ec : CIn c) σ′ {σ}
          → St.blks σ′ ≡ St.blks σ → Fin σ (proj₂ (pre is (lowM nm′ c ec m σ′))) F → Next (pre is (lowM nm′ c ec m σ′)) c m
  preNext {c = c} m o is nm′ ec σ′ e f =
    record { L′ = vlow nm′ ec m o σ′ (fin-from e (fin-pre is (lowM nm′ c ec m σ′) f)) ; ins = is ; at = pre-fst is _ ; kk = refl }

  -- a code that is some code, then a point's (by an equation: the layout's case)
  preNextEq : ∀ {sh T} {c : Codeᴵ sh T} (m : Mode T) → OkM m c → ∀ is (nm′ : Nms sh) (ec : CIn c) σ′ {σ} {X : VCode ℕ × St}
            → X ≡ pre is (lowM nm′ c ec m σ′) → St.blks σ′ ≡ St.blks σ → Fin σ (proj₂ X) F → Next X c m
  preNextEq {c = c} m o is nm′ ec σ′ {σ} eq e f =
    record { L′ = vlow nm′ ec m o σ′ (fin-from e (fin-pre is (lowM nm′ c ec m σ′) (subst (λ q → Fin σ (proj₂ q) F) eq f)))
           ; ins = is ; at = trans (cong proj₁ eq) (pre-fst is _) ; kk = refl }

  -- ★ the tagged cell's codes (`lay-cell`), as equations over the layout
  muIn-cell : ∀ lay w ns (kk : Nm → St → VCode ℕ × St) σ → lay ≡ lay-cell
            → muIn lay w ns kk σ ≡ pre (valloc (hd (proj₁ (freshN 1 σ))) (cellW lay-cell w) ∷ stN (hd (proj₁ (freshN 1 σ))) 0 ns) (kk (proj₁ (freshN 1 σ)) (proj₂ (freshN 1 σ)))
  muIn-cell lay-cell w ns kk σ refl = refl

  muOut-cell : ∀ lay w fr p (kk : Nm → St → VCode ℕ × St) σ → lay ≡ lay-cell
             → muOut lay w fr p kk σ ≡ pre (ldN p 0 (proj₁ (freshN w σ)) ++ freeIf fr p (cellW lay-cell w)) (kk (proj₁ (freshN w σ)) (proj₂ (freshN w σ)))
  muOut-cell lay-cell w fr p kk σ refl = refl

  xchgL-cell : ∀ lay w p l (kk : Nm → Nm → St → VCode ℕ × St) σ → lay ≡ lay-cell
             → xchgL lay w p l kk σ ≡ pre (ldN (hd p) 0 (proj₁ (freshN w σ)) ++ stN (hd p) 0 l) (kk p (proj₁ (freshN w σ)) (proj₂ (freshN w σ)))
  xchgL-cell lay-cell w p l kk σ refl = refl

  -- ★ (G1) a direct call's next point: the call then the results' fresh names, or (a flat copy or free) the
  -- names only, at the same state
  callNNext : ∀ {Es A B S T} {c : Codeᴵ (Es ∣ B ∷ S) T} (nm : Nms (Es ∣ A ∷ S)) (κ : Key (bsig nothing A B)) j (ec : CIn c)
                (k : Mode T) → OkM k c → ∀ σ mf
            → NK κ mf → Fin σ (proj₂ (callN nm κ j (λ nm′ σ′ → lowM nm′ c ec k σ′) σ mf)) F
            → Next (callN nm κ j (λ nm′ σ′ → lowM nm′ c ec k σ′) σ mf) c k
  callNNext nm κ j ec k o σ (just (ffree w)) nk fi = record { L′ = vlow (withTop nm []) ec k o σ fi ; ins = [] ; at = refl ; kk = refl }
  callNNext {B = B} nm κ j ec k o σ nothing nk fi =
    let r = freshN (wsz B) σ in
    record { L′ = vlow (withTop nm (proj₁ r)) ec k o (proj₂ r) (fin-from refl (subst (λ q → Fin σ (proj₂ q) F) (if-false (nullK κ) nk) fi))
           ; ins = vcall (nameOf j) (topO nm) (proj₁ r) ∷ [] ; at = cong proj₁ (if-false (nullK κ) nk) ; kk = refl }

  callJNext : ∀ {E Es A B S T} {c : Codeᴵ (E ∷ Es ∣ B ∷ S) T} (nm : Nms (E ∷ Es ∣ A ∷ S)) (κ : Key (bsig (just E) A B)) j (ec : CIn c)
                (k : Mode T) → OkM k c → ∀ σ mf
            → NK κ mf → Fin σ (proj₂ (callJ nm κ j (λ nm′ σ′ → lowM nm′ c ec k σ′) σ mf)) F
            → Next (callJ nm κ j (λ nm′ σ′ → lowM nm′ c ec k σ′) σ mf) c k
  callJNext nm κ j ec k o σ (just (fcopy w)) nk fi = record { L′ = vlow (withTop nm (topE nm)) ec k o σ fi ; ins = [] ; at = refl ; kk = refl }
  callJNext {B = B} nm κ j ec k o σ nothing nk fi =
    let r = freshN (wsz B) σ in
    record { L′ = vlow (withTop nm (proj₁ r)) ec k o (proj₂ r) (fin-from refl (subst (λ q → Fin σ (proj₂ q) F) (if-false (nullK κ) nk) fi))
           ; ins = vcall (nameOf j) (topE nm ++ topO nm) (proj₁ r) ∷ [] ; at = cong proj₁ (if-false (nullK κ) nk) ; kk = refl }

  -- ★ (plan 0.159 arm 3, foldl) the accumulator site on: the entry's call (the views' words, then the pair's: the
  -- structure's and the accumulator's), then the answer's continuation at the result's fresh names
  siteNext : ∀ {Es X B S R T} (nm : Nms (Es ∣ (X ⊗t B) ∷ S)) ew j {c : Codeᴵ (Es ∣ R ∷ S) T} (ec : CIn c) {k : Kont T} (kg : KG k) σ m d
           → Data.Maybe.Base.is-just m ≡ true → Fin σ (proj₂ (siteK nm ew j c ec k σ m d)) F
           → Next (siteK nm ew j c ec k σ m d) c (mK k kg)
  siteNext {R = R} nm ew j ec {k} kg σ (just g) d e fi =
    let r = freshN (wsz R) σ in
    record { L′ = vlow (withTop nm (proj₁ r)) ec (mK k kg) (refl , tt) (proj₂ r) (fin-from refl fi)
           ; ins = vcall (nameA j) (ew ++ topO nm) (proj₁ r) ∷ [] ; at = refl ; kk = refl }



  -- (plan 0.159, ana Part B, G1/B2) a point whose instruction is lowered as itself, then the rest, in its walk
  PlainAt : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} → VLow (i ⨾ c) → Set
  PlainAt {i = i} {c = c} L = plainB (VLow.m L) i c (proj₂ (VLow.ev L)) ≡ true

  -- …at a point
  plainAt : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} (L : VLow (i ⨾ c))
         → upV i ≡ up-o → finS i ≡ fin-o → unfused (injV i c) ≡ true → PlainAt L
  plainAt {i = i} {c} L eu ef u = plainNI (VLow.m L) {i} {c} {proj₂ (VLow.ev L)} eu ef u

  -- a plain point's next point: through its code's equation, the rest's invariant from its own
  plainNext : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} (L : VLow (i ⨾ c)) → PlainAt L
            → (OkM (VLow.m L) c
               → Fin (VLow.σ L) (proj₂ (lowI (VLow.nm L) i (proj₁ (VLow.ev L)) (λ nm′ σ′ → lowM nm′ c (proj₂ (VLow.ev L)) (VLow.m L) σ′) (VLow.σ L))) F
               → Next (lowI (VLow.nm L) i (proj₁ (VLow.ev L)) (λ nm′ σ′ → lowM nm′ c (proj₂ (VLow.ev L)) (VLow.m L) σ′) (VLow.σ L)) c (VLow.m L))
            → Next (lowM (VLow.nm L) (i ⨾ c) (VLow.ev L) (VLow.m L) (VLow.σ L)) c (VLow.m L)
  plainNext {i = i} {c} (vlow nm (ei , ec) m ok σ fi) p h = nextBy (plain-eq m nm i c ei ec σ p) fi (h (plain-ok m i c ec p ok))

  -- …its code, its blocks and the rest's invariant, read through its walk's equation
  plainCode : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} (L : VLow (i ⨾ c)) → PlainAt L
            → codeOf L ≡ proj₁ (lowI (VLow.nm L) i (proj₁ (VLow.ev L)) (λ nm′ σ′ → lowM nm′ c (proj₂ (VLow.ev L)) (VLow.m L) σ′) (VLow.σ L))
  plainCode {i = i} {c} (vlow nm (ei , ec) m ok σ fi) p = cong proj₁ (plain-eq m nm i c ei ec σ p)

  plainFin : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} (L : VLow (i ⨾ c)) → PlainAt L
           → Fin (VLow.σ L) (proj₂ (lowI (VLow.nm L) i (proj₁ (VLow.ev L)) (λ nm′ σ′ → lowM nm′ c (proj₂ (VLow.ev L)) (VLow.m L) σ′) (VLow.σ L))) F
  plainFin {i = i} {c} (vlow nm (ei , ec) m ok σ fi) p = subst (λ q → Fin σ (proj₂ q) F) (plain-eq m nm i c ei ec σ p) fi

  plainOk : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} (L : VLow (i ⨾ c)) → PlainAt L → OkM (VLow.m L) c
  plainOk {i = i} {c} (vlow nm (ei , ec) m ok σ fi) p = plain-ok m i c ec p ok

  -- an instruction lowered straight at a point: `Straight`; at an `unpair` (the accumulator site off) and a prim
  -- (fused with nothing), plain
  StraightL : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} → VLow (i ⨾ c) → Set
  StraightL {i = unpair} {c = c} L = PlainAt L
  -- (plan 0.159, ana Part B, G1) a prim not fused with what follows (`Lower.injV`: an injection then a case or a roll)
  StraightL {i = i@(prim ds g)} {c = c} L = Straight i × PlainAt L
  {-# CATCHALL #-}
  StraightL {i = i} L = Straight i

  nextAt : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} (L : VLow (i ⨾ c)) → StraightL L
         → Next (lowM (VLow.nm L) (i ⨾ c) (VLow.ev L) (VLow.m L) (VLow.σ L)) c (VLow.m L)
  -- plumbing: the names only
  nextAt {i = unpair} L@(vlow nm (ei , ec) m ok σ fi) pa = plainNext L pa (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = pair} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = swap} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = unit} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = untag} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = untag₁} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = tag₁} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = oncify} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = elend} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = eunlend} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = elift} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = efst} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = esnd} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = eapp} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = epop} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = eword} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  nextAt {i = epair p q} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow _ ec m o σ f ; ins = [] ; at = refl ; kk = refl })
  -- a prim: a renaming, or its code then the result's fresh names
  nextAt {i = prim ds g} {c = c} L@(vlow nm (ei , ec) m ok σ fi) (stg , pa) =
    plainNext L pa (λ _ f → primNext (renP g a) f)
    where
      a = hdA (Nms.opdN nm)
      o′ = plain-ok m (prim ds g) c ec pa ok
      k = m
      kk : Nm → St → VCode ℕ × St
      kk r σ′ = lowM (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec m σ′
      gen : ∀ {A B} (g′ : LTm _ A B) (ei′ : PrimIn ds g′) →
            let r = lowP ds g′ ei′ a (St.fresh σ) in
            Fin σ (proj₂ (pre (proj₁ r) (kk (proj₁ (proj₂ r)) (record σ { fresh = proj₂ (proj₂ r) })))) F
            → Next (pre (proj₁ r) (kk (proj₁ (proj₂ r)) (record σ { fresh = proj₂ (proj₂ r) }))) c k
      gen g′ ei′ f = let r = lowP ds g′ ei′ a (St.fresh σ) in
        preNext m o′ (proj₁ r) (Nms.envN nm ∥ₙ (proj₁ (proj₂ r) ∷ tlA (Nms.opdN nm))) ec (record σ { fresh = proj₂ (proj₂ r) }) refl f
      inN : ∀ lay w → lay ≡ lay-cell → Fin σ (proj₂ (muIn lay w a kk σ)) F → Next (muIn lay w a kk σ) c k
      inN lay w e f = let r = freshN 1 σ in
        preNextEq m o′ (valloc (hd (proj₁ r)) (cellW lay-cell w) ∷ stN (hd (proj₁ r)) 0 a) (Nms.envN nm ∥ₙ (proj₁ r ∷ tlA (Nms.opdN nm))) ec (proj₂ r)
          (muIn-cell lay w a kk σ e) refl f
      outN : ∀ lay w → lay ≡ lay-cell → Fin σ (proj₂ (muOut lay w true (hd a) kk σ)) F → Next (muOut lay w true (hd a) kk σ) c k
      outN lay w e f = let r = freshN w σ in
        preNextEq m o′ (ldN (hd a) 0 (proj₁ r) ++ freeIf true (hd a) (cellW lay-cell w)) (Nms.envN nm ∥ₙ (proj₁ r ∷ tlA (Nms.opdN nm))) ec (proj₂ r)
          (muOut-cell lay w true (hd a) kk σ e) refl f
      codeNext : ∀ {A B} (g′ : LTm _ A B) (ei′ : PrimIn ds g′) → Straight (prim ds g′) → Fin σ (proj₂ (primC ds g′ ei′ a kk σ)) F
               → Next (primC ds g′ ei′ a kk σ) c k
      codeNext (lIn {F = F₁}) ei′ s f   = inN (muLay F₁) _ s f
      codeNext (lOutμ {F = F₁}) ei′ s f = outN (muLay F₁) _ s f
      codeNext g′@ρl ei′ _ f = gen g′ ei′ f
      codeNext g′@ρl⁻ ei′ _ f = gen g′ ei′ f
      codeNext g′@lul ei′ _ f = gen g′ ei′ f
      codeNext g′@lul⁻ ei′ _ f = gen g′ ei′ f
      codeNext g′@lassoc ei′ _ f = gen g′ ei′ f
      codeNext g′@lassoc⁻ ei′ _ f = gen g′ ei′ f
      codeNext g′@lswap ei′ _ f = gen g′ ei′ f
      codeNext g′@drop ei′ _ f = gen g′ ei′ f
      codeNext g′@linl ei′ _ f = gen g′ ei′ f
      codeNext g′@linr ei′ _ f = gen g′ ei′ f
      codeNext g′@ldist ei′ _ f = gen g′ ei′ f
      codeNext g′@(lclo _ _) ei′ _ f = gen g′ ei′ f
      codeNext g′@(lconst _) ei′ _ f = gen g′ ei′ f
      codeNext g′@(lop _) ei′ _ f = gen g′ ei′ f
      codeNext g′@(llam _ _) ei′ _ f = gen g′ ei′ f
      codeNext g′@(llamω _ _) ei′ _ f = gen g′ ei′ f
      codeNext g′@(llamωᶜ _ _) ei′ _ f = gen g′ ei′ f
      codeNext g′@lunf ei′ _ f = gen g′ ei′ f
      codeNext lid () _ f
      codeNext (_ ∘l _) () _ f
      codeNext (_ ⊗l _) () _ f
      codeNext dup () _ f
      codeNext g′@(lcase _ _) ei′ _ f = gen g′ ei′ f
      codeNext lzero () _ f
      codeNext (lcata _ _ _) () _ f
      codeNext (lapp _) () _ f
      codeNext (lend _) () _ f
      codeNext (blift _) () _ f
      codeNext bcopy () _ f
      codeNext lev () _ f
      codeNext levω () _ f
      codeNext lout () _ f
      codeNext (liter _ _) () _ f
      primNext : ∀ x → Fin σ (proj₂ (primK ds g ei a kk σ x)) F → Next (primK ds g ei a kk σ x) c k
      primNext (ren r) f = record { L′ = vlow _ ec m o′ σ f ; ins = [] ; at = refl ; kk = refl }
      primNext code f    = codeNext g ei stg f
  -- a layer's words loaded into fresh names (a tagged cell's: `lay-cell`)
  nextAt {i = eout {F = F₁}} {c = c} L@(vlow nm (ei , ec) m ok σ fi) s = plainNext L (plainAt L refl refl refl) (λ o f → outE o (muLay F₁) s f)
    where
      p = hd (hdA (Nms.envN nm))
      k = m
      kk : Nm → St → VCode ℕ × St
      kk r σ′ = lowM ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c ec m σ′
      outE : OkM m c → ∀ lay → lay ≡ lay-cell → Fin σ (proj₂ (muOut lay (wsz (LF∙ F₁ (μt F₁))) false p kk σ)) F → Next (muOut lay (wsz (LF∙ F₁ (μt F₁))) false p kk σ) c k
      outE o lay e f = let r = freshN (wsz (LF∙ F₁ (μt F₁))) σ in
        preNextEq m o (ldN p 0 (proj₁ r) ++ freeIf false p (cellW lay-cell (wsz (LF∙ F₁ (μt F₁))))) ((proj₁ r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) ec (proj₂ r)
          (muOut-cell lay (wsz (LF∙ F₁ (μt F₁))) false p kk σ e) refl f
  nextAt {i = eoutq {F = F₁}} {c = c} L@(vlow nm (ei , ec) m ok σ fi) s = plainNext L (plainAt L refl refl refl) (λ o f → outE o (muLay F₁) s f)
    where
      p = hd (hdA (Nms.envN nm))
      k = m
      kk : Nm → St → VCode ℕ × St
      kk r σ′ = lowM ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c ec m σ′
      outE : OkM m c → ∀ lay → lay ≡ lay-cell → Fin σ (proj₂ (muOut lay (wsz (LF∙ F₁ (μt F₁))) false p kk σ)) F → Next (muOut lay (wsz (LF∙ F₁ (μt F₁))) false p kk σ) c k
      outE o lay e f = let r = freshN (wsz (LF∙ F₁ (μt F₁))) σ in
        preNextEq m o (ldN p 0 (proj₁ r) ++ freeIf false p (cellW lay-cell (wsz (LF∙ F₁ (μt F₁))))) ((proj₁ r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) ec (proj₂ r)
          (muOut-cell lay (wsz (LF∙ F₁ (μt F₁))) false p kk σ e) refl f
  -- the exchange (a tagged cell's): the old words loaded, the new stored
  nextAt {i = xchg {F = F₁} {L = L₁} e} {c = c} L@(vlow nm (ei , ec) m ok σ fi) s = plainNext L (plainAt L refl refl refl) (λ ok′ f → xN ok′ (muLay F₁) s f)
    where
      o = Nms.opdN nm ; p = hdA o ; l = hdA (tlA o)
      k = m
      kk : Nm → Nm → St → VCode ℕ × St
      kk p′ old σ′ = lowM (Nms.envN nm ∥ₙ (p′ ∷ old ∷ tlA (tlA o))) c ec m σ′
      xN : OkM m c → ∀ lay → lay ≡ lay-cell → Fin σ (proj₂ (xchgL lay (wsz L₁) p l kk σ)) F → Next (xchgL lay (wsz L₁) p l kk σ) c k
      xN ok′ lay e f = let r = freshN (wsz L₁) σ in
        preNextEq m ok′ (ldN (hd p) 0 (proj₁ r) ++ stN (hd p) 0 l) (Nms.envN nm ∥ₙ (p ∷ proj₁ r ∷ tlA (tlA o))) ec (proj₂ r)
          (xchgL-cell lay (wsz L₁) p l kk σ e) refl f
  -- a call: the call, its results' fresh names; (G1) a flat copy or free: the names only
  nextAt {i = call {bsig nothing A B} κ} {c = c} L@(vlow nm (ei , ec) m ok σ fi) nk = plainNext L (plainAt L refl refl refl) (λ o f → callNNext nm κ (idx ei) ec m o σ (flatK? κ) (nk-of (flatK? κ) nk) f)
  nextAt {i = call {bsig (just E) A B} κ} {c = c} L@(vlow nm (ei , ec) m ok σ fi) nk = plainNext L (plainAt L refl refl refl) (λ o f → callJNext nm κ (idx ei) ec m o σ (flatK? κ) (nk-of (flatK? κ) nk) f)
  nextAt {i = icall {B = B}} {c = c} L@(vlow nm (ei , ec) m ok σ fi) _ =
    let r = freshN (wsz B) σ in plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow (withTop nm (proj₁ r)) ec m o (proj₂ r) (fin-from refl f) ; ins = _ ∷ [] ; at = refl ; kk = refl })
  nextAt {i = icallω {B = B}} {c = c} L@(vlow nm (ei , ec) m ok σ fi) _ =
    let r = freshN (wsz B) σ in plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow (withTop nm (proj₁ r)) ec m o (proj₂ r) (fin-from refl f) ; ins = _ ∷ [] ; at = refl ; kk = refl })
  nextAt {i = iobs ds {F = F₁}} {c = c} L@(vlow nm (ei , ec) m ok σ fi) _ =
    let r = freshN (wsz (LF∙ F₁ (Nu F₁))) σ in plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow (withTop nm (proj₁ r)) ec m o (proj₂ r) (fin-from refl f) ; ins = _ ∷ [] ; at = refl ; kk = refl })
  nextAt {i = ccopy} {c = c} L@(vlow nm (ei , ec) m ok σ fi) _ =
    let r = freshN 1 σ in plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow (withTop nm (proj₁ r)) ec m o (proj₂ r) (fin-from refl f) ; ins = _ ∷ [] ; at = refl ; kk = refl })
  nextAt {i = ncopy} {c = c} L@(vlow nm (ei , ec) m ok σ fi) _ =
    let r = freshN 1 σ in plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow (withTop nm (proj₁ r)) ec m o (proj₂ r) (fin-from refl f) ; ins = _ ∷ [] ; at = refl ; kk = refl })
  -- (D741) a copy's reclose: the fresh cell built (`recloseIs`), its name on top
  nextAt {i = reclose {X = X₁}} L@(vlow nm (ei , ec) m ok σ fi) _ =
    let r = freshN 5 σ in
    plainNext L (plainAt L refl refl refl) (λ o f → preNext m o (recloseIs (hd (topE nm)) (wsz X₁) (topO nm) (proj₁ r)) (withTop nm (hd (proj₁ r) ∷ [])) ec (proj₂ r) refl f)
  nextAt {i = cfree} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow (withTop nm []) ec m o σ f ; ins = _ ∷ [] ; at = refl ; kk = refl })
  nextAt {i = nfree} L@(vlow nm (ei , ec) m ok σ fi) _ = plainNext L (plainAt L refl refl refl) (λ o f → record { L′ = vlow (withTop nm []) ec m o σ f ; ins = _ ∷ [] ; at = refl ; kk = refl })
  nextAt {i = loop _} L b = Data.Empty.⊥-elim b
  nextAt {i = lcopy _} L b = Data.Empty.⊥-elim b
  nextAt {i = open1} L b = Data.Empty.⊥-elim b
  nextAt {i = openω} L b = Data.Empty.⊥-elim b
  nextAt {i = nopen} L b = Data.Empty.⊥-elim b
  nextAt {i = copen} L b = Data.Empty.⊥-elim b
  nextAt {i = fopen} L b = Data.Empty.⊥-elim b
  nextAt {i = stuck} L b = Data.Empty.⊥-elim b

  ----------------------------------------------------------------------
  -- ★ D621: A BRANCH TO A JOIN (`branchJ`: a null-nil node built or read).
  -- The point's code tests `t` (the tag 0 / null: block `l₀`, else `l₁`),
  -- each arm block jumps to the join block `J`, the join block over `w`
  -- fresh names `js` holds what follows (lowered at `σJ`, reaching `F`).
  ----------------------------------------------------------------------

  -- the branch's states, as `branchJ` threads them
  bjS₃ : St → St
  bjS₃ σ = proj₂ (reserve (proj₂ (reserve (proj₂ (reserve σ)))))

  bjJ : St → ℕ
  bjJ σ = length (St.blks (proj₂ (reserve (proj₂ (reserve σ)))))

  record JoinAt (t w : ℕ) (z nz : ℕ → St → VCode ℕ × St) (kk : Nm → St → VCode ℕ × St) (σ : St) : Set where
    field
      l₀ l₁ : ℕ
      σz σn σJ : St
      js : Nm
      at   : proj₁ (branchJ t w z nz kk σ) ≡ brt t l₀ [] l₁ []
      blk₀ : bAt (St.blks F) l₀ ≡ just (vblock [] (proj₁ (z (bjJ σ) σz)))
      blk₁ : bAt (St.blks F) l₁ ≡ just (vblock [] (proj₁ (nz (bjJ σ) σn)))
      blkJ : bAt (St.blks F) (bjJ σ) ≡ just (vblock js (proj₁ (kk js σJ)))
      finJ : Fin σJ (proj₂ (kk js σJ)) F
      -- the arms' and the join's names: fresh past the branch's reservations
      σz≡  : σz ≡ proj₂ (freshN w (bjS₃ σ))
      js≡  : js ≡ proj₁ (freshN w (bjS₃ σ))
      -- (D725) the continuation's counter past the zero side's start
      frJ  : St.fresh σz ≤ St.fresh σJ
      frN  : St.fresh σz ≤ St.fresh σn
      -- (D803) each side's own blocks (a side that branches again) reach `F`
      finZ : Fin σz (proj₂ (z (bjJ σ) σz)) F
      finN : Fin σn (proj₂ (nz (bjJ σ) σn)) F

  joinAt : ∀ t w (z nz : ℕ → St → VCode ℕ × St) (kk : Nm → St → VCode ℕ × St) σ
         → (∀ J σ′ → Grows σ′ (proj₂ (z J σ′))) → (∀ J σ′ → Grows σ′ (proj₂ (nz J σ′))) → KGN kk
         → Fin σ (proj₂ (branchJ t w z nz kk σ)) F → JoinAt t w z nz kk σ
  joinAt t w z nz kk σ zg nzg kg fi =
    record { l₀ = L₀ ; l₁ = L₁ ; σz = s₄ ; σn = σ₆ ; σJ = σ₈ ; js = js ; at = refl
           ; blk₀ = blk0 ; blk₁ = blk1 ; blkJ = blkJ′ ; finJ = finJ′ ; σz≡ = refl ; js≡ = refl
           ; frJ = ≤-trans (Grows.fr (zg J s₄)) (Grows.fr (nzg J σ₆)) ; frN = Grows.fr (zg J s₄)
           ; finZ = finZ′ ; finN = finN′ }
    where
      s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁) ; s₃ = proj₂ (reserve s₂)
      L₀ = length (St.blks σ) ; L₁ = length (St.blks s₁) ; J = length (St.blks s₂)
      r₄ = freshN w s₃ ; s₄ = proj₂ r₄ ; js = proj₁ r₄
      a₅ = z J s₄
      b₀ = vblock [] (proj₁ a₅)
      σ₆ = fill L₀ b₀ (proj₂ a₅)
      a₇ = nz J σ₆
      b₁ = vblock [] (proj₁ a₇)
      σ₈ = fill L₁ b₁ (proj₂ a₇)
      a₉ = kk js σ₈
      bJ = vblock js (proj₁ a₉)
      -- lengths
      L₀<L₁ : L₀ < L₁
      L₀<L₁ = res-< σ
      L₁<J : L₁ < J
      L₁<J = res-< s₁
      J<s₃ : J < length (St.blks s₃)
      J<s₃ = res-< s₂
      s₃≤a₅ : length (St.blks s₃) ≤ length (St.blks (proj₂ a₅))
      s₃≤a₅ = grows-len (zg J s₄)
      a₅≡σ₆ : length (St.blks σ₆) ≡ length (St.blks (proj₂ a₅))
      a₅≡σ₆ = len-fill L₀ b₀ (proj₂ a₅)
      σ₆≤a₇ : length (St.blks σ₆) ≤ length (St.blks (proj₂ a₇))
      σ₆≤a₇ = grows-len (nzg J σ₆)
      a₇≡σ₈ : length (St.blks σ₈) ≡ length (St.blks (proj₂ a₇))
      a₇≡σ₈ = len-fill L₁ b₁ (proj₂ a₇)
      g₉ : Grows σ₈ (proj₂ a₉)
      g₉ = kg js σ₈
      s₃≤σ₆ : length (St.blks s₃) ≤ length (St.blks σ₆)
      s₃≤σ₆ = subst (length (St.blks s₃) ≤_) (sym a₅≡σ₆) s₃≤a₅
      s₃≤σ₈ : length (St.blks s₃) ≤ length (St.blks σ₈)
      s₃≤σ₈ = subst (length (St.blks s₃) ≤_) (sym a₇≡σ₈) (≤-trans s₃≤σ₆ σ₆≤a₇)
      J<σ₈ : J < length (St.blks σ₈)
      J<σ₈ = <-≤-trans J<s₃ s₃≤σ₈
      J<a₉ : J < length (St.blks (proj₂ a₉))
      J<a₉ = <-≤-trans J<σ₈ (grows-len g₉)
      L₁<a₇ : L₁ < length (St.blks (proj₂ a₇))
      L₁<a₇ = <-≤-trans (<-trans L₁<J J<s₃) (≤-trans s₃≤σ₆ σ₆≤a₇)
      L₀<σ₆ : L₀ < length (St.blks σ₆)
      L₀<σ₆ = <-≤-trans (<-trans L₀<L₁ (<-trans L₁<J J<s₃)) s₃≤σ₆
      L₀<a₅ : L₀ < length (St.blks (proj₂ a₅))
      L₀<a₅ = subst (L₀ <_) a₅≡σ₆ L₀<σ₆
      L₀<σ₈ : L₀ < length (St.blks σ₈)
      L₀<σ₈ = <-trans L₀<L₁ (<-trans L₁<J J<σ₈)
      L₀≢J : L₀ ≡ J → Data.Empty.⊥
      L₀≢J e = Data.Nat.Properties.<-irrefl e (<-trans L₀<L₁ L₁<J)
      L₀≢L₁ : L₀ ≡ L₁ → Data.Empty.⊥
      L₀≢L₁ e = Data.Nat.Properties.<-irrefl e L₀<L₁
      L₁≢J : L₁ ≡ J → Data.Empty.⊥
      L₁≢J e = Data.Nat.Properties.<-irrefl e L₁<J
      fn = Fin.fin-at fi
      -- the join block: the last fill
      blkJ′ : bAt (St.blks F) J ≡ just bJ
      blkJ′ = fill-final J bJ {a = proj₂ a₉} fi (≤-trans (<⇒≤ L₀<L₁) (<⇒≤ L₁<J)) J<a₉ grows-refl
      -- the second arm: under the join's fill, the continuation's growth
      blk1 : bAt (St.blks F) L₁ ≡ just b₁
      blk1 = fill-final₂ J bJ L₁ b₁ fi (<⇒≤ L₀<L₁) L₁≢J L₁<a₇ g₉
      -- the first arm: under the join's fill, the continuation, the second arm's fill and growth
      blk0 : bAt (St.blks F) L₀ ≡ just b₀
      blk0 = trans (fn L₀ ≤-refl (subst (L₀ <_) (sym (len-fill J bJ (proj₂ a₉))) (<-≤-trans L₀<σ₈ (grows-len g₉))))
               (trans (bAt-setAt-≢ (St.blks (proj₂ a₉)) J bJ L₀ L₀≢J)
                 (trans (grows-at g₉ L₀ L₀<σ₈)
                   (trans (bAt-setAt-≢ (St.blks (proj₂ a₇)) L₁ b₁ L₀ L₀≢L₁)
                     (trans (grows-at (nzg J σ₆) L₀ L₀<σ₆)
                       (bAt-setAt-≡ (St.blks (proj₂ a₅)) L₀ b₀ L₀<a₅)))))
      -- what follows the join: below it the join's fill
      finJ′ : Fin σ₈ (proj₂ a₉) F
      finJ′ = fin-fillˡ {σ′ = σ₈} J bJ fi (≤-trans (<⇒≤ (<-trans L₀<L₁ (<-trans L₁<J J<s₃))) s₃≤σ₈) J<σ₈
      -- (D803) the second side's own blocks: below them the join's fill, the continuation's growth, the side's fill
      L₁<σ₆ : L₁ < length (St.blks σ₆)
      L₁<σ₆ = <-≤-trans (<-trans L₁<J J<s₃) s₃≤σ₆
      finN′ : Fin σ₆ (proj₂ a₇) F
      finN′ = fin-fillˡ {σ′ = σ₆} L₁ b₁ (fin-grow {σ′ = σ₆} (fin-fillˡ {σ′ = σ₆} J bJ fi (<⇒≤ L₀<σ₆) (<-≤-trans J<s₃ s₃≤σ₆)) g₉ ≤-refl) ≤-refl L₁<σ₆
      -- the first side's: below them as well the second side's growth and fill, the first side's fill
      L₁<s₄ : L₁ < length (St.blks s₄)
      L₁<s₄ = <-trans L₁<J J<s₃
      L₀<s₄ : L₀ < length (St.blks s₄)
      L₀<s₄ = <-trans L₀<L₁ L₁<s₄
      finZ′ : Fin s₄ (proj₂ a₅) F
      finZ′ = fin-fillˡ {σ′ = s₄} L₀ b₀
                (fin-grow {σ′ = s₄} (fin-fillˡ {σ′ = s₄} L₁ b₁ (fin-grow {σ′ = s₄} (fin-fillˡ {σ′ = s₄} J bJ fi (<⇒≤ L₀<s₄) J<s₃) g₉ ≤-refl) ≤-refl L₁<s₄)
                          (nzg J σ₆) ≤-refl)
                ≤-refl L₀<s₄

  ----------------------------------------------------------------------
  -- ★ (D725) a null-nil layer's read (`eout`, `eoutq`: one lowering): a join (`branchJ` on the
  -- node's word), the zero side the null layer's tags, the other the cons tag and the cell's words
  -- in the cell's order; the continuation at the join's names over the node's
  ----------------------------------------------------------------------

  outZ : ℕ → ℕ → St → VCode ℕ × St
  outZ w J σ₁ = seqI (Data.List.map (λ n → vtag n nullTag) (proj₁ (freshN w σ₁))) (jmp J (proj₁ (freshN w σ₁))) , proj₂ (freshN w σ₁)

  outNZ : ℕ → Bool → ℕ → ℕ → St → VCode ℕ × St
  outNZ w fr p J σ₁ =
    seqI (vtag (hd (proj₁ (freshN w σ₁))) consTag ∷ ldN p 0 (cellOrd (Data.List.drop 1 (proj₁ (freshN w σ₁))))
          ++ freeIf fr p (cellW lay-null w)) (jmp J (proj₁ (freshN w σ₁))) , proj₂ (freshN w σ₁)

  muOut-null : ∀ lay w fr p (kk : Nm → St → VCode ℕ × St) σ → lay ≡ lay-null
             → muOut lay w fr p kk σ ≡ branchJ p w (outZ w) (outNZ w fr p) kk σ
  muOut-null lay-null w fr p kk σ refl = refl

  -- (plan 0.159 tree T4) at a null-nil μ's free: the null test, its two blocks and the join (`branchJ`'s, `JoinAt`)
  callNNull : ∀ {Es A B S T} {c : Codeᴵ (Es ∣ B ∷ S) T} (nm : Nms (Es ∣ A ∷ S)) (κ : Key (bsig nothing A B)) j (ec : CIn c)
                (k : Mode T) σ
            → nullK κ ≡ true → Fin σ (proj₂ (callN nm κ j (λ nm′ σ′ → lowM nm′ c ec k σ′) σ nothing)) F
            → JoinAt (hd (topO nm)) (wsz B) (nullZ []) (λ J σ₁ → nullNZ (vcall (nameOf j) (topO nm)) J (freshN (wsz B) σ₁))
                     (λ rs σ′ → lowM (withTop nm rs) c ec k σ′) σ
  callNNull {B = B} {c = c} nm κ j ec k σ nk fi =
    joinAt (hd (topO nm)) (wsz B) (nullZ []) (λ J σ₁ → nullNZ (vcall (nameOf j) (topO nm)) J (freshN (wsz B) σ₁))
           (λ rs σ′ → lowM (withTop nm rs) c ec k σ′) σ
           (λ J σ₁ → grows-refl) (λ J σ₁ → grows-same refl (freshN-≤ (wsz B) σ₁))
           (λ rs σ₁ → lowM-g (withTop nm rs) c ec k σ₁)
           (subst (λ q → Fin σ (proj₂ q) F) (if-true (nullK κ) nk) fi)

  -- (plan 0.159 tree T4) at a null-nil μ's copy: the null test (a null copies to itself), its blocks and the join
  callJNull : ∀ {E Es A B S T} {c : Codeᴵ (E ∷ Es ∣ B ∷ S) T} (nm : Nms (E ∷ Es ∣ A ∷ S)) (κ : Key (bsig (just E) A B)) j (ec : CIn c)
                (k : Mode T) σ
            → nullK κ ≡ true → Fin σ (proj₂ (callJ nm κ j (λ nm′ σ′ → lowM nm′ c ec k σ′) σ nothing)) F
            → JoinAt (hd (topE nm)) (wsz B) (nullZ (topE nm)) (λ J σ₁ → nullNZ (vcall (nameOf j) (topE nm ++ topO nm)) J (freshN (wsz B) σ₁))
                     (λ rs σ′ → lowM (withTop nm rs) c ec k σ′) σ
  callJNull {B = B} {c = c} nm κ j ec k σ nk fi =
    joinAt (hd (topE nm)) (wsz B) (nullZ (topE nm)) (λ J σ₁ → nullNZ (vcall (nameOf j) (topE nm ++ topO nm)) J (freshN (wsz B) σ₁))
           (λ rs σ′ → lowM (withTop nm rs) c ec k σ′) σ
           (λ J σ₁ → grows-refl) (λ J σ₁ → grows-same refl (freshN-≤ (wsz B) σ₁))
           (λ rs σ₁ → lowM-g (withTop nm rs) c ec k σ₁)
           (subst (λ q → Fin σ (proj₂ q) F) (if-true (nullK κ) nk) fi)

  -- the join's lowering of what follows, over the layer's names then the node's
  outK : ∀ {F₁ Es S T} (nm : Nms (μt F₁ ∷ Es ∣ S)) (c : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) T) → CIn c → Mode T
       → Nm → St → VCode ℕ × St
  outK nm c ec k r = lowM ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c ec k

  outNull : ∀ {F₁ Es S T} (nm : Nms (μt F₁ ∷ Es ∣ S)) {c : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) T} (ec : CIn c)
              (k : Mode T) σ fr → muLay F₁ ≡ lay-null
          → Fin σ (proj₂ (muOut (muLay F₁) (wsz (LF∙ F₁ (μt F₁))) fr (hd (hdA (Nms.envN nm))) (outK nm c ec k) σ)) F
          → JoinAt (hd (hdA (Nms.envN nm))) (wsz (LF∙ F₁ (μt F₁))) (outZ (wsz (LF∙ F₁ (μt F₁))))
                   (outNZ (wsz (LF∙ F₁ (μt F₁))) fr (hd (hdA (Nms.envN nm)))) (outK nm c ec k) σ
  outNull {F₁} nm {c} ec k σ fr ln fi =
    joinAt p w (outZ w) (outNZ w fr p) (outK nm c ec k) σ
           (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ w σ₁))
           (λ r σ₁ → lowM-g ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c ec k σ₁)
           (subst (λ q → Fin σ (proj₂ q) F) (muOut-null (muLay F₁) w fr p (outK nm c ec k) σ ln) fi)
    where
      w = wsz (LF∙ F₁ (μt F₁))
      p = hd (hdA (Nms.envN nm))

-- (plan 0.159, ana Part B, G1) code whose first instruction is lowered as itself at every point of it
module Pk (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (injV)
  open Fu U ncty using (unfused)

  PlainK : ∀ {sh sh′ T} → Insᴵ sh sh′ → Codeᴵ sh′ T → Set
  PlainK i c = ∀ {F} (L : At.VLow U ncty F (i ⨾ c)) → At.PlainAt U ncty F L

  -- …a prim fused with nothing
  plain-uf : ∀ {Γ} {ds : Defs Γ} {Es A B S T} {g : LTm Γ A B} {c : Codeᴵ (Es ∣ B ∷ S) T}
           → finS (prim ds g) ≡ fin-o → unfused (injV (prim ds g) c) ≡ true → PlainK (prim ds g) c
  plain-uf ef uf {F} L = At.plainAt U ncty F L refl ef uf
