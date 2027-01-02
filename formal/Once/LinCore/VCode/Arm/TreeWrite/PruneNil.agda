-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneNil — plan 0.159, the other tree walks, prune B P3d: ★ A CUT NODE'S ANSWER AT
-- THE WALKED NAMES. A prune's answer at a node it cuts is a nil (`PruneSplit.Cut`); at the walked tree's names
-- (`RelabP.RP`, its `cut`) it is the nil at the leftmost nil under the node (`nilId`: each layer's first child, down to a
-- nil; every node has a child, `hasK`). That nil is the walked tree's, so it is placed at 0 wherever the tree is related
-- (`nil-z`) and it is one of the tree's nils (`nil-in`): the answer, a nil there, relates at the walked placement and
-- its names are the walked tree's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here)
import Data.List.Membership.Propositional.Properties
open import Data.Maybe.Base using (Maybe; just; nothing; fromMaybe; _<∣>_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneNil (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; _⊗f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair; mone)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf; layIn)
import Once.LinCore.VCode.Arm.TreeWrite.MapRen

private
  ∨-l : ∀ {a b} → a ≡ true → a ∨ b ≡ true
  ∨-l refl = refl

  ∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r true  _ = refl
  ∨-r false e = e

  j≢n : ∀ {A : Set} {a : A} → just a ≡ nothing → ∀ {X : Set} → X
  j≢n ()

-- ★ a layer has a child field
hasK : ∀ {H} → Flat H → Bool
hasK f-id           = true
hasK f-one          = false
hasK f-b            = false
hasK (f-pair fa fb) = hasK fa ∨ hasK fb

-- (a layer whose child fields are some has one)
kids-hasK : ∀ {H} (fH : Flat H) k {j js} → kidsOf H k ≡ j ∷ js → hasK fH ≡ true
kids-hasK f-id k e = refl
kids-hasK f-one k ()
kids-hasK f-b k ()
kids-hasK {H₁ ⊗f H₂} (f-pair fa fb) k {j} {js} e = by (kidsOf H₁ k) refl
  where
    by : ∀ l → kidsOf H₁ k ≡ l → hasK fa ∨ hasK fb ≡ true
    by []       q = ∨-r (hasK fa) (kids-hasK fb (proj₂ (layIn H₁ k)) (trans (sym (cong (_++ kidsOf H₂ (proj₂ (layIn H₁ k))) q)) e))
    by (_ ∷ _)  q = ∨-l (kids-hasK fa k q)

module NL {G : LF} (fG : Flat G) where
  T : LTy
  T = μt (Kone ⊕f G)

  -- ★ the leftmost nil under a node: each layer's first child, down to a nil (else the node's own name: never, `hasK`)
  nilId : MV T → Id
  nilL  : ∀ {H} → Flat H → MV (LF∙ H T) → Maybe Id
  nilId (mmu i (minl _)) = i
  nilId (mmu i (minr p)) = fromMaybe i (nilL fG p)
  nilL f-id v                     = just (nilId v)
  nilL f-one v                    = nothing
  nilL f-b v                      = nothing
  nilL (f-pair fa fb) (mpair a b) = nilL fa a <∣> nilL fb b

  -- ★ a cut node's answer at the walked names: the nil there
  cutP : Id → MV (LF∙ G T) → MV T
  cutP i p = mmu (nilId (mmu i (minr p))) (minl mone)

  -- a layer with a child finds a nil
  nilL-just : ∀ {H} (fH : Flat H) (v : MV (LF∙ H T)) → hasK fH ≡ true → Σ Id λ j → nilL fH v ≡ just j
  nilL-just f-id v _ = nilId v , refl
  nilL-just f-one v ()
  nilL-just f-b v ()
  nilL-just (f-pair fa fb) (mpair a b) h = by (nilL fa a) refl
    where
      by : ∀ m → nilL fa a ≡ m → Σ Id λ j → (nilL fa a <∣> nilL fb b) ≡ just j
      by (just j) q = j , cong (_<∣> nilL fb b) q
      by nothing  q = by′ (hasK fa) refl
        where
          by′ : ∀ c → hasK fa ≡ c → Σ Id λ j → (nilL fa a <∣> nilL fb b) ≡ just j
          by′ true  c = j≢n (trans (sym (proj₂ (nilL-just fa a c))) q)
          by′ false c = let (j , e) = nilL-just fb b (subst (λ z → z ∨ hasK fb ≡ true) c h)
                        in j , trans (cong (_<∣> nilL fb b) q) e

  module At {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
            (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
            (P : List (VFun ℕ)) (hk : hasK fG ≡ true) where
    open VRelW {FS} U wordOf using (VV; Rd; θR; vnil; vcons; vmuC; vpair)
    open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (nids; nidsL)

    -- ★ the leftmost nil is one of the tree's nils
    nil-in  : ∀ (v : MV T) → nilId v ∈ nids v
    nilL-in : ∀ {H} (fH : Flat H) (v : MV (LF∙ H T)) j → nilL fH v ≡ just j → j ∈ nidsL fH v
    nil-in (mmu i (minl _)) = here refl
    nil-in (mmu i (minr p)) = let (j , e) = nilL-just fG p hk in subst (λ m → fromMaybe i m ∈ nidsL fG p) (sym e) (nilL-in fG p j e)
    nilL-in f-id v j refl = nil-in v
    nilL-in f-one v j ()
    nilL-in f-b v j ()
    nilL-in (f-pair fa fb) (mpair a b) j e = by (nilL fa a) refl
      where
        by : ∀ m → nilL fa a ≡ m → j ∈ nidsL fa a ++ nidsL fb b
        by (just j′) q = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (nilL-in fa a j (trans q (trans (sym (cong (_<∣> nilL fb b) q)) e)))
        by nothing   q = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (nidsL fa a) (nilL-in fb b j (trans (sym (cong (_<∣> nilL fb b) q)) e))

    -- ★ a tree's nils are placed at 0 wherever it is related
    nids-z  : ∀ {R : Rd} (v : MV T) {ws} → VV R v ws → ∀ {j} → j ∈ nids v → θR R j ≡ 0
    nidsL-z : ∀ {R : Rd} {H} (fH : Flat H) (v : MV (LF∙ H T)) {ws} → VV R v ws → ∀ {j} → j ∈ nidsL fH v → θR R j ≡ 0
    nids-z (mmu i (minl _)) (vnil q) (here refl) = q
    nids-z (mmu i (minl _)) (vmuC () _ _ _) m
    nids-z (mmu i (minr p)) (vcons vvp at lb) m = nidsL-z fG p vvp m
    nids-z (mmu i (minr p)) (vmuC () _ _ _) m
    nidsL-z f-id v vv m = nids-z v vv m
    nidsL-z (f-pair fa fb) (mpair a b) (vpair va vb) {j} m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (nidsL fa a) m)
      where
        by : j ∈ nidsL fa a ⊎ j ∈ nidsL fb b → _
        by (inj₁ ma) = nidsL-z fa a va ma
        by (inj₂ mb) = nidsL-z fb b vb mb

    -- so the leftmost nil
    nil-z : ∀ {R : Rd} (v : MV T) {ws} → VV R v ws → θR R (nilId v) ≡ 0
    nil-z v vv = nids-z v vv (nil-in v)
