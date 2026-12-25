-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.RenTree — plan 0.159, the other tree walks, map B43: ★ A TREE AT OTHER NAMES. A
-- lent tree's ids may repeat (a view is only seen, never counted once), so the lent copy walks the tree at its answer's
-- names: `relab w (er v)`, the view `v`'s words at the answer `w`'s ids, each id once. `ren ρ` renames a tree's ids
-- keeping its shape; related at θ, a tree renamed is related at θ ∘ ρ (`vv-renρ`); the names `ρOf is js` take the list
-- `is` to `js` (`ρ-map`, over ids held once; two placements `Walk.Assign.assign`, one a component); renaming the answer's
-- names back gives the view (`ren-relab`, one shape: `MapRen.MR.Ag`, either way round `ag-sym`, as many nils `ag-nlen`);
-- the answer's words at its own names are the answer (`relab-back`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length)
import Data.List.Properties
import Data.Sum.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Nullary using (Dec; yes; no)

module Once.LinCore.VCode.Arm.TreeWrite.RenTree (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; coh)
import Once.LinCore.Core.Syntax
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair; mbase; mone; _≟ᵢ_; δd)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; δ-same)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ; assign; assign-map; assign-off)
open import Once.LinCore.VCode.Arm.TreeWrite.Relab fmt ans bw using (module RL)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRen fmt ans bw using (module MR)

private
  ++-split : ∀ {X : Set} (xs ys : List X) {xs′ ys′ : List X} → length xs ≡ length ys → xs ++ xs′ ≡ ys ++ ys′ → (xs ≡ ys) × (xs′ ≡ ys′)
  ++-split []       []       _ e = refl , e
  ++-split (x ∷ xs) (y ∷ ys) l e =
    let (a , b) = ++-split xs ys (Data.Nat.Properties.suc-injective l) (Data.List.Properties.∷-injectiveʳ e)
    in cong₂ _∷_ (Data.List.Properties.∷-injectiveˡ e) a , b

  -- (a list split where its parts are as long, under a map)
  map-split : ∀ {X Y : Set} (f : X → Y) (a b : List X) (c d : List Y) → length a ≡ length c → map f (a ++ b) ≡ c ++ d
            → (map f a ≡ c) × (map f b ≡ d)
  map-split f a b c d l e =
    ++-split (map f a) c (trans (Data.List.Properties.length-map f a) l) (trans (sym (Data.List.Properties.map-++ f a b)) e)

  -- (a map into pairs, each component's)
  pair-map : ∀ (f g : Id → ℕ) (is js : List Id) → map f is ≡ map proj₁ js → map g is ≡ map proj₂ js → map (λ i → f i , g i) is ≡ js
  pair-map f g []       []       _ _ = refl
  pair-map f g (i ∷ is) (j ∷ js) a b =
    cong₂ _∷_ (cong₂ _,_ (Data.List.Properties.∷-injectiveˡ a) (Data.List.Properties.∷-injectiveˡ b))
              (pair-map f g is js (Data.List.Properties.∷-injectiveʳ a) (Data.List.Properties.∷-injectiveʳ b))

-- ★ the names taking `is` to `js`, every other id its own
ρOf : List Id → List Id → Id → Id
ρOf is js i = assign is (map proj₁ js) proj₁ i , assign is (map proj₂ js) proj₂ i

ρ-map : ∀ is js → (∀ i → occ i is ≤ 1) → length is ≡ length js → map (ρOf is js) is ≡ js
ρ-map is js o l =
  pair-map (assign is (map proj₁ js) proj₁) (assign is (map proj₂ js) proj₂) is js
    (assign-map is (map proj₁ js) proj₁ o (trans l (sym (Data.List.Properties.length-map proj₁ js))))
    (assign-map is (map proj₂ js) proj₂ o (trans l (sym (Data.List.Properties.length-map proj₂ js))))

ρ-off : ∀ is js i → occ i is ≡ 0 → ρOf is js i ≡ i
ρ-off is js i o = cong₂ _,_ (assign-off is (map proj₁ js) proj₁ i o) (assign-off is (map proj₂ js) proj₂ i o)

-- ★ at two lists' halves: each half to its own
ρ-map2 : ∀ a b c d → (∀ i → occ i (a ++ b) ≤ 1) → length a ≡ length c → length b ≡ length d
       → (map (ρOf (a ++ b) (c ++ d)) a ≡ c) × (map (ρOf (a ++ b) (c ++ d)) b ≡ d)
ρ-map2 a b c d o la lb =
  ++-split (map ρ a) c (trans (Data.List.Properties.length-map ρ a) la)
    (trans (sym (Data.List.Properties.map-++ ρ a b))
           (ρ-map (a ++ b) (c ++ d) o (trans (Data.List.Properties.length-++ a) (trans (cong₂ _+_ la lb) (sym (Data.List.Properties.length-++ c))))))
  where
    ρ = ρOf (a ++ b) (c ++ d)

-- (an id's occurrences in two lists)
occ-++ : ∀ i (xs ys : List Id) → occ i (xs ++ ys) ≡ occ i xs + occ i ys
occ-++ i []       ys = refl
occ-++ i (x ∷ xs) ys = trans (cong (δd (x ≟ᵢ i) +_) (occ-++ i xs ys)) (sym (Data.Nat.Properties.+-assoc (δd (x ≟ᵢ i)) (occ i xs) (occ i ys)))

-- (an id that occurs: one of the list's, so what holds of each holds of it)
occ-all : ∀ {Q : Id → Set} (xs : List Id) → All Q xs → ∀ i → 1 ≤ occ i xs → Q i
occ-all (j ∷ js) (qj ∷ qs) i o = by (j ≟ᵢ i) o
  where
    by : (dc : Dec (j ≡ i)) → 1 ≤ δd dc + occ i js → _
    by (yes refl) _  = qj
    by (no _)     o′ = occ-all js qs i o′

-- (a member occurs)
in-occ : ∀ (xs : List Id) {i} → i ∈ xs → 1 ≤ occ i xs
in-occ (j ∷ js) (here refl) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym (δ-same j))) (Data.Nat.Properties.m≤m+n (δd (j ≟ᵢ j)) (occ j js))
in-occ (j ∷ js) {i} (there m) = Data.Nat.Properties.≤-trans (in-occ js m) (Data.Nat.Properties.m≤n+m (occ i js) (δd (j ≟ᵢ i)))

-- ★ a tree at other names: its shape and words kept
module RN {G : LF} (fG : Flat G) where
  T : LTy
  T = μt (Kone ⊕f G)

  mutual
    ren : (Id → Id) → MV T → MV T
    ren ρ (mmu i (minl a)) = mmu (ρ i) (minl a)
    ren ρ (mmu i (minr p)) = mmu (ρ i) (minr (renL ρ fG p))

    renL : (Id → Id) → ∀ {H} → Flat H → MV (LF∙ H T) → MV (LF∙ H T)
    renL ρ f-id v                     = ren ρ v
    renL ρ f-one v                    = v
    renL ρ f-b v                      = v
    renL ρ (f-pair fa fb) (mpair a b) = mpair (renL ρ fa a) (renL ρ fb b)

  -- (the identity renaming)
  mutual
    ren-id : ∀ (u : MV T) → ren (λ i → i) u ≡ u
    ren-id (mmu i (minl a)) = refl
    ren-id (mmu i (minr p)) = cong (λ q → mmu i (minr q)) (renL-id fG p)

    renL-id : ∀ {H} (fH : Flat H) (p : MV (LF∙ H T)) → renL (λ i → i) fH p ≡ p
    renL-id f-id v                     = ren-id v
    renL-id f-one v                    = refl
    renL-id f-b v                      = refl
    renL-id (f-pair fa fb) (mpair a b) = cong₂ mpair (renL-id fa a) (renL-id fb b)


module RT {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} (fG : Flat G) where
  open TC {FS} U ncty wordOf ldConst fr P fG using (tids; tidsL)
  open MR {FS} U ncty wordOf ldConst fr P fG using (Ag; AgL; ag-nil; ag-node; al-id; al-one; al-b; al-pair; nids; nidsL; ag-lenL)
  open VRelW {FS} U wordOf using (VV; vone; vpair; vbase; vmuC; vnil; vcons)

  open RN fG using (T; ren; renL)

  -- ★ a tree renamed, related at θ: the tree, related at θ ∘ ρ
  mutual
    vv-renρ : ∀ {θ hp al} (ρ : Id → Id) (u : MV T) {ws} → VV (θ , hp , al) (ren ρ u) ws → VV ((λ i → θ (ρ i)) , hp , al) u ws
    vv-renρ ρ (mmu j (minl mone)) (vnil q)         = vnil q
    vv-renρ ρ (mmu j (minl mone)) (vmuC () _ _ _)
    vv-renρ ρ (mmu j (minr p))    (vcons vp at lb) = vcons (vv-renρL ρ fG p vp) at lb
    vv-renρ ρ (mmu j (minr p))    (vmuC () _ _ _)

    vv-renρL : ∀ {θ hp al} (ρ : Id → Id) {H} (fH : Flat H) (p : MV (LF∙ H T)) {ws} → VV (θ , hp , al) (renL ρ fH p) ws
             → VV ((λ i → θ (ρ i)) , hp , al) p ws
    vv-renρL ρ f-id p vv                          = vv-renρ ρ p vv
    vv-renρL ρ f-one mone vone                    = vone
    vv-renρL ρ f-b (mbase h) vbase                = vbase
    vv-renρL ρ (f-pair fa fb) (mpair a b) (vpair va vb) = vpair (vv-renρL ρ fa a va) (vv-renρL ρ fb b vb)

  -- ★ one shape, either way round
  mutual
    ag-sym : ∀ (v w : MV T) → Ag v (er w) → Ag w (er v)
    ag-sym (mmu i (minl a)) (mmu j (minl b))  ag-nil       = ag-nil
    ag-sym (mmu i (minr p)) (mmu j (minr p′)) (ag-node al) = ag-node (ag-symL fG p p′ al)

    ag-symL : ∀ {H} (fH : Flat H) (p p′ : MV (LF∙ H T)) → AgL fH p (coh H T (er p′)) → AgL fH p′ (coh H T (er p))
    ag-symL f-id p p′ (al-id ag) = al-id (ag-sym p p′ ag)
    ag-symL f-one p p′ al-one    = al-one
    ag-symL f-b p p′ al-b        = al-b
    ag-symL (f-pair fa fb) (mpair a b) (mpair a′ b′) (al-pair x y) = al-pair (ag-symL fa a a′ x) (ag-symL fb b b′ y)

  -- ★ one shape: as many nils
  mutual
    ag-nlen : ∀ (v w : MV T) → Ag v (er w) → length (nids w) ≡ length (nids v)
    ag-nlen (mmu j (minl a)) (mmu i (minl b))  ag-nil       = refl
    ag-nlen (mmu j (minr p)) (mmu i (minr p′)) (ag-node al) = ag-nlenL fG p p′ al

    ag-nlenL : ∀ {H} (fH : Flat H) (p p′ : MV (LF∙ H T)) → AgL fH p (coh H T (er p′)) → length (nidsL fH p′) ≡ length (nidsL fH p)
    ag-nlenL f-id p p′ (al-id ag) = ag-nlen p p′ ag
    ag-nlenL f-one p p′ al-one    = refl
    ag-nlenL f-b p p′ al-b        = refl
    ag-nlenL (f-pair fa fb) (mpair a b) (mpair a′ b′) (al-pair x y) =
      trans (Data.List.Properties.length-++ (nidsL fa a′))
        (trans (cong₂ _+_ (ag-nlenL fa a a′ x) (ag-nlenL fb b b′ y)) (sym (Data.List.Properties.length-++ (nidsL fa a))))

  -- ★ the answer's names taken back to the view's: the view
  mutual
    ren-relab : ∀ (ρ : Id → Id) (v w : MV T) → Ag w (er v) → map ρ (tids w) ≡ tids v → map ρ (nids w) ≡ nids v
              → ren ρ (RL.relab fG w (er v)) ≡ v
    ren-relab ρ (mmu j (minl mone)) (mmu i (minl mone)) ag-nil mt mn = cong (λ k → mmu k (minl mone)) (Data.List.Properties.∷-injectiveˡ mn)
    ren-relab ρ (mmu j (minr pv)) (mmu i (minr pw)) (ag-node al) mt mn =
      cong₂ (λ k q → mmu k (minr q)) (Data.List.Properties.∷-injectiveˡ mt)
            (ren-relabL ρ fG pv pw al (Data.List.Properties.∷-injectiveʳ mt) mn)

    ren-relabL : ∀ (ρ : Id → Id) {H} (fH : Flat H) (pv pw : MV (LF∙ H T)) → AgL fH pw (coh H T (er pv))
               → map ρ (tidsL fH pw) ≡ tidsL fH pv → map ρ (nidsL fH pw) ≡ nidsL fH pv
               → renL ρ fH (RL.relabL fG fH pw (coh H T (er pv))) ≡ pv
    ren-relabL ρ f-id pv pw (al-id ag) mt mn = ren-relab ρ pv pw ag mt mn
    ren-relabL ρ f-one mone mone al-one mt mn = refl
    ren-relabL ρ f-b (mbase h) (mbase h′) al-b mt mn = refl
    ren-relabL ρ (f-pair fa fb) (mpair a b) (mpair a′ b′) (al-pair x y) mt mn =
      cong₂ mpair (ren-relabL ρ fa a a′ x (proj₁ ST) (proj₁ SN)) (ren-relabL ρ fb b b′ y (proj₂ ST) (proj₂ SN))
      where
        ST = map-split ρ (tidsL fa a′) (tidsL fb b′) (tidsL fa a) (tidsL fb b) (sym (ag-lenL fa a′ a x)) mt
        SN = map-split ρ (nidsL fa a′) (nidsL fb b′) (nidsL fa a) (nidsL fb b) (sym (ag-nlenL fa a′ a x)) mn

  -- ★ a tree's own words at its names, whatever words it was given: the tree
  mutual
    relab-back : ∀ (w : MV T) d → RL.relab fG (RL.relab fG w d) (er w) ≡ w
    relab-back (mmu i (minl mone)) d = refl
    relab-back (mmu i (minr p)) (Once.LinCore.Core.Syntax.inμ (Data.Sum.Base.inj₁ _)) = cong (λ q → mmu i (minr q)) (relabL-self fG p)
    relab-back (mmu i (minr p)) (Once.LinCore.Core.Syntax.inμ (Data.Sum.Base.inj₂ d)) = cong (λ q → mmu i (minr q)) (relabL-back fG p d)

    relabL-back : ∀ {H} (fH : Flat H) (p : MV (LF∙ H T)) d → RL.relabL fG fH (RL.relabL fG fH p d) (coh H T (er p)) ≡ p
    relabL-back f-id p d = relab-back p d
    relabL-back f-one mone d = refl
    relabL-back f-b (mbase h) d = refl
    relabL-back (f-pair fa fb) (mpair a b) (x , y) = cong₂ mpair (relabL-back fa a x) (relabL-back fb b y)

    relab-self : ∀ (w : MV T) → RL.relab fG w (er w) ≡ w
    relab-self (mmu i (minl mone)) = refl
    relab-self (mmu i (minr p))    = cong (λ q → mmu i (minr q)) (relabL-self fG p)

    relabL-self : ∀ {H} (fH : Flat H) (p : MV (LF∙ H T)) → RL.relabL fG fH p (coh H T (er p)) ≡ p
    relabL-self f-id p = relab-self p
    relabL-self f-one mone = refl
    relabL-self f-b (mbase h) = refl
    relabL-self (f-pair fa fb) (mpair a b) = cong₂ mpair (relabL-self fa a) (relabL-self fb b)
