-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapRen — plan 0.159, the other tree walks, map B15a: ★ THE ANSWER AT ITS OWN NAMES.
-- The owned map's loop relates the walked tree's names, at its words, with the cells (`Relab.RL.relab v (er w)`); the
-- answer `w` itself has names of its own. Where `v` and `w` have one shape (`Ag`: the shape relab reads) and a placement
-- θ′ puts each node of `w` where θ puts `v`'s node in order (`tids`) and each nil of `w` (`nids`) at 0, `w` is related
-- at θ′ with the same words (`vv-ren`). A tree's count is its nodes' and nils' (`cnt-tree`); one shape, as many nodes
-- (`ag-len`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
import Data.List.Relation.Binary.Permutation.Propositional
import Data.List.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.MapRen (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; Mu; inμ; FS; coh; One)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair; mbase; mone; wsz)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellW; lay-null)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ; occ-↭)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Arm.TreeWrite.Relab fmt ans bw using (module RL)
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ; module FL)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-inl; m-inr; m-in; m-var; m-hidden; m-op; m-condˡ; m-condʳ; m-app)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (isNil)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (true)

private
  occ-++ : ∀ i (xs ys : List Id) → occ i (xs ++ ys) ≡ occ i xs + occ i ys
  occ-++ i []       ys = refl
  occ-++ i (x ∷ xs) ys = trans (cong (δ x i +_) (occ-++ i xs ys)) (sym (Data.Nat.Properties.+-assoc (δ x i) (occ i xs) (occ i ys)))

  swap4 : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap4 a b c d =
    trans (Data.Nat.Properties.+-assoc a b (c + d))
      (trans (cong (a +_) (trans (sym (Data.Nat.Properties.+-assoc b c d)) (trans (cong (_+ d) (Data.Nat.Properties.+-comm b c)) (Data.Nat.Properties.+-assoc c b d))))
        (sym (Data.Nat.Properties.+-assoc a c (b + d))))

  ++-split : ∀ {X : Set} (xs ys : List X) {xs′ ys′ : List X} → length xs ≡ length ys → xs ++ xs′ ≡ ys ++ ys′ → (xs ≡ ys) × (xs′ ≡ ys′)
  ++-split []       []       _ e = refl , e
  ++-split (x ∷ xs) (y ∷ ys) l e =
    let (a , b) = ++-split xs ys (Data.Nat.Properties.suc-injective l) (Data.List.Properties.∷-injectiveʳ e)
    in cong₂ _∷_ (Data.List.Properties.∷-injectiveˡ e) a , b

-- ★ a nil's normal form stands for a nil
mt-isnil : ∀ {σ G z} {w : MV (μt (Kone ⊕f G))} → isNil z ≡ true → Mt σ z (μt (Kone ⊕f G)) w → Σ Id λ i → Σ (MV One) λ a → w ≡ mmu i (minl a)
mt-isnil q (m-in {i = i} (m-inl {x = a} m)) = i , a , refl
mt-isnil () (m-in (m-inr _))
mt-isnil () (m-var _)
mt-isnil () m-hidden
mt-isnil () (m-op _ _ _ _)
mt-isnil () (m-condˡ _ _)
mt-isnil () (m-condʳ _ _)
mt-isnil () (m-app _ _ _)

module MR {FSe : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FSe) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} (fG : Flat G) where
  open TC {FSe} U ncty wordOf ldConst fr P fG using (tids; tidsL)
  open VRelW {FSe} U wordOf using (VV; vnil; vcons; vmuC; vone; vpair; vbase; LiveB)
  open Rel {FSe} U wordOf using (At; cellPtr)

  T : LTy
  T = μt (Kone ⊕f G)

  -- ★ one shape: a nil at a nil, a node at a node, its children at its children
  data Ag : MV T → Mu (Kone ⊕f G) → Set
  data AgL : ∀ {H} → Flat H → MV (LF∙ H T) → FS H (Mu (Kone ⊕f G)) → Set

  data Ag where
    ag-nil  : ∀ {i a d} → Ag (mmu i (minl a)) (inμ (inj₁ d))
    ag-node : ∀ {i p d} → AgL fG p d → Ag (mmu i (minr p)) (inμ (inj₂ d))

  data AgL where
    al-id   : ∀ {v d} → Ag v d → AgL f-id v d
    al-one  : ∀ {v d} → AgL f-one v d
    al-b    : ∀ {b v d} → AgL (f-b {b}) v d
    al-pair : ∀ {H₁ H₂} {fa : Flat H₁} {fb : Flat H₂} {a b d₁ d₂} → AgL fa a d₁ → AgL fb b d₂ → AgL (f-pair fa fb) (mpair a b) (d₁ , d₂)

  open SlotsOf {G} using (sk; slots)

  -- (a layer's slots: as many at any of its values)
  slots-len : ∀ {H} (fH : Flat H) (y y′ : MV (LF∙ H T)) → length (slots fH y) ≡ length (slots fH y′)
  slots-len fH y y′ = trans (sym (FL.layIn-len fH 0 y)) (FL.layIn-len fH 0 y′)

  -- ★ one shape moves along a layer whose children are erased the same
  agL-tr : ∀ {H} (fH : Flat H) (z y y′ : MV (LF∙ H T)) → AgL fH z (coh H T (er y))
         → (∀ j q q′ → nth (slots fH y) j ≡ just (sk q) → nth (slots fH y′) j ≡ just (sk q′) → er q ≡ er q′)
         → AgL fH z (coh H T (er y′))
  agL-tr f-id z y y′ (al-id ag) h = al-id (subst (Ag z) (h 0 y y′ refl refl) ag)
  agL-tr f-one z y y′ al-one h = al-one
  agL-tr f-b z y y′ al-b h = al-b
  agL-tr (f-pair fa fb) (mpair a b) (mpair ya yb) (mpair ya′ yb′) (al-pair pa pb) h =
    al-pair (agL-tr fa a ya ya′ pa (λ j q q′ u u′ → h j q q′ (nth-++ˡ (slots fa ya) (slots fb yb) u) (nth-++ˡ (slots fa ya′) (slots fb yb′) u′)))
            (agL-tr fb b yb yb′ pb (λ j q q′ u u′ → h (length (slots fa ya) + j) q q′
               (trans (nth-++ʳ (slots fa ya) (slots fb yb) j) u)
               (trans (cong (λ l → nth (slots fa ya′ ++ slots fb yb′) (l + j)) (slots-len fa ya ya′)) (trans (nth-++ʳ (slots fa ya′) (slots fb yb′) j) u′))))

  -- the nils' ids
  mutual
    nids : MV T → List Id
    nids (mmu i (minl _)) = i ∷ []
    nids (mmu i (minr p)) = nidsL fG p

    nidsL : ∀ {H} → Flat H → MV (LF∙ H T) → List Id
    nidsL f-id v                     = nids v
    nidsL f-one v                    = []
    nidsL f-b v                      = []
    nidsL (f-pair fa fb) (mpair a b) = nidsL fa a ++ nidsL fb b

  -- ★ a tree's count: its nodes' and its nils'
  mutual
    cnt-tree : ∀ (w : MV T) i → cnt w i ≡ occ i (tids w) + occ i (nids w)
    cnt-tree (mmu j (minl mone)) i = refl
    cnt-tree (mmu j (minr p))    i =
      trans (cong (δ j i +_) (cnt-treeL fG p i)) (sym (Data.Nat.Properties.+-assoc (δ j i) (occ i (tidsL fG p)) (occ i (nidsL fG p))))

    cnt-treeL : ∀ {H} (fH : Flat H) (v : MV (LF∙ H T)) i → cnt v i ≡ occ i (tidsL fH v) + occ i (nidsL fH v)
    cnt-treeL f-id v i               = cnt-tree v i
    cnt-treeL f-one mone i           = refl
    cnt-treeL f-b (mbase h) i        = refl
    cnt-treeL (f-pair fa fb) (mpair a b) i =
      trans (cong₂ _+_ (cnt-treeL fa a i) (cnt-treeL fb b i))
        (trans (swap4 (occ i (tidsL fa a)) (occ i (nidsL fa a)) (occ i (tidsL fb b)) (occ i (nidsL fb b)))
          (sym (cong₂ _+_ (occ-++ i (tidsL fa a) (tidsL fb b)) (occ-++ i (nidsL fa a) (nidsL fb b)))))

  -- ★ one shape: as many nodes
  mutual
    ag-len : ∀ (v w : MV T) → Ag v (er w) → length (tids w) ≡ length (tids v)
    ag-len (mmu j (minl a)) (mmu i (minl b))  ag-nil       = refl
    ag-len (mmu j (minr p)) (mmu i (minr p′)) (ag-node al) = cong suc (ag-lenL fG p p′ al)

    ag-lenL : ∀ {H} (fH : Flat H) (p p′ : MV (LF∙ H T)) → AgL fH p (coh H T (er p′)) → length (tidsL fH p′) ≡ length (tidsL fH p)
    ag-lenL f-id p p′ (al-id ag) = ag-len p p′ ag
    ag-lenL f-one p p′ al-one    = refl
    ag-lenL f-b p p′ al-b        = refl
    ag-lenL (f-pair fa fb) (mpair a b) (mpair a′ b′) (al-pair x y) =
      trans (Data.List.Properties.length-++ (tidsL fa a′))
        (trans (cong₂ _+_ (ag-lenL fa a a′ x) (ag-lenL fb b b′ y)) (sym (Data.List.Properties.length-++ (tidsL fa a))))

  -- (a node's cell at a block)
  vcons-at : ∀ {θ′ hp al i b} {p : MV (LF∙ G T)} {wp} → θ′ i ≡ b → VV (θ′ , hp , al) p wp → At hp (0 , b) 0 (ordW wp)
           → LiveB al b (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))) → VV (θ′ , hp , al) (mmu i (minr p)) (cellPtr (0 , b) ∷ [])
  vcons-at refl vp at lb = vcons vp at lb

  -- ★★ the answer at its own names: where each node of `w` is placed as `v`'s node in order, each nil at 0
  mutual
    vv-ren : ∀ {θ θ′ hp al} (v w : MV T) → Ag v (er w) → map θ′ (tids w) ≡ map θ (tids v) → (∀ i → 1 ≤ occ i (nids w) → θ′ i ≡ 0)
           → ∀ {ws} → VV (θ , hp , al) (RL.relab fG v (er w)) ws → VV (θ′ , hp , al) w ws
    vv-ren (mmu j (minl mone)) (mmu i (minl mone)) ag-nil me nz (vnil _) =
      vnil (nz i (subst (λ k → 1 ≤ k + 0) (sym (δ-same i)) (s≤s z≤n)))
    vv-ren (mmu j (minl mone)) (mmu i (minl mone)) ag-nil me nz (vmuC () _ _ _)
    vv-ren (mmu j (minr p)) (mmu i (minr p′)) (ag-node al) me nz (vcons vp at lb) =
      vcons-at (Data.List.Properties.∷-injectiveˡ me)
        (vv-renL fG p p′ al (Data.List.Properties.∷-injectiveʳ me) nz vp) at lb
    vv-ren (mmu j (minr p)) (mmu i (minr p′)) (ag-node al) me nz (vmuC () _ _ _)

    vv-renL : ∀ {θ θ′ hp al H} (fH : Flat H) (p p′ : MV (LF∙ H T)) → AgL fH p (coh H T (er p′))
            → map θ′ (tidsL fH p′) ≡ map θ (tidsL fH p) → (∀ i → 1 ≤ occ i (nidsL fH p′) → θ′ i ≡ 0)
            → ∀ {ws} → VV (θ , hp , al) (RL.relabL fG fH p (coh H T (er p′))) ws → VV (θ′ , hp , al) p′ ws
    vv-renL f-id p p′ (al-id ag) me nz vv = vv-ren p p′ ag me nz vv
    vv-renL f-one mone mone al-one me nz vone = vone
    vv-renL f-b (mbase h) (mbase h′) al-b me nz vbase = vbase
    vv-renL {θ} {θ′} (f-pair fa fb) (mpair a b) (mpair a′ b′) (al-pair x y) me nz (vpair va vb) =
      vpair (vv-renL fa a a′ x (proj₁ SP) (λ i o → nz i (Data.Nat.Properties.≤-trans o (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n _ _)
                                                                                     (Data.Nat.Properties.≤-reflexive (sym (occ-++ i (nidsL fa a′) (nidsL fb b′))))))) va)
            (vv-renL fb b b′ y (proj₂ SP) (λ i o → nz i (Data.Nat.Properties.≤-trans o (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m _ _)
                                                                                     (Data.Nat.Properties.≤-reflexive (sym (occ-++ i (nidsL fa a′) (nidsL fb b′))))))) vb)
      where
        SP = ++-split (map θ′ (tidsL fa a′)) (map θ (tidsL fa a))
               (trans (Data.List.Properties.length-map θ′ (tidsL fa a′)) (trans (ag-lenL fa a a′ x) (sym (Data.List.Properties.length-map θ (tidsL fa a)))))
               (trans (sym (Data.List.Properties.map-++ θ′ (tidsL fa a′) (tidsL fb b′))) (trans me (Data.List.Properties.map-++ θ (tidsL fa a) (tidsL fb b))))

  -- ★ at any cut (a prune's: a cut node's answer a nil): the answer at the walked names agrees with the answer and is
  -- its own relabelling
  module Cut (src : ℕ → ℕ) (cut : Id → MV (LF∙ G T) → MV T) where
    open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG src cut using (relabP; fillL; AgP; AgPL; agp-nil; agp-node; agp-cut; apl-id; apl-one; apl-b; apl-pair; kidAt; er-nil)

    -- (a nil, at a nil)
    ag-nil′ : ∀ u {d} → (Σ Id λ j → Σ _ λ a → u ≡ mmu j (minl a)) → Ag u (inμ (inj₁ d))
    ag-nil′ u (j , a , refl) = ag-nil
    relab-nil′ : ∀ u {d} → (Σ Id λ j → Σ _ λ a → u ≡ mmu j (minl a)) → RL.relab fG u (inμ (inj₁ d)) ≡ u
    relab-nil′ u (j , a , refl) = refl

    ag-relabP : ∀ v d → AgP v d → Ag (relabP v d) d
    agL-fill  : ∀ {H} (fH : Flat H) ss k x d → AgPL fH ss k x d → AgL fH (fillL fH ss k x d) d
    ag-relabP (mmu i (minl a)) (inμ (inj₁ d)) agp-nil = ag-nil
    ag-relabP (mmu i (minr p)) (inμ (inj₂ d)) (agp-node al) = ag-node (agL-fill fG (slots fG p) 0 p d al)
    ag-relabP (mmu i (minr p)) (inμ (inj₁ d)) (agp-cut q) = ag-nil′ (cut i p) (er-nil (cut i p) q)
    agL-fill f-id ss k v d (apl-id ag) = al-id (ag-relabP (kidAt ss (src k) v) d ag)
    agL-fill f-one ss k v d apl-one = al-one
    agL-fill f-b ss k (mbase h) d apl-b = al-b
    agL-fill (f-pair fa fb) ss k (mpair a b) (d₁ , d₂) (apl-pair x y) = al-pair (agL-fill fa ss k a d₁ x) (agL-fill fb ss _ b d₂ y)

    relab-relabP : ∀ v d → AgP v d → RL.relab fG (relabP v d) d ≡ relabP v d
    relabL-fill  : ∀ {H} (fH : Flat H) ss k x d → AgPL fH ss k x d → RL.relabL fG fH (fillL fH ss k x d) d ≡ fillL fH ss k x d
    relab-relabP (mmu i (minl a)) (inμ (inj₁ d)) agp-nil = refl
    relab-relabP (mmu i (minr p)) (inμ (inj₂ d)) (agp-node al) = cong (λ q → mmu i (minr q)) (relabL-fill fG (slots fG p) 0 p d al)
    relab-relabP (mmu i (minr p)) (inμ (inj₁ d)) (agp-cut q) = relab-nil′ (cut i p) (er-nil (cut i p) q)
    relabL-fill f-id ss k v d (apl-id ag) = relab-relabP (kidAt ss (src k) v) d ag
    relabL-fill f-one ss k v d apl-one = refl
    relabL-fill f-b ss k (mbase h) d apl-b = refl
    relabL-fill (f-pair fa fb) ss k (mpair a b) (d₁ , d₂) (apl-pair x y) = cong₂ mpair (relabL-fill fa ss k a d₁ x) (relabL-fill fb ss _ b d₂ y)

  -- ★ the children moved (`RelabP`): the answer at the walked tree's names has the answer's shape and is its own relabelling
  module P (src : ℕ → ℕ) where
    open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG src (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (relabP; fillL; AgP; AgPL; agp-nil; agp-node; apl-id; apl-one; apl-b; apl-pair; kidAt; Moves; module Ids)
    open Once.LinCore.VCode.Arm.TreeWrite.RelabP fmt ans bw using (layF)

    -- (the map's: a node kept)
    ag-relabP : ∀ v d → AgP v d → Ag (relabP v d) d
    ag-relabP = Cut.ag-relabP src (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw)
    relab-relabP : ∀ v d → AgP v d → RL.relab fG (relabP v d) d ≡ relabP v d
    relab-relabP = Cut.relab-relabP src (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw)

    -- (a layer's node ids and nil ids: its children's in field order)
    tidsL-layF : ∀ {H} (fH : Flat H) x → tidsL fH x ≡ layF tids fH x
    tidsL-layF f-id x = refl
    tidsL-layF f-one x = refl
    tidsL-layF f-b x = refl
    tidsL-layF (f-pair fa fb) (mpair a b) = cong₂ _++_ (tidsL-layF fa a) (tidsL-layF fb b)

    nidsL-layF : ∀ {H} (fH : Flat H) x → nidsL fH x ≡ layF nids fH x
    nidsL-layF f-id x = refl
    nidsL-layF f-one x = refl
    nidsL-layF f-b x = refl
    nidsL-layF (f-pair fa fb) (mpair a b) = cong₂ _++_ (nidsL-layF fa a) (nidsL-layF fb b)

    -- ★★ where `src` permutes the kid fields (moving a child onto a child): the answer at the walked names has the walked
    -- tree's nodes and nils, reordered, so each name as often
    module Perm (mv : ∀ p → Moves (slots fG p)) (permK : map src (kidsOf G 0) ↭ kidsOf G 0) where
      module IT = Ids tids (λ i xs → i ∷ xs) (λ i p → cong (i ∷_) (tidsL-layF fG p)) (λ i q → Data.List.Relation.Binary.Permutation.Propositional.prep i q) mv permK
      module IN = Ids nids (λ i xs → xs) (λ i p → nidsL-layF fG p) (λ i q → q) mv permK

      tids-relabP : ∀ v d → tids (relabP v d) ↭ tids v
      tids-relabP = IT.Perm.F-relabP (λ _ _ → Data.List.Relation.Binary.Permutation.Propositional.↭-refl)

      nids-relabP : ∀ v d → nids (relabP v d) ↭ nids v
      nids-relabP = IN.Perm.F-relabP (λ _ _ → Data.List.Relation.Binary.Permutation.Propositional.↭-refl)

      cnt-relabP : ∀ v d j → cnt (relabP v d) j ≡ cnt v j
      cnt-relabP v d j = trans (cnt-tree (relabP v d) j) (trans (cong₂ _+_ (occ-↭ j (tids-relabP v d)) (occ-↭ j (nids-relabP v d))) (sym (cnt-tree v j)))
