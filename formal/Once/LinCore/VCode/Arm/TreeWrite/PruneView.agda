-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneView — plan 0.159, the other tree walks, lent prune L6: ★ THE LENT PRUNE'S
-- VIEW. The lent copy walks a tree whose ids are apart (the meaning finds a child by its value), at the answer's names
-- (the copies are the answer's cells). The lent map's view (`ViewB`) takes every id from the answer, every node kept;
-- the prune's cut subtrees are not in the answer. So the view `coP w v k`: where the answer `w` has a node, its id,
-- the children in place (`Fit`: the answer's nils at the walked tree's nils or cut nodes, child by child); where it
-- has a nil at a walked node (a cut), the walked subtree at fresh ids `(K , k …)` (`frT`), its leftmost nil the
-- answer's (`setNil`, `PruneNil.NL.nilId`). Its ids each once (`co-le1`): the answer's by U1, the fresh ones counted
-- apart (`Fr`), past every id of the answer (`K`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; _∨_)
open import Data.Maybe.Base using (Maybe; just; nothing; _<∣>_)
import Data.Maybe.Base
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List using (List; []; _∷_; _++_; map)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
import Data.List.Relation.Unary.All
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
import Data.Empty
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Arm.TreeWrite.PruneView (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF; LF∙; μt; Kone; _⊕f_; _⊗f_; inμ; coh)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair; mbase; _≟ᵢ_; δd)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-≢; δ-same; er)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOrder fmt ans bw using (rng-++)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (occ-++; in-occ; ρOf; ρ-map2; module RN; module RT)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.TreeWrite.Relab fmt ans bw using (module RL)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneNil fmt ans bw using (hasK; module NL)
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
open import Once.LinCore.VCode.Arm.TreeWrite.RelabP fmt ans bw using (module RP)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)

private
  swap3 : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap3 = solve-∀

  swap4 : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap4 = solve-∀

  assoc3 : ∀ a b c → (a + b) + c ≡ a + (b + c)
  assoc3 = solve-∀

  -- (one occurrence: that id)
  δ-1 : ∀ x y → 1 ≤ δ x y → x ≡ y
  δ-1 x y = by (x ≟ᵢ y)
    where
      by : (d : Dec (x ≡ y)) → 1 ≤ δd d → x ≡ y
      by (yes e) _ = e
      by (no _) ()

-- ★ ids each at most once: apart
occ-uniq : ∀ (is : List Id) → (∀ i → occ i is ≤ 1) → Unique is
occ-uniq []       le = []
occ-uniq (j ∷ js) le = Data.List.Relation.Unary.All.tabulate (λ {y} m → two y m) ∷ occ-uniq js (λ i → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (occ i js) (δ j i)) (le i))
  where
    two : ∀ y → y ∈ js → ¬ j ≡ y
    two y m refl = Data.Nat.Properties.<-irrefl refl
                     (Data.Nat.Properties.≤-trans (s≤s (in-occ js m)) (subst (λ z → z + occ j js ≤ 1) (δ-same j) (le j)))

-- ★ past every first part of a list of ids (the view's fresh ids' `K`)
mx : List Id → ℕ
mx []       = 0
mx (x ∷ xs) = proj₁ x Data.Nat.⊔ mx xs

mx-in : ∀ x xs → 1 ≤ occ x xs → proj₁ x < suc (mx xs)
mx-in x []       ()
mx-in x (y ∷ xs) o = by (δ y x) refl
  where
    by : ∀ d → δ y x ≡ d → proj₁ x < suc (mx (y ∷ xs))
    by zero    e = s≤s (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-pred (mx-in x xs (subst (λ z → 1 ≤ z + occ x xs) e o))) (Data.Nat.Properties.m≤n⊔m (proj₁ y) (mx xs)))
    by (suc d) e = s≤s (subst (_≤ mx (y ∷ xs)) (cong proj₁ (δ-1 y x (subst (1 ≤_) (sym e) (s≤s z≤n)))) (Data.Nat.Properties.m≤m⊔n (proj₁ y) (mx xs)))

module PV {G : LF} (fG : Flat G) (K : ℕ) where
  T : LTy
  T = μt (Kone ⊕f G)

  -- ★ the answer fits the walked tree: a nil at a nil or at a cut node, a node at a node, child by child in place
  data Fit : MV T → MV T → Set
  data FitL : ∀ {H} → Flat H → MV (LF∙ H T) → MV (LF∙ H T) → Set
  data Fit where
    ft-nil  : ∀ {i j a b} → Fit (mmu i (minl a)) (mmu j (minl b))
    ft-cut  : ∀ {i j a q} → Fit (mmu i (minl a)) (mmu j (minr q))
    ft-node : ∀ {i j p q} → FitL fG p q → Fit (mmu i (minr p)) (mmu j (minr q))
  data FitL where
    fl-id   : ∀ {a b} → Fit a b → FitL f-id a b
    fl-one  : ∀ {a b} → FitL f-one a b
    fl-b    : ∀ {c a b} → FitL (f-b {c}) a b
    fl-pair : ∀ {H₁ H₂} {fa : Flat H₁} {fb : Flat H₂} {a b a′ b′} → FitL fa a a′ → FitL fb b b′ → FitL (f-pair fa fb) (mpair a b) (mpair a′ b′)

  -- (a tree's ids counted: its nodes and its nils)
  mutual
    szN : MV T → ℕ
    szN (mmu i (minl a)) = 1
    szN (mmu i (minr p)) = suc (szNL fG p)

    szNL : ∀ {H} → Flat H → MV (LF∙ H T) → ℕ
    szNL f-id v                     = szN v
    szNL f-one v                    = 0
    szNL f-b v                      = 0
    szNL (f-pair fa fb) (mpair a b) = szNL fa a + szNL fb b

  -- ★ the fresh ids from `k` on, `s` of them
  Fr : ℕ → ℕ → List Id
  Fr k s = map (λ m → (K , m)) (rng k s)

  -- ★ a subtree at fresh ids, counted from `k`, a node before its children
  mutual
    frT : ℕ → MV T → MV T
    frT k (mmu i (minl a)) = mmu (K , k) (minl a)
    frT k (mmu i (minr p)) = mmu (K , k) (minr (frL fG (suc k) p))

    frL : ∀ {H} → Flat H → ℕ → MV (LF∙ H T) → MV (LF∙ H T)
    frL f-id k v                     = frT k v
    frL f-one k v                    = v
    frL f-b k v                      = v
    frL (f-pair fa fb) k (mpair a b) = mpair (frL fa k a) (frL fb (k + szNL fa a) b)

  -- ★ a subtree's leftmost nil at `j` (`PruneNil.NL.nilId`'s: each layer's first child)
  mutual
    setNil : Id → MV T → MV T
    setNil j (mmu i (minl a)) = mmu j (minl a)
    setNil j (mmu i (minr p)) = mmu i (minr (setL fG j p))

    setL : ∀ {H} → Flat H → Id → MV (LF∙ H T) → MV (LF∙ H T)
    setL f-id j v                     = setNil j v
    setL f-one j v                    = v
    setL f-b j v                      = v
    setL (f-pair fa fb) j (mpair a b) = setP (hasK fa) fa fb j a b

    setP : ∀ {H₁ H₂} → Bool → (fa : Flat H₁) (fb : Flat H₂) → Id → MV (LF∙ H₁ T) → MV (LF∙ H₂ T) → MV (LF∙ (H₁ ⊗f H₂) T)
    setP true  fa fb j a b = mpair (setL fa j a) b
    setP false fa fb j a b = mpair a (setL fb j b)

  -- ★★ the view: the answer's ids where it has nodes and nils, a cut subtree fresh but its leftmost nil the answer's
  mutual
    coP : MV T → MV T → ℕ → MV T
    coP (mmu i (minl a)) (mmu j (minl b)) k = mmu i (minl a)
    coP (mmu i (minl a)) (mmu j (minr q)) k = setNil i (frT k (mmu j (minr q)))
    coP (mmu i (minr p)) (mmu j (minl b)) k = mmu j (minl b)
    coP (mmu i (minr p)) (mmu j (minr q)) k = mmu i (minr (coL fG p q (suc k)))

    coL : ∀ {H} → Flat H → MV (LF∙ H T) → MV (LF∙ H T) → ℕ → MV (LF∙ H T)
    coL f-id a b k                               = coP a b k
    coL f-one a b k                              = b
    coL f-b a b k                                = b
    coL (f-pair fa fb) (mpair a b) (mpair a′ b′) k = mpair (coL fa a a′ k) (coL fb b b′ (k + szNL fa a′))

  ----------------------------------------------------------------------
  -- ★ the counts
  ----------------------------------------------------------------------

  Fr-++ : ∀ k a b x → occ x (Fr k (a + b)) ≡ occ x (Fr k a) + occ x (Fr (k + a) b)
  Fr-++ k a b x =
    trans (cong (λ l → occ x (map (λ m → (K , m)) l)) (rng-++ k a b))
      (trans (cong (occ x) (Data.List.Properties.map-++ (λ m → (K , m)) (rng k a) (rng (k + a) b)))
             (occ-++ x (Fr k a) (Fr (k + a) b)))

  -- a fresh subtree's ids: the run's
  mutual
    fr-cnt : ∀ k (u : MV T) x → cnt (frT k u) x ≡ occ x (Fr k (szN u))
    fr-cnt k (mmu i (minl mone)) x = refl
    fr-cnt k (mmu i (minr p))    x = cong (δ (K , k) x +_) (frL-cnt fG (suc k) p x)

    frL-cnt : ∀ {H} (fH : Flat H) k (u : MV (LF∙ H T)) x → cnt (frL fH k u) x ≡ occ x (Fr k (szNL fH u))
    frL-cnt f-id k u x                     = fr-cnt k u x
    frL-cnt f-one k mone x                 = refl
    frL-cnt f-b k (mbase h) x              = refl
    frL-cnt (f-pair fa fb) k (mpair a b) x =
      trans (cong₂ _+_ (frL-cnt fa k a x) (frL-cnt fb (k + szNL fa a) b x)) (sym (Fr-++ k (szNL fa a) (szNL fb b) x))

  -- the leftmost nil moved: one id more at most
  mutual
    set-cnt : ∀ j (u : MV T) x → cnt (setNil j u) x ≤ δ j x + cnt u x
    set-cnt j (mmu i (minl mone)) x = Data.Nat.Properties.+-monoʳ-≤ (δ j x) z≤n
    set-cnt j (mmu i (minr p))    x =
      Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ (δ i x) (setL-cnt fG j p x)) (Data.Nat.Properties.≤-reflexive (swap3 (δ i x) (δ j x) (cnt p x)))

    setL-cnt : ∀ {H} (fH : Flat H) j (u : MV (LF∙ H T)) x → cnt (setL fH j u) x ≤ δ j x + cnt u x
    setL-cnt f-id j u x                     = set-cnt j u x
    setL-cnt f-one j u x                    = Data.Nat.Properties.m≤n+m (cnt u x) (δ j x)
    setL-cnt f-b j u x                      = Data.Nat.Properties.m≤n+m (cnt u x) (δ j x)
    setL-cnt (f-pair fa fb) j (mpair a b) x = setP-cnt (hasK fa) fa fb j a b x

    setP-cnt : ∀ {H₁ H₂} c (fa : Flat H₁) (fb : Flat H₂) j a b x → cnt (setP c fa fb j a b) x ≤ δ j x + (cnt a x + cnt b x)
    setP-cnt true fa fb j a b x =
      Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoˡ-≤ (cnt b x) (setL-cnt fa j a x)) (Data.Nat.Properties.≤-reflexive (assoc3 (δ j x) (cnt a x) (cnt b x)))
    setP-cnt false fa fb j a b x =
      Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ (cnt a x) (setL-cnt fb j b x)) (Data.Nat.Properties.≤-reflexive (swap3 (cnt a x) (δ j x) (cnt b x)))

  -- ★ the view's ids: the answer's and the fresh run's
  mutual
    co-cnt : ∀ (w v : MV T) k → Fit w v → ∀ x → cnt (coP w v k) x ≤ cnt w x + occ x (Fr k (szN v))
    co-cnt (mmu i (minl a)) (mmu j (minl b)) k ft-nil x = Data.Nat.Properties.m≤m+n _ (occ x (Fr k 1))
    co-cnt (mmu i (minl mone)) (mmu j (minr q)) k ft-cut x =
      Data.Nat.Properties.≤-trans (set-cnt i (frT k (mmu j (minr q))) x)
        (Data.Nat.Properties.≤-reflexive (trans (cong (δ i x +_) (fr-cnt k (mmu j (minr q)) x))
                                               (cong (_+ occ x (Fr k (szN (mmu j (minr q))))) (sym (Data.Nat.Properties.+-identityʳ (δ i x))))))
    co-cnt (mmu i (minr p)) (mmu j (minr q)) k (ft-node fl) x =
      Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ (δ i x) (coL-cnt fG p q (suc k) fl x))
        (Data.Nat.Properties.≤-trans
          (Data.Nat.Properties.≤-reflexive (sym (assoc3 (δ i x) (cnt p x) (occ x (Fr (suc k) (szNL fG q))))))
          (Data.Nat.Properties.+-monoʳ-≤ (δ i x + cnt p x) (Data.Nat.Properties.m≤n+m (occ x (Fr (suc k) (szNL fG q))) (δ (K , k) x))))

    coL-cnt : ∀ {H} (fH : Flat H) (a b : MV (LF∙ H T)) k → FitL fH a b → ∀ x → cnt (coL fH a b k) x ≤ cnt a x + occ x (Fr k (szNL fH b))
    coL-cnt f-id a b k (fl-id ft) x = co-cnt a b k ft x
    coL-cnt f-one a mone k fl-one x = z≤n
    coL-cnt f-b a (mbase h) k fl-b x = z≤n
    coL-cnt (f-pair fa fb) (mpair a b) (mpair a′ b′) k (fl-pair la lb) x =
      Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-mono-≤ (coL-cnt fa a a′ k la x) (coL-cnt fb b b′ (k + szNL fa a′) lb x))
        (Data.Nat.Properties.≤-reflexive
          (trans (swap4 (cnt a x) (occ x (Fr k (szNL fa a′))) (cnt b x) (occ x (Fr (k + szNL fa a′) (szNL fb b′))))
                 (cong (cnt a x + cnt b x +_) (sym (Fr-++ k (szNL fa a′) (szNL fb b′) x)))))

  -- the fresh run: each id once, and every one's first part `K`
  private
    fr-below : ∀ k s a m → m < k → occ (a , m) (Fr k s) ≡ 0
    fr-below k zero a m lt = refl
    fr-below k (suc s) a m lt =
      cong₂ _+_ (δ-≢ (λ e → Data.Nat.Properties.<-irrefl (sym (cong proj₂ e)) lt))
                (fr-below (suc k) s a m (Data.Nat.Properties.≤-trans lt (Data.Nat.Properties.n≤1+n k)))

  fr-le1 : ∀ k s x → occ x (Fr k s) ≤ 1
  fr-le1 k zero x = z≤n
  fr-le1 k (suc s) (a , m) = by ((K , k) ≟ᵢ (a , m))
    where
      by : (d : Dec ((K , k) ≡ (a , m))) → δd d + occ (a , m) (Fr (suc k) s) ≤ 1
      by (yes e) = subst (λ z → 1 + z ≤ 1) (sym (fr-below (suc k) s a m (subst (_< suc k) (cong proj₂ e) (Data.Nat.Properties.n<1+n k)))) (s≤s z≤n)
      by (no _)  = fr-le1 (suc k) s (a , m)

  fr-fst : ∀ k s x → 1 ≤ occ x (Fr k s) → proj₁ x ≡ K
  fr-fst k zero x ()
  fr-fst k (suc s) x o = by (δ (K , k) x) refl
    where
      by : ∀ d → δ (K , k) x ≡ d → proj₁ x ≡ K
      by zero    e = fr-fst (suc k) s x (subst (λ z → 1 ≤ z + occ x (Fr (suc k) s)) e o)
      by (suc d) e = sym (cong proj₁ (δ-1 (K , k) x (subst (1 ≤_) (sym e) (s≤s z≤n))))

  -- ★★ the view's ids each once, where the answer's are and lie below `K`
  co-le1 : ∀ (w v : MV T) k → Fit w v → (∀ x → cnt w x ≤ 1) → (∀ x → 1 ≤ cnt w x → proj₁ x < K) → ∀ x → cnt (coP w v k) x ≤ 1
  co-le1 w v k ft u1 lt x = by (cnt w x) refl (occ x (Fr k (szN v))) refl
    where
      bound = co-cnt w v k ft x
      by : ∀ c → cnt w x ≡ c → ∀ o → occ x (Fr k (szN v)) ≡ o → cnt (coP w v k) x ≤ 1
      by c e zero eo = Data.Nat.Properties.≤-trans bound
                         (subst (λ z → z ≤ 1) (sym (trans (cong₂ _+_ refl eo) (Data.Nat.Properties.+-identityʳ (cnt w x)))) (u1 x))
      by zero e (suc o) eo = Data.Nat.Properties.≤-trans bound (subst (_≤ 1) (cong₂ _+_ (sym e) refl) (fr-le1 k (szN v) x))
      by (suc c) e (suc o) eo =
        Data.Empty.⊥-elim (Data.Nat.Properties.<-irrefl (fr-fst k (szN v) x (subst (1 ≤_) (sym eo) (s≤s z≤n)))
                                                         (lt x (subst (1 ≤_) (sym e) (s≤s z≤n))))

  ----------------------------------------------------------------------
  -- ★ the view erases to the walked tree, and names itself
  ----------------------------------------------------------------------

  mutual
    set-er : ∀ j (u : MV T) → er (setNil j u) ≡ er u
    set-er j (mmu i (minl a)) = refl
    set-er j (mmu i (minr p)) = cong (λ z → inμ (inj₂ (coh G T z))) (setL-er fG j p)

    setL-er : ∀ {H} (fH : Flat H) j (u : MV (LF∙ H T)) → er (setL fH j u) ≡ er u
    setL-er f-id j u                     = set-er j u
    setL-er f-one j u                    = refl
    setL-er f-b j u                      = refl
    setL-er (f-pair fa fb) j (mpair a b) = setP-er (hasK fa) fa fb j a b

    setP-er : ∀ {H₁ H₂} c (fa : Flat H₁) (fb : Flat H₂) j a b → er (setP c fa fb j a b) ≡ er (mpair a b)
    setP-er true  fa fb j a b = cong (λ z → (z , er b)) (setL-er fa j a)
    setP-er false fa fb j a b = cong (λ z → (er a , z)) (setL-er fb j b)

  mutual
    fr-er : ∀ k (u : MV T) → er (frT k u) ≡ er u
    fr-er k (mmu i (minl a)) = refl
    fr-er k (mmu i (minr p)) = cong (λ z → inμ (inj₂ (coh G T z))) (frL-er fG (suc k) p)

    frL-er : ∀ {H} (fH : Flat H) k (u : MV (LF∙ H T)) → er (frL fH k u) ≡ er u
    frL-er f-id k u                     = fr-er k u
    frL-er f-one k u                    = refl
    frL-er f-b k u                      = refl
    frL-er (f-pair fa fb) k (mpair a b) = cong₂ _,_ (frL-er fa k a) (frL-er fb (k + szNL fa a) b)

  mutual
    co-er : ∀ (w v : MV T) k → er (coP w v k) ≡ er v
    co-er (mmu i (minl mone)) (mmu j (minl mone)) k = refl
    co-er (mmu i (minl mone)) (mmu j (minr q)) k = trans (set-er i (frT k (mmu j (minr q)))) (fr-er k (mmu j (minr q)))
    co-er (mmu i (minr p)) (mmu j (minl b)) k = refl
    co-er (mmu i (minr p)) (mmu j (minr q)) k = cong (λ z → inμ (inj₂ (coh G T z))) (coL-er fG p q (suc k))

    coL-er : ∀ {H} (fH : Flat H) (a b : MV (LF∙ H T)) k → er (coL fH a b k) ≡ er b
    coL-er f-id a b k                                 = co-er a b k
    coL-er f-one a b k                                = refl
    coL-er f-b a b k                                  = refl
    coL-er (f-pair fa fb) (mpair a b) (mpair a′ b′) k = cong₂ _,_ (coL-er fa a a′ k) (coL-er fb b b′ (k + szNL fa a′))

  -- ★ a tree relabelled at its own words: itself
  mutual
    relab-er : ∀ (u : MV T) → RL.relab fG u (er u) ≡ u
    relab-er (mmu i (minl a)) = refl
    relab-er (mmu i (minr p)) = cong (λ z → mmu i (minr z)) (relabL-er fG p)

    relabL-er : ∀ {H} (fH : Flat H) (u : MV (LF∙ H T)) → RL.relabL fG fH u (coh H T (er u)) ≡ u
    relabL-er f-id u                     = relab-er u
    relabL-er f-one u                    = refl
    relabL-er f-b (mbase h)              = refl
    relabL-er (f-pair fa fb) (mpair a b) = cong₂ mpair (relabL-er fa a) (relabL-er fb b)

  -- ★ the leftmost nil moved: there
  module NilAt (hk : hasK fG ≡ true) where
    open NL fG using (nilId; nilL)

    nilL-no : ∀ {H} (fH : Flat H) (u : MV (LF∙ H T)) → hasK fH ≡ false → nilL fH u ≡ nothing
    nilL-no f-one u e = refl
    nilL-no f-b u e = refl
    nilL-no (f-pair fa fb) (mpair a b) e = by (hasK fa) refl
      where
        by : ∀ c → hasK fa ≡ c → (nilL fa a <∣> nilL fb b) ≡ nothing
        by false c = trans (cong (_<∣> nilL fb b) (nilL-no fa a c)) (nilL-no fb b (subst (λ z → z ∨ hasK fb ≡ false) c e))
        by true c = by′ (subst (λ z → z ∨ hasK fb ≡ false) c e)
          where
            by′ : true ≡ false → (nilL fa a <∣> nilL fb b) ≡ nothing
            by′ ()

    mutual
      nil-set : ∀ j (u : MV T) → nilId (setNil j u) ≡ j
      nil-set j (mmu i (minl a)) = refl
      nil-set j (mmu i (minr p)) = cong (Data.Maybe.Base.fromMaybe i) (nilL-set fG j p hk)

      nilL-set : ∀ {H} (fH : Flat H) j (u : MV (LF∙ H T)) → hasK fH ≡ true → nilL fH (setL fH j u) ≡ just j
      nilL-set f-id j u h = cong just (nil-set j u)
      nilL-set (f-pair fa fb) j (mpair a b) h = by (hasK fa) refl
        where
          by : ∀ c → hasK fa ≡ c → nilL (f-pair fa fb) (setP c fa fb j a b) ≡ just j
          by true c  = cong (_<∣> nilL fb b) (nilL-set fa j a c)
          by false c = trans (cong (_<∣> nilL fb (setL fb j b)) (nilL-no fa a c)) (nilL-set fb j b (subst (λ z → z ∨ hasK fb ≡ true) c h))

  -- ★ a tree agrees with its own words
  module AgS {FSe : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
             (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FSe) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
             (P : List (VFun ℕ)) where
    open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FSe} U ncty wordOf ldConst fr P fG using (Ag; AgL; ag-nil; ag-node; al-id; al-one; al-b; al-pair; nids; cnt-tree; ag-len)
    open TC {FSe} U ncty wordOf ldConst fr P fG using (tids)
    open RT {FSe} U ncty wordOf ldConst fr P fG using (ren-relab; ag-nlen)
    open RN fG using (ren)

    mutual
      ag-er : ∀ (u : MV T) → Ag u (er u)
      ag-er (mmu i (minl a)) = ag-nil
      ag-er (mmu i (minr p)) = ag-node (agL-er fG p)

      agL-er : ∀ {H} (fH : Flat H) (u : MV (LF∙ H T)) → AgL fH u (coh H T (er u))
      agL-er f-id u                     = al-id (ag-er u)
      agL-er f-one u                    = al-one
      agL-er f-b u                      = al-b
      agL-er (f-pair fa fb) (mpair a b) = al-pair (agL-er fa a) (agL-er fb b)

    -- ★★ the view renamed back: the walked tree (`ρOf` from the view's ids to the walked tree's)
    module Ren (w v : MV T) (ft : Fit w v) (u1 : ∀ x → cnt w x ≤ 1) (lt : ∀ x → 1 ≤ cnt w x → proj₁ x < K) where
      v° : MV T
      v° = coP w v 0

      ρ : Id → Id
      ρ = ρOf (tids v° ++ nids v°) (tids v ++ nids v)

      AGv : Ag v° (er v)
      AGv = subst (Ag v°) (co-er w v 0) (ag-er v°)

      ren-view : ren ρ v° ≡ v
      ren-view =
        let o = λ i → subst (_≤ 1) (trans (cnt-tree v° i) (sym (occ-++ i (tids v°) (nids v°)))) (co-le1 w v 0 ft u1 lt i)
            (mt , mn) = ρ-map2 (tids v°) (nids v°) (tids v) (nids v) o (sym (ag-len v° v AGv)) (sym (ag-nlen v° v AGv))
        in trans (cong (ren ρ) (sym (trans (cong (RL.relab fG v°) (sym (co-er w v 0))) (relab-er v°)))) (ren-relab ρ v v° AGv mt mn)

  ----------------------------------------------------------------------
  -- ★★ the answer at the view's names: the answer (the children in place: `src` the identity on child fields)
  ----------------------------------------------------------------------
  module Back (src : ℕ → ℕ) (hk : hasK fG ≡ true)
              (kin : ∀ p {n w} → nth (SlotsOf.slots {G} fG p) n ≡ just (SlotsOf.sk {G} w) → n ∈ kidsOf G 0)
              (sid : ∀ {k} → k ∈ kidsOf G 0 → src k ≡ k) where
    open NL fG using (cutP)
    open NilAt hk using (nil-set)
    open RP fG src cutP using (AgP; AgPL; agp-nil; agp-node; agp-cut; apl-id; apl-one; apl-b; apl-pair; relabP; fillL; slotKid; Sits; at-k; sits-l; sits-r)
    open SlotsOf {G} using (sk; slots)

    -- (the root's fields: at 0, a child's field its own)
    sits0 : ∀ (p : MV (LF∙ G T)) → Sits (slots fG p) 0 (slots fG p)
    sits0 p = [] , [] , sym (Data.List.Properties.++-identityʳ (slots fG p)) , refl

    -- ★ the walked tree agreeing with the answer's shape: the answer fits it
    fit-of  : ∀ (v w : MV T) → AgP v (er w) → Fit w v
    fitL-of : ∀ {H} (fH : Flat H) ss k (x y : MV (LF∙ H T)) → Sits ss k (slots fH x)
            → (∀ {n u} → nth ss n ≡ just (sk u) → src n ≡ n) → AgPL fH ss k x (coh H T (er y)) → FitL fH y x
    fit-of (mmu j (minl b)) (mmu i (minl a)) agp-nil      = ft-nil
    fit-of (mmu j (minr q)) (mmu i (minl a)) (agp-cut e)  = ft-cut
    fit-of (mmu j (minr q)) (mmu i (minr p)) (agp-node al) = ft-node (fitL-of fG (slots fG q) 0 q p (sits0 q) (λ e → sid (kin q e)) al)
    fitL-of f-id ss k x y st ks (apl-id ag) =
      fl-id (fit-of x y (subst (λ z → AgP z (er y)) (trans (cong (λ n → slotKid x (nth ss n)) (ks (at-k st))) (cong (slotKid x) (at-k st))) ag))
    fitL-of f-one ss k x y st ks apl-one = fl-one
    fitL-of f-b ss k x y st ks apl-b = fl-b
    fitL-of (f-pair fa fb) ss k (mpair a b) (mpair a′ b′) st ks (apl-pair la lb) =
      fl-pair (fitL-of fa ss k a a′ (sits-l fa fb a b st) ks la) (fitL-of fb ss (k + _) b b′ (sits-r fa fb a b st) ks lb)

    -- ★★ BACK: the view relabelled at the answer's words is the answer
    back  : ∀ (w v : MV T) k → Fit w v → relabP (coP w v k) (er w) ≡ w
    backL : ∀ {H} (fH : Flat H) ss k′ (a b : MV (LF∙ H T)) k → Sits ss k′ (slots fH (coL fH a b k))
          → (∀ {n u} → nth ss n ≡ just (sk u) → src n ≡ n) → FitL fH a b → fillL fH ss k′ (coL fH a b k) (coh H T (er a)) ≡ a
    back (mmu i (minl a)) (mmu j (minl b)) k ft-nil = refl
    back (mmu i (minl mone)) (mmu j (minr q)) k ft-cut = cong (λ z → mmu z (minl mone)) (nil-set i (frT k (mmu j (minr q))))
    back (mmu i (minr p)) (mmu j (minr q)) k (ft-node fl) =
      cong (λ z → mmu i (minr z)) (backL fG (slots fG (coL fG p q (suc k))) 0 p q (suc k) (sits0 (coL fG p q (suc k))) (λ e → sid (kin (coL fG p q (suc k)) e)) fl)
    backL f-id ss k′ a b k st ks (fl-id ft) =
      trans (cong (λ z → relabP z (er a)) (trans (cong (λ n → slotKid (coP a b k) (nth ss n)) (ks (at-k st))) (cong (slotKid (coP a b k)) (at-k st))))
            (back a b k ft)
    backL f-one ss k′ mone mone k st ks fl-one = refl
    backL f-b ss k′ (mbase h) (mbase h′) k st ks fl-b = refl
    backL (f-pair fa fb) ss k′ (mpair a b) (mpair a′ b′) k st ks (fl-pair la lb) =
      cong₂ mpair (backL fa ss k′ a a′ k (sits-l fa fb _ _ st) ks la) (backL fb ss (k′ + _) b b′ (k + szNL fa a′) (sits-r fa fb _ _ st) ks lb)
