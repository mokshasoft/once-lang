-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.RelabBack — plan 0.159, the other tree walks, mirror M6: ★ A MOVE UNDONE. Two
-- moves of the children, `g` and `h`, `g` after `h` the field itself on every child field: `d` at `a`'s names moved by
-- `g`, then `a` at those names moved by `h`, is `a` (`back`). Slot by slot (a layer is its slots, `slots-inj`): child
-- slot `j` is the first's at `h j`, the walked node's at `g (h j) = j` (`RelabP.RP.rsP-kid` twice); a word slot `a`'s
-- (`rsP-wrd`). It recurses through every child of a layer (`backS`), so structurally.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List.Properties
import Data.Nat.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.RelabBack (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; coh)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mpair; mbase; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
import Once.LinCore.VCode.Arm.TreeWrite.RelabP

-- (rows of one length, each field of the first the second's: one row)
nth-ext : ∀ {X : Set} (xs ys : List X) → length xs ≡ length ys → (∀ j z → nth xs j ≡ just z → nth ys j ≡ just z) → xs ≡ ys
nth-ext []       []       _ _ = refl
nth-ext (x ∷ xs) (y ∷ ys) l f = cong₂ _∷_ (just-inj (sym (f 0 x refl))) (nth-ext xs ys (Data.Nat.Properties.suc-injective l) (λ j z e → f (suc j) z e))
  where
    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

-- (rows of one length first: each part one)
++-inj : ∀ {X : Set} (a a′ : List X) {b b′} → length a ≡ length a′ → a ++ b ≡ a′ ++ b′ → (a ≡ a′) × (b ≡ b′)
++-inj []      []        l e = refl , e
++-inj (x ∷ a) (x′ ∷ a′) l e =
  let (ea , eb) = ++-inj a a′ (Data.Nat.Properties.suc-injective l) (Data.List.Properties.∷-injectiveʳ e)
  in cong₂ _∷_ (Data.List.Properties.∷-injectiveˡ e) ea , eb

-- (a fact over every slot: at each)
all-nth : ∀ {X : Set} {P : X → Set} {xs : List X} {j z} → All P xs → nth xs j ≡ just z → P z
all-nth {xs = x ∷ xs} {zero}  (p ∷ ps) refl = p
all-nth {xs = x ∷ xs} {suc j} (p ∷ ps) e    = all-nth ps e

module RB {G : LF} (fG : Flat G) (g h : ℕ → ℕ) where
  module Gm = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG g (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (AgP; AgPL; Moves; Sits; agPL-at; agp-cut; agp-nil; agp-node; fillL; relabP; relabP-slots; rsP-kid; slots-wd)
  module Hm = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG h (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (AgP; Moves; Sits; agPL-of; agp-nil; agp-node; fillL; relabP; relabP-slots; rsP-kid; rsP-wrd; slot-kid)
  open SlotsOf {G} using (Slot; sb; sk; slots)

  T : LTy
  T = μt (Kone ⊕f G)

  -- ★ a layer is its slots
  slots-inj : ∀ {H} (fH : Flat H) (x y : MV (LF∙ H T)) → slots fH x ≡ slots fH y → x ≡ y
  slots-inj f-id x y refl = refl
  slots-inj f-one mone mone e = refl
  slots-inj f-b (mbase a) (mbase b) refl = refl
  slots-inj (f-pair fa fb) (mpair x y) (mpair x′ y′) e =
    let (ea , eb) = ++-inj (slots fa x) (slots fa x′) (trans (Gm.slots-wd fa x) (sym (Gm.slots-wd fa x′))) e
    in cong₂ mpair (slots-inj fa x x′ ea) (slots-inj fb y y′ eb)

  module Back (gh : ∀ {k} → k ∈ kidsOf G 0 → g (h k) ≡ k)
              (kin : ∀ p {n w} → nth (slots fG p) n ≡ just (sk w) → n ∈ kidsOf G 0)
              (mvg : ∀ p → Gm.Moves (slots fG p)) (mvh : ∀ p → Hm.Moves (slots fG p)) where

    Back : MV T → Set
    Back a = ∀ (b : MV T) → Gm.AgP a (er b) → Hm.relabP (Gm.relabP a (er b)) (er a) ≡ a

    SB : Slot → Set
    SB (sk c) = Back c
    SB (sb _) = ⊤

    private
      sits0 : ∀ (ss : List Slot) → Gm.Sits ss 0 ss
      sits0 ss = [] , [] , sym (Data.List.Properties.++-identityʳ ss) , refl

      sits0h : ∀ (ss : List Slot) → Hm.Sits ss 0 ss
      sits0h ss = [] , [] , sym (Data.List.Properties.++-identityʳ ss) , refl

      sk-inj : ∀ {a b : MV T} → just (sk a) ≡ just (sk b) → a ≡ b
      sk-inj refl = refl

    back  : ∀ a → Back a
    backS : ∀ {H} (fH : Flat H) (x : MV (LF∙ H T)) → All SB (slots fH x)

    -- ★ a node: its layer slot by slot
    node-eq : ∀ (p bl : MV (LF∙ G T)) → Gm.AgPL fG (slots fG p) 0 p (coh G T (er bl)) → All SB (slots fG p)
            → Hm.fillL fG (slots fG (Gm.fillL fG (slots fG p) 0 p (coh G T (er bl)))) 0 (Gm.fillL fG (slots fG p) 0 p (coh G T (er bl))) (coh G T (er p)) ≡ p
    node-eq p bl al BK = slots-inj fG _ p (nth-ext _ _ (trans (Gm.slots-wd fG _) (sym (Gm.slots-wd fG p))) E)
      where
        x′ = Gm.fillL fG (slots fG p) 0 p (coh G T (er bl))
        RSo = Hm.relabP-slots fG (slots fG x′) 0 x′ p (sits0h (slots fG x′)) (mvh x′)
        RSi = Gm.relabP-slots fG (slots fG p) 0 p bl (sits0 (slots fG p)) (mvg p)
        E : ∀ j z → nth (slots fG (Hm.fillL fG (slots fG x′) 0 x′ (coh G T (er p)))) j ≡ just z → nth (slots fG p) j ≡ just z
        E j (sk r) e =
          let (v , q , a1 , b1 , re) = Hm.rsP-kid RSo e
              (v₀ , q₁ , a2 , b2 , re2) = Gm.rsP-kid RSi a1
              jj = gh (kin p b1)
              vq : v₀ ≡ q
              vq = sk-inj (trans (sym (subst (λ n → nth (slots fG p) n ≡ just (sk v₀)) jj a2)) b1)
              (w′ , a3 , ag) = Gm.agPL-at fG (slots fG p) 0 p bl (sits0 (slots fG p)) (mvg p) al (h j) q₁ b2
              wq : w′ ≡ q
              wq = sk-inj (trans (sym (subst (λ n → nth (slots fG p) n ≡ just (sk w′)) jj a3)) b1)
              BQ : Back q
              BQ = all-nth BK b1
              rq : r ≡ q
              rq = trans re (trans (cong (λ u → Hm.relabP u (er q)) (trans re2 (cong (λ u → Gm.relabP u (er q₁)) vq)))
                                   (BQ q₁ (subst (λ u → Gm.AgP u (er q₁)) wq ag)))
          in subst (λ u → nth (slots fG p) j ≡ just (sk u)) (sym rq) b1
        E j (sb d) e = let (h0 , _ , nb) = Hm.rsP-wrd RSo e in nb

    back (mmu i (minl x)) b ag = refl
    back (mmu i (minr p)) (mmu j (minl _)) (Gm.agp-cut ())
    back (mmu i (minr p)) (mmu j (minr bl)) (Gm.agp-node al) = cong (λ z → mmu i (minr z)) (node-eq p bl al (backS fG p))

    backS f-id x = back x ∷ []
    backS f-one x = []
    backS f-b (mbase _) = tt ∷ []
    backS (f-pair fa fb) (mpair x y) = Data.List.Relation.Unary.All.Properties.++⁺ (backS fa x) (backS fb y)

    -- ★ the agreement flipped: `a`'s child `g q` agrees with `b`'s child `q`, so `b`'s child `h k` with `a`'s child `k`
    module Flip (hin : ∀ {k} → k ∈ kidsOf G 0 → h k ∈ kidsOf G 0) where
      Fl : MV T → Set
      Fl a = ∀ (b : MV T) → Gm.AgP a (er b) → Hm.AgP b (er a)

      FS′ : Slot → Set
      FS′ (sk c) = Fl c
      FS′ (sb _) = ⊤

      flip  : ∀ a → Fl a
      flipS : ∀ {H} (fH : Flat H) (x : MV (LF∙ H T)) → All FS′ (slots fH x)

      flip (mmu i (minl x)) (mmu j (minl y)) Gm.agp-nil = Hm.agp-nil
      flip (mmu i (minl x)) (mmu j (minr bl)) ()
      flip (mmu i (minr p)) (mmu j (minl y)) (Gm.agp-cut ())
      flip (mmu i (minr p)) (mmu j (minr bl)) (Gm.agp-node al) = Hm.agp-node (Hm.agPL-of fG (slots fG bl) 0 bl p H′)
        where
          FL = flipS fG p
          H′ : ∀ j q → nth (slots fG p) j ≡ just (sk q) → Σ (MV T) λ w′ → (nth (slots fG bl) (h j) ≡ just (sk w′)) × Hm.AgP w′ (er q)
          H′ j q e =
            let jk = kin p e
                (c , ec) = Hm.slot-kid fG (slots fG bl) 0 bl (sits0h (slots fG bl)) (hin jk)
                (w″ , e2 , ag) = Gm.agPL-at fG (slots fG p) 0 p bl (sits0 (slots fG p)) (mvg p) al (h j) c ec
                wq : w″ ≡ q
                wq = sk-inj (trans (sym (subst (λ n → nth (slots fG p) n ≡ just (sk w″)) (gh jk) e2)) e)
            in c , ec , all-nth FL e c (subst (λ u → Gm.AgP u (er c)) wq ag)

      flipS f-id x = flip x ∷ []
      flipS f-one x = []
      flipS f-b (mbase _) = tt ∷ []
      flipS (f-pair fa fb) (mpair x y) = Data.List.Relation.Unary.All.Properties.++⁺ (flipS fa x) (flipS fb y)
