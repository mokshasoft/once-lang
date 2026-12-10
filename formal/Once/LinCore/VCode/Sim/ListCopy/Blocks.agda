-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.ListCopy.Blocks (was `VCopyAt`, T4b) — plan 0.159 R2b (D740): ★ A LIST'S COPY AT A
-- NULL-NIL LAYOUT, ITS BLOCKS (`VCode.Compile.Lower.copyL lay-null`). The point's code
-- branches on the list's word (null: `Lnull`, else `Lfirst`); the six
-- blocks `Lnull`, `Lfirst`, `L` (the loop's head over `f pv s`), `Lstep`,
-- `Lend` and `X` (what follows, over the copy's one name `x`) are found in
-- the function's final blocks, as `VCode.Lowering.PointLowering.loopAt`'s two (the fills chained
-- under the continuation's growth). The names are fresh past the point's
-- counter and distinct where the loop reads them back.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-refl; <-trans; <-≤-trans; <⇒≤; n≤1+n; <⇒≢; m≤n+m)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Sim.ListCopy.Blocks
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Syntax fmt using (vblock; VCode; brt; jmp; _⨾_; valloc; vtag; vst)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (res-<)

------------------------------------------------------------------------
-- fresh names: a prefix and the rest of a run of them
------------------------------------------------------------------------

fv-ge : ∀ n c → All (c ≤_) (proj₁ (freshV n c))
fv-ge zero    c = []
fv-ge (suc n) c = ≤-refl ∷ Data.List.Relation.Unary.All.map (λ p → ≤-trans (n≤1+n c) p) (fv-ge n (suc c))

fv-len : ∀ n c → length (proj₁ (freshV n c)) ≡ n
fv-len zero    c = refl
fv-len (suc n) c = cong suc (fv-len n (suc c))

fv-end : ∀ n c → proj₂ (freshV n c) ≡ n + c
fv-end zero    c = refl
fv-end (suc n) c = trans (fv-end n (suc c)) (Data.Nat.Properties.+-suc n c)

fv-take : ∀ k j c → take k (proj₁ (freshV (k + j) c)) ≡ proj₁ (freshV k c)
fv-take zero    j c = refl
fv-take (suc k) j c = cong (c ∷_) (fv-take k j (suc c))

fv-drop : ∀ k j c → drop k (proj₁ (freshV (k + j) c)) ≡ proj₁ (freshV j (k + c))
fv-drop zero    j c = refl
fv-drop (suc k) j c = trans (fv-drop k j (suc c)) (cong (λ z → proj₁ (freshV j z)) (Data.Nat.Properties.+-suc k c))

fv-all : ∀ k c → take k (proj₁ (freshV k c)) ≡ proj₁ (freshV k c)
fv-all zero    c = refl
fv-all (suc k) c = cong (c ∷_) (fv-all k (suc c))

-- two offsets from the same base differ
off-ne : ∀ c a b → a < b → ¬ (a + c ≡ b + c)
off-ne c a b lt e = <⇒≢ lt (Data.Nat.Properties.+-cancelʳ-≡ c a b e)

-- a name below every one of a run is none of them
below-all : ∀ {a d} (ys : List ℕ) → a < d → All (d ≤_) ys → All (λ y → ¬ a ≡ y) ys
below-all []       lt []       = []
below-all (y ∷ ys) lt (p ∷ ps) = (λ e → <⇒≢ (<-≤-trans lt p) e) ∷ below-all ys lt ps

module CA (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (F : St) where
  open Lowering U ncty using (copyL; seqI; nth)
  open G U ncty using (KGN)

  -- a copy's payload width (the cell's words: the layer's, past its tag)
  wG : ℕ → ℕ
  wG w = w ∸ 1

  ----------------------------------------------------------------------
  -- ★ the copy's code at a point: the branch, the six blocks, the names
  ----------------------------------------------------------------------

  record CopyAt (e w : ℕ) (kk : Nm → St → VCode ℕ × St) (σ : St) : Set where
    field
      r₀ c f pv s f′ pv′ s′ c′ f″ x : ℕ
      xs ys : Nm
      lN lF lL lS lE lX : ℕ
      σX : St
      at : proj₁ (copyL lay-null e w kk σ) ≡ brt e lN [] lF []
      bN : bAt (St.blks F) lN ≡ just (vblock [] (vtag r₀ nullTag ⨾ jmp lX (r₀ ∷ [])))
      bF : bAt (St.blks F) lF ≡ just (vblock [] (seqI (ldN e 0 xs ++ valloc c (cellW lay-null w) ∷ stN c 0 xs)
                                                      (jmp lL (c ∷ c ∷ nth xs cellLink ∷ []))))
      bL : bAt (St.blks F) lL ≡ just (vblock (f ∷ pv ∷ s ∷ []) (brt s lE (f ∷ []) lS (f ∷ pv ∷ s ∷ [])))
      bS : bAt (St.blks F) lS ≡ just (vblock (f′ ∷ pv′ ∷ s′ ∷ [])
             (seqI (ldN s′ 0 ys ++ valloc c′ (cellW lay-null w) ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ [])
                   (jmp lL (f′ ∷ c′ ∷ nth ys cellLink ∷ []))))
      bE : bAt (St.blks F) lE ≡ just (vblock (f″ ∷ []) (jmp lX (f″ ∷ [])))
      bX : bAt (St.blks F) lX ≡ just (vblock (x ∷ []) (proj₁ (kk (x ∷ []) σX)))
      finX : Fin σX (proj₂ (kk (x ∷ []) σX)) F
      -- the names: fresh past the point's counter; the copy's own below what follows
      ge  : All (St.fresh σ ≤_) (r₀ ∷ c ∷ f ∷ pv ∷ s ∷ f′ ∷ pv′ ∷ s′ ∷ c′ ∷ f″ ∷ x ∷ [])
      geX : All (St.fresh σ ≤_) xs
      geY : All (St.fresh σ ≤_) ys
      xlt : x < St.fresh σX
      frX : St.fresh σ ≤ St.fresh σX
      lenX : length xs ≡ wG w
      lenY : length ys ≡ wG w
      xsF : xs ≡ proj₁ (freshV (wG w) (11 + St.fresh σ))
      ysF : ys ≡ proj₁ (freshV (wG w) (wG w + (11 + St.fresh σ)))
      -- distinct where read back: the first cell's name off the payload's; the head's parameters;
      -- the step's parameters and cell off the payload's and each other
      cxs : All (λ y → ¬ c ≡ y) xs
      d-fpv : ¬ f ≡ pv
      d-fs  : ¬ f ≡ s
      d-pvs : ¬ pv ≡ s
      s′ys  : All (λ y → ¬ s′ ≡ y) ys
      c′ys  : All (λ y → ¬ c′ ≡ y) ys
      pv′ys : All (λ y → ¬ pv′ ≡ y) ys
      f′ys  : All (λ y → ¬ f′ ≡ y) ys
      d-f′pv′ : ¬ f′ ≡ pv′
      d-f′s′  : ¬ f′ ≡ s′
      d-pv′s′ : ¬ pv′ ≡ s′
      d-c′pv′ : ¬ c′ ≡ pv′
      d-c′f′  : ¬ c′ ≡ f′

  copyAt : ∀ e w (kk : Nm → St → VCode ℕ × St) σ → KGN kk → Fin σ (proj₂ (copyL lay-null e w kk σ)) F → CopyAt e w kk σ
  copyAt e w kk σ kg fi = record
    { r₀ = r₀′ ; c = c₁ ; f = f₁ ; pv = pv₁ ; s = s₁′ ; f′ = f₂ ; pv′ = pv₂ ; s′ = s₂′ ; c′ = c₂ ; f″ = f₃ ; x = x₁
    ; xs = xs₁ ; ys = ys₁
    ; lN = lN ; lF = lF ; lL = lL ; lS = lS ; lE = lE ; lX = lX ; σX = σ₆
    ; at = refl
    ; bN = trans (gx lN (<-trans lN<lF (<-trans lF<lL (<-trans lL<lS (<-trans lS<lE lE<lX)))) ≤-refl)
             (trans (bAt-setAt-≢ (St.blks σ₅) lE bE′ lN (<⇒≢ (<-trans lN<lF (<-trans lF<lL (<-trans lL<lS lS<lE)))))
             (trans (bAt-setAt-≢ (St.blks σ₄) lS bS′ lN (<⇒≢ (<-trans lN<lF (<-trans lF<lL lL<lS))))
             (trans (bAt-setAt-≢ (St.blks σ₃) lL bL′ lN (<⇒≢ (<-trans lN<lF lF<lL)))
             (trans (bAt-setAt-≢ (St.blks σ₂) lF bF′ lN (<⇒≢ lN<lF))
                    (bAt-setAt-≡ (St.blks s₆) lN bN′ lN<s₆)))))
    ; bF = trans (gx lF (<-trans lF<lL (<-trans lL<lS (<-trans lS<lE lE<lX))) (<⇒≤ lN<lF))
             (trans (bAt-setAt-≢ (St.blks σ₅) lE bE′ lF (<⇒≢ (<-trans lF<lL (<-trans lL<lS lS<lE))))
             (trans (bAt-setAt-≢ (St.blks σ₄) lS bS′ lF (<⇒≢ (<-trans lF<lL lL<lS)))
             (trans (bAt-setAt-≢ (St.blks σ₃) lL bL′ lF (<⇒≢ lF<lL))
                    (bAt-setAt-≡ (St.blks σ₂) lF bF′ (subst (lF <_) (sym (len-fill lN bN′ s₆)) lF<s₆)))))
    ; bL = trans (gx lL (<-trans lL<lS (<-trans lS<lE lE<lX)) (<⇒≤ (<-trans lN<lF lF<lL)))
             (trans (bAt-setAt-≢ (St.blks σ₅) lE bE′ lL (<⇒≢ (<-trans lL<lS lS<lE)))
             (trans (bAt-setAt-≢ (St.blks σ₄) lS bS′ lL (<⇒≢ lL<lS))
                    (bAt-setAt-≡ (St.blks σ₃) lL bL′ (subst (lL <_) (sym len₃) lL<s₆))))
    ; bS = trans (gx lS (<-trans lS<lE lE<lX) (<⇒≤ (<-trans lN<lF (<-trans lF<lL lL<lS))))
             (trans (bAt-setAt-≢ (St.blks σ₅) lE bE′ lS (<⇒≢ lS<lE))
                    (bAt-setAt-≡ (St.blks σ₄) lS bS′ (subst (lS <_) (sym len₄) lS<s₆)))
    ; bE = trans (gx lE lE<lX (<⇒≤ (<-trans lN<lF (<-trans lF<lL (<-trans lL<lS lS<lE)))))
                 (bAt-setAt-≡ (St.blks σ₅) lE bE′ (subst (lE <_) (sym len₅) lE<s₆))
    ; bX = fill-final lX bX′ {a = proj₂ q} fi (<⇒≤ lN<lX) lX<q grows-refl
    ; finX = fin-fillˡ {σ′ = σ₆} lX bX′ fi (subst (lN ≤_) (sym len₆) (<⇒≤ lN<s₆)) (subst (lX <_) (sym len₆) lX<s₆)
    ; ge = ≤-refl ∷ up 1 ∷ up 2 ∷ up 3 ∷ up 4 ∷ up 5 ∷ up 6 ∷ up 7 ∷ up 8 ∷ up 9 ∷ up 10 ∷ []
    ; geX = Data.List.Relation.Unary.All.map (λ p → ≤-trans (up 11) p)
              (Data.List.Relation.Unary.All.Properties.take⁺ (wG w) (fv-ge (wG w + wG w) (11 + c₀)))
    ; geY = Data.List.Relation.Unary.All.map (λ p → ≤-trans (up 11) p)
              (Data.List.Relation.Unary.All.Properties.take⁺ (wG w)
                (Data.List.Relation.Unary.All.Properties.drop⁺ (wG w) (fv-ge (wG w + wG w) (11 + c₀))))
    ; xlt = subst (x₁ <_) (sym (fv-end (11 + (wG w + wG w)) c₀))
              (Data.Nat.Properties.+-monoʳ-≤ 11 (m≤n+m c₀ (wG w + wG w)))
    ; frX = freshV-≤ (11 + (wG w + wG w)) c₀
    ; lenX = trans (cong length (fv-take (wG w) (wG w) (11 + c₀))) (fv-len (wG w) (11 + c₀))
    ; lenY = trans (cong (λ z → length (take (wG w) z)) (fv-drop (wG w) (wG w) (11 + c₀)))
               (trans (cong length (fv-all (wG w) (wG w + (11 + c₀)))) (fv-len (wG w) (wG w + (11 + c₀))))
    ; xsF = fv-take (wG w) (wG w) (11 + c₀)
    ; ysF = trans (cong (take (wG w)) (fv-drop (wG w) (wG w) (11 + c₀))) (fv-all (wG w) (wG w + (11 + c₀)))
    ; cxs = below-all xs₁ (Data.Nat.Properties.+-monoʳ-≤ 2 (m≤n+m c₀ 9))
              (Data.List.Relation.Unary.All.Properties.take⁺ (wG w) (fv-ge (wG w + wG w) (11 + c₀)))
    ; d-fpv = off-ne c₀ 2 3 (s≤s (s≤s (s≤s z≤n)))
    ; d-fs  = off-ne c₀ 2 4 (s≤s (s≤s (s≤s z≤n)))
    ; d-pvs = off-ne c₀ 3 4 (s≤s (s≤s (s≤s (s≤s z≤n))))
    ; s′ys  = below-all ys₁ (Data.Nat.Properties.+-monoʳ-≤ 8 (m≤n+m c₀ 3)) ysge
    ; c′ys  = below-all ys₁ (Data.Nat.Properties.+-monoʳ-≤ 9 (m≤n+m c₀ 2)) ysge
    ; pv′ys = below-all ys₁ (Data.Nat.Properties.+-monoʳ-≤ 7 (m≤n+m c₀ 4)) ysge
    ; f′ys  = below-all ys₁ (Data.Nat.Properties.+-monoʳ-≤ 6 (m≤n+m c₀ 5)) ysge
    ; d-f′pv′ = off-ne c₀ 5 6 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
    ; d-f′s′  = off-ne c₀ 5 7 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
    ; d-pv′s′ = off-ne c₀ 6 7 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
    ; d-c′pv′ = λ eq → off-ne c₀ 6 8 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))) (sym eq)
    ; d-c′f′  = λ eq → off-ne c₀ 5 8 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))) (sym eq)
    }
    where
      c₀ = St.fresh σ
      NN = 11 + (wG w + wG w)
      ns = proj₁ (freshN NN σ)
      s₀ = proj₂ (freshN NN σ)
      s₁ = proj₂ (reserve s₀)
      s₂ = proj₂ (reserve s₁)
      s₃ = proj₂ (reserve s₂)
      s₄ = proj₂ (reserve s₃)
      s₅ = proj₂ (reserve s₄)
      s₆ = proj₂ (reserve s₅)
      lN = length (St.blks s₀)
      lF = length (St.blks s₁)
      lL = length (St.blks s₂)
      lS = length (St.blks s₃)
      lE = length (St.blks s₄)
      lX = length (St.blks s₅)
      cw = cellW lay-null w
      r₀′ = nth ns 0
      c₁  = nth ns 1
      f₁  = nth ns 2
      pv₁ = nth ns 3
      s₁′ = nth ns 4
      f₂  = nth ns 5
      pv₂ = nth ns 6
      s₂′ = nth ns 7
      c₂  = nth ns 8
      f₃  = nth ns 9
      x₁  = nth ns 10
      xs₁ = take (wG w) (drop 11 ns)
      ys₁ = take (wG w) (drop (11 + wG w) ns)
      bN′ = vblock [] (vtag r₀′ nullTag ⨾ jmp lX (r₀′ ∷ []))
      bF′ = vblock [] (seqI (ldN e 0 xs₁ ++ valloc c₁ cw ∷ stN c₁ 0 xs₁) (jmp lL (c₁ ∷ c₁ ∷ nth xs₁ cellLink ∷ [])))
      bL′ = vblock (f₁ ∷ pv₁ ∷ s₁′ ∷ []) (brt s₁′ lE (f₁ ∷ []) lS (f₁ ∷ pv₁ ∷ s₁′ ∷ []))
      bS′ = vblock (f₂ ∷ pv₂ ∷ s₂′ ∷ [])
              (seqI (ldN s₂′ 0 ys₁ ++ valloc c₂ cw ∷ stN c₂ 0 ys₁ ++ vst pv₂ cellLink c₂ ∷ []) (jmp lL (f₂ ∷ c₂ ∷ nth ys₁ cellLink ∷ [])))
      bE′ = vblock (f₃ ∷ []) (jmp lX (f₃ ∷ []))
      σ₂ = fill lN bN′ s₆
      σ₃ = fill lF bF′ σ₂
      σ₄ = fill lL bL′ σ₃
      σ₅ = fill lS bS′ σ₄
      σ₆ = fill lE bE′ σ₅
      q  = kk (x₁ ∷ []) σ₆
      bX′ = vblock (x₁ ∷ []) (proj₁ q)
      -- the labels in order, below the reserved blocks' end
      lN<lF : lN < lF
      lN<lF = res-< s₀
      lF<lL : lF < lL
      lF<lL = res-< s₁
      lL<lS : lL < lS
      lL<lS = res-< s₂
      lS<lE : lS < lE
      lS<lE = res-< s₃
      lE<lX : lE < lX
      lE<lX = res-< s₄
      lX<s₆ : lX < length (St.blks s₆)
      lX<s₆ = res-< s₅
      lE<s₆ = <-trans lE<lX lX<s₆
      lS<s₆ = <-trans lS<lE lE<s₆
      lL<s₆ = <-trans lL<lS lS<s₆
      lF<s₆ = <-trans lF<lL lL<s₆
      lN<s₆ = <-trans lN<lF lF<s₆
      lN<lX : lN < lX
      lN<lX = <-trans lN<lF (<-trans lF<lL (<-trans lL<lS (<-trans lS<lE lE<lX)))
      -- the fills keep the length
      len₃ : length (St.blks σ₃) ≡ length (St.blks s₆)
      len₃ = trans (len-fill lF bF′ σ₂) (len-fill lN bN′ s₆)
      len₄ : length (St.blks σ₄) ≡ length (St.blks s₆)
      len₄ = trans (len-fill lL bL′ σ₃) len₃
      len₅ : length (St.blks σ₅) ≡ length (St.blks s₆)
      len₅ = trans (len-fill lS bS′ σ₄) len₄
      len₆ : length (St.blks σ₆) ≡ length (St.blks s₆)
      len₆ = trans (len-fill lE bE′ σ₅) len₅
      g₇ : Grows σ₆ (proj₂ q)
      g₇ = kg (x₁ ∷ []) σ₆
      lX<q : lX < length (St.blks (proj₂ q))
      lX<q = <-≤-trans (subst (lX <_) (sym len₆) lX<s₆) (grows-len g₇)
      -- below the exit: the final blocks are the continuation's, and those the fills' before it
      gx : ∀ l → l < lX → lN ≤ l → bAt (St.blks F) l ≡ bAt (St.blks σ₆) l
      gx l lt le =
        trans (Fin.fin-at fi l le (subst (l <_) (sym (len-fill lX bX′ (proj₂ q))) (<-trans lt lX<q)))
              (trans (bAt-setAt-≢ (St.blks (proj₂ q)) lX bX′ l (<⇒≢ lt))
                     (grows-at g₇ l (<-trans lt (subst (lX <_) (sym len₆) lX<s₆))))
      up : ∀ k → c₀ ≤ k + c₀
      up k = m≤n+m c₀ k
      ysge : All (11 + c₀ ≤_) ys₁
      ysge = Data.List.Relation.Unary.All.Properties.take⁺ (wG w)
               (Data.List.Relation.Unary.All.Properties.drop⁺ (wG w) (fv-ge (wG w + wG w) (11 + c₀)))

  -- the copy's code at a point, sealed: where it is used its fields stay names (D700)
  opaque
    copyAtO : ∀ e w (kk : Nm → St → VCode ℕ × St) σ → KGN kk → Fin σ (proj₂ (copyL lay-null e w kk σ)) F → CopyAt e w kk σ
    copyAtO = copyAt
