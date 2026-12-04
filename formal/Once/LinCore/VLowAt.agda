-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VLowAt — plan 0.159 R2b (D611): ★ A POINT'S LOWERING,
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

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-refl; <-trans; <-≤-trans; <⇒≤; n<1+n; ≤-reflexive)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Membership.Propositional using (_∈_)
import Data.Empty
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VLowAt
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Code fmt bw using (Sh; _∣_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.VCode fmt using (VBlock; vblock; VCode; brt; jmp)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowBlocks fmt bw

-- a reservation's index is past every earlier block
res-< : ∀ a → length (St.blks a) < length (St.blks (proj₂ (reserve a)))
res-< a = subst (length (St.blks a) <_) (sym (len-reserve a)) (n<1+n _)

module At (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (F : St) where
  open Lowering U ncty
  open G U ncty
  open In U using (CIn)

  -- ★ a point's lowering, inside the function whose final builder state is `F`
  record VLow {sh T} (c : Codeᴵ sh T) : Set where
    constructor vlow
    field
      nm  : Nms sh
      ev  : CIn c
      k   : Kont T
      kg  : KG k
      σ   : St
      vfin : Fin σ (proj₂ (lowC nm c ev k σ)) F

  -- the code at the point
  codeOf : ∀ {sh T} {c : Codeᴵ sh T} → VLow c → VCode ℕ
  codeOf {c = c} (vlow nm ev k kg σ _) = proj₁ (lowC nm c ev k σ)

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

  caseAt : ∀ {Es A B S T} {c₁ : Codeᴵ (Es ∣ A ∷ S) T} {c₂ : Codeᴵ (Es ∣ B ∷ S) T} (L : VLow (case c₁ c₂)) → CaseAt L
  caseAt {A = A} {B} {c₁ = c₁} {c₂} (vlow nm (e₁ , e₂) k kg σ fi) =
    let ab = topO nm ; s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        n₁ = withTop nm (payload A ab) ; n₂ = withTop nm (payload B ab)
        a₁ = lowC n₁ c₁ e₁ k s₂
        b₁ = vblock [] (proj₁ a₁)
        σ₁ = fill (length (St.blks σ)) b₁ (proj₂ a₁)
        a₂ = lowC n₂ c₂ e₂ k σ₁
        b₂ = vblock [] (proj₁ a₂)
        σ<s₁ = res-< σ ; s₁<s₂ = res-< s₁ ; σ<s₂ = <-trans σ<s₁ s₁<s₂
        s₂≤a₁ : length (St.blks s₂) ≤ length (St.blks (proj₂ a₁))
        s₂≤a₁ = grows-len (lowC-g n₁ c₁ e₁ kg s₂)
        a₁≡σ₁ : length (St.blks σ₁) ≡ length (St.blks (proj₂ a₁))
        a₁≡σ₁ = len-fill (length (St.blks σ)) b₁ (proj₂ a₁)
        s₂≤σ₁ = subst (length (St.blks s₂) ≤_) (sym a₁≡σ₁) s₂≤a₁
        g₂ : Grows σ₁ (proj₂ a₂)
        g₂ = lowC-g n₂ c₂ e₂ kg σ₁
        -- arm 1: below it the second fill, the second arm's growth, the first fill
        f₁ = fin-fillˡ {σ′ = s₂} (length (St.blks s₁)) b₂ fi (<⇒≤ σ<s₂) s₁<s₂
        f₂ = fin-grow {σ′ = s₂} f₁ g₂ ≤-refl
        f₃ = fin-fillˡ {σ′ = s₂} (length (St.blks σ)) b₁ f₂ ≤-refl σ<s₂
        -- arm 2: below it the second fill
        f₄ = fin-fillˡ {σ′ = σ₁} (length (St.blks s₁)) b₂ fi (≤-trans (<⇒≤ σ<s₂) s₂≤σ₁) (<-≤-trans s₁<s₂ s₂≤σ₁)
        σ≢s₁ : length (St.blks σ) ≡ length (St.blks s₁) → Data.Empty.⊥
        σ≢s₁ e = Data.Nat.Properties.<-irrefl e σ<s₁
    in record
      { L₁ = vlow n₁ e₁ k kg s₂ f₃ ; L₂ = vlow n₂ e₂ k kg σ₁ f₄
      ; l₁ = length (St.blks σ) ; l₂ = length (St.blks s₁) ; at = refl
      ; blk₁ = fill-final₂ (length (St.blks s₁)) b₂ (length (St.blks σ)) b₁ fi ≤-refl σ≢s₁
                 (<-≤-trans σ<s₂ s₂≤a₁) g₂
      ; blk₂ = fill-final (length (St.blks s₁)) b₂ {a = proj₂ a₂} fi (<⇒≤ σ<s₁)
                 (<-≤-trans (<-≤-trans s₁<s₂ s₂≤σ₁) (grows-len g₂)) grows-refl
      ; nm₁ = refl ; nm₂ = refl }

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

  ecaseAt : ∀ {E₁ E₂ Es S T} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T}
            (L : VLow (ecase c₁ c₂)) → ECaseAt L
  ecaseAt {E₁} {E₂} {c₁ = c₁} {c₂} (vlow nm (e₁ , e₂) k kg σ fi) =
    let e = topE nm ; s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        n₁ = (payload E₁ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm
        n₂ = (payload E₂ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm
        a₁ = lowC n₁ c₁ e₁ k s₂
        b₁ = vblock [] (proj₁ a₁)
        σ₁ = fill (length (St.blks σ)) b₁ (proj₂ a₁)
        a₂ = lowC n₂ c₂ e₂ k σ₁
        b₂ = vblock [] (proj₁ a₂)
        σ<s₁ = res-< σ ; s₁<s₂ = res-< s₁ ; σ<s₂ = <-trans σ<s₁ s₁<s₂
        s₂≤a₁ : length (St.blks s₂) ≤ length (St.blks (proj₂ a₁))
        s₂≤a₁ = grows-len (lowC-g n₁ c₁ e₁ kg s₂)
        a₁≡σ₁ : length (St.blks σ₁) ≡ length (St.blks (proj₂ a₁))
        a₁≡σ₁ = len-fill (length (St.blks σ)) b₁ (proj₂ a₁)
        s₂≤σ₁ = subst (length (St.blks s₂) ≤_) (sym a₁≡σ₁) s₂≤a₁
        g₂ : Grows σ₁ (proj₂ a₂)
        g₂ = lowC-g n₂ c₂ e₂ kg σ₁
        f₁ = fin-fillˡ {σ′ = s₂} (length (St.blks s₁)) b₂ fi (<⇒≤ σ<s₂) s₁<s₂
        f₂ = fin-grow {σ′ = s₂} f₁ g₂ ≤-refl
        f₃ = fin-fillˡ {σ′ = s₂} (length (St.blks σ)) b₁ f₂ ≤-refl σ<s₂
        f₄ = fin-fillˡ {σ′ = σ₁} (length (St.blks s₁)) b₂ fi (≤-trans (<⇒≤ σ<s₂) s₂≤σ₁) (<-≤-trans s₁<s₂ s₂≤σ₁)
        σ≢s₁ : length (St.blks σ) ≡ length (St.blks s₁) → Data.Empty.⊥
        σ≢s₁ eq = Data.Nat.Properties.<-irrefl eq σ<s₁
    in record
      { L₁ = vlow n₁ e₁ k kg s₂ f₃ ; L₂ = vlow n₂ e₂ k kg σ₁ f₄
      ; l₁ = length (St.blks σ) ; l₂ = length (St.blks s₁) ; at = refl
      ; blk₁ = fill-final₂ (length (St.blks s₁)) b₂ (length (St.blks σ)) b₁ fi ≤-refl σ≢s₁
                 (<-≤-trans σ<s₂ s₂≤a₁) g₂
      ; blk₂ = fill-final (length (St.blks s₁)) b₂ {a = proj₂ a₂} fi (<⇒≤ σ<s₁)
                 (<-≤-trans (<-≤-trans s₁<s₂ s₂≤σ₁) (grows-len g₂)) grows-refl
      ; nm₁ = refl ; nm₂ = refl }

  ----------------------------------------------------------------------
  -- ★ a loop: its head block (the round, over fresh names; its end the dispatch) and its exit block (what follows,
  -- over fresh names), entered by a jump on the operand's names
  ----------------------------------------------------------------------

  record LoopAt {E Es A B S T} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
                (L : VLow (loop b ⨾ k′)) : Set where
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
      kb   : VLow.k Lb ≡ dispK {A = A} {B = B} h (suc h)
      -- after the exit, what followed the loop
      kx   : VLow.k Lx ≡ VLow.k L

  loopAt : ∀ {E Es A B S T} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
           (L : VLow (loop b ⨾ k′)) → LoopAt L
  loopAt {E} {Es} {A} {B} {S} {b = b} {k′} (vlow nm (eb , ek) k kg σ fi) =
    let s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        r₃ = freshS nm s₂ ; hn = proj₁ r₃
        r₄ = lowC hn b eb (dispK {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))) (proj₂ r₃)
        bh = vblock (flatN hn) (proj₁ r₄)
        σ₄ = fill (length (St.blks σ)) bh (proj₂ r₄)
        r₅ = freshS {E ∷ Es ∣ B ∷ S} (withTop hn (Data.List.replicate (wsz B) 0)) σ₄ ; xn = proj₁ r₅
        r₆ = lowC xn k′ ek k (proj₂ r₅)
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
        g₆ = grows-trans (grows-same (freshS-blks (withTop {B = B} hn (Data.List.replicate (wsz B) 0)) σ₄)) (lowC-g xn k′ ek kg (proj₂ r₅))
        -- the round: below it the exit's fill, the continuation's growth, the head's fill
        f₁ = fin-fillˡ {σ′ = proj₂ r₃} (length (St.blks s₁)) bx fi (≤-trans (<⇒≤ σ<s₂) s₂≤r₃) (<-≤-trans s₁<s₂ s₂≤r₃)
        f₂ = fin-grow {σ′ = proj₂ r₃} f₁ g₆ ≤-refl
        f₃ = fin-fillˡ {σ′ = proj₂ r₃} (length (St.blks σ)) bh f₂ ≤-refl (<-≤-trans σ<s₂ s₂≤r₃)
        -- the exit: below it the exit's fill
        f₄ = fin-fillˡ {σ′ = proj₂ r₅} (length (St.blks s₁)) bx fi (≤-trans (<⇒≤ σ<s₂) s₂≤r₅) (<-≤-trans s₁<s₂ s₂≤r₅)
        σ≢s₁ : length (St.blks σ) ≡ length (St.blks s₁) → Data.Empty.⊥
        σ≢s₁ eq = Data.Nat.Properties.<-irrefl eq σ<s₁
    in record
      { Lb = vlow hn eb (dispK {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ))))
                  (dispK-g {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))) (proj₂ r₃) f₃
      ; Lx = vlow xn ek k kg (proj₂ r₅) f₄
      ; h = length (St.blks σ) ; x = length (St.blks s₁) ; x≡ = len-reserve σ ; at = refl
      ; blkh = fill-final₂ (length (St.blks s₁)) bx (length (St.blks σ)) bh fi ≤-refl σ≢s₁
                 (<-≤-trans (<-≤-trans σ<s₂ s₂≤r₃) r₃≤r₄) g₆
      ; blkx = fill-final (length (St.blks s₁)) bx {a = proj₂ r₆} fi (<⇒≤ σ<s₁)
                 (<-≤-trans (<-≤-trans s₁<s₂ s₂≤r₅) (grows-len (lowC-g xn k′ ek kg (proj₂ r₅)))) grows-refl
      ; kb = refl ; kx = refl }
