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
import Data.Unit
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
open import Once.LinCore.VCode fmt using (VBlock; vblock; VCode; VIns; brt; jmp; _⨾_)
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
      kb   : VLow.k Lb ≡ dispK {A = A} {B = B} h (suc h)
      -- after the exit, what followed the loop
      kx   : VLow.k Lx ≡ VLow.k L

  loopAt : ∀ {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
           (L : VLow (loop {cnt = cnt} b ⨾ k′)) → LoopAt L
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

  -- the instructions with a next point (the rest: a loop, a list's copy, a trampoline's cell part)
  Straight : ∀ {sh sh′} → Insᴵ sh sh′ → Set
  Straight (loop _)    = Data.Empty.⊥
  Straight (lcopy _)   = Data.Empty.⊥
  Straight open1       = Data.Empty.⊥
  Straight openω       = Data.Empty.⊥
  Straight nopen       = Data.Empty.⊥
  Straight copen       = Data.Empty.⊥
  Straight reclose     = Data.Empty.⊥
  Straight fopen       = Data.Empty.⊥
  Straight stuck       = Data.Empty.⊥
  {-# CATCHALL #-}
  Straight _           = Data.Unit.⊤

  record Next {sh T} (q : VCode ℕ × St) (c : Codeᴵ sh T) (k : Kont T) : Set where
    field
      L′  : VLow c
      ins : List (VIns ℕ)
      at  : proj₁ q ≡ seqI ins (codeOf L′)
      kk  : VLow.k L′ ≡ k

  nextAt : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} (L : VLow (i ⨾ c)) → Straight i
         → Next (lowC (VLow.nm L) (i ⨾ c) (VLow.ev L) (VLow.k L) (VLow.σ L)) c (VLow.k L)
  -- plumbing: the names only
  nextAt {i = unpair} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = pair} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = swap} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = unit} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = untag} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = untag₁} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = tag₁} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = oncify} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = elend} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = eunlend} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = elift} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = efst} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = esnd} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = eapp} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = epop} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = eword} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  nextAt {i = epair p q} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow _ ec k kg σ fi ; ins = [] ; at = refl ; kk = refl }
  -- a prim: a renaming, or its code then the result's fresh names
  nextAt {i = prim ds g} {c = c} (vlow nm (ei , ec) k kg σ fi) _ = primNext (renP g (hdA (Nms.opdN nm))) fi
    where
      kk : Nm → St → VCode ℕ × St
      kk r σ′ = lowC (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec k σ′
      primNext : ∀ x → Fin σ (proj₂ (primK ds g ei (hdA (Nms.opdN nm)) kk σ x)) F → Next (primK ds g ei (hdA (Nms.opdN nm)) kk σ x) c k
      primNext (ren r) f = record { L′ = vlow _ ec k kg σ f ; ins = [] ; at = refl ; kk = refl }
      primNext code f =
        let r = lowP ds g ei (hdA (Nms.opdN nm)) (St.fresh σ)
            σ′ = record σ { fresh = proj₂ (proj₂ r) }
            q = kk (proj₁ (proj₂ r)) σ′
        in record { L′ = vlow _ ec k kg σ′ (fin-from refl (fin-pre (proj₁ r) q f)) ; ins = proj₁ r ; at = pre-fst (proj₁ r) q ; kk = refl }
  -- a layer's words loaded into fresh names
  nextAt {i = eout {F = F₁}} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN (wsz (LF∙ F₁ (μt F₁))) σ ; is = ldN (hd (hdA (Nms.envN nm))) 0 (proj₁ r)
        q = lowC ((proj₁ r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c ec k (proj₂ r)
    in record { L′ = vlow _ ec k kg (proj₂ r) (fin-from refl (fin-pre is q fi)) ; ins = is ; at = pre-fst is q ; kk = refl }
  nextAt {i = eoutq {F = F₁}} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN (wsz (LF∙ F₁ (μt F₁))) σ ; is = ldN (hd (hdA (Nms.envN nm))) 0 (proj₁ r)
        q = lowC ((proj₁ r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c ec k (proj₂ r)
    in record { L′ = vlow _ ec k kg (proj₂ r) (fin-from refl (fin-pre is q fi)) ; ins = is ; at = pre-fst is q ; kk = refl }
  -- the exchange: the old words loaded, the new stored
  nextAt {i = xchg {L = L₁} e} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let o = Nms.opdN nm ; p = hdA o ; l = hdA (tlA o) ; r = freshN (wsz L₁) σ
        is = ldN (hd p) 0 (proj₁ r) ++ stN (hd p) 0 l
        q = lowC (Nms.envN nm ∥ₙ (p ∷ proj₁ r ∷ tlA (tlA o))) c ec k (proj₂ r)
    in record { L′ = vlow _ ec k kg (proj₂ r) (fin-from refl (fin-pre is q fi)) ; ins = is ; at = pre-fst is q ; kk = refl }
  -- a call: the call, its results' fresh names
  nextAt {i = call {bsig nothing A B} κ} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN (wsz B) σ in record { L′ = vlow (withTop nm (proj₁ r)) ec k kg (proj₂ r) (fin-from refl fi) ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = call {bsig (just E) A B} κ} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN (wsz B) σ in record { L′ = vlow (withTop nm (proj₁ r)) ec k kg (proj₂ r) (fin-from refl fi) ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = icall {B = B}} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN (wsz B) σ in record { L′ = vlow (withTop nm (proj₁ r)) ec k kg (proj₂ r) (fin-from refl fi) ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = icallω {B = B}} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN (wsz B) σ in record { L′ = vlow (withTop nm (proj₁ r)) ec k kg (proj₂ r) (fin-from refl fi) ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = iobs ds {F = F₁}} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN (wsz (LF∙ F₁ (Nu F₁))) σ in record { L′ = vlow (withTop nm (proj₁ r)) ec k kg (proj₂ r) (fin-from refl fi) ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = ccopy} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN 1 σ in record { L′ = vlow (withTop nm (proj₁ r)) ec k kg (proj₂ r) (fin-from refl fi) ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = ncopy} {c = c} (vlow nm (ei , ec) k kg σ fi) _ =
    let r = freshN 1 σ in record { L′ = vlow (withTop nm (proj₁ r)) ec k kg (proj₂ r) (fin-from refl fi) ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = cfree} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow (withTop nm []) ec k kg σ fi ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = nfree} (vlow nm (ei , ec) k kg σ fi) _ = record { L′ = vlow (withTop nm []) ec k kg σ fi ; ins = _ ∷ [] ; at = refl ; kk = refl }
  nextAt {i = loop _} L ()
  nextAt {i = lcopy _} L ()
  nextAt {i = open1} L ()
  nextAt {i = openω} L ()
  nextAt {i = nopen} L ()
  nextAt {i = copen} L ()
  nextAt {i = reclose} L ()
  nextAt {i = fopen} L ()
  nextAt {i = stuck} L ()
