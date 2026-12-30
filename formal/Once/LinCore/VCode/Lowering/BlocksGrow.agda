-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Lowering.BlocksGrow (was `VLowBlocks`, T4b) — plan 0.159 R2b (D611): ★ THE BUILDER'S BLOCKS
-- ONLY GROW.
--
-- VLower reserves a block (a placeholder at the end), lowers what jumps to
-- it, then fills it. Every lowering, from a builder state `σ`, fills only
-- blocks it reserved itself, so `σ`'s blocks are a PREFIX of the result's
-- (`Grows`): a block filled stays filled, whatever is lowered after it.
-- This gives each reserved block's content in the function's final blocks
-- (`fill-final`): what a jump to it runs.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (m+[n∸m]≡n; ≤-trans; m≤m+n; m≤n+m; n≤1+n; ≤-refl)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
import Data.Empty
open import Data.List.Properties using (++-identityʳ; ++-assoc; length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Lowering.BlocksGrow
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; leave; vcall; vcallc; valloc; vtag; vmov; jmp; _⨾_)
import Data.Bool
import Data.Bool.ListAction
import Once.LinCore.VCode.Compile.While
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; nameA; idx; cmpOf)

------------------------------------------------------------------------
-- 1. GROWING: the blocks a prefix
------------------------------------------------------------------------

-- a block by its index (`Machine.blockAt`'s clauses)
bAt : List (VBlock ℕ) → ℕ → Maybe (VBlock ℕ)
bAt []       l       = nothing
bAt (b ∷ bs) zero    = just b
bAt (b ∷ bs) (suc l) = bAt bs l

-- (a record, so its states are inferred from its type)
record Grows (a b : St) : Set where
  constructor grows
  field
    ext : List (VBlock ℕ)
    eq  : St.blks b ≡ St.blks a ++ ext
    -- D711: the name counter no lower
    fr  : St.fresh a ≤ St.fresh b

grows-refl : ∀ {a} → Grows a a
grows-refl {a} = grows [] (sym (++-identityʳ (St.blks a))) ≤-refl

grows-trans : ∀ {a b c} → Grows a b → Grows b c → Grows a c
grows-trans {a} (grows xs e₁ f₁) (grows ys e₂ f₂) = grows (xs ++ ys) (trans e₂ (trans (cong (_++ ys) e₁) (++-assoc (St.blks a) xs ys))) (≤-trans f₁ f₂)

grows-reserve : ∀ {a} → Grows a (proj₂ (reserve a))
grows-reserve = grows (vblock [] leave ∷ []) refl ≤-refl

grows-len : ∀ {a b} → Grows a b → length (St.blks a) ≤ length (St.blks b)
grows-len {a} (grows xs e _) = subst (length (St.blks a) ≤_) (sym (trans (cong length e) (length-++ (St.blks a)))) (m≤m+n _ _)

private
  setAt-++ : ∀ (xs ys : List (VBlock ℕ)) n b → setAt (xs ++ ys) (length xs + n) b ≡ xs ++ setAt ys n b
  setAt-++ []       ys n b = refl
  setAt-++ (x ∷ xs) ys n b = cong (x ∷_) (setAt-++ xs ys n b)

-- ★ a fill at an index reserved after `a` (the length of a state `s` grown from `a`) keeps `a`'s blocks
grows-fill : ∀ {a s b} bl → Grows a s → Grows a b → Grows a (fill (length (St.blks s)) bl b)
grows-fill {a} {s} {b} bl g₁ (grows xs e f) =
  let n = length (St.blks s) ∸ length (St.blks a)
      eq : length (St.blks s) ≡ length (St.blks a) + n
      eq = sym (m+[n∸m]≡n (grows-len g₁))
  in grows (setAt xs n bl)
       (trans (cong (λ z → setAt z (length (St.blks s)) bl) e)
              (trans (cong (λ z → setAt (St.blks a ++ xs) z bl) eq) (setAt-++ (St.blks a) xs n bl)))
       f

-- ★ (plan 0.159, ana Part B) a fill at any index at or past `a`'s blocks keeps them
grows-fillAt : ∀ {a b} l bl → length (St.blks a) ≤ l → Grows a b → Grows a (fill l bl b)
grows-fillAt {a} l bl le (grows xs e f) =
  let n = l ∸ length (St.blks a)
      eq : l ≡ length (St.blks a) + n
      eq = sym (m+[n∸m]≡n le)
  in grows (setAt xs n bl)
       (trans (cong (λ z → setAt z l bl) e)
              (trans (cong (λ z → setAt (St.blks a ++ xs) z bl) eq) (setAt-++ (St.blks a) xs n bl)))
       f

-- from a state with the same blocks (fresh names taken)
grows-from : ∀ {a a′ b} → St.blks a′ ≡ St.blks a → St.fresh a ≤ St.fresh a′ → Grows a′ b → Grows a b
grows-from {a} {a′} e le (grows xs q f) = grows xs (trans q (cong (_++ xs) e)) (≤-trans le f)

-- a state whose blocks are another's (its counter no lower)
grows-same : ∀ {a b} → St.blks b ≡ St.blks a → St.fresh a ≤ St.fresh b → Grows a b
grows-same {a} e le = grows [] (trans e (sym (++-identityʳ (St.blks a)))) le

-- fresh names raise the counter
freshV-≤ : ∀ n c → c ≤ proj₂ (freshV n c)
freshV-≤ zero    c = ≤-refl
freshV-≤ (suc n) c = ≤-trans (Data.Nat.Properties.n≤1+n c) (freshV-≤ n (suc c))

freshN-≤ : ∀ n σ → St.fresh σ ≤ St.fresh (proj₂ (freshN n σ))
freshN-≤ n σ = freshV-≤ n (St.fresh σ)

grows-freshN : ∀ {a b} n → Grows a b → Grows a (proj₂ (freshN n b))
grows-freshN {b = b} n g = grows-trans g (grows-same refl (freshN-≤ n b))

-- either side, of any property
ite-p : ∀ {A : Set} (P : A → Set) b {x y : A} → P x → P y → P (if b then x else y)
ite-p P true  px py = px
ite-p P false px py = py

-- either state
ite-st-g : ∀ (b : Bool) {σ} (x y : St) → Grows σ x → Grows σ y → Grows σ (if b then x else y)
ite-st-g true  x y gx gy = gx
ite-st-g false x y gx gy = gy

------------------------------------------------------------------------
-- 2. what keeps the blocks: fresh names, prefixed code
------------------------------------------------------------------------

pre-snd : ∀ is (r : VCode ℕ × St) → proj₂ (pre is r) ≡ proj₂ r
pre-snd []       r = refl
pre-snd (i ∷ is) r = pre-snd is r

pre-g : ∀ {σ} is (r : VCode ℕ × St) → Grows σ (proj₂ r) → Grows σ (proj₂ (pre is r))
pre-g {σ} is r g = subst (Grows σ) (sym (pre-snd is r)) g

------------------------------------------------------------------------
-- 3. ★ EVERY LOWERING GROWS
------------------------------------------------------------------------

module G (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty
  open In U

  freshA-blks : ∀ {xs : List LTy} (ns : All (λ _ → Nm) xs) σ → St.blks (proj₂ (freshA ns σ)) ≡ St.blks σ
  freshA-blks []       σ = refl
  freshA-blks (n ∷ ns) σ = freshA-blks ns (proj₂ (freshN (length n) σ))

  freshS-blks : ∀ {sh} (nm : Nms sh) σ → St.blks (proj₂ (freshS nm σ)) ≡ St.blks σ
  freshS-blks (es ∥ₙ os) σ = trans (freshA-blks os (proj₂ (freshA es σ))) (freshA-blks es σ)

  freshA-≤ : ∀ {xs : List LTy} (ns : All (λ _ → Nm) xs) σ → St.fresh σ ≤ St.fresh (proj₂ (freshA ns σ))
  freshA-≤ []       σ = ≤-refl
  freshA-≤ (n ∷ ns) σ = ≤-trans (freshN-≤ (length n) σ) (freshA-≤ ns (proj₂ (freshN (length n) σ)))

  freshS-≤ : ∀ {sh} (nm : Nms sh) σ → St.fresh σ ≤ St.fresh (proj₂ (freshS nm σ))
  freshS-≤ (es ∥ₙ os) σ = ≤-trans (freshA-≤ es σ) (freshA-≤ os (proj₂ (freshA es σ)))

  -- a sigop's and a cell header's code raise the counter
  opCode-≤ : ∀ s ns c m → c ≤ proj₂ (proj₂ (opCode s ns c m))
  opCode-≤ s ns c nothing  = freshV-≤ (wsz ⌜ scod s ⌝) c
  opCode-≤ s ns c (just o) = freshV-≤ 2 c

  -- a closure's cell: its name, then the header's four
  hdr-≤ : ∀ c → c ≤ proj₂ (freshV 4 (proj₂ (freshV 1 c)))
  hdr-≤ c = ≤-trans (freshV-≤ 1 c) (freshV-≤ 4 (proj₂ (freshV 1 c)))

  -- (plan 0.159 bool L1) `Bool`'s braiding: one fresh name, or none
  swapL-≤ : ∀ {Γ A B C} (f : LTm Γ A C) (g : LTm Γ B C) ns c (v : SwapV f g) → c ≤ proj₂ (proj₂ (swapL f g ns c v))
  swapL-≤ f g ns c (sw _ _) = freshV-≤ 1 c
  swapL-≤ f g ns c nsw = ≤-refl

  -- ★ a prim's code raises the counter
  lowP-≤ : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (p : PrimIn ds g) ns c → c ≤ proj₂ (proj₂ (lowP ds g p ns c))
  lowP-≤ ds linl p ns c = freshV-≤ 1 c
  lowP-≤ ds linr p ns c = freshV-≤ 1 c
  lowP-≤ ds lIn p ns c = freshV-≤ 1 c
  lowP-≤ ds (lOutμ {F = F}) p ns c = freshV-≤ (wsz (LF∙ F (μt F))) c
  lowP-≤ ds (lconst v) p ns c = freshV-≤ 1 c
  lowP-≤ ds (lop s) p ns c = opCode-≤ s ns c (cmpOf s)
  lowP-≤ ds (llam b γ) p ns c = hdr-≤ c
  lowP-≤ ds (llamω b γ) p ns c = hdr-≤ c
  lowP-≤ ds (llamωᶜ b γ) p ns c = hdr-≤ c
  lowP-≤ ds lunf p ns c = hdr-≤ c
  lowP-≤ ds ρl p ns c = ≤-refl
  lowP-≤ ds ρl⁻ p ns c = ≤-refl
  lowP-≤ ds lul p ns c = ≤-refl
  lowP-≤ ds lul⁻ p ns c = ≤-refl
  lowP-≤ ds lassoc p ns c = ≤-refl
  lowP-≤ ds lassoc⁻ p ns c = ≤-refl
  lowP-≤ ds lswap p ns c = ≤-refl
  lowP-≤ ds drop p ns c = ≤-refl
  lowP-≤ ds ldist p ns c = ≤-refl
  lowP-≤ ds (lclo F q) p ns c = ≤-refl
  lowP-≤ ds lid () ns c
  lowP-≤ ds (_ ∘l _) () ns c
  lowP-≤ ds (_ ⊗l _) () ns c
  lowP-≤ ds dup () ns c
  lowP-≤ ds (lcase f g) p ns c = swapL-≤ f g ns c (swapV f g)
  lowP-≤ ds lzero () ns c
  lowP-≤ ds (lcata _ _ _) () ns c
  lowP-≤ ds (lapp _) () ns c
  lowP-≤ ds (lend _) () ns c
  lowP-≤ ds (blift _) () ns c
  lowP-≤ ds bcopy () ns c
  lowP-≤ ds lev () ns c
  lowP-≤ ds levω () ns c
  lowP-≤ ds lout () ns c
  lowP-≤ ds (liter _ _) () ns c


  -- a continuation that grows
  KG : ∀ {sh} → Kont sh → Set
  KG {sh} k = ∀ (nm : Nms sh) σ → Grows σ (proj₂ (k nm σ))

  KGN : (Nm → St → VCode ℕ × St) → Set
  KGN k = ∀ ns σ → Grows σ (proj₂ (k ns σ))

  dispK-g : ∀ {E Es A B S} h x → KG (dispK {E} {Es} {A} {B} {S} h x)
  dispK-g h x nT σ = grows-refl

  callK-g : ∀ (i : Nm → VIns ℕ) w {kk} → KGN kk → ∀ σ → Grows σ (proj₂ (callK i w kk σ))
  callK-g i w {kk} kg σ = let r = freshN w σ in pre-g (i (proj₁ r) ∷ []) (kk (proj₁ r) (proj₂ r)) (grows-from refl (freshN-≤ w σ) (kg _ _))

  -- either side of a test
  if-g : ∀ (b : Bool) {σ} (x y : VCode ℕ × St) → Grows σ (proj₂ x) → Grows σ (proj₂ y) → Grows σ (proj₂ (if b then x else y))
  if-g true  x y gx gy = gx
  if-g false x y gx gy = gy

  -- ★ D621: a two-way branch to a join block: three reserved, the zero side, the other, the join filled
  branchJ-g : ∀ t w {z nz kk} → (∀ J σ → Grows σ (proj₂ (z J σ))) → (∀ J σ → Grows σ (proj₂ (nz J σ))) → KGN kk
            → ∀ σ → Grows σ (proj₂ (branchJ t w z nz kk σ))
  branchJ-g t w {z} {nz} {kk} zg nzg kg σ =
    let s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁) ; s₃ = proj₂ (reserve s₂)
        J = length (St.blks s₂)
        r₄ = freshN w s₃ ; s₄ = proj₂ r₄
        g₁ : Grows σ s₁
        g₁ = grows-reserve {σ}
        g₂ = grows-trans g₁ (grows-reserve {s₁})
        g₃ = grows-trans g₂ (grows-reserve {s₂})
        g₄ = grows-trans g₃ (grows-same {s₃} {s₄} refl (freshN-≤ w s₃))
        a₅ = z J s₄
        h₅ = grows-trans g₄ (zg J s₄)
        f₅ = grows-fill {s = σ} (vblock [] (proj₁ a₅)) (grows-refl {σ}) h₅
        σ₆ = fill (length (St.blks σ)) (vblock [] (proj₁ a₅)) (proj₂ a₅)
        a₇ = nz J σ₆
        h₇ = grows-trans f₅ (nzg J σ₆)
        f₇ = grows-fill {s = s₁} (vblock [] (proj₁ a₇)) g₁ h₇
        σ₈ = fill (length (St.blks s₁)) (vblock [] (proj₁ a₇)) (proj₂ a₇)
        a₉ = kk (proj₁ r₄) σ₈
        h₉ = grows-trans f₇ (kg (proj₁ r₄) σ₈)
    in grows-fill {s = s₂} (vblock (proj₁ r₄) (proj₁ a₉)) g₂ h₉

  -- (plan 0.159 tree T4) a null-tested call: `branchJ`'s shape
  nullC-g : ∀ x nullRes (mk : Nm → VIns ℕ) w {kk} → KGN kk → ∀ σ → Grows σ (proj₂ (nullC x nullRes mk w kk σ))
  nullC-g x nullRes mk w {kk} kg σ =
    branchJ-g x w {nullZ nullRes} {λ J σ₁ → nullNZ mk J (freshN w σ₁)} {kk}
      (λ J σ₁ → grows-refl) (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) kg σ

  -- (G1) a direct call, or a flat copy's or free's renaming
  callN-g : ∀ {Es A B S} (nm : Nms (Es ∣ A ∷ S)) (κ : Key (bsig nothing A B)) j {k : Kont (Es ∣ B ∷ S)} → KG k
          → ∀ σ m → Grows σ (proj₂ (callN nm κ j k σ m))
  callN-g nm κ j kg σ (just (ffree w)) = kg _ σ
  callN-g {B = B} nm κ j {k} kg σ nothing =
    if-g (nullK κ) (nullC (hd (topO nm)) [] (vcall (nameOf j) (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ)
         (callK (vcall (nameOf j) (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ)
         (nullC-g (hd (topO nm)) [] (vcall (nameOf j) (topO nm)) (wsz B) {λ rs → k (withTop nm rs)} (λ rs → kg _) σ)
         (callK-g (vcall (nameOf j) (topO nm)) (wsz B) {λ rs → k (withTop nm rs)} (λ rs → kg _) σ)

  callJ-g : ∀ {E Es A B S} (nm : Nms (E ∷ Es ∣ A ∷ S)) (κ : Key (bsig (just E) A B)) j {k : Kont (E ∷ Es ∣ B ∷ S)} → KG k
          → ∀ σ m → Grows σ (proj₂ (callJ nm κ j k σ m))
  callJ-g nm κ j kg σ (just (fcopy w)) = kg _ σ
  callJ-g {B = B} nm κ j {k} kg σ nothing =
    if-g (nullK κ) (nullC (hd (topE nm)) (topE nm) (vcall (nameOf j) (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ)
         (callK (vcall (nameOf j) (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ)
         (nullC-g (hd (topE nm)) (topE nm) (vcall (nameOf j) (topE nm ++ topO nm)) (wsz B) {λ rs → k (withTop nm rs)} (λ rs → kg _) σ)
         (callK-g (vcall (nameOf j) (topE nm ++ topO nm)) (wsz B) {λ rs → k (withTop nm rs)} (λ rs → kg _) σ)

  -- the list copy's loop: nine blocks reserved, the continuation, the nine filled (each at an index past `σ₀`'s)
  copyV-g : ∀ e wL {kk} → KGN kk → ∀ σ₀ → Grows σ₀ (proj₂ (copyV e wL kk σ₀))
  copyV-g e wL {kk} kg σ₀ =
    let s₀ = proj₂ (freshN (wL + 5) σ₀)
        s₁ = proj₂ (reserve s₀) ; s₂ = proj₂ (reserve s₁) ; s₃ = proj₂ (reserve s₂) ; s₄ = proj₂ (reserve s₃)
        s₅ = proj₂ (reserve s₄) ; s₆ = proj₂ (reserve s₅) ; s₇ = proj₂ (reserve s₆) ; s₈ = proj₂ (reserve s₇)
        s₉ = proj₂ (reserve s₈)
        g₀ : Grows σ₀ s₀
        g₀ = grows-same refl (freshN-≤ (wL + 5) σ₀)
        g₁ = grows-trans g₀ (grows-reserve {s₀}) ; g₂ = grows-trans g₁ (grows-reserve {s₁})
        g₃ = grows-trans g₂ (grows-reserve {s₂}) ; g₄ = grows-trans g₃ (grows-reserve {s₃})
        g₅ = grows-trans g₄ (grows-reserve {s₄}) ; g₆ = grows-trans g₅ (grows-reserve {s₅})
        g₇ = grows-trans g₆ (grows-reserve {s₆}) ; g₈ = grows-trans g₇ (grows-reserve {s₇})
        g₉ = grows-trans g₈ (grows-reserve {s₈})
        k₉ = grows-trans g₉ (kg _ s₉)
        f₁ = grows-fill {s = s₀} _ g₀ k₉ ; f₂ = grows-fill {s = s₁} _ g₁ f₁ ; f₃ = grows-fill {s = s₂} _ g₂ f₂
        f₄ = grows-fill {s = s₃} _ g₃ f₃ ; f₅ = grows-fill {s = s₄} _ g₄ f₄ ; f₆ = grows-fill {s = s₅} _ g₅ f₅
        f₇ = grows-fill {s = s₆} _ g₆ f₆ ; f₈ = grows-fill {s = s₇} _ g₇ f₇
    in grows-fill {s = s₈} _ g₈ f₈

  muIn-g : ∀ lay w ns {kk} → KGN kk → ∀ σ → Grows σ (proj₂ (muIn lay w ns kk σ))
  muIn-g lay-cell w ns {kk} kg σ = let r = freshN 1 σ in pre-g (valloc (hd (proj₁ r)) (cellW lay-cell w) ∷ stN (hd (proj₁ r)) 0 ns) (kk (proj₁ r) (proj₂ r)) (grows-from refl (freshN-≤ 1 σ) (kg _ _))
  muIn-g lay-null w ns {kk} kg σ =
    branchJ-g (hd ns) 1
      {λ J σ₁ → vtag (hd (proj₁ (freshN 1 σ₁))) nullTag ⨾ jmp J (proj₁ (freshN 1 σ₁)) , proj₂ (freshN 1 σ₁)}
      {λ J σ₁ → seqI (valloc (hd (proj₁ (freshN 1 σ₁))) (cellW lay-null w) ∷ stN (hd (proj₁ (freshN 1 σ₁))) 0
                       (cellOrd (Data.List.take (w ∸ 1) (Data.List.drop 1 ns)))) (jmp J (proj₁ (freshN 1 σ₁))) , proj₂ (freshN 1 σ₁)}
      {kk} (λ J σ₁ → grows-same refl (freshN-≤ 1 σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ 1 σ₁)) kg σ

  muOut-g : ∀ lay w fr p {kk} → KGN kk → ∀ σ → Grows σ (proj₂ (muOut lay w fr p kk σ))
  muOut-g lay-cell w fr p {kk} kg σ = let r = freshN w σ in pre-g (ldN p 0 (proj₁ r) ++ freeIf fr p (cellW lay-cell w)) (kk (proj₁ r) (proj₂ r)) (grows-from refl (freshN-≤ w σ) (kg _ _))
  muOut-g lay-null w fr p {kk} kg σ =
    branchJ-g p w
      {λ J σ₁ → seqI (Data.List.map (λ n → vtag n nullTag) (proj₁ (freshN w σ₁))) (jmp J (proj₁ (freshN w σ₁))) , proj₂ (freshN w σ₁)}
      {λ J σ₁ → seqI (vtag (hd (proj₁ (freshN w σ₁))) consTag ∷ ldN p 0 (cellOrd (Data.List.drop 1 (proj₁ (freshN w σ₁))))
                       ++ freeIf fr p (cellW lay-null w)) (jmp J (proj₁ (freshN w σ₁))) , proj₂ (freshN w σ₁)}
      {kk} (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) kg σ

  -- two blocks of their own: two reserved, the first side, its fill, the second, its fill
  arms-g : ∀ t {f₀ f₁ : St → VCode ℕ × St} → (∀ σ → Grows σ (proj₂ (f₀ σ))) → (∀ σ → Grows σ (proj₂ (f₁ σ)))
         → ∀ σ → Grows σ (proj₂ (arms t f₀ f₁ σ))
  arms-g t {f₀} {f₁} g₀ g₁ σ =
    let s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        a₀ = f₀ s₂
        h₂ : Grows σ s₂
        h₂ = grows-trans (grows-reserve {σ}) (grows-reserve {s₁})
        f₃ = grows-fill {s = σ} (vblock [] (proj₁ a₀)) (grows-refl {σ}) (grows-trans h₂ (g₀ s₂))
        a₁ = f₁ (fill (length (St.blks σ)) (vblock [] (proj₁ a₀)) (proj₂ a₀))
    in grows-fill {s = s₁} (vblock [] (proj₁ a₁)) (grows-reserve {σ}) (grows-trans f₃ (g₁ _))

  -- (D803) the null-nil exchange's sides: the old node null, a cell
  xnNil-g : ∀ w l J σ → Grows σ (proj₂ (xnNil w l J (freshN w σ)))
  xnNil-g w l J σ =
    pre-g (Data.List.map (λ n → vtag n nullTag) (proj₁ (freshN w σ)))
          (muIn lay-null w l (λ r σ₃ → jmp J (r ++ proj₁ (freshN w σ)) , σ₃) (proj₂ (freshN w σ)))
          (grows-from refl (freshN-≤ w σ) (muIn-g lay-null w l {λ r σ₃ → jmp J (r ++ proj₁ (freshN w σ)) , σ₃} (λ r σ₃ → grows-refl) (proj₂ (freshN w σ))))

  xnCons-g : ∀ w p l J σ → Grows σ (proj₂ (xnCons w p l J (freshN w σ)))
  xnCons-g w p l J σ =
    pre-g (vtag (hd (proj₁ (freshN w σ))) consTag ∷ ldN p 0 (cellOrd (Data.List.drop 1 (proj₁ (freshN w σ)))))
          (arms (hd l) (λ σ₃ → xnFree w p J (proj₁ (freshN w σ)) (freshN 1 σ₃)) (xnKeep w p l J (proj₁ (freshN w σ))) (proj₂ (freshN w σ)))
          (grows-from refl (freshN-≤ w σ) (arms-g (hd l) {λ σ₃ → xnFree w p J (proj₁ (freshN w σ)) (freshN 1 σ₃)} {xnKeep w p l J (proj₁ (freshN w σ))} (λ σ₃ → grows-same refl (freshN-≤ 1 σ₃)) (λ σ₃ → grows-refl) (proj₂ (freshN w σ))))

  xchgL-g : ∀ lay w p l {k : Nm → Nm → St → VCode ℕ × St} → (∀ a b σ → Grows σ (proj₂ (k a b σ)))
          → ∀ σ → Grows σ (proj₂ (xchgL lay w p l k σ))
  xchgL-g lay-cell w p l {k} kg σ = let r = freshN w σ in pre-g (ldN (hd p) 0 (proj₁ r) ++ stN (hd p) 0 l) (k p (proj₁ r) (proj₂ r)) (grows-from refl (freshN-≤ w σ) (kg _ _ _))
  xchgL-g lay-null w p l {k} kg σ =
    branchJ-g (hd p) (suc w) {λ J σ₁ → xnNil w l J (freshN w σ₁)} {λ J σ₁ → xnCons w (hd p) l J (freshN w σ₁)}
      {λ js σ′ → k (Data.List.take 1 js) (Data.List.drop 1 js) σ′}
      (λ J σ₁ → xnNil-g w l J σ₁) (λ J σ₁ → xnCons-g w (hd p) l J σ₁) (λ js σ′ → kg (Data.List.take 1 js) (Data.List.drop 1 js) σ′) σ

  -- the null-nil copy: six blocks reserved, five filled, the continuation, the exit filled
  copyL-g : ∀ lay e w {kk} → KGN kk → ∀ σ → Grows σ (proj₂ (copyL lay e w kk σ))
  copyL-g lay-cell e w {kk} kg σ = copyV-g e w {kk} kg σ
  copyL-g lay-null e w {kk} kg σ =
    let s₀ = proj₂ (freshN (11 + ((w ∸ 1) + (w ∸ 1))) σ)
        s₁ = proj₂ (reserve s₀) ; s₂ = proj₂ (reserve s₁) ; s₃ = proj₂ (reserve s₂)
        s₄ = proj₂ (reserve s₃) ; s₅ = proj₂ (reserve s₄) ; s₆ = proj₂ (reserve s₅)
        g₀ : Grows σ s₀
        g₀ = grows-same refl (freshN-≤ (11 + ((w ∸ 1) + (w ∸ 1))) σ)
        g₁ = grows-trans g₀ (grows-reserve {s₀}) ; g₂ = grows-trans g₁ (grows-reserve {s₁})
        g₃ = grows-trans g₂ (grows-reserve {s₂}) ; g₄ = grows-trans g₃ (grows-reserve {s₃})
        g₅ = grows-trans g₄ (grows-reserve {s₄}) ; g₆ = grows-trans g₅ (grows-reserve {s₅})
        f₁ = grows-fill {s = s₀} _ g₀ g₆ ; f₂ = grows-fill {s = s₁} _ g₁ f₁ ; f₃ = grows-fill {s = s₂} _ g₂ f₂
        f₄ = grows-fill {s = s₃} _ g₃ f₃ ; f₅ = grows-fill {s = s₄} _ g₄ f₄
    in grows-fill {s = s₅} _ g₅ (grows-trans f₅ (kg _ _))

  -- a prim's code at its argument's names (`primC`: a node built, a layer read, else its instructions)
  primL-g : ∀ (r : List (VIns ℕ) × Nm × ℕ) {kk} → KGN kk → ∀ σ → St.fresh σ ≤ proj₂ (proj₂ r)
          → Grows σ (proj₂ (pre (proj₁ r) (kk (proj₁ (proj₂ r)) (record σ { fresh = proj₂ (proj₂ r) }))))
  primL-g r {kk} kg σ le = pre-g (proj₁ r) (kk (proj₁ (proj₂ r)) (record σ { fresh = proj₂ (proj₂ r) })) (grows-from refl le (kg _ _))

  primC-g : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (ev : PrimIn ds g) a {kk} → KGN kk
          → ∀ σ → Grows σ (proj₂ (primC ds g ev a kk σ))
  primC-g ds (lIn {F = F}) ev a {kk} kg σ   = muIn-g (muLay F) _ a {kk} kg σ
  primC-g ds (lOutμ {F = F}) ev a {kk} kg σ = muOut-g (muLay F) _ true (hd a) {kk} kg σ
  primC-g ds g@ρl ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@ρl⁻ ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@lul ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@lul⁻ ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@lassoc ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@lassoc⁻ ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@lswap ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@drop ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@linl ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@linr ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@ldist ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@(lclo F p) ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@(lconst v) ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@(lop s) ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@(llam b γ) ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@(llamω b γ) ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@(llamωᶜ b γ) ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds g@lunf ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds lid () a kg σ
  primC-g ds (_ ∘l _) () a kg σ
  primC-g ds (_ ⊗l _) () a kg σ
  primC-g ds dup () a kg σ
  primC-g ds g@(lcase f h) ev a {kk} kg σ = primL-g (lowP ds g ev a (St.fresh σ)) {kk} kg σ (lowP-≤ ds g ev a (St.fresh σ))
  primC-g ds lzero () a kg σ
  primC-g ds (lcata _ _ _) () a kg σ
  primC-g ds (lapp _) () a kg σ
  primC-g ds (lend _) () a kg σ
  primC-g ds (blift _) () a kg σ
  primC-g ds bcopy () a kg σ
  primC-g ds lev () a kg σ
  primC-g ds levω () a kg σ
  primC-g ds lout () a kg σ
  primC-g ds (liter _ _) () a kg σ

  primK-g : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (ev : PrimIn ds g) a {kk} → KGN kk
          → ∀ σ x → Grows σ (proj₂ (primK ds g ev a kk σ x))
  primK-g ds g ev a kg σ (ren r) = kg r σ
  primK-g ds g ev a {kk} kg σ code    = primC-g ds g ev a {kk} kg σ

  ----------------------------------------------------------------------
  -- (plan 0.159, ana Part B) G1's roll of a known side; the while's pieces
  ----------------------------------------------------------------------

  rollPick-g : ∀ lay w s ns {kr} {gen : St → VCode ℕ × St} → KGN kr → (∀ σ → Grows σ (proj₂ (gen σ)))
             → ∀ σ → Grows σ (proj₂ (rollPick lay w s ns kr gen σ))
  rollPick-g lay-null w false ns {kr} kg gg σ =
    pre-g (vtag (hd (proj₁ (freshN 1 σ))) nullTag ∷ []) (kr (proj₁ (freshN 1 σ)) (proj₂ (freshN 1 σ)))
          (grows-from refl (freshN-≤ 1 σ) (kg _ _))
  rollPick-g lay-null w true ns {kr} {gen} kg gg σ =
    if-g (length ns Data.Nat.≡ᵇ (w ∸ 1))
      (pre (valloc (hd (proj₁ (freshN 1 σ))) (cellW lay-null w) ∷ stN (hd (proj₁ (freshN 1 σ))) 0 (cellOrd ns))
           (kr (proj₁ (freshN 1 σ)) (proj₂ (freshN 1 σ))))
      (gen σ)
      (pre-g (valloc (hd (proj₁ (freshN 1 σ))) (cellW lay-null w) ∷ stN (hd (proj₁ (freshN 1 σ))) 0 (cellOrd ns))
             (kr (proj₁ (freshN 1 σ)) (proj₂ (freshN 1 σ))) (grows-from refl (freshN-≤ 1 σ) (kg _ _)))
      (gg σ)
  rollPick-g lay-cell w s ns kg gg σ = gg σ

  rollAt-g : ∀ {Γ X Y} (t : LTm Γ X Y) (v : RollV t) s ns {kr} {gen : St → VCode ℕ × St} → KGN kr → (∀ σ → Grows σ (proj₂ (gen σ)))
           → ∀ σ → Grows σ (proj₂ (rollAt t v s ns kr gen σ))
  rollAt-g _ (rv-in {F = F}) s ns kg gg σ = rollPick-g (muLay F) (wsz (LF∙ F (μt F))) s ns kg gg σ
  rollAt-g _ rv-o            s ns kg gg σ = gg σ

  armNamesV-g : ∀ {sh T} {c : Codeᴵ sh T} (v : Once.LinCore.VCode.Compile.While.ArmV fmt bw c) nP σ → Grows σ (proj₂ (armNamesV v nP σ))
  armNamesV-g (Once.LinCore.VCode.Compile.While.around _ _) nP σ =
    ite-p (λ r → Grows σ (proj₂ r)) (Once.LinCore.VCode.Compile.While.uniqN fmt bw (flatN nP)) grows-refl (grows-same (freshS-blks nP σ) (freshS-≤ nP σ))
  armNamesV-g (Once.LinCore.VCode.Compile.While.aout _ _)   nP σ = grows-same (freshS-blks nP σ) (freshS-≤ nP σ)
  armNamesV-g Once.LinCore.VCode.Compile.While.ano          nP σ = grows-same (freshS-blks nP σ) (freshS-≤ nP σ)

  armNames-g : ∀ {sh T} (c : Codeᴵ sh T) nP σ → Grows σ (proj₂ (armNames c nP σ))
  armNames-g c = armNamesV-g (Once.LinCore.VCode.Compile.While.armV fmt bw c)

  -- the arm blocks: reserved, at or past the case's first
  rsvW-g : ∀ tw σ → Grows σ (rsvW tw σ)
  rsvW-g nothing σ = grows-trans (grows-reserve {σ}) (grows-reserve {proj₂ (reserve σ)})
  rsvW-g (just _) σ =
    let s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁) ; s₃ = proj₂ (reserve s₂)
    in grows-trans (grows-reserve {σ}) (grows-trans (grows-reserve {s₁}) (grows-trans (grows-reserve {s₂}) (grows-reserve {s₃})))

  armLs-≥ : ∀ tw L0 → L0 ≤ proj₁ (armLs tw L0) × L0 ≤ proj₂ (armLs tw L0)
  armLs-≥ nothing      L0 = ≤-refl , n≤1+n L0
  armLs-≥ (just true)  L0 = ≤-refl , m≤n+m L0 2
  armLs-≥ (just false) L0 = m≤n+m L0 2 , ≤-refl

  PlanUp : ℕ → Maybe (ℕ × ℕ × Bool) → Set
  PlanUp m nothing             = ⊤
  PlanUp m (just (lp , lb , _)) = m ≤ lp × m ≤ lb

  planA-≥ : ∀ tw L0 → PlanUp L0 (planA tw L0)
  planA-≥ nothing   L0 = tt
  planA-≥ (just cf) L0 = n≤1+n L0 , m≤n+m L0 3

  twoAt-g : ∀ {a} l lp lb ps c re σ d k → length (St.blks a) ≤ l → length (St.blks a) ≤ lp → length (St.blks a) ≤ lb → Grows a σ
          → (∀ σ′ → Grows σ′ (proj₂ (re σ′))) → Grows a (twoAt l lp lb ps c re σ d k)
  twoAt-g l lp lb ps c re σ d k le₁ le₂ le₃ g rg =
    let g₁ = grows-fillAt l _ le₁ (grows-freshN 1 (grows-freshN 1 g))
        g₂ = grows-fillAt lp _ le₂ g₁
    in grows-fillAt lb _ le₃ (grows-trans g₂ (rg _))

  twoGo-g : ∀ {a} l lp lb ps c re σ xs b → length (St.blks a) ≤ l → length (St.blks a) ≤ lp → length (St.blks a) ≤ lb → Grows a σ
          → (∀ σ′ → Grows σ′ (proj₂ (re σ′))) → Grows a (twoGo l lp lb ps c re σ xs b)
  twoGo-g l lp lb ps c re σ ((d , k) ∷ []) false le₁ le₂ le₃ g rg =
    ite-st-g (Once.LinCore.VCode.Compile.While.uniqN fmt bw (ps ++ d ∷ [])) _ _
      (twoAt-g l lp lb ps c re σ d k le₁ le₂ le₃ g rg) (grows-fillAt l _ le₁ g)
  twoGo-g l lp lb ps c re σ []             b     le₁ le₂ le₃ g rg = grows-fillAt l _ le₁ g
  twoGo-g l lp lb ps c re σ ((d , k) ∷ []) true  le₁ le₂ le₃ g rg = grows-fillAt l _ le₁ g
  twoGo-g l lp lb ps c re σ (_ ∷ _ ∷ _)    b     le₁ le₂ le₃ g rg = grows-fillAt l _ le₁ g

  fillA-g : ∀ {a} tw side l ps c re σ → length (St.blks a) ≤ l → PlanUp (length (St.blks a)) tw → Grows a σ
          → (∀ σ′ → Grows σ′ (proj₂ (re σ′))) → Grows a (fillA tw side l ps c re σ)
  fillA-g (just (lp , lb , cf)) side l ps c re σ le (le₂ , le₃) g rg =
    ite-st-g (cf Data.Bool.∧ side Data.Bool.∨ Data.Bool.not cf Data.Bool.∧ Data.Bool.not side) _ _
      (twoGo-g l lp lb ps c re σ (Once.LinCore.VCode.Compile.While.allocsK fmt bw c) (Once.LinCore.VCode.Compile.While.freesK fmt bw c) le le₂ le₃ g rg)
      (grows-fillAt l _ le g)
  fillA-g nothing side l ps c re σ le _ g rg = grows-fillAt l _ le g

  movesT-g : ∀ {sh} (nC : Nms sh) t as (nA : Nms sh) σ → (∀ n σ′ → Grows σ′ (proj₂ (t n σ′))) → Grows σ (proj₂ (movesT nC t as nA σ))
  movesT-g nC t as nA σ tg =
    let mv = Data.List.filterᵇ (λ p → Data.Bool.not (proj₁ p Data.Nat.≡ᵇ proj₂ p)) (Data.List.zip (flatN nC) as)
    in if-g (Data.Bool.ListAction.any (λ p → Data.Bool.ListAction.any (λ q → proj₁ q Data.Nat.≡ᵇ proj₂ p) mv) mv) (t nA σ)
         (pre (Data.List.map (λ p → vmov (proj₁ p) (proj₂ p)) mv) (t nC σ)) (tg nA σ)
         (pre-g (Data.List.map (λ p → vmov (proj₁ p) (proj₂ p)) mv) (t nC σ) (tg nC σ))

  lowI-g : ∀ {sh sh′} (nm : Nms sh) (i : Insᴵ sh sh′) (ev : IIn i) {k : Kont sh′} → KG k
         → ∀ σ → Grows σ (proj₂ (lowI nm i ev k σ))
  lowC-g : ∀ {sh T} (nm : Nms sh) (c : Codeᴵ sh T) (ev : CIn c) {k : Kont T} → KG k
         → ∀ σ → Grows σ (proj₂ (lowC nm c ev k σ))
  -- (plan 0.159 arm 3, foldl) the accumulator site (`lowS`), stage by stage: the default, else one call
  lowS-g : ∀ {sh sh′ T} (nm : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ei : IIn i) (ec : CIn c) {k : Kont T} → KG k
         → ∀ σ → Grows σ (proj₂ (lowS nm i c ei ec k σ))
  siteA-g : ∀ {Es A B S T} (nm : Nms (Es ∣ (A ⊗t B) ∷ S)) (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (ec : CIn c) {k : Kont T} → KG k
          → ∀ σ {d : VCode ℕ × St} → Grows σ (proj₂ d) → Grows σ (proj₂ (siteA nm c ec k σ d))
  siteB-g : ∀ {Es B S T σ′} (nm : Nms (BSig.top σ′ ⊳ Es ∣ _ ∷ S)) (κ : Key σ′) (κ∈ : (σ′ , κ) ∈ allK U)
            (c : Codeᴵ (BSig.top σ′ ⊳ Es ∣ BSig.cod σ′ ∷ B ∷ S) T) (ec : CIn c) {k : Kont T} → KG k
          → ∀ σ {d : VCode ℕ × St} → Grows σ (proj₂ d) → Grows σ (proj₂ (siteB nm κ κ∈ c ec k σ d))
  siteC-g : ∀ {Es X C B S T σ′} (nm : Nms (Es ∣ (X ⊗t B) ∷ S)) (ew : Nm) (κ : Key σ′) (j : ℕ)
            (c : Codeᴵ (Es ∣ C ∷ B ∷ S) T) (ec : CIn c) {k : Kont T} → KG k
          → ∀ σ {d : VCode ℕ × St} → Grows σ (proj₂ d) → Grows σ (proj₂ (siteC nm ew κ j c ec k σ d))
  lowSV-g : ∀ {sh sh′ T} (nm : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ei : IIn i) (ec : CIn c) {k : Kont T} → KG k
          → ∀ σ (v : UpV i) → Grows σ (proj₂ (lowSV nm i c ei ec k σ v))
  siteAV-g : ∀ {Es A B S T} (nm : Nms (Es ∣ (A ⊗t B) ∷ S)) (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (ec : CIn c) {k : Kont T} → KG k
           → ∀ σ {d : VCode ℕ × St} → Grows σ (proj₂ d) → (v : CaV c) → Grows σ (proj₂ (siteAV nm c ec k σ d v))
  siteBV-g : ∀ {Es B S T σ′} (nm : Nms (BSig.top σ′ ⊳ Es ∣ _ ∷ S)) (κ : Key σ′) (κ∈ : (σ′ , κ) ∈ allK U)
             (c : Codeᴵ (BSig.top σ′ ⊳ Es ∣ BSig.cod σ′ ∷ B ∷ S) T) (ec : CIn c) {k : Kont T} → KG k
           → ∀ σ {d : VCode ℕ × St} → Grows σ (proj₂ d) → (v : SgV σ′) → Grows σ (proj₂ (siteBV nm κ κ∈ c ec k σ d v))
  siteCV-g : ∀ {Es X C B S T σ′} (nm : Nms (Es ∣ (X ⊗t B) ∷ S)) (ew : Nm) (κ : Key σ′) (j : ℕ)
             (c : Codeᴵ (Es ∣ C ∷ B ∷ S) T) (ec : CIn c) {k : Kont T} → KG k
           → ∀ σ {d : VCode ℕ × St} → Grows σ (proj₂ d) → (v : PoV c) → Grows σ (proj₂ (siteCV nm ew κ j c ec k σ d v))
  siteK-g : ∀ {Es X B S R T} (nm : Nms (Es ∣ (X ⊗t B) ∷ S)) (ew : Nm) (j : ℕ) (c : Codeᴵ (Es ∣ R ∷ S) T) (ec : CIn c) {k : Kont T} → KG k
          → ∀ σ (m : Maybe (VFun ℕ)) {d : VCode ℕ × St} → Grows σ (proj₂ d) → Grows σ (proj₂ (siteK nm ew j c ec k σ m d))
  lowSI-g : ∀ {sh sh′ T} (nm : Nms sh) (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (ei : IIn i) (ec : CIn c) {k : Kont T} → KG k
          → ∀ σ (v : InjV i c) → Grows σ (proj₂ (lowSI nm i c ei ec k σ v))
  plainL-g : ∀ {E Es A B S} (nm : Nms (E ∷ Es ∣ A ∷ S)) (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ev : CIn c)
             {k : Kont (E ∷ Es ∣ B ∷ S)} → KG k → ∀ σ → Grows σ (proj₂ (plainL nm c ev k σ))
  whileW-g : ∀ {E Es A B S} (nm : Nms (E ∷ Es ∣ A ∷ S)) (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ev : CIn c)
             {k : Kont (E ∷ Es ∣ B ∷ S)} → KG k → ∀ σ tp b → Grows σ (proj₂ (whileW nm c ev k σ tp b))
  lowT₁-g : ∀ {E Es A B S sh} tw {x : Kont (E ∷ Es ∣ B ∷ S)} → KG x →
            (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (nm : Nms sh)
            (c : Codeᴵ sh (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ec : CIn c) → ∀ σ → Grows σ (proj₂ (lowT₁ tw x cR evR nC nm c ec σ))
  lowT₂-g : ∀ {sh T} (l₁ l₂ : ℕ) (nm : Nms sh) (c : Codeᴵ sh T) (ec : CIn c) σ → Grows σ (proj₂ (lowT₂ l₁ l₂ nm c ec σ))
  lowArm-g : ∀ {E Es A B S sh} (l₁ l₂ : ℕ) {x : Kont (E ∷ Es ∣ B ∷ S)} → KG x →
             (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (n : Nms sh)
             (c : Codeᴵ sh (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ec : CIn c) → ∀ σ → Grows σ (proj₂ (lowArm l₁ l₂ x cR evR nC n c ec σ))
  lowArmI-g : ∀ {E Es A B S sh sh′} (l₁ l₂ : ℕ) {x : Kont (E ∷ Es ∣ B ∷ S)} → KG x →
              (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (n : Nms sh)
              (i : Insᴵ sh sh′) (c : Codeᴵ sh′ (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ei : IIn i) (ec : CIn c) (f : FinS i) → ∀ σ
            → Grows σ (proj₂ (lowArmI l₁ l₂ x cR evR nC n i c ei ec f σ))
  lowArmJ-g : ∀ {E Es A B S sh sh′} (l₁ l₂ : ℕ) {x : Kont (E ∷ Es ∣ B ∷ S)} → KG x →
              (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (evR : CIn cR) (nC : Nms (E ∷ Es ∣ A ∷ S)) (n : Nms sh)
              (i : Insᴵ sh sh′) (c : Codeᴵ sh′ (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ei : IIn i) (ec : CIn c) (v : InjV i c) → ∀ σ
            → Grows σ (proj₂ (lowArmJ l₁ l₂ x cR evR nC n i c ei ec v σ))

  lowI-g nm unpair ev kg σ = kg _ σ
  lowI-g nm pair ev kg σ = kg _ σ
  lowI-g nm swap ev kg σ = kg _ σ
  lowI-g nm unit ev kg σ = kg _ σ
  lowI-g nm (prim ds g) ev {k} kg σ =
    primK-g ds g ev (hdA (Nms.opdN nm)) {λ r → k (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm)))} (λ r → kg _) σ (renP g (hdA (Nms.opdN nm)))
  lowI-g nm untag ev kg σ = kg _ σ
  lowI-g nm untag₁ ev kg σ = kg _ σ
  lowI-g nm tag₁ ev kg σ = kg _ σ
  lowI-g nm elend ev kg σ = kg _ σ
  lowI-g nm eunlend ev kg σ = kg _ σ
  lowI-g nm elift ev kg σ = kg _ σ
  lowI-g nm efst ev kg σ = kg _ σ
  lowI-g nm esnd ev kg σ = kg _ σ
  lowI-g nm (eout {F = F}) ev {k} kg σ =
    muOut-g (muLay F) (wsz (LF∙ F (μt F))) false (hd (hdA (Nms.envN nm))) {λ r → k ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm)} (λ r → kg _) σ
  lowI-g nm (eoutq {F = F}) ev {k} kg σ =
    muOut-g (muLay F) (wsz (LF∙ F (μt F))) false (hd (hdA (Nms.envN nm))) {λ r → k ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm)} (λ r → kg _) σ
  lowI-g nm eapp ev kg σ = kg _ σ
  lowI-g nm epop ev kg σ = kg _ σ
  lowI-g nm eword ev kg σ = kg _ σ
  lowI-g nm (epair p q) ev kg σ = kg _ σ
  lowI-g nm (call {bsig nothing A B} κ) κ∈ kg σ = callN-g nm κ (idx κ∈) kg σ (flatK? κ)
  lowI-g nm (call {bsig (just E) A B} κ) κ∈ kg σ = callJ-g nm κ (idx κ∈) kg σ (flatK? κ)
  lowI-g nm (icall {B = B}) ev {k} kg σ = callK-g (vcallc (hd (topO nm)) 4 (topO nm)) (wsz B) {λ rs → k (withTop nm rs)} (λ rs → kg _) σ
  lowI-g nm (icallω {B = B}) ev {k} kg σ = callK-g (vcallc (hd (topE nm)) 1 (topE nm ++ topO nm)) (wsz B) {λ rs → k (withTop nm rs)} (λ rs → kg _) σ
  lowI-g nm oncify ev kg σ = kg _ σ
  lowI-g nm (xchg {F = F} {L = L} e) ev {k} kg σ =
    xchgL-g (muLay F) (wsz L) (hdA (Nms.opdN nm)) (hdA (tlA (Nms.opdN nm)))
            {λ p′ old σ′ → k (Nms.envN nm ∥ₙ (p′ ∷ old ∷ tlA (tlA (Nms.opdN nm)))) σ′} (λ p′ old σ′ → kg _ σ′) σ
  lowI-g nm (iobs ds {F = F}) ev {k} kg σ = callK-g (vcallc (hd (topO nm)) 1 (topO nm)) (wsz (LF∙ F (Nu F))) {λ rs → k (withTop nm rs)} (λ rs → kg _) σ
  lowI-g nm ccopy ev {k} kg σ = callK-g (vcallc (hd (topE nm)) 2 (topE nm)) 1 {λ rs → k (withTop nm rs)} (λ rs → kg _) σ
  lowI-g nm ncopy ev {k} kg σ = callK-g (vcallc (hd (topE nm)) 2 (topE nm)) 1 {λ rs → k (withTop nm rs)} (λ rs → kg _) σ
  lowI-g nm (lcopy {F = F} l) ev {k} kg σ = copyL-g (muLay F) (hd (topE nm)) (wsz (LF∙ F (μt F))) {λ rs → k (withTop nm rs)} (λ rs → kg _) σ
  lowI-g nm cfree ev {k} kg σ = kg _ σ
  lowI-g nm nfree ev {k} kg σ = kg _ σ
  lowI-g nm open1 ev kg σ = grows-refl
  lowI-g nm openω ev kg σ = grows-refl
  lowI-g nm nopen ev kg σ = grows-refl
  lowI-g nm copen ev kg σ = grows-refl
  -- (D741) a copy's reclose: five fresh names, the cell built
  lowI-g nm (reclose {X = X}) ev {k} kg σ =
    let r = freshN 5 σ in pre-g (recloseIs (hd (topE nm)) (wsz X) (topO nm) (proj₁ r)) (k (withTop nm (hd (proj₁ r) ∷ [])) (proj₂ r))
                                (grows-from refl (freshN-≤ 5 σ) (kg _ _))
  lowI-g nm fopen ev kg σ = grows-refl
  lowI-g nm stuck ev kg σ = grows-refl
  -- the loop: plain, else a while
  lowI-g nm (loop {cnt = cnt} c) ev {k} kg σ =
    if-g (cnt Data.Bool.∧ canWhile c) (whileW nm c ev k σ (twoPlan c) (outsC c Data.Nat.≡ᵇ 1)) (plainL nm c ev k σ)
         (whileW-g nm c ev {k} kg σ (twoPlan c) (outsC c Data.Nat.≡ᵇ 1)) (plainL-g nm c ev {k} kg σ)

  lowC-g nm end ev kg σ = kg nm σ
  lowC-g nm halted ev kg σ = grows-refl
  lowC-g nm (i ⨾ c) (ei , ec) {k} kg σ = lowS-g nm i c ei ec kg σ
  lowC-g nm (case {A = A} {B} c₁ c₂) (e₁ , e₂) {k} kg σ =
    let ab = topO nm ; s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        a₁ = lowC (withTop nm (payload A ab)) c₁ e₁ k s₂
        g₁ : Grows σ s₁
        g₁ = grows-reserve {σ}
        g₂ = grows-trans g₁ (grows-reserve {s₁})
        h₁ = grows-trans g₂ (lowC-g (withTop nm (payload A ab)) c₁ e₁ kg s₂)
        f₁ = grows-fill {s = σ} (vblock [] (proj₁ a₁)) (grows-refl {σ}) h₁
        σ₁ = fill (length (St.blks σ)) (vblock [] (proj₁ a₁)) (proj₂ a₁)
        h₂ = grows-trans f₁ (lowC-g (withTop nm (payload B ab)) c₂ e₂ kg σ₁)
    in grows-fill {s = s₁} _ g₁ h₂
  lowC-g nm (ecase {E₁} {E₂} c₁ c₂) (e₁ , e₂) {k} kg σ =
    let e = topE nm ; s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        n₁ = (payload E₁ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm
        n₂ = (payload E₂ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm
        a₁ = lowC n₁ c₁ e₁ k s₂
        g₁ : Grows σ s₁
        g₁ = grows-reserve {σ}
        g₂ = grows-trans g₁ (grows-reserve {s₁})
        h₁ = grows-trans g₂ (lowC-g n₁ c₁ e₁ kg s₂)
        f₁ = grows-fill {s = σ} (vblock [] (proj₁ a₁)) (grows-refl {σ}) h₁
        σ₁ = fill (length (St.blks σ)) (vblock [] (proj₁ a₁)) (proj₂ a₁)
        h₂ = grows-trans f₁ (lowC-g n₂ c₂ e₂ kg σ₁)
    in grows-fill {s = s₁} _ g₁ h₂

  lowS-g nm i c ei ec kg σ = lowSV-g nm i c ei ec kg σ (upV i)

  lowSV-g nm _ c e₀ ec {k} kg σ up-u = siteA-g nm c ec kg σ (lowI-g nm unpair e₀ {λ nm′ σ′ → lowC nm′ c ec k σ′} (λ nm′ σ′ → lowC-g nm′ c ec kg σ′) σ)
  lowSV-g nm i c ei ec {k} kg σ up-o = lowSI-g nm i c ei ec kg σ (injV i c)

  lowSI-g nm _ _ ei (e₁ , e₂) kg σ (iv-l {c₁ = c₁}) = lowC-g nm c₁ e₁ kg σ
  lowSI-g nm _ _ ei (e₁ , e₂) kg σ (iv-r {c₂ = c₂}) = lowC-g nm c₂ e₂ kg σ
  lowSI-g nm i _ ei (et , ec) {k} kg σ (iv-in {ds′ = ds′} {s = s} {t = t} {c = c} _) =
    rollAt-g t (rollV t) s (hdA (Nms.opdN nm)) {λ r σ′ → lowC (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec k σ′}
      {lowI nm i ei (λ nm′ σ′ → lowC nm′ (prim ds′ t ⨾ c) (et , ec) k σ′)}
      (λ r σ′ → lowC-g (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec kg σ′)
      (λ σ′ → lowI-g nm i ei {λ nm′ σ″ → lowC nm′ (prim ds′ t ⨾ c) (et , ec) k σ″} (λ nm′ σ″ → lowC-g nm′ (prim ds′ t ⨾ c) (et , ec) kg σ″) σ′) σ
  lowSI-g nm i c ei ec {k} kg σ iv-o = lowI-g nm i ei {λ nm′ σ′ → lowC nm′ c ec k σ′} (λ nm′ σ′ → lowC-g nm′ c ec kg σ′) σ

  -- the loop: its head and exit reserved, the round lowered, the head filled, the continuation, the exit filled
  plainL-g {E} {Es} {A} {B} {S} nm c ev {k} kg σ =
    let s₁ = proj₂ (reserve σ) ; s₂ = proj₂ (reserve s₁)
        r₃ = freshS nm s₂ ; hn = proj₁ r₃
        r₄ = lowC hn c ev (dispK {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))) (proj₂ r₃)
        g₁ : Grows σ s₁
        g₁ = grows-reserve {σ}
        g₂ = grows-trans g₁ (grows-reserve {s₁})
        g₃ = grows-trans g₂ (grows-same (freshS-blks nm s₂) (freshS-≤ nm s₂))
        g₄ = grows-trans g₃ (lowC-g hn c ev (dispK-g {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))) (proj₂ r₃))
        f₄ = grows-fill {s = σ} (vblock (flatN hn) (proj₁ r₄)) (grows-refl {σ}) g₄
        σ₄ = fill (length (St.blks σ)) (vblock (flatN hn) (proj₁ r₄)) (proj₂ r₄)
        r₅ = freshS {E ∷ Es ∣ B ∷ S} (withTop hn (Data.List.replicate (wsz B) 0)) σ₄
        g₅ = grows-trans f₄ (grows-same (freshS-blks (withTop {B = B} hn (Data.List.replicate (wsz B) 0)) σ₄) (freshS-≤ (withTop {B = B} hn (Data.List.replicate (wsz B) 0)) σ₄))
        r₆ = k (proj₁ r₅) (proj₂ r₅)
        g₆ = grows-trans g₅ (kg (proj₁ r₅) (proj₂ r₅))
    in grows-fill {s = s₁} {b = proj₂ r₆} (vblock (flatN (proj₁ r₅)) (proj₁ r₆)) g₁ g₆

  whileW-g nm c ev kg σ nothing true = lowT₁-g nothing kg c ev nm nm c ev σ
  whileW-g {B = B} nm c ev {k} kg σ nothing false =
    let r₃ = reserve σ ; x = proj₁ r₃
        r₄ = lowT₁ nothing (λ nB σ′ → jmp x (flatN nB) , σ′) c ev nm nm c ev (proj₂ r₃)
        g₄ = grows-trans (grows-reserve {σ}) (lowT₁-g nothing {λ nB σ′ → jmp x (flatN nB) , σ′} (λ nB σ′ → grows-refl) c ev nm nm c ev (proj₂ r₃))
        xm = withTop {B = B} nm (Data.List.replicate (wsz B) 0)
        r₅ = freshS xm (proj₂ r₄) ; xn = proj₁ r₅
        g₅ = grows-trans g₄ (grows-same (freshS-blks xm (proj₂ r₄)) (freshS-≤ xm (proj₂ r₄)))
        r₆ = k xn (proj₂ r₅)
        g₆ = grows-trans g₅ (kg xn (proj₂ r₅))
    in grows-fill {s = σ} {b = proj₂ r₆} (vblock (flatN xn) (proj₁ r₆)) (grows-refl {σ}) g₆
  whileW-g nm c ev kg σ (just cf) b = lowT₁-g (just cf) kg c ev nm nm c ev σ

  lowT₁-g tw {x} kx cR evR nC nm (i ⨾ c) (ei , ec) σ =
    lowI-g nm i ei {λ nm′ σ′ → lowT₁ tw x cR evR nC nm′ c ec σ′} (λ nm′ σ′ → lowT₁-g tw kx cR evR nC nm′ c ec σ′) σ
  lowT₁-g tw {x} kx cR evR nC nm (case {A = X} {B = Y} c₁ c₂) (e₁ , e₂) σ =
    let L0 = length (St.blks σ) ; l₁ = proj₁ (armLs tw L0) ; l₂ = proj₂ (armLs tw L0)
        le₁ = proj₁ (armLs-≥ tw L0) ; le₂ = proj₂ (armLs-≥ tw L0) ; pu = planA-≥ tw L0
        s₀ = rsvW tw σ ; g₀ = rsvW-g tw σ
        r₁ = armNames c₁ (withTop {B = X} nm (payload X (topO nm))) s₀ ; n₁ = proj₁ r₁
        g₁ = grows-trans g₀ (armNames-g c₁ (withTop {B = X} nm (payload X (topO nm))) s₀)
        b₁ = lowArm l₁ l₂ x cR evR nC n₁ c₁ e₁ (proj₂ r₁)
        h₁ = grows-trans g₁ (lowArm-g l₁ l₂ kx cR evR nC n₁ c₁ e₁ (proj₂ r₁))
        σ₁ = fillA (planA tw L0) true l₁ (flatN n₁) (sinkA (proj₁ b₁)) (sinkR (lowArm l₁ l₂ x cR evR nC n₁ c₁ e₁)) (proj₂ b₁)
        f₁ = fillA-g (planA tw L0) true l₁ (flatN n₁) (sinkA (proj₁ b₁)) (sinkR (lowArm l₁ l₂ x cR evR nC n₁ c₁ e₁)) (proj₂ b₁) le₁ pu h₁
                     (λ σ′ → lowArm-g l₁ l₂ kx cR evR nC n₁ c₁ e₁ σ′)
        r₂ = armNames c₂ (withTop {B = Y} nm (payload Y (topO nm))) σ₁ ; n₂ = proj₁ r₂
        g₂ = grows-trans f₁ (armNames-g c₂ (withTop {B = Y} nm (payload Y (topO nm))) σ₁)
        b₂ = lowArm l₁ l₂ x cR evR nC n₂ c₂ e₂ (proj₂ r₂)
        h₂ = grows-trans g₂ (lowArm-g l₁ l₂ kx cR evR nC n₂ c₂ e₂ (proj₂ r₂))
    in fillA-g (planA tw L0) false l₂ (flatN n₂) (sinkA (proj₁ b₂)) (sinkR (lowArm l₁ l₂ x cR evR nC n₂ c₂ e₂)) (proj₂ b₂) le₂ pu h₂
               (λ σ′ → lowArm-g l₁ l₂ kx cR evR nC n₂ c₂ e₂ σ′)
  lowT₁-g tw kx cR evR nC nm end ec σ = grows-refl
  lowT₁-g tw kx cR evR nC nm halted ec σ = grows-refl
  lowT₁-g tw kx cR evR nC nm (ecase c₁ c₂) ec σ = grows-refl

  lowT₂-g l₁ l₂ nm (i ⨾ c) (ei , ec) σ =
    lowI-g nm i ei {λ nm′ σ′ → lowT₂ l₁ l₂ nm′ c ec σ′} (λ nm′ σ′ → lowT₂-g l₁ l₂ nm′ c ec σ′) σ
  lowT₂-g l₁ l₂ nm (case c₁ c₂) ec σ = grows-refl
  lowT₂-g l₁ l₂ nm end ec σ = grows-refl
  lowT₂-g l₁ l₂ nm halted ec σ = grows-refl
  lowT₂-g l₁ l₂ nm (ecase c₁ c₂) ec σ = grows-refl

  lowArm-g l₁ l₂ kx cR evR nC n (i ⨾ c) (ei , ec) σ = lowArmI-g l₁ l₂ kx cR evR nC n i c ei ec (finS i) σ
  lowArm-g l₁ l₂ kx cR evR nC n end ec σ = grows-refl
  lowArm-g l₁ l₂ kx cR evR nC n halted ec σ = grows-refl
  lowArm-g l₁ l₂ kx cR evR nC n (case c₁ c₂) ec σ = grows-refl
  lowArm-g l₁ l₂ kx cR evR nC n (ecase c₁ c₂) ec σ = grows-refl

  lowArmI-g {B = B} l₁ l₂ {x} kx cR evR nC n i c ei ec fin-l σ =
    if-g (isPops c) (lowC (withTop n (topO n)) c ec (λ nE σ′ → x (withTop {B = B} nE (topO nE)) σ′) σ)
         (lowArmJ l₁ l₂ x cR evR nC n i c ei ec (injV i c) σ)
         (lowC-g (withTop n (topO n)) c ec {λ nE σ′ → x (withTop {B = B} nE (topO nE)) σ′} (λ nE σ′ → kx _ σ′) σ)
         (lowArmJ-g l₁ l₂ kx cR evR nC n i c ei ec (injV i c) σ)
  lowArmI-g {A = A} l₁ l₂ {x} kx cR evR nC n i c ei ec fin-r σ =
    if-g (isPops c)
         (lowC (withTop n (topO n)) c ec
           (λ nA σ′ → movesT nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN (withTop {B = A} nA (topO nA))) (withTop {B = A} nA (topO nA)) σ′) σ)
         (lowArmJ l₁ l₂ x cR evR nC n i c ei ec (injV i c) σ)
         (lowC-g (withTop n (topO n)) c ec
           {λ nA σ′ → movesT nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN (withTop {B = A} nA (topO nA))) (withTop {B = A} nA (topO nA)) σ′}
           (λ nA σ′ → movesT-g nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN (withTop {B = A} nA (topO nA))) (withTop {B = A} nA (topO nA)) σ′
                        (λ n′ σ″ → lowT₂-g l₁ l₂ n′ cR evR σ″)) σ)
         (lowArmJ-g l₁ l₂ kx cR evR nC n i c ei ec (injV i c) σ)
  lowArmI-g l₁ l₂ {x} kx cR evR nC n i c ei ec fin-o σ =
    lowI-g n i ei {λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′} (λ n′ σ′ → lowArm-g l₁ l₂ kx cR evR nC n′ c ec σ′) σ

  lowArmJ-g l₁ l₂ {x} kx cR evR nC n i _ ei (et , ec′) (iv-in {ds′ = ds′} {s = s} {t = t} {c = c′} _) σ =
    rollAt-g t (rollV t) s (hdA (Nms.opdN n)) {λ r σ′ → lowArm l₁ l₂ x cR evR nC (Nms.envN n ∥ₙ (r ∷ tlA (Nms.opdN n))) c′ ec′ σ′}
      {lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ (prim ds′ t ⨾ c′) (et , ec′) σ′)}
      (λ r σ′ → lowArm-g l₁ l₂ kx cR evR nC (Nms.envN n ∥ₙ (r ∷ tlA (Nms.opdN n))) c′ ec′ σ′)
      (λ σ′ → lowI-g n i ei {λ n′ σ″ → lowArm l₁ l₂ x cR evR nC n′ (prim ds′ t ⨾ c′) (et , ec′) σ″}
                (λ n′ σ″ → lowArm-g l₁ l₂ kx cR evR nC n′ (prim ds′ t ⨾ c′) (et , ec′) σ″) σ′) σ
  lowArmJ-g {sh′ = sh′} l₁ l₂ {x} kx cR evR nC n i c ei ec iv-l σ =
    lowI-g n i ei {λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′} (λ (n′ : Nms sh′) σ′ → lowArm-g l₁ l₂ {x} kx cR evR nC n′ c ec σ′) σ
  lowArmJ-g {sh′ = sh′} l₁ l₂ {x} kx cR evR nC n i c ei ec iv-r σ =
    lowI-g n i ei {λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′} (λ (n′ : Nms sh′) σ′ → lowArm-g l₁ l₂ {x} kx cR evR nC n′ c ec σ′) σ
  lowArmJ-g l₁ l₂ {x} kx cR evR nC n i c ei ec iv-o σ =
    lowI-g n i ei {λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′} (λ n′ σ′ → lowArm-g l₁ l₂ kx cR evR nC n′ c ec σ′) σ

  siteA-g nm c ec kg σ dg = siteAV-g nm c ec kg σ dg (caV c)

  siteAV-g nm _ ec kg σ dg (ca-k κ c) = siteB-g nm κ (proj₁ ec) c (proj₂ ec) kg σ dg
  siteAV-g nm c ec kg σ dg ca-o     = dg

  siteB-g {σ′ = s} nm κ κ∈ c ec kg σ dg = siteBV-g nm κ κ∈ c ec kg σ dg (sgV s)

  siteBV-g nm κ κ∈ c ec kg σ dg (sg-j E X C) = siteC-g nm (topE nm) κ (idx κ∈) c ec kg σ dg
  siteBV-g nm κ κ∈ c ec kg σ dg sg-o       = dg

  siteC-g nm ew κ j c ec kg σ dg = siteCV-g nm ew κ j c ec kg σ dg (poV c)

  siteCV-g nm ew κ j _ ec kg σ dg (po-k c) = siteK-g nm ew j c (proj₂ (proj₂ (proj₂ ec))) kg σ (accFn j κ) dg
  siteCV-g nm ew κ j c ec kg σ dg po-o   = dg

  siteK-g {R = R} nm ew j c ec {k} kg σ (just _) dg =
    callK-g (vcall (nameA j) (ew ++ topO nm)) (wsz R) {λ rs → lowC (withTop nm rs) c ec k} (λ rs → lowC-g (withTop nm rs) c ec kg) σ
  siteK-g nm ew j c ec kg σ nothing dg = dg

------------------------------------------------------------------------
-- 4. ★ A BLOCK'S CONTENT: lookups through growth and fills
------------------------------------------------------------------------

bAt-++ˡ : ∀ (xs ys : List (VBlock ℕ)) l → l < length xs → bAt (xs ++ ys) l ≡ bAt xs l
bAt-++ˡ (x ∷ xs) ys zero    _         = refl
bAt-++ˡ (x ∷ xs) ys (suc l) (s≤s lt) = bAt-++ˡ xs ys l lt

length-setAt : ∀ (xs : List (VBlock ℕ)) m b → length (setAt xs m b) ≡ length xs
length-setAt []       m       b = refl
length-setAt (x ∷ xs) zero    b = refl
length-setAt (x ∷ xs) (suc m) b = cong suc (length-setAt xs m b)

bAt-setAt-≢ : ∀ (xs : List (VBlock ℕ)) m b l → (l ≡ m → Data.Empty.⊥) → bAt (setAt xs m b) l ≡ bAt xs l
bAt-setAt-≢ []       m       b l       ne = refl
bAt-setAt-≢ (x ∷ xs) zero    b zero    ne = Data.Empty.⊥-elim (ne refl)
bAt-setAt-≢ (x ∷ xs) zero    b (suc l) ne = refl
bAt-setAt-≢ (x ∷ xs) (suc m) b zero    ne = refl
bAt-setAt-≢ (x ∷ xs) (suc m) b (suc l) ne = bAt-setAt-≢ xs m b l (λ e → ne (cong suc e))

bAt-setAt-≡ : ∀ (xs : List (VBlock ℕ)) l b → l < length xs → bAt (setAt xs l b) l ≡ just b
bAt-setAt-≡ (x ∷ xs) zero    b _         = refl
bAt-setAt-≡ (x ∷ xs) (suc l) b (s≤s lt) = bAt-setAt-≡ xs l b lt

-- a grown state keeps the blocks it had
grows-at : ∀ {a b} → Grows a b → ∀ l → l < length (St.blks a) → bAt (St.blks b) l ≡ bAt (St.blks a) l
grows-at {a} (grows xs e _) l lt = trans (cong (λ z → bAt z l) e) (bAt-++ˡ (St.blks a) xs l lt)

-- ★ a sub-lowering's blocks reach the final ones: those it made (from `σ`'s length to its result's)
-- (a record, so its states are inferred from its type)
record Fin (σ r F : St) : Set where
  constructor fin
  field
    fin-at : ∀ l → length (St.blks σ) ≤ l → l < length (St.blks r) → bAt (St.blks F) l ≡ bAt (St.blks r) l

-- the root: the final state itself
fin-root : ∀ {σ F} → Fin σ F F
fin-root = fin λ l _ _ → refl

-- a reservation adds one block
len-reserve : ∀ a → length (St.blks (proj₂ (reserve a))) ≡ suc (length (St.blks a))
len-reserve a = trans (length-++ (St.blks a)) (Data.Nat.Properties.+-comm (length (St.blks a)) 1)

len-fill : ∀ l bl a → length (St.blks (fill l bl a)) ≡ length (St.blks a)
len-fill l bl a = length-setAt (St.blks a) l bl

-- ★ a fill's block, found after more growth: `F` agrees with `r` on the range a sub-lowering made, `r` grown from
-- the state the fill made
fill-final : ∀ {σ r F} l bl {a} → Fin σ r F → length (St.blks σ) ≤ l → l < length (St.blks a)
           → Grows (fill l bl a) r → bAt (St.blks F) l ≡ just bl
fill-final {σ} {r} {F} l bl {a} (fin fn) le lt g =
  let lt′ : l < length (St.blks (fill l bl a))
      lt′ = subst (l <_) (sym (len-fill l bl a)) lt
  in trans (fn l le (Data.Nat.Properties.<-≤-trans lt′ (grows-len g)))
           (trans (grows-at g l lt′) (bAt-setAt-≡ (St.blks a) l bl lt))

-- a fill below the range: the range's blocks are the filled state's
fin-fillˡ : ∀ {σ σ′ r F} m bl → Fin σ (fill m bl r) F → length (St.blks σ) ≤ length (St.blks σ′)
          → m < length (St.blks σ′) → Fin σ′ r F
fin-fillˡ {σ} {σ′} {r} {F} m bl (fin fn) le lt = fin λ l le′ lt′ →
  trans (fn l (≤-trans le le′) (subst (l <_) (sym (len-fill m bl r)) lt′))
        (bAt-setAt-≢ (St.blks r) m bl l (λ e → Data.Nat.Properties.<-irrefl (sym e) (Data.Nat.Properties.<-≤-trans lt le′)))

-- growth below the range
fin-grow : ∀ {σ σ′ a r F} → Fin σ r F → Grows a r → length (St.blks σ) ≤ length (St.blks σ′) → Fin σ′ a F
fin-grow {σ} {σ′} {a} {r} {F} (fin fn) g le = fin λ l le′ lt →
  trans (fn l (≤-trans le le′) (Data.Nat.Properties.<-≤-trans lt (grows-len g))) (grows-at g l lt)

-- ★ a block filled, then another filled above it after more growth: the first's block
fill-final₂ : ∀ {σ F a r} m bm l bl → Fin σ (fill m bm r) F → length (St.blks σ) ≤ l → (l ≡ m → Data.Empty.⊥)
            → l < length (St.blks a) → Grows (fill l bl a) r → bAt (St.blks F) l ≡ just bl
fill-final₂ {σ} {F} {a} {r} m bm l bl (fin fn) le ne lt g =
  let lt′ : l < length (St.blks (fill l bl a))
      lt′ = subst (l <_) (sym (len-fill l bl a)) lt
      ltr = Data.Nat.Properties.<-≤-trans lt′ (grows-len g)
  in trans (fn l le (subst (l <_) (sym (len-fill m bm r)) ltr))
           (trans (bAt-setAt-≢ (St.blks r) m bm l ne)
                  (trans (grows-at g l lt′) (bAt-setAt-≡ (St.blks a) l bl lt)))
