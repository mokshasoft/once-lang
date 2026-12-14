-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.FusedLoad (was `VPvFuse`, T4b) — plan 0.159, D743 item 4 (`pv`): ★ THE FUSED-LOAD
-- CHECK HOLDS OF EVERY FUNCTION (`fz-ok`: `allSF (FzD f) f ≡ true`).
--
-- A load is fused (D635) only when its name `h` has ONE use in the whole
-- function (`once`), in the sigop next. Then `h` is never live after that
-- sigop: count, per code, a fused spot and `h` live at its head — neither
-- more than the code's uses of `h` (`W`). Summed over the function's codes
-- the uses are one and the spot takes it, so no block has `h` live at its
-- head, in any liveness round (`Rounds.keep`), nor after the sigop.
-- Nothing here reads the lowering: the check holds of every `VFun`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Check.FusedLoad (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤; +-monoʳ-≤; +-monoˡ-≤; +-assoc; +-comm; +-identityʳ;
  m≤m+n; m≤n+m; m+n≤o⇒m≤o; +-cancelʳ-≤; ≡ᵇ⇒≡)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using (List; []; _∷_; _++_; foldr; map; length)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Label using (EntryId)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vcall; vcallc)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; module Walk; lookupL; paramsOf; livesF)
open import Once.LinCore.VCode.Check.Soundness fmt using (allS; allSF)
open import Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)
open import Once.LinCore.VCode.Check.LivenessRounds fmt using (stepL; rounds-ind)
open import Once.LinCore.VCode.Emit.Names fmt using (minus-mem; refl-ᵇ)
import Once.LinCore.VCode.Emit.Joint
import Once.LinCore.VCode.Compile.Emit

----------------------------------------------------------------------
-- Bool and ℕ facts
----------------------------------------------------------------------

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

  ∨-i : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  ∨-i b refl = refl

  ∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r true  _ = refl
  ∨-r false e = e

  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

  eqb : ∀ {a b} → (a ≡ᵇ b) ≡ true → a ≡ b
  eqb {a} {b} e = ≡ᵇ⇒≡ a b (subst T (sym e) tt)

  pred≤ : ∀ {x y} → suc x ≤ suc y → x ≤ y
  pred≤ (s≤s q) = q

  swap3 : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap3 a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

  inner : ∀ a s c l → (a + s) + (c + l) ≡ (a + c) + (s + l)
  inner a s c l = trans (+-assoc a s (c + l)) (trans (cong (a +_) (swap3 s c l)) (sym (+-assoc a c (s + l))))

-- a Bool's indicator
ind : Bool → ℕ
ind true  = 1
ind false = 0

ind-1 : ∀ {b} → b ≡ true → ind b ≡ 1
ind-1 refl = refl

ind-0 : ∀ {b} → b ≡ false → ind b ≡ 0
ind-0 refl = refl

ind≤0 : ∀ b → ind b ≤ 0 → b ≡ false
ind≤0 false _ = refl
ind≤0 true  ()

1≤ind : ∀ {b} → b ≡ true → 1 ≤ ind b
1≤ind e = ≤-reflexive (sym (ind-1 e))

-- a union's, a difference's names
ind-union : ∀ h xs ys → ind (memN h (unionN xs ys)) ≤ ind (memN h xs) + ind (memN h ys)
ind-union h xs ys = go (memN h (unionN xs ys)) refl
  where
    side : (memN h xs ≡ true) ⊎ (memN h ys ≡ true) → 1 ≤ ind (memN h xs) + ind (memN h ys)
    side (inj₁ q) = ≤-trans (1≤ind q) (m≤m+n (ind (memN h xs)) (ind (memN h ys)))
    side (inj₂ q) = ≤-trans (1≤ind q) (m≤n+m (ind (memN h ys)) (ind (memN h xs)))
    go : ∀ b → memN h (unionN xs ys) ≡ b → ind b ≤ ind (memN h xs) + ind (memN h ys)
    go false _ = z≤n
    go true  e = side (Once.LinCore.VCode.Emit.Joint.mem-union fmt {FS} h xs ys e)

ind-minus : ∀ h xs ys → ind (memN h (minusN xs ys)) ≤ ind (memN h xs)
ind-minus h xs ys = go (memN h (minusN xs ys)) refl
  where
    go : ∀ b → memN h (minusN xs ys) ≡ b → ind b ≤ ind (memN h xs)
    go false _ = z≤n
    go true  e = 1≤ind (proj₁ (minus-mem h xs ys e))

minus-out : ∀ h xs ys → memN h ys ≡ true → memN h (minusN xs ys) ≡ false
minus-out h xs ys y = go (memN h (minusN xs ys)) refl
  where
    go : ∀ b → memN h (minusN xs ys) ≡ b → memN h (minusN xs ys) ≡ false
    go false e = e
    go true  e = t≢f (trans (sym y) (proj₂ (minus-mem h xs ys e)))

----------------------------------------------------------------------
-- ★ every position's check, from the check at each position
----------------------------------------------------------------------

allS-suf : ∀ (p : VIns ℕ → VCode ℕ → Bool) {c₀} → (∀ {i c} → Suffix (i ⨾ c) c₀ → p i c ≡ true) → ∀ c → Suffix c c₀ → allS p c ≡ true
allS-suf p q (i ⨾ c)             s = ∧-i (q s) (allS-suf p q c (there s))
allS-suf p q (jmp l as)          s = refl
allS-suf p q (brt t l₀ a₀ l₁ a₁) s = refl
allS-suf p q (ret xs)            s = refl
allS-suf p q leave               s = refl

allS-blocks : ∀ (p : VIns ℕ → VCode ℕ → Bool) (f : VFun ℕ) → (∀ {i c} → Pos f (i ⨾ c) → p i c ≡ true)
            → ∀ bs → (∀ {b} → BlockIn b bs → BlockIn b (VFun.blocks f)) → all (λ b → allS p (VBlock.body b)) bs ≡ true
allS-blocks p f q []       inj = refl
allS-blocks p f q (b ∷ bs) inj =
  ∧-i (allS-suf p (λ s → q (inj₂ (b , inj bhere , s))) (VBlock.body b) here) (allS-blocks p f q bs (λ bi → inj (bthere bi)))

allSF-pos : ∀ (p : VIns ℕ → VCode ℕ → Bool) (f : VFun ℕ) → (∀ {i c} → Pos f (i ⨾ c) → p i c ≡ true) → allSF p f ≡ true
allSF-pos p f q = ∧-i (allS-suf p (λ s → q (inj₁ s)) (VFun.entry f) here) (allS-blocks p f q (VFun.blocks f) (λ bi → bi))

----------------------------------------------------------------------
-- ★ THE COUNT, over an emission's uses
----------------------------------------------------------------------

module Gen (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (usesC; usesF; countN; regSig)

  countN-++ : ∀ h xs ys → countN h (xs ++ ys) ≡ countN h xs + countN h ys
  countN-++ h []       ys = refl
  countN-++ h (x ∷ xs) ys =
    trans (cong ((if h ≡ᵇ x then 1 else 0) +_) (countN-++ h xs ys)) (sym (+-assoc (if h ≡ᵇ x then 1 else 0) (countN h xs) (countN h ys)))

  ind-mem : ∀ h xs → ind (memN h xs) ≤ countN h xs
  ind-mem h []       = z≤n
  ind-mem h (x ∷ xs) = step (h ≡ᵇ x) (ind-mem h xs)
    where
      step : ∀ b → ind (memN h xs) ≤ countN h xs → ind (b ∨ memN h xs) ≤ (if b then 1 else 0) + countN h xs
      step true  _ = s≤s z≤n
      step false q = q

  -- a suffix's uses are among its code's
  suf-le : ∀ h {c X} → Suffix c X → countN h (usesC c) ≤ countN h (usesC X)
  suf-le h here = ≤-refl
  suf-le h (there {i} {c} s) =
    ≤-trans (m≤n+m (countN h (usesC c)) (countN h (useI i))) (≤-trans (≤-reflexive (sym (countN-++ h (useI i) (usesC c)))) (suf-le h s))

  -- the names a code's head uses (its first instruction's, or its end's)
  hdU : VCode ℕ → List ℕ
  hdU (i ⨾ c)             = useI i
  hdU (jmp l as)          = as
  hdU (brt t l₀ a₀ l₁ a₁) = t ∷ a₀ ++ a₁
  hdU (ret xs)            = xs
  hdU leave               = []

  ----------------------------------------------------------------------
  -- ★ one name `h`: a spot (an instruction defining it, then a head using it: a fused load's sigop, an
  -- unwritten tag's branch), and the count bound
  ----------------------------------------------------------------------

  module H (h : ℕ) where
    defH : VIns ℕ → Bool
    defH i = memN h (defI i)

    useH : VCode ℕ → Bool
    useH c = memN h (hdU c)

    spotC : VCode ℕ → Bool
    spotC (i ⨾ c)             = (defH i ∧ useH c) ∨ spotC c
    spotC (jmp l as)          = false
    spotC (brt t l₀ a₀ l₁ a₁) = false
    spotC (ret xs)            = false
    spotC leave               = false

    hd-le : ∀ c → countN h (hdU c) ≤ countN h (usesC c)
    hd-le (i ⨾ c)             = ≤-trans (m≤m+n (countN h (useI i)) (countN h (usesC c))) (≤-reflexive (sym (countN-++ h (useI i) (usesC c))))
    hd-le (jmp l as)          = ≤-refl
    hd-le (brt t l₀ a₀ l₁ a₁) = ≤-refl
    hd-le (ret xs)            = ≤-refl
    hd-le leave               = ≤-refl

    useH-use : ∀ c → useH c ≡ true → 1 ≤ countN h (usesC c)
    useH-use c e = ≤-trans (1≤ind e) (≤-trans (ind-mem h (hdU c)) (hd-le c))

    -- the spots and the uses over a list of blocks
    sN sS : List (VBlock ℕ) → ℕ
    sN []       = 0
    sN (b ∷ bs) = countN h (usesC (VBlock.body b)) + sN bs
    sS []       = 0
    sS (b ∷ bs) = ind (spotC (VBlock.body b)) + sS bs

    sN-in : ∀ {b} bs → BlockIn b bs → countN h (usesC (VBlock.body b)) ≤ sN bs
    sN-in (b ∷ bs)  bhere       = m≤m+n (countN h (usesC (VBlock.body b))) (sN bs)
    sN-in (b′ ∷ bs) (bthere bi) = ≤-trans (sN-in bs bi) (m≤n+m (sN bs) (countN h (usesC (VBlock.body b′))))

    sS-in : ∀ {b} bs → BlockIn b bs → ind (spotC (VBlock.body b)) ≤ sS bs
    sS-in (b ∷ bs)  bhere       = m≤m+n (ind (spotC (VBlock.body b))) (sS bs)
    sS-in (b′ ∷ bs) (bthere bi) = ≤-trans (sS-in bs bi) (m≤n+m (sS bs) (ind (spotC (VBlock.body b′))))

    -- a function's uses: its blocks', then its entry's
    total : ∀ bs e → countN h (foldr (λ b acc → usesC (VBlock.body b) ++ acc) e bs) ≡ sN bs + countN h e
    total []       e = refl
    total (b ∷ bs) e =
      trans (countN-++ h (usesC (VBlock.body b)) (foldr (λ b acc → usesC (VBlock.body b) ++ acc) e bs))
        (trans (cong (countN h (usesC (VBlock.body b)) +_) (total bs e)) (sym (+-assoc (countN h (usesC (VBlock.body b))) (sN bs) (countN h e))))

    spot-suf : ∀ {c X} → Suffix c X → spotC c ≡ true → spotC X ≡ true
    spot-suf here              q = q
    spot-suf (there {i} {c} s) q = spot-suf s (∨-r (defH i ∧ useH c) q)

    -- ★ the bound, at live-in names `LI` that never hold `h`
    module HL (LI P : ℕ → List ℕ) (free : ∀ l → memN h (LI l) ≡ false) where
      live : VCode ℕ → List ℕ
      live c = proj₁ (Walk.walk LI P c)

      ind-jl : ∀ l as → ind (memN h (Walk.jlive LI P l as)) ≤ countN h as
      ind-jl l as =
        ≤-trans (ind-union h as (minusN (LI l) (P l)))
          (≤-trans (+-monoʳ-≤ (ind (memN h as)) (≤-trans (ind-minus h (LI l) (P l)) (≤-reflexive (ind-0 (free l)))))
            (≤-trans (≤-reflexive (+-identityʳ (ind (memN h as)))) (ind-mem h as)))

      Wseq : ∀ i c → ind (spotC c) + ind (memN h (live c)) ≤ countN h (usesC c)
           → ind ((defH i ∧ useH c) ∨ spotC c) + ind (memN h (live (i ⨾ c))) ≤ countN h (usesC (i ⨾ c))
      Wseq i c ih = go (defH i ∧ useH c) refl
        where
          tot : countN h (useI i) + countN h (usesC c) ≡ countN h (usesC (i ⨾ c))
          tot = sym (countN-++ h (useI i) (usesC c))
          go : ∀ b → (defH i ∧ useH c) ≡ b → ind (b ∨ spotC c) + ind (memN h (live (i ⨾ c))) ≤ countN h (usesC (i ⨾ c))
          go false _ =
            ≤-trans (+-monoʳ-≤ (ind (spotC c)) (≤-trans (ind-union h (useI i) (minusN (live c) (defI i)))
                                                   (+-monoʳ-≤ (ind (memN h (useI i))) (ind-minus h (live c) (defI i)))))
              (≤-trans (≤-reflexive (swap3 (ind (spotC c)) (ind (memN h (useI i))) (ind (memN h (live c)))))
                (≤-trans (+-mono-≤ (ind-mem h (useI i)) ih) (≤-reflexive tot)))
          go true  e =
            ≤-trans (≤-reflexive (+-comm 1 (ind (memN h (live (i ⨾ c))))))
              (≤-trans (+-mono-≤ bU (useH-use c (∧-r {defH i} e))) (≤-reflexive tot))
            where
              bU : ind (memN h (live (i ⨾ c))) ≤ countN h (useI i)
              bU = ≤-trans (ind-union h (useI i) (minusN (live c) (defI i)))
                     (≤-trans (≤-reflexive (cong (ind (memN h (useI i)) +_) (ind-0 (minus-out h (live c) (defI i) (∧-l {defH i} e)))))
                       (≤-trans (≤-reflexive (+-identityʳ (ind (memN h (useI i))))) (ind-mem h (useI i))))

      W : ∀ c → ind (spotC c) + ind (memN h (live c)) ≤ countN h (usesC c)
      W (i ⨾ c)             = Wseq i c (W c)
      W (jmp l as)          = ind-jl l as
      W (brt t l₀ a₀ l₁ a₁) =
        ≤-trans (ind-union h (t ∷ []) (unionN (Walk.jlive LI P l₀ a₀) (Walk.jlive LI P l₁ a₁)))
          (≤-trans (+-mono-≤ (ind-mem h (t ∷ [])) (≤-trans (ind-union h (Walk.jlive LI P l₀ a₀) (Walk.jlive LI P l₁ a₁))
                                                     (+-mono-≤ (ind-jl l₀ a₀) (ind-jl l₁ a₁))))
            (≤-reflexive (sym (trans (countN-++ h (t ∷ []) (a₀ ++ a₁)) (cong (countN h (t ∷ []) +_) (countN-++ h a₀ a₁))))))
      W (ret xs)            = ind-mem h xs
      W leave               = z≤n

      sL : List (VBlock ℕ) → ℕ
      sL []       = 0
      sL (b ∷ bs) = ind (memN h (live (VBlock.body b))) + sL bs

      sL-in : ∀ {b} bs → BlockIn b bs → ind (memN h (live (VBlock.body b))) ≤ sL bs
      sL-in (b ∷ bs)  bhere       = m≤m+n (ind (memN h (live (VBlock.body b)))) (sL bs)
      sL-in (b′ ∷ bs) (bthere bi) = ≤-trans (sL-in bs bi) (m≤n+m (sL bs) (ind (memN h (live (VBlock.body b′)))))

      Wsum : ∀ bs → sS bs + sL bs ≤ sN bs
      Wsum []       = z≤n
      Wsum (b ∷ bs) =
        ≤-trans (≤-reflexive (inner (ind (spotC (VBlock.body b))) (sS bs) (ind (memN h (live (VBlock.body b)))) (sL bs)))
          (+-mono-≤ (W (VBlock.body b)) (Wsum bs))

    -- live-in names without `h`
    Free : List (List ℕ) → Set
    Free lis = ∀ l → memN h (lookupL lis l) ≡ false

    free-map : ∀ (g : VBlock ℕ → List ℕ) bs → (∀ {b} → BlockIn b bs → memN h (g b) ≡ false) → Free (map g bs)
    free-map g []       q l       = refl
    free-map g (b ∷ bs) q zero    = q bhere
    free-map g (b ∷ bs) q (suc l) = free-map g bs (λ bi → q (bthere bi)) l

    -- ★ the rounds keep `h` out of every block's live-in names: the function's one use is its spot's
    module Rounds (E : VCode ℕ) (bs : List (VBlock ℕ)) (one : sN bs + countN h (usesC E) ≡ 1)
                  (sp : 1 ≤ sS bs + ind (spotC E)) where
      keep : ∀ lis → Free lis → Free (stepL bs lis)
      keep lis fr = free-map (λ b → HL.live (lookupL lis) (paramsOf bs) fr (VBlock.body b)) bs blk
        where
          module L = HL (lookupL lis) (paramsOf bs) fr
          spE : ind (spotC E) ≤ countN h (usesC E)
          spE = m+n≤o⇒m≤o (ind (spotC E)) (L.W E)
          rearr : (sS bs + L.sL bs) + ind (spotC E) ≡ L.sL bs + (sS bs + ind (spotC E))
          rearr = trans (cong (_+ ind (spotC E)) (+-comm (sS bs) (L.sL bs))) (+-assoc (L.sL bs) (sS bs) (ind (spotC E)))
          le1 : (sS bs + L.sL bs) + ind (spotC E) ≤ 1
          le1 = ≤-trans (+-mono-≤ (L.Wsum bs) spE) (≤-reflexive one)
          sL0 : L.sL bs ≤ 0
          sL0 = +-cancelʳ-≤ (sS bs + ind (spotC E)) (L.sL bs) 0 (≤-trans (≤-reflexive (sym rearr)) (≤-trans le1 sp))
          blk : ∀ {b} → BlockIn b bs → memN h (L.live (VBlock.body b)) ≡ false
          blk {b} bi = ind≤0 (memN h (L.live (VBlock.body b))) (≤-trans (L.sL-in bs bi) sL0)

      start : Free (map (λ _ → []) bs)
      start = free-map (λ _ → []) bs (λ _ → refl)

    -- ★ a spot of `f`, its name used once in `f`: no block has `h` live at its head, and the spot's code holds
    -- the one use
    module Spot (f : VFun ℕ) {X : VCode ℕ} (pos : Pos f X) (sx : spotC X ≡ true) (once : countN h (usesF f) ≡ 1) where
      bs = VFun.blocks f
      E  = VFun.entry f

      one : sN bs + countN h (usesC E) ≡ 1
      one = trans (sym (total bs (usesC E))) once

      spPos : Pos f X → 1 ≤ sS bs + ind (spotC E)
      spPos (inj₁ x)            = ≤-trans (1≤ind (spot-suf x sx)) (m≤n+m (ind (spotC E)) (sS bs))
      spPos (inj₂ (b , bi , x)) = ≤-trans (1≤ind (spot-suf x sx)) (≤-trans (sS-in bs bi) (m≤m+n (sS bs) (ind (spotC E))))

      sp : 1 ≤ sS bs + ind (spotC E)
      sp = spPos pos

      fr : Free (livesF f)
      fr = rounds-ind bs Free (Rounds.keep E bs one sp) (suc (suc (length bs + length bs))) (map (λ _ → []) bs) (Rounds.start E bs one sp)

      module L = HL (lookupL (livesF f)) (paramsOf bs) fr

      posN : Pos f X → countN h (usesC X) ≤ sN bs + countN h (usesC E)
      posN (inj₁ x)            = ≤-trans (suf-le h x) (m≤n+m (countN h (usesC E)) (sN bs))
      posN (inj₂ (b , bi , x)) = ≤-trans (suf-le h x) (≤-trans (sN-in bs bi) (m≤m+n (sN bs) (countN h (usesC E))))

      atMost : countN h (usesC X) ≤ 1
      atMost = ≤-trans (posN pos) (≤-reflexive one)

    private
      m+n≤o⇒n≤o′ : ∀ {a b o} → a + b ≤ o → b ≤ o
      m+n≤o⇒n≤o′ {a} {b} {o} q = ≤-trans (m≤n+m b a) q

      self : memN h (h ∷ []) ≡ true
      self = ∨-i false (refl-ᵇ h)

    module Dead (f : VFun ℕ) {p j s as rs c₁} (pos : Pos f (vld h p j ⨾ vop s as rs ⨾ c₁)) (once : countN h (usesF f) ≡ 1) (m : memN h as ≡ true) where
      module S = Spot f pos (∨-i (spotC (vop s as rs ⨾ c₁)) (∧-i self m)) once
      atLeast : suc (countN h (usesC c₁)) ≤ countN h (usesC (vld h p j ⨾ vop s as rs ⨾ c₁))
      atLeast =
        ≤-trans (+-monoˡ-≤ (countN h (usesC c₁)) (≤-trans (1≤ind m) (ind-mem h as)))
          (≤-trans (m≤n+m (countN h as + countN h (usesC c₁)) (countN h (p ∷ [])))
            (≤-reflexive (sym (trans (countN-++ h (p ∷ []) (as ++ usesC c₁)) (cong (countN h (p ∷ []) +_) (countN-++ h as (usesC c₁)))))))
      n0 : countN h (usesC c₁) ≤ 0
      n0 = pred≤ (≤-trans atLeast S.atMost)

      out : memN h (proj₁ (Walk.walk (lookupL (livesF f)) (paramsOf (VFun.blocks f)) c₁)) ≡ false
      out = ind≤0 _ (≤-trans (m+n≤o⇒n≤o′ (S.L.W c₁)) n0)

    module ArmsDead (f : VFun ℕ) {v l₀ a₀ l₁ a₁ t} (pos : Pos f (vtag h v ⨾ brt t l₀ a₀ l₁ a₁)) (once : countN h (usesF f) ≡ 1) (ht : (h ≡ᵇ t) ≡ true) where
      module S = Spot f pos (∨-i false (∧-i self (∨-i (memN h (a₀ ++ a₁)) ht))) once
      jl = Walk.jlive (lookupL (livesF f)) (paramsOf (VFun.blocks f))
      arms : ind (memN h (unionN (jl l₀ a₀) (jl l₁ a₁))) ≤ countN h (a₀ ++ a₁)
      arms = ≤-trans (ind-union h (jl l₀ a₀) (jl l₁ a₁))
               (≤-trans (+-mono-≤ (S.L.ind-jl l₀ a₀) (S.L.ind-jl l₁ a₁)) (≤-reflexive (sym (countN-++ h a₀ a₁))))
      n0 : countN h (a₀ ++ a₁) ≤ 0
      n0 = pred≤ (subst (λ x → x + countN h (a₀ ++ a₁) ≤ 1) (cong (λ b → if b then 1 else 0) ht) S.atMost)
      out : memN h (unionN (jl l₀ a₀) (jl l₁ a₁)) ≡ false
      out = ind≤0 _ (≤-trans arms n0)

    -- ★ at a fused spot of `f` (its name used once): `h` dead after the sigop
    dead : ∀ (f : VFun ℕ) {p j s as rs c₁} → Pos f (vld h p j ⨾ vop s as rs ⨾ c₁) → countN h (usesF f) ≡ 1 → memN h as ≡ true
         → memN h (proj₁ (Walk.walk (lookupL (livesF f)) (paramsOf (VFun.blocks f)) c₁)) ≡ false
    dead f pos once m = Dead.out f pos once m

    -- ★ (L1) at a tag of `f` branched on just after, the branch its one use: `h` live into neither arm
    armsDead : ∀ (f : VFun ℕ) {v l₀ a₀ l₁ a₁ t} → Pos f (vtag h v ⨾ brt t l₀ a₀ l₁ a₁) → countN h (usesF f) ≡ 1 → (h ≡ᵇ t) ≡ true
             → memN h (unionN (Walk.jlive (lookupL (livesF f)) (paramsOf (VFun.blocks f)) l₀ a₀)
                              (Walk.jlive (lookupL (livesF f)) (paramsOf (VFun.blocks f)) l₁ a₁)) ≡ false
    armsDead f pos once ht = ArmsDead.out f pos once ht

  ----------------------------------------------------------------------
  -- ★★ THE CHECK, of every function: `allSF (FzD f) f ≡ true` for any emission parameters
  ----------------------------------------------------------------------

  module Fz (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (f : VFun ℕ) where
    private
      module FC = Once.LinCore.VCode.Emit.Joint.FuseCheck fmt {FS} ldConst k ro owner B fb col (usesF f) (lookupL (livesF f)) (paramsOf (VFun.blocks f))
      module FU = Once.LinCore.VCode.Emit.Joint.Fusion fmt {FS} ldConst k ro owner B fb col (usesF f)
      module IF = Once.LinCore.VCode.Compile.Emit.Emit.InFun fmt ldConst k ro owner B fb col (usesF f)

      fz-b : ∀ rs b M → FU.fz rs b M ≡ true → b ≡ true
      fz-b []            b M ()
      fz-b (r ∷ [])      b M e = ∧-l {b} e
      fz-b (r ∷ r′ ∷ rs) b M ()

      vldAt : ∀ h p j s as rs c₁ → Pos f (vld h p j ⨾ vop s as rs ⨾ c₁) → FC.fzDeadI (vld h p j) (vop s as rs ⨾ c₁) ≡ true
      vldAt h p j s as rs c₁ pos = go (FU.fusedAt h p j (vop s as rs ⨾ c₁)) refl
        where
          go : ∀ b → FU.fusedAt h p j (vop s as rs ⨾ c₁) ≡ b → not b ∨ FC.restDead h (vop s as rs ⨾ c₁) ≡ true
          go false _ = refl
          go true  e = cong not (H.dead h f pos (eqb (∧-l {IF.once h} e₃)) (∧-r {IF.once h} e₃))
            where
              e₀ : IF.fuse? h p s as ≡ true
              e₀ = fz-b rs (IF.fuse? h p s as) _ e
              e₃ : IF.once h ∧ memN h as ≡ true
              e₃ = ∧-r {IF.inReg p} (∧-r {regSig s} e₀)

      -- (L1) a tag branched on just after: where the emission folds them (the branch on the tag, its one use), the
      -- tag live into neither arm
      tagGo : ∀ t v t′ l₀ a₀ l₁ a₁ → Pos f (vtag t v ⨾ brt t′ l₀ a₀ l₁ a₁) → ∀ b → ((t ≡ᵇ t′) ∧ IF.once t) ≡ b
            → not b ∨ FC.armsDead t (brt t′ l₀ a₀ l₁ a₁) ≡ true
      tagGo t v t′ l₀ a₀ l₁ a₁ pos false _ = refl
      tagGo t v t′ l₀ a₀ l₁ a₁ pos true  e = cong not (H.armsDead t f pos (eqb (∧-r {t ≡ᵇ t′} e)) (∧-l {t ≡ᵇ t′} e))

      tagAt : ∀ t v c → Pos f (vtag t v ⨾ c) → FC.fzDeadI (vtag t v) c ≡ true
      tagAt t v (brt t′ l₀ a₀ l₁ a₁) pos = tagGo t v t′ l₀ a₀ l₁ a₁ pos ((t ≡ᵇ t′) ∧ IF.once t) refl
      tagAt t v (vmov d s ⨾ c) _ = refl
      tagAt t v (vld d q i ⨾ c) _ = refl
      tagAt t v (vst q i s ⨾ c) _ = refl
      tagAt t v (vaddr d q i ⨾ c) _ = refl
      tagAt t v (valloc d i ⨾ c) _ = refl
      tagAt t v (vfree q i ⨾ c) _ = refl
      tagAt t v (vfreec g l i ⨾ c) _ = refl
      tagAt t v (vlit d w ⨾ c) _ = refl
      tagAt t v (vtag d w ⨾ c) _ = refl
      tagAt t v (vcode d ℓ ⨾ c) _ = refl
      tagAt t v (vop s as rs ⨾ c) _ = refl
      tagAt t v (vnz d s ⨾ c) _ = refl
      tagAt t v (vcall g as rs ⨾ c) _ = refl
      tagAt t v (vcallc x w as rs ⨾ c) _ = refl
      tagAt t v (jmp l as) _ = refl
      tagAt t v (ret xs) _ = refl
      tagAt t v leave _ = refl

    fzAt : ∀ {i c} → Pos f (i ⨾ c) → FC.fzDeadI i c ≡ true
    fzAt {vmov d s} _ = refl
    fzAt {vld h p j} {vop s as rs ⨾ c₁} pos = vldAt h p j s as rs c₁ pos
    fzAt {vld h p j} {vmov d s ⨾ c} _ = refl
    fzAt {vld h p j} {vld d q i ⨾ c} _ = refl
    fzAt {vld h p j} {vst q i s ⨾ c} _ = refl
    fzAt {vld h p j} {vaddr d q i ⨾ c} _ = refl
    fzAt {vld h p j} {valloc d i ⨾ c} _ = refl
    fzAt {vld h p j} {vfree q i ⨾ c} _ = refl
    fzAt {vld h p j} {vfreec g l i ⨾ c} _ = refl
    fzAt {vld h p j} {vlit d v ⨾ c} _ = refl
    fzAt {vld h p j} {vtag d t ⨾ c} _ = refl
    fzAt {vld h p j} {vcode d ℓ ⨾ c} _ = refl
    fzAt {vld h p j} {vnz d s ⨾ c} _ = refl
    fzAt {vld h p j} {vcall g as rs ⨾ c} _ = refl
    fzAt {vld h p j} {vcallc x w as rs ⨾ c} _ = refl
    fzAt {vld h p j} {jmp l as} _ = refl
    fzAt {vld h p j} {brt t l₀ a₀ l₁ a₁} _ = refl
    fzAt {vld h p j} {ret xs} _ = refl
    fzAt {vld h p j} {leave} _ = refl
    fzAt {vst p j s} _ = refl
    fzAt {vaddr d p j} _ = refl
    fzAt {valloc d j} _ = refl
    fzAt {vfree p j} _ = refl
    fzAt {vfreec g l j} _ = refl
    fzAt {vlit d v} _ = refl
    fzAt {vtag d t} {c} pos = tagAt d t c pos
    fzAt {vcode d ℓ} _ = refl
    fzAt {vop s as rs} _ = refl
    fzAt {vnz d s} _ = refl
    fzAt {vcall g as rs} _ = refl
    fzAt {vcallc x w as rs} _ = refl

    -- ★ the fused-load check holds of `f`
    fz-ok : allSF FC.fzDeadI f ≡ true
    fz-ok = allSF-pos FC.fzDeadI f fzAt
