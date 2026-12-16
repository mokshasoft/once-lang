-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.UsedOnce — plan 0.159: ★ A NAME USED ONCE, RIGHT AFTER ITS DEFINITION, IS
-- DEAD PAST THAT USE.
--
-- The emission fuses an instruction with the use after it when the name between them has one use in
-- the whole function (`Emit.once`): a load into the sigop (D635), a literal into the sigop as an
-- immediate, a compare's word into its flag and the flag into the branch, a tag into its branch. Each
-- needs the name dead past the use: in no block's live-in names, and not live after the use (or, a
-- branch's flag, in neither arm's jump). One count does them all (D653's, the fused load's, generalised):
-- per code, a SPOT (`h` defined at an instruction, used by the next instruction or by the terminator)
-- and `h` live at its head are together no more than the code's uses of `h` (`W`). Summed over the
-- function's codes the uses are one and the spot takes it, so no block has `h` live at its head, in any
-- liveness round (`Rounds.keep`), nor past the use (`dead-seq`, `dead-brt`).
-- Nothing here reads the lowering: it holds of every `VFun`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Check.UsedOnce (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤; +-monoʳ-≤; +-monoˡ-≤; +-assoc; +-comm; +-identityʳ;
  m≤m+n; m≤n+m; m+n≤o⇒m≤o; +-cancelʳ-≤)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; foldr; map; length)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; loud; module Walk; lookupL; paramsOf; livesF)
open import Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)
open import Once.LinCore.VCode.Check.LivenessRounds fmt using (stepL; rounds-ind)
open import Once.LinCore.VCode.Emit.Names fmt using (minus-mem; refl-ᵇ)
open import Once.LinCore.VCode.Check.Valid fmt using (mem-union′)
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

  pred≤ : ∀ {x y} → suc x ≤ suc y → x ≤ y
  pred≤ (s≤s q) = q

  swap3 : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap3 a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

  inner : ∀ a s c l → (a + s) + (c + l) ≡ (a + c) + (s + l)
  inner a s c l = trans (+-assoc a s (c + l)) (trans (cong (a +_) (swap3 s c l)) (sym (+-assoc a c (s + l))))

  n≤o′ : ∀ {a b o} → a + b ≤ o → b ≤ o
  n≤o′ {a} {b} {o} q = ≤-trans (m≤n+m b a) q

-- a Bool's indicator
ind : Bool → ℕ
ind true  = 1
ind false = 0

ind-0 : ∀ {b} → b ≡ false → ind b ≡ 0
ind-0 refl = refl

ind≤0 : ∀ b → ind b ≤ 0 → b ≡ false
ind≤0 false _ = refl
ind≤0 true  ()

1≤ind : ∀ {b} → b ≡ true → 1 ≤ ind b
1≤ind refl = s≤s z≤n

-- a union's, a difference's names
private
  ind-side : ∀ h xs ys → (memN h xs ≡ true) ⊎ (memN h ys ≡ true) → 1 ≤ ind (memN h xs) + ind (memN h ys)
  ind-side h xs ys (inj₁ q) = ≤-trans (1≤ind q) (m≤m+n (ind (memN h xs)) (ind (memN h ys)))
  ind-side h xs ys (inj₂ q) = ≤-trans (1≤ind q) (m≤n+m (ind (memN h ys)) (ind (memN h xs)))

  ind-union-by : ∀ h xs ys b → memN h (unionN xs ys) ≡ b → ind b ≤ ind (memN h xs) + ind (memN h ys)
  ind-union-by h xs ys false _ = z≤n
  ind-union-by h xs ys true  e = ind-side h xs ys (mem-union′ h xs ys e)

  ind-minus-by : ∀ h xs ys b → memN h (minusN xs ys) ≡ b → ind b ≤ ind (memN h xs)
  ind-minus-by h xs ys false _ = z≤n
  ind-minus-by h xs ys true  e = 1≤ind (proj₁ (minus-mem h xs ys e))

  minus-out-by : ∀ h xs ys → memN h ys ≡ true → ∀ b → memN h (minusN xs ys) ≡ b → memN h (minusN xs ys) ≡ false
  minus-out-by h xs ys y false e = e
  minus-out-by h xs ys y true  e = t≢f (trans (sym y) (proj₂ (minus-mem h xs ys e)))

ind-union : ∀ h xs ys → ind (memN h (unionN xs ys)) ≤ ind (memN h xs) + ind (memN h ys)
ind-union h xs ys = ind-union-by h xs ys (memN h (unionN xs ys)) refl

ind-minus : ∀ h xs ys → ind (memN h (minusN xs ys)) ≤ ind (memN h xs)
ind-minus h xs ys = ind-minus-by h xs ys (memN h (minusN xs ys)) refl

minus-out : ∀ h xs ys → memN h ys ≡ true → memN h (minusN xs ys) ≡ false
minus-out h xs ys y = minus-out-by h xs ys y (memN h (minusN xs ys)) refl

----------------------------------------------------------------------
-- ★ THE COUNT, over an emission's uses
----------------------------------------------------------------------

module Gen (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (usesC; usesF; countN)

  countN-++ : ∀ h xs ys → countN h (xs ++ ys) ≡ countN h xs + countN h ys
  countN-++ h []       ys = refl
  countN-++ h (x ∷ xs) ys =
    trans (cong ((if h ≡ᵇ x then 1 else 0) +_) (countN-++ h xs ys)) (sym (+-assoc (if h ≡ᵇ x then 1 else 0) (countN h xs) (countN h ys)))

  private
    mem-step : ∀ h xs b → ind (memN h xs) ≤ countN h xs → ind (b ∨ memN h xs) ≤ (if b then 1 else 0) + countN h xs
    mem-step h xs true  _ = s≤s z≤n
    mem-step h xs false q = q

  ind-mem : ∀ h xs → ind (memN h xs) ≤ countN h xs
  ind-mem h []       = z≤n
  ind-mem h (x ∷ xs) = mem-step h xs (h ≡ᵇ x) (ind-mem h xs)

  -- a suffix's uses are among its code's
  suf-le : ∀ h {c X} → Suffix c X → countN h (usesC c) ≤ countN h (usesC X)
  suf-le h here = ≤-refl
  suf-le h (there {i} {c} s) =
    ≤-trans (m≤n+m (countN h (usesC c)) (countN h (useI i))) (≤-trans (≤-reflexive (sym (countN-++ h (useI i) (usesC c)))) (suf-le h s))

  ----------------------------------------------------------------------
  -- ★ one name `h`: a spot (`h` defined, then used by what comes next), and the count bound
  ----------------------------------------------------------------------

  module H (h : ℕ) where
    -- what a code's head uses: its first instruction's names, or its terminator's
    headU : VCode ℕ → List ℕ
    headU (i ⨾ c)             = useI i
    headU (jmp l as)          = as
    headU (brt t l₀ a₀ l₁ a₁) = t ∷ a₀ ++ a₁
    headU (ret xs)            = xs
    headU leave               = []

    head-use : ∀ c → memN h (headU c) ≡ true → 1 ≤ countN h (usesC c)
    head-use (i ⨾ c) e =
      ≤-trans (1≤ind e) (≤-trans (ind-mem h (useI i)) (≤-trans (m≤m+n (countN h (useI i)) (countN h (usesC c)))
                                                          (≤-reflexive (sym (countN-++ h (useI i) (usesC c))))))
    head-use (jmp l as)          e = ≤-trans (1≤ind e) (ind-mem h as)
    head-use (brt t l₀ a₀ l₁ a₁) e = ≤-trans (1≤ind e) (ind-mem h (t ∷ a₀ ++ a₁))
    head-use (ret xs)            e = ≤-trans (1≤ind e) (ind-mem h xs)
    head-use leave               ()

    spotC : VCode ℕ → Bool
    spotC (i ⨾ c)             = (memN h (defI i) ∧ memN h (headU c)) ∨ spotC c
    spotC (jmp l as)          = false
    spotC (brt t l₀ a₀ l₁ a₁) = false
    spotC (ret xs)            = false
    spotC leave               = false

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
    spot-suf (there {i} {c} s) q = spot-suf s (∨-r (memN h (defI i) ∧ memN h (headU c)) q)

    -- ★ the bound, at live-in names `LI` that never hold `h`
    module HL (LI P : ℕ → List ℕ) (free : ∀ l → memN h (LI l) ≡ false) where
      live : VCode ℕ → List ℕ
      live c = proj₁ (Walk.walk loud LI P c)

      ind-jl : ∀ l as → ind (memN h (Walk.jlive loud LI P l as)) ≤ countN h as
      ind-jl l as =
        ≤-trans (ind-union h as (minusN (LI l) (P l)))
          (≤-trans (+-monoʳ-≤ (ind (memN h as)) (≤-trans (ind-minus h (LI l) (P l)) (≤-reflexive (ind-0 (free l)))))
            (≤-trans (≤-reflexive (+-identityʳ (ind (memN h as)))) (ind-mem h as)))

      private
        -- a spot's head: `h` defined, so not live before it; its use the next one's
        spot-bound : ∀ i c → memN h (defI i) ≡ true → ind (memN h (live (i ⨾ c))) ≤ countN h (useI i)
        spot-bound i c d =
          ≤-trans (ind-union h (useI i) (minusN (live c) (defI i)))
            (≤-trans (≤-reflexive (cong (ind (memN h (useI i)) +_) (ind-0 (minus-out h (live c) (defI i) d))))
              (≤-trans (≤-reflexive (+-identityʳ (ind (memN h (useI i))))) (ind-mem h (useI i))))

        Wby : ∀ i c → ind (spotC c) + ind (memN h (live c)) ≤ countN h (usesC c) → ∀ b → (memN h (defI i) ∧ memN h (headU c)) ≡ b
            → ind (b ∨ spotC c) + ind (memN h (live (i ⨾ c))) ≤ countN h (usesC (i ⨾ c))
        Wby i c ih false _ =
          ≤-trans (+-monoʳ-≤ (ind (spotC c)) (≤-trans (ind-union h (useI i) (minusN (live c) (defI i)))
                                                 (+-monoʳ-≤ (ind (memN h (useI i))) (ind-minus h (live c) (defI i)))))
            (≤-trans (≤-reflexive (swap3 (ind (spotC c)) (ind (memN h (useI i))) (ind (memN h (live c)))))
              (≤-trans (+-mono-≤ (ind-mem h (useI i)) ih) (≤-reflexive (sym (countN-++ h (useI i) (usesC c))))))
        Wby i c ih true e =
          ≤-trans (≤-reflexive (+-comm 1 (ind (memN h (live (i ⨾ c))))))
            (≤-trans (+-mono-≤ (spot-bound i c (∧-l {memN h (defI i)} e)) (head-use c (∧-r {memN h (defI i)} e)))
              (≤-reflexive (sym (countN-++ h (useI i) (usesC c)))))

      W : ∀ c → ind (spotC c) + ind (memN h (live c)) ≤ countN h (usesC c)
      W (i ⨾ c)             = Wby i c (W c) (memN h (defI i) ∧ memN h (headU c)) refl
      W (jmp l as)          = ind-jl l as
      W (brt t l₀ a₀ l₁ a₁) =
        ≤-trans (ind-union h (t ∷ []) (unionN (Walk.jlive loud LI P l₀ a₀) (Walk.jlive loud LI P l₁ a₁)))
          (≤-trans (+-mono-≤ (ind-mem h (t ∷ [])) (≤-trans (ind-union h (Walk.jlive loud LI P l₀ a₀) (Walk.jlive loud LI P l₁ a₁))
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
      private
        blk-by : ∀ lis (fr : Free lis) {b} → BlockIn b bs → memN h (HL.live (lookupL lis) (paramsOf bs) fr (VBlock.body b)) ≡ false
        blk-by lis fr {b} bi =
          let module L = HL (lookupL lis) (paramsOf bs) fr
              spE = m+n≤o⇒m≤o (ind (spotC E)) (L.W E)
              rearr = trans (cong (_+ ind (spotC E)) (+-comm (sS bs) (L.sL bs))) (+-assoc (L.sL bs) (sS bs) (ind (spotC E)))
              le1 = ≤-trans (+-mono-≤ (L.Wsum bs) spE) (≤-reflexive one)
              sL0 = +-cancelʳ-≤ (sS bs + ind (spotC E)) (L.sL bs) 0 (≤-trans (≤-reflexive (sym rearr)) (≤-trans le1 sp))
          in ind≤0 (memN h (L.live (VBlock.body b))) (≤-trans (L.sL-in bs bi) sL0)

      keep : ∀ lis → Free lis → Free (stepL bs lis)
      keep lis fr = free-map (λ b → HL.live (lookupL lis) (paramsOf bs) fr (VBlock.body b)) bs (blk-by lis fr)

      start : Free (map (λ _ → []) bs)
      start = free-map (λ _ → []) bs (λ _ → refl)

    ----------------------------------------------------------------------
    -- ★★ at a spot of `f`, its name used once: no block has it live at its head, and the spot's code
    -- holds the one use
    ----------------------------------------------------------------------

    record Once1 (f : VFun ℕ) (c : VCode ℕ) : Set where
      field
        free   : Free (livesF f)
        atMost : countN h (usesC c) ≤ 1

    private
      sp-pos : ∀ (f : VFun ℕ) {c} → spotC c ≡ true → Pos f c → 1 ≤ sS (VFun.blocks f) + ind (spotC (VFun.entry f))
      sp-pos f q (inj₁ x)            = ≤-trans (1≤ind (spot-suf x q)) (m≤n+m (ind (spotC (VFun.entry f))) (sS (VFun.blocks f)))
      sp-pos f q (inj₂ (b , bi , x)) = ≤-trans (1≤ind (spot-suf x q)) (≤-trans (sS-in (VFun.blocks f) bi) (m≤m+n (sS (VFun.blocks f)) (ind (spotC (VFun.entry f)))))

      n-pos : ∀ (f : VFun ℕ) {c} → Pos f c → countN h (usesC c) ≤ sN (VFun.blocks f) + countN h (usesC (VFun.entry f))
      n-pos f (inj₁ x)            = ≤-trans (suf-le h x) (m≤n+m (countN h (usesC (VFun.entry f))) (sN (VFun.blocks f)))
      n-pos f (inj₂ (b , bi , x)) = ≤-trans (suf-le h x) (≤-trans (sN-in (VFun.blocks f) bi) (m≤m+n (sN (VFun.blocks f)) (countN h (usesC (VFun.entry f)))))

    once-at : ∀ (f : VFun ℕ) {i c} → Pos f (i ⨾ c) → countN h (usesF f) ≡ 1 → memN h (defI i) ≡ true → memN h (headU c) ≡ true
            → Once1 f (i ⨾ c)
    once-at f {i} {c} pos once d u =
      let bs = VFun.blocks f
          E  = VFun.entry f
          one = trans (sym (total bs (usesC E))) once
          q = ∨-i (spotC c) (∧-i d u)
      in record
        { free   = rounds-ind bs Free (Rounds.keep E bs one (sp-pos f q pos)) (suc (suc (length bs + length bs)))
                     (map (λ _ → []) bs) (Rounds.start E bs one (sp-pos f q pos))
        ; atMost = ≤-trans (n-pos f pos) (≤-reflexive one) }

    -- ★ the name dead past its use, an instruction
    dead-seq : ∀ (f : VFun ℕ) {i i′ c₁} → Pos f (i ⨾ i′ ⨾ c₁) → countN h (usesF f) ≡ 1 → memN h (defI i) ≡ true → memN h (useI i′) ≡ true
             → memN h (proj₁ (Walk.walk loud (lookupL (livesF f)) (paramsOf (VFun.blocks f)) c₁)) ≡ false
    dead-seq f {i} {i′} {c₁} pos once d u =
      let O = once-at f pos once d u
          module L = HL (lookupL (livesF f)) (paramsOf (VFun.blocks f)) (Once1.free O)
          atLeast : suc (countN h (usesC c₁)) ≤ countN h (usesC (i ⨾ i′ ⨾ c₁))
          atLeast =
            ≤-trans (+-monoˡ-≤ (countN h (usesC c₁)) (≤-trans (1≤ind u) (ind-mem h (useI i′))))
              (≤-trans (m≤n+m (countN h (useI i′) + countN h (usesC c₁)) (countN h (useI i)))
                (≤-reflexive (sym (trans (countN-++ h (useI i) (useI i′ ++ usesC c₁)) (cong (countN h (useI i) +_) (countN-++ h (useI i′) (usesC c₁)))))))
      in ind≤0 _ (≤-trans (n≤o′ (L.W c₁)) (pred≤ (≤-trans atLeast (Once1.atMost O))))

    -- ★ the name dead past its use, a branch on it: in neither arm's jump
    dead-brt : ∀ (f : VFun ℕ) {i l₀ a₀ l₁ a₁} → Pos f (i ⨾ brt h l₀ a₀ l₁ a₁) → countN h (usesF f) ≡ 1 → memN h (defI i) ≡ true
             → (memN h (Walk.jlive loud (lookupL (livesF f)) (paramsOf (VFun.blocks f)) l₀ a₀) ≡ false)
             × (memN h (Walk.jlive loud (lookupL (livesF f)) (paramsOf (VFun.blocks f)) l₁ a₁) ≡ false)
    dead-brt f {i} {l₀} {a₀} {l₁} {a₁} pos once d =
      let O = once-at f pos once d (∨-i (memN h (a₀ ++ a₁)) (refl-ᵇ h))
          module L = HL (lookupL (livesF f)) (paramsOf (VFun.blocks f)) (Once1.free O)
          split : countN h (usesC (i ⨾ brt h l₀ a₀ l₁ a₁)) ≡ countN h (useI i) + suc (countN h a₀ + countN h a₁)
          split = trans (countN-++ h (useI i) (h ∷ a₀ ++ a₁))
                    (cong (countN h (useI i) +_) (trans (cong (λ b → (if b then 1 else 0) + countN h (a₀ ++ a₁)) (refl-ᵇ h))
                                                         (cong suc (countN-++ h a₀ a₁))))
          arms0 : countN h a₀ + countN h a₁ ≤ 0
          arms0 = pred≤ (n≤o′ {countN h (useI i)} (≤-trans (≤-reflexive (sym split)) (Once1.atMost O)))
      in ind≤0 _ (≤-trans (L.ind-jl l₀ a₀) (≤-trans (m≤m+n (countN h a₀) (countN h a₁)) arms0))
       , ind≤0 _ (≤-trans (L.ind-jl l₁ a₁) (≤-trans (m≤n+m (countN h a₁) (countN h a₀)) arms0))
