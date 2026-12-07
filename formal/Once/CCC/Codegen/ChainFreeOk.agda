-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.ChainFreeOk — plan 0.159 (D632/D633, D661): ★ THE
-- CHAIN FREE RUNS, once for every list arm. `AllocExpandChain.walk` reads a
-- chain free that did not fault back to the blocks it freed; this is the
-- other direction. A chain linked through word `free-link` (`Lnk`), its
-- blocks distinct, each a live block of the size, and fuel for all of them:
-- the chain free is the blocks' frees one by one (`freeAll`), no fault.
-- The fuel the machine gives is the heap counter, enough when every block is
-- below it (`uniq-bound`, the spike's `distinct-bound`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.ChainFreeOk {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
import Data.Bool
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties
import Data.Unit
import Relation.Binary.PropositionalEquality
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Codegen.AllocExpandRen {FS} using (ref-of; blk)
open import Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk; lnk-last; lnk-frame; free-miss)
import Once.CCC.Codegen.AllocExpandChain
open LocState using (heapMem)
open AllocState using (block-size; freed)

module AE = AbstractExec {FS}

private
  ≡ᵇ-refl : ∀ r → (r ≡ᵇ r) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc r) = ≡ᵇ-refl r

  ≡ᵇ-miss : ∀ a b → ¬ a ≡ b → (a ≡ᵇ b) ≡ false
  ≡ᵇ-miss zero    zero    ne = ⊥-elim (ne refl)
  ≡ᵇ-miss zero    (suc b) ne = refl
  ≡ᵇ-miss (suc a) zero    ne = refl
  ≡ᵇ-miss (suc a) (suc b) ne = ≡ᵇ-miss a b (λ e → ne (cong suc e))


  -- the step's cases, by the three tests
  step-last : ∀ n f v l g c mn s al → g ≡ true → c ≡ true → AE.chainStep n f v l g c mn s al ≡ AE.freeBlock v s al
  step-last n f v l .true .true mn s al refl refl = refl

  step-on : ∀ n f v l g c mn s al {nx} → g ≡ true → c ≡ false → mn ≡ just nx
          → AE.chainStep n f v l g c mn s al ≡ AE.chainFree n f nx l (proj₁ (AE.freeBlock v s al)) (proj₂ (AE.freeBlock v s al))
  step-on n f v l .true .false .(just _) s al refl refl refl = refl

-- a block's base passes the free's gate when it is live and of the size
base-t : ∀ n b (al : AllocState {FS}) → block-size al b ≡ n → freed al b ≡ false → 0 < n → AE.baseOk n (blk b) al ≡ true
base-t (suc n) b al sz fr _ =
  cong₂ (λ x y → true ∧ x ∧ true ∧ not y) (trans (cong (_≡ᵇ suc n) sz) (≡ᵇ-refl (suc n))) fr

-- ★ the blocks freed one by one, first to last
freeAll : List ℕ → LocState FS → AllocState {FS} → LocState FS × AllocState {FS}
freeAll []       s al = s , al
freeAll (b ∷ bs) s al = freeAll bs (proj₁ (AE.freeBlock (blk b) s al)) (proj₂ (AE.freeBlock (blk b) s al))

-- ★★ THE CHAIN FREE RUNS: a linked chain of distinct live blocks of the size, with fuel for them
walk-ok : ∀ n f b bs t (s : LocState FS) (al : AllocState {FS}) → Lnk (heapMem s) b bs t
        → All (λ x → (block-size al x ≡ n) × (freed al x ≡ false)) (b ∷ bs) → 0 < n
        → Unique (b ∷ bs) → length (b ∷ bs) ≤ f
        → AE.chainFree n f (blk b) (blk t) s al ≡ freeAll (b ∷ bs) s al
walk-ok n (suc f) b [] .b s al refl ((sz , fr) ∷ []) pos u le =
  step-last n f (blk b) (blk b) _ _ _ s al (base-t n b al sz fr pos) (≡ᵇ-refl b)
walk-ok n (suc f) b (b′ ∷ bs) t s al (lk , lks) ((sz , fr) ∷ lv) pos (b∉ ∷ u) (s≤s le) =
  trans (step-on n f (blk b) (blk t) _ _ _ s al (base-t n b al sz fr pos) (≡ᵇ-miss b t b≢t) lk)
        (walk-ok n f b′ bs t s₁ al₁
           (lnk-frame (heapMem s) (heapMem s₁) b′ bs t (λ x m → free-miss (heapMem s) b (heap-loc (mkHeapRef x) 0) (λ e → ne-of x m e)) lks)
           (lv-all lv b∉)
           pos u le)
  where
    s₁  = proj₁ (AE.freeBlock (blk b) s al)
    al₁ = proj₂ (AE.freeBlock (blk b) s al)
    -- the walk's end is on the rest, so not this block
    b≢t : ¬ b ≡ t
    b≢t e = all-miss b∉ (lnk-last (heapMem s) b′ bs t lks) e
      where
        all-miss : ∀ {xs} → All (λ x → ¬ b ≡ x) xs → t ∈ xs → b ≡ t → ⊥
        all-miss (p ∷ _)  (here refl) e′ = p e′
        all-miss (_ ∷ ps) (there m)   e′ = all-miss ps m e′
    ne-of : ∀ x → x ∈ b′ ∷ bs → x ≡ b → ⊥
    ne-of x m e = go b∉ m
      where
        go : ∀ {xs} → All (λ y → ¬ b ≡ y) xs → x ∈ xs → ⊥
        go (p ∷ _)  (here refl) = p (sym e)
        go (_ ∷ ps) (there m′)  = go ps m′
    -- the rest stay live: this block's free marks only it
    lv-all : ∀ {xs} → All (λ x → (block-size al x ≡ n) × (freed al x ≡ false)) xs → All (λ x → ¬ b ≡ x) xs
           → All (λ x → (block-size al₁ x ≡ n) × (freed al₁ x ≡ false)) xs
    lv-all []                 []        = []
    lv-all {x ∷ _} ((sz′ , fr′) ∷ ls) (nb ∷ nbs) = (sz′ , cong₂ _∨_ (≡ᵇ-miss x b (λ e → nb (sym e))) fr′) ∷ lv-all ls nbs

------------------------------------------------------------------------
-- ★ THE FUEL SUFFICES: distinct blocks below the counter are at most as many
-- (the spike's `distinct-bound`)
------------------------------------------------------------------------

private
  -- a list without the value `k`, the rest below it
  record Rm (k : ℕ) (xs : List ℕ) : Set₁ where
    field
      ys  : List ℕ
      uys : Unique ys
      lt  : All (λ y → y < k) ys
      len : length xs ≤ suc (length ys)
      sub : ∀ {P : ℕ → Set} → All P xs → All P ys

  lower : ∀ k {x} → x ≡ k → ∀ ys → All (λ y → ¬ x ≡ y) ys → All (λ y → y < suc k) ys → All (λ y → y < k) ys
  lower k e []       []        []         = []
  lower k e (y ∷ ys) (ne ∷ nes) (lt ∷ lts) =
    Data.Nat.Properties.≤∧≢⇒< (Data.Nat.Properties.≤-pred lt) (λ yk → ne (trans e (sym yk))) ∷ lower k e ys nes lts

  rm : ∀ k xs → Unique xs → All (λ x → x < suc k) xs → Rm k xs
  rm k []       _          _          = record { ys = [] ; uys = [] ; lt = [] ; len = z≤n ; sub = λ _ → [] }
  rm k (x ∷ xs) (nx ∷ u) (lt ∷ a) = rmC (x Data.Nat.≟ k)
    where
      r : Rm k xs
      r = rm k xs u a
      tl : ∀ {P : ℕ → Set} → All P (x ∷ xs) → All P xs
      tl (_ ∷ ps) = ps
      cs : ∀ {P : ℕ → Set} → All P (x ∷ xs) → All P (x ∷ Rm.ys r)
      cs (p ∷ ps) = p ∷ Rm.sub r ps
      rmC : Dec (x ≡ k) → Rm k (x ∷ xs)
      rmC (yes x≡k) = record { ys = xs ; uys = u ; lt = lower k x≡k xs nx a ; len = Data.Nat.Properties.≤-refl ; sub = tl }
      rmC (no x≢k)  = record { ys = x ∷ Rm.ys r ; uys = Rm.sub r nx ∷ Rm.uys r
                             ; lt = Data.Nat.Properties.≤∧≢⇒< (Data.Nat.Properties.≤-pred lt) x≢k ∷ Rm.lt r
                             ; len = s≤s (Rm.len r) ; sub = cs }

uniq-bound : ∀ n xs → Unique xs → All (λ x → x < n) xs → length xs ≤ n
uniq-bound zero    []       u a        = z≤n
uniq-bound zero    (x ∷ xs) u (() ∷ a)
uniq-bound (suc k) xs       u a        = Data.Nat.Properties.≤-trans (Rm.len r) (s≤s (uniq-bound k (Rm.ys r) (Rm.uys r) (Rm.lt r)))
  where r = rm k xs u a

------------------------------------------------------------------------
-- ★ WHAT THE FREES DID: only the heap and the marks change; the blocks'
-- words are gone, every other word is kept; the blocks are marked, no other
------------------------------------------------------------------------

freeAll-loc : ∀ bs (s : LocState FS) (al : AllocState {FS}) → Σ (HeapMem FS) λ H → proj₁ (freeAll bs s al) ≡ record s { heapMem = H }
freeAll-loc []       s al = heapMem s , refl
freeAll-loc (b ∷ bs) s al = freeAll-loc bs (proj₁ (AE.freeBlock (blk b) s al)) (proj₂ (AE.freeBlock (blk b) s al))

freeAll-al : ∀ bs (s : LocState FS) (al : AllocState {FS}) → Σ (ℕ → Bool) λ M → proj₂ (freeAll bs s al) ≡ record al { freed = M }
freeAll-al []       s al = freed al , refl
freeAll-al (b ∷ bs) s al = freeAll-al bs (proj₁ (AE.freeBlock (blk b) s al)) (proj₂ (AE.freeBlock (blk b) s al))

freeAll-miss : ∀ bs (s : LocState FS) (al : AllocState {FS}) hl → All (λ b → ¬ ref-of hl ≡ b) bs
             → heapMem (proj₁ (freeAll bs s al)) hl ≡ heapMem s hl
freeAll-miss []       s al hl []         = refl
freeAll-miss (b ∷ bs) s al hl (ne ∷ nes) =
  trans (freeAll-miss bs (proj₁ (AE.freeBlock (blk b) s al)) (proj₂ (AE.freeBlock (blk b) s al)) hl nes)
        (free-miss (heapMem s) b hl ne)

-- an emptied word stays empty
freeAll-empty : ∀ bs (s : LocState FS) (al : AllocState {FS}) hl → heapMem s hl ≡ nothing
              → heapMem (proj₁ (freeAll bs s al)) hl ≡ nothing
freeAll-empty []       s al hl e = e
freeAll-empty (b ∷ bs) s al hl e =
  freeAll-empty bs (proj₁ (AE.freeBlock (blk b) s al)) (proj₂ (AE.freeBlock (blk b) s al)) hl
    (AE.freeMem-keeps (λ w → w ≡ nothing) (blk b) (heapMem s) hl refl e)

freeAll-hit : ∀ bs (s : LocState FS) (al : AllocState {FS}) hl → ref-of hl ∈ bs
            → heapMem (proj₁ (freeAll bs s al)) hl ≡ nothing
freeAll-hit (b ∷ bs) s al hl (here e)  =
  freeAll-empty bs (proj₁ (AE.freeBlock (blk b) s al)) (proj₂ (AE.freeBlock (blk b) s al)) hl
    (Once.CCC.Codegen.AllocExpandChain.free-hit {FS} (heapMem s) b hl e)
freeAll-hit (b ∷ bs) s al hl (there m) = freeAll-hit bs (proj₁ (AE.freeBlock (blk b) s al)) (proj₂ (AE.freeBlock (blk b) s al)) hl m

-- ★ the marks: a block not in the list keeps its mark (D687: what a caller's other cells need)
freeAll-mark-miss : ∀ bs (s : LocState FS) (al : AllocState {FS}) x → All (λ b → ¬ x ≡ b) bs
                  → freed (proj₂ (freeAll bs s al)) x ≡ freed al x
freeAll-mark-miss []       s al x []         = refl
freeAll-mark-miss (b ∷ bs) s al x (ne ∷ nes) =
  trans (freeAll-mark-miss bs (proj₁ (AE.freeBlock (blk b) s al)) (proj₂ (AE.freeBlock (blk b) s al)) x nes) (one x b ne)
  where
    one : ∀ x b → ¬ x ≡ b → (x ≡ᵇ b) ∨ freed al x ≡ freed al x
    one x b ne = cong (_∨ freed al x) (ff (x ≡ᵇ b) refl)
      where
        ff : ∀ q → (x ≡ᵇ b) ≡ q → (x ≡ᵇ b) ≡ false
        ff false e = e
        ff true  e = ⊥-elim (ne (Data.Nat.Properties.≡ᵇ⇒≡ x b (Relation.Binary.PropositionalEquality.subst Data.Bool.T (sym e) Data.Unit.tt)))
