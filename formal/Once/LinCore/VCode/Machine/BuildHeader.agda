-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.BuildHeader (was `VLoadHdr`, T4b) — plan 0.159 R2b (D734): ★ A CELL'S HEADER BUILT
-- on the VCode machine (`VCode.Compile.Lower.header`: a closure's, an unfold's). The
-- counter's block is allocated (`valloc`), word 0 the cell's own pointer,
-- words 1–4 code addresses (each `vcode` into a fresh name, then stored),
-- the payload's words from word `hdr` (`stN`). The block reads the words
-- back; every other block is as it was.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_; map)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Code; AbstractInstr; AllocState; module AllocState; LocState; module LocState)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Machine.BuildHeader
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vst; valloc; vcode; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (stN; hd; freshV; module Lowering)
open import Once.LinCore.Lower fmt bw using (tl)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (size-self)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell

-- the code words' stores: a fresh name loaded, then stored at the next word
codeSt : ℕ → ℕ → List (ℕ × LabelId) → List (VIns ℕ)
codeSt c o []             = []
codeSt c o ((n , ℓ) ∷ ps) = vcode n ℓ ∷ vst c o n ∷ codeSt c (suc o) ps

twoL : ∀ {X : Set} → List X → ℕ
twoL []       = 0
twoL (_ ∷ xs) = suc (suc (twoL xs))

-- ★ a header's code words' names and labels, as `VCode.Compile.Lower.header` takes them (its names fresh after the cell's)
hdrPs : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × LabelId)
hdrPs c jb jc jf jo =
  let ns = proj₁ (freshV 4 (suc c))
  in (hd ns , tl jb) ∷ (hd (Data.List.drop 1 ns) , tl jc) ∷ (hd (Data.List.drop 2 ns) , tl jf) ∷ (hd (Data.List.drop 3 ns) , tl jo) ∷ []

-- the four names above the cell's
mk4 : ∀ {c n₁ n₂ n₃ n₄} {ℓ₁ ℓ₂ ℓ₃ ℓ₄ : LabelId} → All (suc c ≤_) (n₁ ∷ n₂ ∷ n₃ ∷ n₄ ∷ [])
    → All (λ p → c < proj₁ p) ((n₁ , ℓ₁) ∷ (n₂ , ℓ₂) ∷ (n₃ , ℓ₃) ∷ (n₄ , ℓ₄) ∷ [])
mk4 (a ∷ b ∷ d ∷ f ∷ []) = a ∷ b ∷ d ∷ f ∷ []

module H {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; set-miss; set-hit; sets-miss; gets-sets-below)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (st-step; code-step; stN-run; alloc-step; allocM; outM; stM; inb; wh-hit; wh-miss; steps-+)
  open Lowering U ncty using (seqI)

  codeW : List (ℕ × LabelId) → List W
  codeW = map (λ p → SV-Code (proj₂ p))

  codeN : List (ℕ × LabelId) → List ℕ
  codeN = map proj₁

  heapOf : Mem → HeapLocation → Maybe W
  heapOf m = LocState.heapMem (Mem.loc m)

  seqI-++ : ∀ xs ys k → seqI (xs ++ ys) k ≡ seqI xs (seqI ys k)
  seqI-++ []       ys k = refl
  seqI-++ (x ∷ xs) ys k = cong (seqI (x ∷ [])) (seqI-++ xs ys k)

  -- a cell's words read back from a heap that agrees on them
  at-keep : ∀ {H H′ : HeapLocation → Maybe W} x o ws → At H x o ws
          → (∀ j → o ≤ j → j < o + length ws → H′ (cellLoc x j) ≡ H (cellLoc x j)) → At H′ x o ws
  at-keep x o []       _        _ = tt
  at-keep x o (w ∷ ws) (h , at) k =
    trans (k o Data.Nat.Properties.≤-refl (Data.Nat.Properties.m<m+n o (s≤s z≤n))) h
    , at-keep x (suc o) ws at (λ j le lt → k j (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n o) le)
                                              (subst (j <_) (sym (Data.Nat.Properties.+-suc o (length ws))) lt))

  at-++ : ∀ {H : HeapLocation → Maybe W} x o as bs → At H x o as → At H x (o + length as) bs → At H x o (as ++ bs)
  at-++ {H} x o []       bs _        b = subst (λ q → At H x q bs) (Data.Nat.Properties.+-identityʳ o) b
  at-++ {H} x o (a ∷ as) bs (h , at) b = h , at-++ x (suc o) as bs at (subst (λ q → At H x q bs) (Data.Nat.Properties.+-suc o (length as)) b)

  -- ★ the code words: each loaded into its name, then stored at the next word
  codesRun : ∀ frm bl k st c x o (ps : List (ℕ × LabelId)) (e : Env) m → e c ≡ just (cellPtr x) → All (λ p → ¬ c ≡ proj₁ p) ps
           → AllocState.freed (Mem.alloc m) (serial x) ≡ false → o + length ps ≤ AllocState.block-size (Mem.alloc m) (serial x)
           → LocState.halted (Mem.loc m) ≡ false
           → Σ Mem λ m′ → stepsS P (twoL ps) (vstate frm bl (seqI (codeSt c o ps) k) e m st) ≡ vstate frm bl k (sets e (codeN ps) (codeW ps)) m′ st
               × At (heapOf m′) x o (codeW ps)
               × (∀ hl → (¬ ref-of {FS} hl ≡ serial x ⊎ HeapLocation.heap-offset hl < o) → heapOf m′ hl ≡ heapOf m hl)
               × LocState.halted (Mem.loc m′) ≡ false × Mem.alloc m′ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  codesRun frm bl k st c x o []             e m ec cs fr le h = m , refl , tt , (λ _ _ → refl) , h , refl , refl
  codesRun frm bl k st c x o ((n , ℓ) ∷ ps) e m ec (cn ∷ cs) fr le h =
    proj₁ R
    , trans (cong (stepsS P (twoL ps)) (trans (cong (stepsS P 1) S₁) S₂)) (proj₁ (proj₂ R))
    , (trans (Un (cellLoc x o) (inj₂ (Data.Nat.Properties.n<1+n o))) (wh-hit (heapOf m) (cellLoc x o) w) , proj₁ (proj₂ (proj₂ R)))
    , (λ hl q → trans (Un hl (weak q)) (wh-miss (heapOf m) (cellLoc x o) w hl (ne hl q)))
    , proj₂ (proj₂ (proj₂ (proj₂ R)))
    where
      w  = SV-Code ℓ
      e₁ = set e n w
      m₁ = outM m w
      ec₁ : e₁ c ≡ just (cellPtr x)
      ec₁ = trans (set-miss e n w c cn) ec
      lt : o < AllocState.block-size (Mem.alloc m) (serial x)
      lt = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.m<m+n o (s≤s z≤n)) le
      S₁ = code-step frm bl (vst c o n ⨾ seqI (codeSt c (suc o) ps) k) st n ℓ e m h
      S₂ = st-step frm bl (seqI (codeSt c (suc o) ps) k) st c o n x e₁ m₁ ec₁ (set-hit e n w) (inb (Mem.alloc m) x o fr lt) h
      m₂ = stM m₁ (cellPtr x) w (cellLoc x o)
      le′ : suc o + length ps ≤ AllocState.block-size (Mem.alloc m) (serial x)
      le′ = subst (_≤ AllocState.block-size (Mem.alloc m) (serial x)) (Data.Nat.Properties.+-suc o (length ps)) le
      R = codesRun frm bl k st c x (suc o) ps e₁ m₂ ec₁ cs fr le′ h
      Un = proj₁ (proj₂ (proj₂ (proj₂ R)))
      weak : ∀ {hl} → (¬ ref-of {FS} hl ≡ serial x ⊎ HeapLocation.heap-offset hl < o)
           → (¬ ref-of {FS} hl ≡ serial x ⊎ HeapLocation.heap-offset hl < suc o)
      weak (inj₁ a) = inj₁ a
      weak (inj₂ b) = inj₂ (Data.Nat.Properties.m<n⇒m<1+n b)
      ne : ∀ hl → (¬ ref-of {FS} hl ≡ serial x ⊎ HeapLocation.heap-offset hl < o) → ¬ cellLoc x o ≡ hl
      ne .(cellLoc x o) (inj₁ a) refl = a refl
      ne .(cellLoc x o) (inj₂ b) refl = Data.Nat.Properties.<-irrefl refl b

  neP : ∀ {c} (ps : List (ℕ × LabelId)) → All (λ p → c < proj₁ p) ps → All (λ p → ¬ c ≡ proj₁ p) ps
  neP []       []       = []
  neP (_ ∷ ps) (l ∷ ls) = Data.Nat.Properties.<⇒≢ l ∷ neP ps ls

  neN : ∀ {c} (ps : List (ℕ × LabelId)) → All (λ p → c < proj₁ p) ps → All (λ d → ¬ c ≡ d) (codeN ps)
  neN []       []       = []
  neN (_ ∷ ps) (l ∷ ls) = Data.Nat.Properties.<⇒≢ l ∷ neN ps ls

  geN : ∀ {c} (ps : List (ℕ × LabelId)) → All (λ p → c < proj₁ p) ps → All (c ≤_) (codeN ps)
  geN []       []       = []
  geN (_ ∷ ps) (l ∷ ls) = Data.Nat.Properties.<⇒≤ l ∷ geN ps ls

  lenW : ∀ (ps : List (ℕ × LabelId)) → length (codeW ps) ≡ length ps
  lenW ps = Data.List.Properties.length-map (λ (p : ℕ × LabelId) → SV-Code {FS} (proj₂ p)) ps

  -- ★★ the header: the counter's block allocated; word 0 its pointer, then the code words, then the payload
  hdr-run : ∀ frm bl k st c K (ps : List (ℕ × LabelId)) xs ws (e : Env) m
          → gets e xs ≡ just ws → Below c xs → All (λ p → c < proj₁ p) ps
          → suc (length ps + length xs) ≤ K
          → AllocState.freed (Mem.alloc m) (AllocState.next-heap-ref (Mem.alloc m)) ≡ false
          → LocState.halted (Mem.loc m) ≡ false
          → Σ Mem λ m′
              → stepsS P (suc (suc (twoL ps + length xs)))
                  (vstate frm bl (seqI (valloc c K ∷ vst c 0 c ∷ codeSt c 1 ps ++ stN c (suc (length ps)) xs) k) e m st)
                ≡ vstate frm bl k (sets e (c ∷ codeN ps) (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m)) ∷ codeW ps)) m′ st
              × At (heapOf m′) (0 , AllocState.next-heap-ref (Mem.alloc m)) 0 (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m)) ∷ codeW ps ++ ws)
              × (∀ hl → ¬ ref-of {FS} hl ≡ AllocState.next-heap-ref (Mem.alloc m) → heapOf m′ hl ≡ heapOf m hl)
              × LocState.halted (Mem.loc m′) ≡ false × Mem.alloc m′ ≡ Mem.alloc (allocM m K)
              × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  hdr-run frm bl k st c K ps xs ws e m gx bx cps hK fr h =
    proj₁ N , EQ
    , ( trans (UnN L0 (inj₂ (s≤s z≤n))) (trans (UnC L0 (inj₂ (s≤s z≤n))) (wh-hit (heapOf m) L0 ptr))
      , at-++ x 1 (codeW ps) ws
          (at-keep x 1 (codeW ps) (proj₁ (proj₂ (proj₂ C)))
             (λ j le lt → UnN (cellLoc x j) (inj₂ (subst (j <_) (cong suc (lenW ps)) lt))))
          (subst (λ q → At (heapOf (proj₁ N)) x q ws) (cong suc (sym (lenW ps))) (proj₁ (proj₂ (proj₂ N)))))
    , (λ hl ne → trans (UnN hl (inj₁ ne)) (trans (UnC hl (inj₁ ne)) (wh-miss (heapOf m) L0 ptr hl (λ q → ne (cong (ref-of {FS}) (sym q))))))
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ N))))
    , trans (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ N)))))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C))))))
    , trans (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ N)))))) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C))))))
    where
      nx  = AllocState.next-heap-ref (Mem.alloc m)
      x   = (0 , nx)
      ptr = cellPtr x
      L0  = cellLoc x 0
      lp  = suc (length ps)
      rest = seqI (stN c lp xs) k
      m₁  = allocM m K
      e₁  = set e c ptr
      sz₁ : AllocState.block-size (Mem.alloc m₁) nx ≡ K
      sz₁ = size-self K nx (AllocState.block-size (Mem.alloc m))
      A1 = alloc-step frm bl (seqI (vst c 0 c ∷ codeSt c 1 ps ++ stN c lp xs) k) st c K e m h
      S0 = st-step frm bl (seqI (codeSt c 1 ps ++ stN c lp xs) k) st c 0 c x e₁ m₁ (set-hit e c ptr) (set-hit e c ptr)
                   (inb (Mem.alloc m₁) x 0 fr (subst (0 <_) (sym sz₁) (Data.Nat.Properties.<-≤-trans (s≤s z≤n) hK))) h
      m₂  = stM m₁ ptr ptr L0
      C   = codesRun frm bl rest st c x 1 ps e₁ m₂ (set-hit e c ptr) (neP ps cps) fr
                     (subst (lp ≤_) (sym sz₁) (Data.Nat.Properties.≤-trans (s≤s (Data.Nat.Properties.m≤m+n (length ps) (length xs))) hK)) h
      m₃  = proj₁ C
      e₃  = sets e₁ (codeN ps) (codeW ps)
      AL3 : Mem.alloc m₃ ≡ Mem.alloc m₁
      AL3 = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C)))))
      N   = stN-run frm bl k st c x lp xs ws e₃ m₃
                    (trans (sets-miss e₁ (codeN ps) (codeW ps) c (neN ps cps)) (set-hit e c ptr))
                    (trans (gets-sets-below e c (c ∷ codeN ps) (ptr ∷ codeW ps) xs bx (Data.Nat.Properties.≤-refl ∷ geN ps cps)) gx)
                    (trans (cong (λ a → AllocState.freed a nx) AL3) fr)
                    (subst (lp + length xs ≤_) (sym (trans (cong (λ a → AllocState.block-size a nx) AL3) sz₁)) hK)
                    (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ C)))))
      UnN = proj₁ (proj₂ (proj₂ (proj₂ N)))
      UnC = proj₁ (proj₂ (proj₂ (proj₂ C)))
      EQ  = trans (cong (stepsS P (twoL ps + length xs)) (trans (cong (stepS P) A1) S0))
              (trans (steps-+ (twoL ps) (length xs) (vstate frm bl (seqI (codeSt c 1 ps ++ stN c lp xs) k) e₁ m₂ st))
                (trans (cong (stepsS P (length xs))
                         (trans (cong (λ cd → stepsS P (twoL ps) (vstate frm bl cd e₁ m₂ st)) (seqI-++ (codeSt c 1 ps) (stN c lp xs) k))
                                (proj₁ (proj₂ C))))
                       (proj₁ (proj₂ N))))
