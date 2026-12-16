-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandChain — the chain free's expansion, simulated (D633, D640).
--
-- The primitive chain free walks from Output's block along each block's word
-- `free-link` to Input1's, freeing each one (gated as a free is, D640). The
-- walk that does not fault visits distinct live blocks of the size, each
-- linked to the next by a base pointer (`walk`, `Walked`). Its expansion
-- splices the renamed chain onto its class's list in five steps (`Run`): the
-- last block's link := the head, the head := the first. The chain's other
-- links are its renamed words already, so the relation then holds with the
-- walked blocks off the live part and on the list, in their order
-- (`Step.step-chain`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandChain {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Sum
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_; _<ᵇ_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-map⁻)
import Data.List.Membership.DecPropositional
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef; module HeapLocation; module HeapRef)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; flat-exec-instr; block-base?; straight-go; straight-at)
open FlatState
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.CCC.Codegen.AllocExpandRen {FS} using (ref-of; rec-loc; blk; rhl; rv)
open import Once.CCC.Codegen.AllocExpandRun {FS}
open MemOps {FS} using (writeLocToHeap)
open import Once.CCC.Codegen.AllocExpandFree {FS} using (hw-same; hw-other; base-of; Base)
open Base using (b-ref; b-ptr; b-size)
open import Once.CCC.Codegen.AllocExpandRel {FS} using (Rel; module Rel; Chain; Live)
open import Once.CCC.Codegen.AllocExpandPc {FS} using (off; off-suc; fetch-exp)
open import Once.CCC.Codegen.AllocExpandStep {FS} using (module L)

open LocState using (heapMem)
open AllocState using (block-size; freed)
private
  module AE = AbstractExec {FS}
private
  module DecM = Data.List.Membership.DecPropositional Data.Nat.Properties._≟_

------------------------------------------------------------------------
-- 0. Small facts
------------------------------------------------------------------------

private
  ≡ᵇ-refl : ∀ r → (r ≡ᵇ r) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc r) = ≡ᵇ-refl r

  ≡ᵇ-miss : ∀ a b → ¬ a ≡ b → (a ≡ᵇ b) ≡ false
  ≡ᵇ-miss zero    zero    ne = ⊥-elim (ne refl)
  ≡ᵇ-miss zero    (suc b) ne = refl
  ≡ᵇ-miss (suc a) zero    ne = refl
  ≡ᵇ-miss (suc a) (suc b) ne = ≡ᵇ-miss a b (λ e → ne (cong suc e))

  ≡ᵇ-t : ∀ {m n} → (m ≡ᵇ n) ≡ true → m ≡ n
  ≡ᵇ-t {m} {n} e = Data.Nat.Properties.≡ᵇ⇒≡ m n (subst Data.Bool.T (sym e) Data.Unit.tt)
    where import Data.Unit
          import Data.Bool

  ≡ᵇ-f : ∀ {m n} → (m ≡ᵇ n) ≡ false → ¬ m ≡ n
  ≡ᵇ-f {m} e refl = t≢f (trans (sym (≡ᵇ-refl m)) e)
    where t≢f : true ≡ false → ⊥
          t≢f ()

  inv3 : ∀ a b c → (a ∧ (b ∧ c)) ≡ true → (a ≡ true) × (b ≡ true) × (c ≡ true)
  inv3 true true true _ = refl , refl , refl

  not-t : ∀ {a : Bool} → not a ≡ true → a ≡ false
  not-t {false} _ = refl

  split∨ : ∀ (a b : Bool) → (a ∨ b) ≡ false → (a ≡ false) × (b ≡ false)
  split∨ false false _ = refl , refl

  t≢f : true ≡ false → ⊥
  t≢f ()

  nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

-- the cleared block's cells are empty; another block's are as they were
free-hit : ∀ (mem : HeapMem FS) r hl → ref-of hl ≡ r → AE.freeMem (blk r) mem hl ≡ nothing
free-hit mem r hl e = go (HeapRef.ref-id (HeapLocation.heap-ref hl) Data.Nat.≟ r)
  where
    go : ∀ (d : Dec (ref-of hl ≡ r)) → MemOps.clearBlock-aux {FS} d (mem hl) ≡ nothing
    go (yes _) = refl
    go (no ne) = ⊥-elim (ne e)

free-miss : ∀ (mem : HeapMem FS) r hl → ¬ ref-of hl ≡ r → AE.freeMem (blk r) mem hl ≡ mem hl
free-miss mem r hl ne = AE.freeMem-miss mem (heap-loc (mkHeapRef r) 0) r hl ne refl

------------------------------------------------------------------------
-- 1. The primitive walk, inverted
------------------------------------------------------------------------

-- the walked blocks' links: each block's word 0 the next one's base, the last `t`
Lnk : HeapMem FS → ℕ → List ℕ → ℕ → Set
Lnk h b []        t = b ≡ t
Lnk h b (b′ ∷ bs) t = h (heap-loc (mkHeapRef b) 0) ≡ just (blk b′) × Lnk h b′ bs t

-- the last is on the chain
lnk-last : ∀ h b bs t → Lnk h b bs t → t ∈ b ∷ bs
lnk-last h b []        t refl     = here refl
lnk-last h b (b′ ∷ bs) t (_ , lk) = there (lnk-last h b′ bs t lk)

-- the links, read through a heap that agrees on the chain's first words
lnk-frame : ∀ (h h′ : HeapMem FS) b bs t → (∀ x → x ∈ b ∷ bs → h′ (heap-loc (mkHeapRef x) 0) ≡ h (heap-loc (mkHeapRef x) 0))
          → Lnk h b bs t → Lnk h′ b bs t
lnk-frame h h′ b []        t same e        = e
lnk-frame h h′ b (b′ ∷ bs) t same (e , lk) =
  trans (same b (here refl)) e , lnk-frame h h′ b′ bs t (λ x m → same x (there m)) lk

-- ★ what a walk that does not fault did: the blocks it freed, from `v`'s to `t`
record Walked (n : ℕ) (v : StoredValue FS) (t : ℕ) (s : LocState FS) (al : AllocState {FS})
              (out : LocState FS × AllocState {FS}) : Set where
  field
    w-b     : ℕ
    w-bs    : List ℕ
    w-v     : v ≡ blk w-b
    w-lnk   : Lnk (heapMem s) w-b w-bs t
    w-base  : All (λ b → (block-size al b ≡ n) × (freed al b ≡ false)) (w-b ∷ w-bs)
    w-pos   : 0 < n
    w-uniq  : Unique (w-b ∷ w-bs)
    w-H     : HeapMem FS
    w-st    : proj₁ out ≡ record s { heapMem = w-H }
    w-hit   : ∀ hl → ref-of hl ∈ w-b ∷ w-bs → w-H hl ≡ nothing
    w-miss  : ∀ hl → ¬ ref-of hl ∈ w-b ∷ w-bs → w-H hl ≡ heapMem s hl
    w-M     : ℕ → Bool
    w-al    : proj₂ out ≡ record al { freed = w-M }
    w-mhit  : ∀ r → r ∈ w-b ∷ w-bs → w-M r ≡ true
    w-mmiss : ∀ r → ¬ r ∈ w-b ∷ w-bs → w-M r ≡ freed al r
open Walked

walk   : ∀ n f v t s al → LocState.faulted (proj₁ (AE.chainFree n f v (blk t) s al)) ≡ false
       → Walked n v t s al (AE.chainFree n f v (blk t) s al)
walk-g : ∀ n f b t s al g → AE.baseOk n (blk b) al ≡ g → ∀ c → (b ≡ᵇ t) ≡ c → ∀ mn → AE.linkOf (blk b) s ≡ mn
       → LocState.faulted (proj₁ (AE.chainStep n f (blk b) (blk t) g c mn s al)) ≡ false
       → Walked n (blk b) t s al (AE.chainStep n f (blk b) (blk t) g c mn s al)

walk n zero v t s al ()
walk n (suc f) (SV-Ptr (AtDynamic (heap-loc (mkHeapRef b) zero))) t s al nf = walk-g n f b t s al _ refl _ refl _ refl nf
walk n (suc f) (SV-Ptr (AtDynamic (heap-loc (mkHeapRef b) (suc o)))) t s al ()
walk n (suc f) (SV-Ptr (AtStack _ _)) t s al ()
walk n (suc f) (SV-Tag _) t s al ()
walk n (suc f) (SV-Lit _ _) t s al ()
walk n (suc f) (SV-Code _) t s al ()

walk-g n f b t s al false eg c ec mn em ()
walk-g n f b t s al true eg false ec nothing em ()
walk-g n f b t s al true eg true ec mn em nf = record
  { w-b = b ; w-bs = [] ; w-v = refl ; w-lnk = ≡ᵇ-t ec
  ; w-base = (sz , fr) ∷ [] ; w-pos = pos ; w-uniq = [] ∷ []
  ; w-H = AE.freeMem (blk b) (heapMem s) ; w-st = refl
  ; w-hit = λ { hl (here e) → free-hit (heapMem s) b hl e }
  ; w-miss = λ hl nm → free-miss (heapMem s) b hl (λ e → nm (here e))
  ; w-M = AE.freeMark (blk b) (freed al) ; w-al = refl
  ; w-mhit = λ { r (here refl) → cong (_∨ freed al r) (≡ᵇ-refl r) }
  ; w-mmiss = λ r nm → cong (_∨ freed al r) (≡ᵇ-miss r b (λ e → nm (here e))) }
  where
    i = inv3 (block-size al b ≡ᵇ n) (0 <ᵇ n) (not (freed al b)) eg
    sz = ≡ᵇ-t (proj₁ i)
    pos = Data.Nat.Properties.<ᵇ⇒< 0 n (subst Data.Bool.T (sym (proj₁ (proj₂ i))) Data.Unit.tt)
      where import Data.Unit
            import Data.Bool
    fr = not-t (proj₂ (proj₂ i))
walk-g n f b t s al true eg false ec (just nx) em nf = record
  { w-b = b ; w-bs = w-b W ∷ w-bs W ; w-v = refl
  ; w-lnk = trans em (cong just (w-v W)) , lnk-frame (heapMem s₁) (heapMem s) (w-b W) (w-bs W) t
              (λ x m → sym (free-miss (heapMem s) b (heap-loc (mkHeapRef x) 0) (notb x m))) (w-lnk W)
  ; w-base = (sz , fr) ∷ Data.List.Relation.Unary.All.map (λ { (z , q) → z , proj₂ (split∨ _ _ q) }) (w-base W)
  ; w-pos = pos
  ; w-uniq = Data.List.Relation.Unary.All.tabulate (λ {y} m e → notb y m (sym e)) ∷ w-uniq W
  ; w-H = w-H W ; w-st = w-st W
  ; w-hit = λ { hl (here e) → trans (w-miss W hl (λ m → notb (ref-of hl) m e)) (free-hit (heapMem s) b hl e)
              ; hl (there m) → w-hit W hl m }
  ; w-miss = λ hl nm → trans (w-miss W hl (λ m → nm (there m))) (free-miss (heapMem s) b hl (λ e → nm (here e)))
  ; w-M = w-M W ; w-al = w-al W
  ; w-mhit = λ { r (here refl) → trans (w-mmiss W r (λ m → notb r m refl)) (cong (_∨ freed al r) (≡ᵇ-refl r))
               ; r (there m) → w-mhit W r m }
  ; w-mmiss = λ r nm → trans (w-mmiss W r (λ m → nm (there m))) (cong (_∨ freed al r) (≡ᵇ-miss r b (λ e → nm (here e)))) }
  where
    i = inv3 (block-size al b ≡ᵇ n) (0 <ᵇ n) (not (freed al b)) eg
    sz = ≡ᵇ-t (proj₁ i)
    pos = Data.Nat.Properties.<ᵇ⇒< 0 n (subst Data.Bool.T (sym (proj₁ (proj₂ i))) Data.Unit.tt)
      where import Data.Unit
            import Data.Bool
    fr = not-t (proj₂ (proj₂ i))
    s₁ = proj₁ (AE.freeBlock (blk b) s al)
    al₁ = proj₂ (AE.freeBlock (blk b) s al)
    W = walk n f nx t s₁ al₁ nf
    -- the rest was live after this block's free, so it is not this block
    notb : ∀ x → x ∈ w-b W ∷ w-bs W → ¬ x ≡ b
    notb x m refl = t≢f (trans (sym (cong (_∨ freed al x) (≡ᵇ-refl x)))
                               (proj₂ (Data.List.Relation.Unary.All.lookup (w-base W) m)))

------------------------------------------------------------------------
-- 2. The expanded chain free's run: five steps
------------------------------------------------------------------------

module Run (prog : AbstractTrace) (x : FlatState) (h b n : ℕ) (v₀ : StoredValue FS)
           (f₀ : fetch prog (fpc x) ≡ just (store-rec w-s1))
           (f₁ : fetch prog (suc (fpc x)) ≡ just (load-rec h))
           (f₂ : fetch prog (suc (suc (fpc x))) ≡ just (store-at free-link))
           (f₃ : fetch prog (suc (suc (suc (fpc x)))) ≡ just (load-rec w-s1))
           (f₄ : fetch prog (suc (suc (suc (suc (fpc x))))) ≡ just (store-rec h))
           (hx : LocState.halted (floc x) ≡ false) (nx : AllocState.next-heap-ref (falloc x) ≡ suc n)
           (hd : LocState.heapMem (floc x) (rec-loc h) ≡ just v₀)
           (inx : readReg (LocState.regs (floc x)) Input1 ≡ blk b)
           -- (D769: the gate has checked both ends written)
           (oo : Registers.out-ok (LocState.regs (floc x)) ≡ true) (io : Registers.in1-ok (LocState.regs (floc x)) ≡ true)
           (ib : ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc x)) (AtDynamic (heap-loc (mkHeapRef b) 0)) ≡ true)
           (h≢1 : ¬ h ≡ w-s1) (b≢0 : ¬ b ≡ 0) where

  O = readReg (LocState.regs (floc x)) Output

  x₁ = record x  { floc = writeLocToHeap (floc x) (rec-loc w-s1) O ; fpc = suc (fpc x) }
  x₂ = record x₁ { floc = record (floc x₁) { regs = writeReg (LocState.regs (floc x₁)) Output v₀ } ; fpc = suc (fpc x₁) }
  x₃ = record x₂ { floc = writeLocToHeap (floc x₂) (heap-loc (mkHeapRef b) 0) v₀ ; fpc = suc (fpc x₂) }
  x₄ = record x₃ { floc = record (floc x₃) { regs = writeReg (LocState.regs (floc x₃)) Output O } ; fpc = suc (fpc x₃) }
  x₅ = record x₄ { floc = writeLocToHeap (floc x₄) (rec-loc h) (readReg (LocState.regs (floc x₄)) Output) ; fpc = suc (fpc x₄) }

  private
    rec≢ : ∀ {i j} → ¬ i ≡ j → ¬ rec-loc i ≡ rec-loc j
    rec≢ ne e = ne (cong HeapLocation.heap-offset e)
    blk≢rec : ∀ k → ¬ heap-loc (mkHeapRef b) 0 ≡ rec-loc k
    blk≢rec k e = b≢0 (cong (λ q → HeapRef.ref-id (HeapLocation.heap-ref q)) e)

  hd₁ : LocState.heapMem (floc x₁) (rec-loc h) ≡ just v₀
  hd₁ = trans (hw-other (LocState.heapMem (floc x)) (rec-loc w-s1) (rec-loc h) O (rec≢ (λ e → h≢1 (sym e)))) hd

  sc₃ : LocState.heapMem (floc x₃) (rec-loc w-s1) ≡ just O
  sc₃ = trans (hw-other (LocState.heapMem (floc x₂)) (heap-loc (mkHeapRef b) 0) (rec-loc w-s1) v₀ (blk≢rec w-s1))
              (hw-same (LocState.heapMem (floc x)) (rec-loc w-s1) O)

  -- ★ the five steps
  run : FlatSteps prog 5 x x₅
  run = FlatSteps-++ (run-store-rec-live prog x w-s1 n nx oo hx f₀)
       (FlatSteps-++ (run-load-rec prog x₁ h n v₀ nx hx f₁ hd₁)
       (FlatSteps-++ (run-store-at0 prog x₂ b inx ib refl io hx f₂)
       (FlatSteps-++ (run-load-rec prog x₃ w-s1 n O nx hx f₃ sc₃)
                     (run-store-rec-live prog x₄ h n nx refl hx f₄))))

  out-head : LocState.heapMem (floc x₅) (rec-loc h) ≡ just O
  out-head = hw-same (LocState.heapMem (floc x₄)) (rec-loc h) _

  out-link : LocState.heapMem (floc x₅) (heap-loc (mkHeapRef b) 0) ≡ just v₀
  out-link = trans (hw-other (LocState.heapMem (floc x₄)) (rec-loc h) (heap-loc (mkHeapRef b) 0) _ (λ e → blk≢rec h (sym e)))
                   (hw-same (LocState.heapMem (floc x₂)) (heap-loc (mkHeapRef b) 0) v₀)

  out-other : ∀ q → ¬ q ≡ rec-loc h → ¬ q ≡ heap-loc (mkHeapRef b) 0 → ¬ q ≡ rec-loc w-s1
            → LocState.heapMem (floc x₅) q ≡ LocState.heapMem (floc x) q
  out-other q n₁ n₂ n₃ =
    trans (hw-other (LocState.heapMem (floc x₄)) (rec-loc h) q _ (λ e → n₁ (sym e)))
      (trans (hw-other (LocState.heapMem (floc x₂)) (heap-loc (mkHeapRef b) 0) q v₀ (λ e → n₂ (sym e)))
             (hw-other (LocState.heapMem (floc x)) (rec-loc w-s1) q O (λ e → n₃ (sym e))))

------------------------------------------------------------------------
-- 3. ★ The chain free's step
------------------------------------------------------------------------

module Step (C : Classes) (P : AbstractTrace) (Sz : ℕ → Set)
            (uniform  : ∀ k k′ → Sz k → Sz k′ → cls C k ≡ cls C k′ → bsz C k ≡ bsz C k′)
            (fits     : ∀ k → k ≤ bsz C k)
            (in-range : ∀ k → cls C k < count C)
            (sz-chain : ∀ n k → fetch P n ≡ just (instr-free-chain k) → Sz k) where
  open Rel

  E = expand C P

  succ-of : ∀ {a m} → a < m → Σ ℕ λ n → m ≡ suc n
  succ-of {m = suc n} _ = n , refl

  -- a block of a positive size, not freed, is live
  sized-live : ∀ {fs gs} (R : Rel C P Sz fs gs) k b → 0 < k → block-size (falloc fs) b ≡ k → freed (falloc fs) b ≡ false
             → Live (falloc fs) b
  sized-live {fs} R k b k>0 sz fr = pos , below , fr
    where
      pos : 0 < b
      pos = nz b refl
        where
          nz : ∀ r → b ≡ r → 0 < b
          nz (suc r) e = subst (0 <_) (sym e) (s≤s z≤n)
          nz zero    e = ⊥-elim (Data.Nat.Properties.<-irrefl refl
                           (subst (0 <_) (trans (sym sz) (trans (cong (block-size (falloc fs)) e) (r-rec0 R))) k>0))
      below : b < AllocState.next-heap-ref (falloc fs)
      below = Data.Nat.Properties.≰⇒> λ ge → Data.Nat.Properties.<-irrefl refl (subst (0 <_) (trans (sym sz) (r-unsized R b ge)) k>0)

  -- a chain read through a heap that agrees on its cells
  chain-frame : ∀ (h h′ : HeapMem FS) σ (bs : List ℕ) v
              → (∀ b → b ∈ bs → h′ (heap-loc (mkHeapRef b) 0) ≡ h (heap-loc (mkHeapRef b) 0))
              → Chain h σ bs v → Chain h′ σ bs v
  chain-frame h h′ σ []       v same c = c
  chain-frame h h′ σ (b ∷ bs) v same (e , w , hw , c) =
    e , w , trans (same b (here refl)) hw , chain-frame h h′ σ bs w (λ b′ m → same b′ (there m)) c

  -- a list with the walked blocks spliced on, on its class
  push-all : ∀ {c c′ : ℕ} → Dec (c ≡ c′) → List ℕ → List ℕ → List ℕ
  push-all (yes _) xs ys = xs ++ ys
  push-all (no _)  xs ys = ys

  push-mem : ∀ {c c′ : ℕ} (d : Dec (c ≡ c′)) xs ys z → z ∈ push-all d xs ys → (c ≡ c′ × z ∈ xs) Data.Sum.⊎ z ∈ ys
  push-mem (yes e) xs ys z m = Data.Sum.map (λ m′ → e , m′) (λ m′ → m′) (∈-++⁻ xs m)
  push-mem (no _)  xs ys z m = Data.Sum.inj₂ m

  -- ★ the chain free: its splice, and the relation after
  step-chain : ∀ {fs gs} (R : Rel C P Sz fs gs) k → fetch P (fpc fs) ≡ just (instr-free-chain k) → LocState.halted (floc fs) ≡ false
             → LocState.faulted (floc (flat-exec-instr (instr-free-chain k) P fs)) ≡ false
             → Σ FlatState λ gs′ → FlatSteps E 5 gs gs′ × Rel C P Sz (flat-exec-instr (instr-free-chain k) P fs) gs′
  step-chain {fs} {gs} R k f hx nf =
    go (block-base? k (readReg (LocState.regs (floc fs)) Output) (falloc fs))
       (block-base? k (readReg (LocState.regs (floc fs)) Input1) (falloc fs))
       (Registers.out-ok (LocState.regs (floc fs))) (Registers.in1-ok (LocState.regs (floc fs))) refl refl refl nf
    where
      -- (D769: the gate reads both ends' bits too)
      go : ∀ a b c d → block-base? k (readReg (LocState.regs (floc fs)) Input1) (falloc fs) ≡ b
         → Registers.out-ok (LocState.regs (floc fs)) ≡ c → Registers.in1-ok (LocState.regs (floc fs)) ≡ d
         → LocState.faulted (floc (straight-at (a ∧ b ∧ (c ∧ d)) (instr-free-chain k) fs)) ≡ false
         → Σ FlatState λ gs′ → FlatSteps E 5 gs gs′ × Rel C P Sz (straight-at (a ∧ b ∧ (c ∧ d)) (instr-free-chain k) fs) gs′
      go false b    c     d     _ _ _ ()
      go true false c     d     _ _ _ ()
      go true true  false d     _ _ _ ()
      go true true  true  false _ _ _ ()
      go true true  true  true eb oo io nf′ = RR.x₅ , RR.run , subst (λ z → Rel C P Sz z RR.x₅) (sym eq) R′
        where
          s = floc fs
          al = falloc fs
          pc = fpc fs
          O = readReg (LocState.regs s) Output
          I = readReg (LocState.regs s) Input1
          N = AllocState.next-heap-ref al
          BI = base-of al k I eb
          t = b-ref BI
          nfw : LocState.faulted (proj₁ (AE.chainFree k N O (blk t) s al)) ≡ false
          nfw = subst (λ l → LocState.faulted (proj₁ (AE.chainFree k N O l s al)) ≡ false) (b-ptr BI) nf′
          W = walk k N O t s al nfw
          B = w-b W ∷ w-bs W
          H = w-H W
          M = w-M W
          fs″ = record fs { floc = record s { heapMem = H } ; falloc = record al { freed = M } ; fpc = suc pc }
          eq : straight-go (instr-free-chain k) fs ≡ fs″
          eq = cong (λ p → record fs { floc = proj₁ p ; falloc = proj₂ p ; fpc = suc pc })
                    (trans (cong (λ l → AE.chainFree k N O l s al) (b-ptr BI)) (cong₂ _,_ (w-st W) (w-al W)))
          inB-live : ∀ y → y ∈ B → Live al y
          inB-live y m = sized-live R k y (w-pos W) (proj₁ (Data.List.Relation.Unary.All.lookup (w-base W) m))
                                                   (proj₂ (Data.List.Relation.Unary.All.lookup (w-base W) m))
          tB : t ∈ B
          tB = lnk-last (heapMem s) (w-b W) (w-bs W) t (w-lnk W)
          lt = inB-live t tB
          c₀ = cls C k
          h = head-word c₀
          -- the expansion's fetches
          fe : ∀ j i → fetch (chain-code C k) j ≡ just i → fetch E (j + fpc gs) ≡ just i
          fe j i e′ = subst (λ z → fetch E z ≡ just i)
                            (trans (Data.Nat.Properties.+-comm (off C 0 P pc) j) (cong (j +_) (sym (r-pc R))))
                            (fetch-exp C 0 P pc (instr-free-chain k) f j i e′)
          f0 = fe 0 (store-rec w-s1) refl
          f1 = fe 1 (load-rec h) refl
          f2 = fe 2 (store-at free-link) refl
          f3 = fe 3 (load-rec w-s1) refl
          f4 = fe 4 (store-rec h) refl
          hg : LocState.halted (floc gs) ≡ false
          hg = trans (L.LRel.l-halt (r-loc R)) hx
          rb = r-below R t lt
          n = proj₁ (succ-of (proj₂ rb))
          nx = proj₂ (succ-of (proj₂ rb))
          hds = r-heads R c₀ (in-range k)
          v₀ = proj₁ hds
          hd = proj₁ (proj₂ hds)
          inx : readReg (LocState.regs (floc gs)) Input1 ≡ blk (ρ R t)
          inx = trans (L.LRel.l-regs (r-loc R) Input1 io) (cong (rv (ρ R)) (b-ptr BI))
          oeq : readReg (LocState.regs (floc gs)) Output ≡ blk (ρ R (w-b W))
          oeq = trans (L.LRel.l-regs (r-loc R) Output oo) (cong (rv (ρ R)) (w-v W))
          oog : Registers.out-ok (LocState.regs (floc gs)) ≡ true
          oog = trans (L.LRel.l-ok (r-loc R) Output) oo
          iog : Registers.in1-ok (LocState.regs (floc gs)) ≡ true
          iog = trans (L.LRel.l-ok (r-loc R) Input1) io
          b≢0 : ¬ ρ R t ≡ 0
          b≢0 e′ = Data.Nat.Properties.<-irrefl (sym e′) (proj₁ rb)
          -- the last block passes the store gate: its size at least the class's, at least 1
          ib : ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc gs)) (AtDynamic (heap-loc (mkHeapRef (ρ R t)) 0)) ≡ true
          ib = of-T (Data.Nat.Properties.<⇒<ᵇ (Data.Nat.Properties.<-≤-trans k>0
                 (Data.Nat.Properties.≤-trans (fits k)
                   (subst (λ z → bsz C z ≤ ExecFinal.live-size {FS} (falloc gs) (ρ R t)) (b-size BI)
                     (subst (bsz C (block-size al t) ≤_)
                            (sym (cong (λ fr → Data.Bool.if fr then 0 else block-size (falloc gs) (ρ R t)) (r-nofree R (ρ R t))))
                            (r-csize R t lt))))))
            where
              import Data.Bool
              k>0 : 0 < k
              k>0 = w-pos W
              of-T : ∀ {b : Bool} → Data.Bool.T b → b ≡ true
              of-T {true} _ = refl
          module RR = Run E gs h (ρ R t) n v₀ f0 f1 f2 f3 f4 hg nx hd inx oog iog ib (λ ()) b≢0
          G = RR.x₅
          -- liveness after the walk: before, off the walked blocks
          to′ : ∀ r′ → Live (record al { freed = M }) r′ → Live al r′ × ¬ r′ ∈ B
          to′ r′ (pos , lt′ , fr) = (pos , lt′ , trans (sym (w-mmiss W r′ nm)) fr) , nm
            where
              nm : ¬ r′ ∈ B
              nm m = t≢f (trans (sym (w-mhit W r′ m)) fr)
          fro′ : ∀ r′ → Live al r′ → ¬ r′ ∈ B → Live (record al { freed = M }) r′
          fro′ r′ (pos , lt′ , fr) nm = pos , lt′ , trans (w-mmiss W r′ nm) fr
          inj′ : ∀ a b′ → Live (record al { freed = M }) a → Live (record al { freed = M }) b′ → ρ R a ≡ ρ R b′ → a ≡ b′
          inj′ a b′ la lb = r-inj R a b′ (proj₁ (to′ a la)) (proj₁ (to′ b′ lb))
          -- a live block off the chain is not renamed to the last one's
          ρ≢t : ∀ r′ → Live al r′ → ¬ r′ ∈ B → ¬ ρ R r′ ≡ ρ R t
          ρ≢t r′ l nm e′ = nm (subst (_∈ B) (sym (r-inj R r′ t l lt e′)) tB)
          -- the expanded words the run did not write
          ref≢ : ∀ q j → 0 < ref-of q → ¬ q ≡ rec-loc j
          ref≢ q j p e′ = Data.Nat.Properties.<-irrefl (sym (cong ref-of e′)) p
          blk≢ : ∀ q → ¬ ref-of q ≡ ρ R t → ¬ q ≡ heap-loc (mkHeapRef (ρ R t)) 0
          blk≢ q ne e′ = ne (cong ref-of e′)
          kept : ∀ q → 0 < ref-of q → ¬ ref-of q ≡ ρ R t → heapMem (floc G) q ≡ heapMem (floc gs) q
          kept q p ne = RR.out-other q (ref≢ q h p) (blk≢ q ne) (ref≢ q w-s1 p)
          -- a renamed walked block
          inmap : ∀ b′ → b′ ∈ map (ρ R) B → Σ ℕ λ y → (y ∈ B) × (b′ ≡ ρ R y)
          inmap b′ m = ∈-map⁻ (ρ R) m
          lists′ : ℕ → List ℕ
          lists′ c = push-all (c Data.Nat.≟ c₀) (map (ρ R) B) (lists R c)
          -- a list's old blocks: their links are as they were
          chain-kept : ∀ c v → Chain (heapMem (floc gs)) (σ R) (lists R c) v → Chain (heapMem (floc G)) (σ R) (lists R c) v
          chain-kept c v ch = chain-frame (heapMem (floc gs)) (heapMem (floc G)) (σ R) (lists R c) v
                                (λ b′ m → kept (heap-loc (mkHeapRef b′) 0) (r-lpos R c b′ m) (λ e′ → r-not-free R t c b′ lt m (sym e′))) ch
          -- ★ the spliced chain: each walked block's renamed link is the next one's, the last's the old head
          seg : ∀ y ys → Lnk (heapMem s) y ys t → Unique (y ∷ ys) → (∀ z → z ∈ y ∷ ys → z ∈ B)
              → Chain (heapMem (floc G)) (σ R) (map (ρ R) (y ∷ ys) ++ lists R c₀) (blk (ρ R y))
          seg y [] refl u sub = refl , v₀ , RR.out-link , chain-kept c₀ v₀ (proj₂ (proj₂ hds))
          seg y (y′ ∷ ys) (e , lk) (ny ∷ u) sub = refl , blk (ρ R y′) , mid , seg y′ ys lk u (λ z m → sub z (there m))
            where
              ly = inB-live y (sub y (here refl))
              y≢t : ¬ y ≡ t
              y≢t = Data.List.Relation.Unary.All.lookup ny (lnk-last (heapMem s) y′ ys t lk)
              mid : heapMem (floc G) (heap-loc (mkHeapRef (ρ R y)) 0) ≡ just (blk (ρ R y′))
              mid = trans (kept (heap-loc (mkHeapRef (ρ R y)) 0) (proj₁ (r-below R y ly)) (λ e′ → y≢t (r-inj R y t ly lt e′)))
                          (L.LRel.l-heap (r-loc R) (heap-loc (mkHeapRef y) 0) (blk y′) ly e)
          heads′ : ∀ c → c < count C → Σ (StoredValue FS) λ v → heapMem (floc G) (rec-loc (head-word c)) ≡ just v
                                                             × Chain (heapMem (floc G)) (σ R) (lists′ c) v
          heads′ c c< = hd′ (c Data.Nat.≟ c₀)
            where
              hd′ : ∀ (d : Dec (c ≡ c₀)) → Σ (StoredValue FS) λ v → heapMem (floc G) (rec-loc (head-word c)) ≡ just v
                                                                × Chain (heapMem (floc G)) (σ R) (push-all d (map (ρ R) B) (lists R c)) v
              hd′ (yes refl) = blk (ρ R (w-b W)) , trans RR.out-head (cong just oeq) , seg (w-b W) (w-bs W) (w-lnk W) (w-uniq W) (λ z m → m)
              hd′ (no ne) = old (r-heads R c c<)
                where
                  suc-inj : ∀ {a b′} → suc a ≡ suc b′ → a ≡ b′
                  suc-inj refl = refl
                  old : (Σ (StoredValue FS) λ v → heapMem (floc gs) (rec-loc (head-word c)) ≡ just v
                                                × Chain (heapMem (floc gs)) (σ R) (lists R c) v)
                      → Σ (StoredValue FS) λ v → heapMem (floc G) (rec-loc (head-word c)) ≡ just v
                                                × Chain (heapMem (floc G)) (σ R) (lists R c) v
                  old (v , e′ , ch) = v , trans (RR.out-other (rec-loc (head-word c)) (λ e″ → ne (suc-inj (suc-inj (suc-inj (cong HeapLocation.heap-offset e″)))))
                                                   (λ e″ → b≢0 (sym (cong ref-of e″))) (λ ()) ) e′
                                    , chain-kept c v ch
          -- the spliced list holds each block once
          uniq : ∀ ys → Unique ys → (∀ z → z ∈ ys → z ∈ B) → Unique (map (ρ R) ys ++ lists R c₀)
          uniq [] _ _ = r-luniq R c₀
          uniq (y ∷ ys) (ny ∷ u) sub =
            Data.List.Relation.Unary.All.Properties.++⁺
              (Data.List.Relation.Unary.All.Properties.map⁺
                (Data.List.Relation.Unary.All.tabulate (λ {z} m e′ →
                   Data.List.Relation.Unary.All.lookup ny m (r-inj R y z ly (inB-live z (sub z (there m))) e′))))
              (Data.List.Relation.Unary.All.tabulate (λ {z} m e′ → r-not-free R y c₀ z ly m e′))
            ∷ uniq ys u (λ z m → sub z (there m))
            where
              ly = inB-live y (sub y (here refl))
          R′ : Rel C P Sz fs″ G
          R′ = record
            { ρ = ρ R ; σ = σ R ; lists = lists′
            ; r-pc = trans (cong (λ z → suc (suc (suc (suc (suc z))))) (r-pc R))
                           (sym (trans (off-suc C 0 P pc (instr-free-chain k) f) (Data.Nat.Properties.+-comm (off C 0 P pc) 5)))
            ; r-ret = r-ret R ; r-link = r-link R
            ; r-frame = r-frame R ; r-saved = r-saved R ; r-slots = r-slots R ; r-next-slot = r-next-slot R
            ; r-inj = inj′
            ; r-loc = record
                { l-regs = λ { Input1 ok → L.LRel.l-regs (r-loc R) Input1 ok ; Output ok → L.LRel.l-regs (r-loc R) Output ok ; (Gp i) ok → L.LRel.l-regs (r-loc R) (Gp i) ok }
                ; l-stack = L.LRel.l-stack (r-loc R)
                ; l-heap = λ hl v l e′ → let tl = to′ (ref-of hl) l in
                    trans (kept (rhl (ρ R) hl) (proj₁ (r-below R (ref-of hl) (proj₁ tl))) (ρ≢t (ref-of hl) (proj₁ tl) (proj₂ tl)))
                          (L.LRel.l-heap (r-loc R) hl v (proj₁ tl) (trans (sym (w-miss W hl (proj₂ tl))) e′))
                ; l-live = live′
                ; l-halt = L.LRel.l-halt (r-loc R) ; l-fault = L.LRel.l-fault (r-loc R)
                ; l-left = L.LRel.l-left (r-loc R) ; l-log = L.LRel.l-log (r-loc R)
                ; l-ok = λ { Input1 → L.LRel.l-ok (r-loc R) Input1 ; Output → sym oo ; (Gp i) → L.LRel.l-ok (r-loc R) (Gp i) } }
            ; r-clo = r-clo R
            ; r-size = r-size R
            ; r-below = λ r′ l → r-below R r′ (proj₁ (to′ r′ l))
            ; r-not-σ = λ r′ l → r-not-σ R r′ (proj₁ (to′ r′ l))
            ; r-not-free = λ r′ c b′ l m → nfree r′ c b′ l (push-mem (c Data.Nat.≟ c₀) (map (ρ R) B) (lists R c) b′ m)
            ; r-heads = heads′
            ; r-sent = trans (kept (heap-loc (mkHeapRef (σ R)) 0) (r-σpos R) (λ e″ → r-not-σ R t lt (sym e″))) (r-sent R)
            ; r-lpos = λ c b′ m → lpos c b′ (push-mem (c Data.Nat.≟ c₀) (map (ρ R) B) (lists R c) b′ m)
            ; r-σpos = r-σpos R
            ; r-nofree = r-nofree R
            ; r-unsized = r-unsized R
            ; r-rec0 = r-rec0 R
            ; r-csize = λ r′ l → r-csize R r′ (proj₁ (to′ r′ l))
            ; r-lsize = λ c b′ m k′ z ec → lsize c b′ (push-mem (c Data.Nat.≟ c₀) (map (ρ R) B) (lists R c) b′ m) k′ z ec
            ; r-lbelow = λ c b′ m → lbelow c b′ (push-mem (c Data.Nat.≟ c₀) (map (ρ R) B) (lists R c) b′ m)
            ; r-lσ = λ c b′ m → lσ c b′ (push-mem (c Data.Nat.≟ c₀) (map (ρ R) B) (lists R c) b′ m)
            ; r-luniq = λ c → luniq c (c Data.Nat.≟ c₀)
            ; r-lone = λ c c′ b′ m m′ → lone c c′ b′ (push-mem (c Data.Nat.≟ c₀) (map (ρ R) B) (lists R c) b′ m)
                                                    (push-mem (c′ Data.Nat.≟ c₀) (map (ρ R) B) (lists R c′) b′ m′)
            ; r-σbelow = r-σbelow R ; r-pnext = r-pnext R
            ; r-pfresh = λ r′ le → trans (w-mmiss W r′ (λ m → Data.Nat.Properties.<-irrefl refl
                                              (Data.Nat.Properties.<-≤-trans (proj₁ (proj₂ (inB-live r′ m))) le)))
                                         (r-pfresh R r′ le)
            ; r-ρbelow = r-ρbelow R }
            where
              Pm : ℕ → ℕ → Set
              Pm c b′ = (c ≡ c₀ × b′ ∈ map (ρ R) B) Data.Sum.⊎ b′ ∈ lists R c
              lbelow : ∀ c b′ → Pm c b′ → b′ < AllocState.next-heap-ref (falloc G)
              lbelow c b′ (Data.Sum.inj₁ (_ , m)) = let (y , yB , e) = inmap b′ m in
                subst (_< AllocState.next-heap-ref (falloc gs)) (sym e) (proj₂ (r-below R y (inB-live y yB)))
              lbelow c b′ (Data.Sum.inj₂ m) = r-lbelow R c b′ m
              lσ : ∀ c b′ → Pm c b′ → ¬ b′ ≡ σ R
              lσ c b′ (Data.Sum.inj₁ (_ , m)) e′ = let (y , yB , e) = inmap b′ m in r-not-σ R y (inB-live y yB) (trans (sym e) e′)
              lσ c b′ (Data.Sum.inj₂ m) = r-lσ R c b′ m
              lpos : ∀ c b′ → Pm c b′ → 0 < b′
              lpos c b′ (Data.Sum.inj₁ (_ , m)) = let (y , yB , e) = inmap b′ m in
                subst (0 <_) (sym e) (proj₁ (r-below R y (inB-live y yB)))
              lpos c b′ (Data.Sum.inj₂ m) = r-lpos R c b′ m
              luniq : ∀ c (d : Dec (c ≡ c₀)) → Unique (push-all d (map (ρ R) B) (lists R c))
              luniq c (yes refl) = uniq B (w-uniq W) (λ z m → m)
              luniq c (no _)     = r-luniq R c
              -- a renamed walked block was on no list
              off-old : ∀ c′ b′ → b′ ∈ map (ρ R) B → b′ ∈ lists R c′ → ⊥
              off-old c′ b′ m m′ = let (y , yB , e) = inmap b′ m in r-not-free R y c′ b′ (inB-live y yB) m′ (sym e)
              lone : ∀ c c′ b′ → Pm c b′ → Pm c′ b′ → c ≡ c′
              lone c c′ b′ (Data.Sum.inj₁ (e₁ , _)) (Data.Sum.inj₁ (e₂ , _)) = trans e₁ (sym e₂)
              lone c c′ b′ (Data.Sum.inj₁ (_ , m)) (Data.Sum.inj₂ m′) = ⊥-elim (off-old c′ b′ m m′)
              lone c c′ b′ (Data.Sum.inj₂ m) (Data.Sum.inj₁ (_ , m′)) = ⊥-elim (off-old c b′ m′ m)
              lone c c′ b′ (Data.Sum.inj₂ m) (Data.Sum.inj₂ m′) = r-lone R c c′ b′ m m′
              live′ : ∀ hl v → H hl ≡ just v → Live (record al { freed = M }) (ref-of hl)
              live′ hl v e′ = by (ref-of hl DecM.∈? B)
                where
                  by : Dec (ref-of hl ∈ B) → Live (record al { freed = M }) (ref-of hl)
                  by (yes m) = ⊥-elim (nothing≢just (trans (sym (w-hit W hl m)) e′))
                  by (no nm) = fro′ (ref-of hl) (L.LRel.l-live (r-loc R) hl v (trans (sym (w-miss W hl nm)) e′)) nm
              nfree : ∀ r′ c b′ → Live (record al { freed = M }) r′ → Pm c b′ → ¬ ρ R r′ ≡ b′
              nfree r′ c b′ l (Data.Sum.inj₁ (_ , m)) e′ = let (y , yB , e) = inmap b′ m in
                proj₂ (to′ r′ l) (subst (_∈ B) (sym (r-inj R r′ y (proj₁ (to′ r′ l)) (inB-live y yB) (trans e′ e))) yB)
              nfree r′ c b′ l (Data.Sum.inj₂ m) = r-not-free R r′ c b′ (proj₁ (to′ r′ l)) m
              lsize : ∀ c b′ → Pm c b′ → ∀ k′ → Sz k′ → cls C k′ ≡ c → bsz C k′ ≤ block-size (falloc G) b′
              lsize c b′ (Data.Sum.inj₁ (ec₀ , m)) k′ z ec = let (y , yB , e) = inmap b′ m in
                subst (λ q → bsz C k′ ≤ block-size (falloc gs) q) (sym e)
                  (subst (_≤ block-size (falloc gs) (ρ R y)) (sym (uniform k′ k z (sz-chain pc k f) (trans ec ec₀)))
                    (subst (λ q → bsz C q ≤ block-size (falloc gs) (ρ R y)) (proj₁ (Data.List.Relation.Unary.All.lookup (w-base W) yB))
                      (r-csize R y (inB-live y yB))))
              lsize c b′ (Data.Sum.inj₂ m) k′ z ec = r-lsize R c b′ m k′ z ec
