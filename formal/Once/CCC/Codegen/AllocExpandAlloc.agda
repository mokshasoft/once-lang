-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandAlloc — the alloc's expansion, simulated (D470, 3c3b).
--
-- The primitive alloc hands out the counter's block into its register `d`,
-- the other scratch registers dropped; its expansion pops the class's list
-- (eight steps: the head block, its link the new head, the block moved into
-- `d`, the ghost drop) or, at null, bumps the expanded counter (five
-- steps, the primitive itself). Either way the registers are as the
-- primitive's (`DropScratch.After`), with no save.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandAlloc {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef; module HeapLocation; module HeapRef)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; flat-exec-instr; find-label)
open FlatState
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.CCC.Codegen.AllocExpandRen {FS} using (ref-of; rec-loc; blk)
open import Once.CCC.Codegen.AllocExpandRun {FS}
open import Once.CCC.Codegen.AllocExpandFree {FS} using (hw-same; hw-other)
open import Once.CCC.Machine.DropScratch using (After; after-pop; after-bump; after-alloc; after-rel; wr-read; wr-ok)
open MemOps {FS} using (writeLocToHeap)

private
  rec≢ : ∀ {i j} → ¬ i ≡ j → ¬ rec-loc i ≡ rec-loc j
  rec≢ ne e = ne (cong HeapLocation.heap-offset e)

  blk≢rec : ∀ b k → ¬ b ≡ 0 → ¬ heap-loc (mkHeapRef b) 0 ≡ rec-loc k
  blk≢rec b k b≢0 e = b≢0 (cong (λ q → HeapRef.ref-id (HeapLocation.heap-ref q)) e)

  -- the head just loaded into `d`: readable, and its test (null: an empty list) is the word's
  head-rd : ∀ (s : LocState FS) d v → regIn FS d ≡ true → regRd (record s { regs = writeReg (LocState.regs s) d v }) d ≡ true
  head-rd s d v rd = trans (cong (λ b → b Data.Bool.∧ reg-ok (writeReg (LocState.regs s) d v) d) rd) (wr-ok d v (LocState.regs s))

  head-test : ∀ al (s : LocState FS) d v → regIn FS d ≡ true
            → FlatMachine.polar {FS} true (FlatMachine.reg-test {FS} al (record s { regs = writeReg (LocState.regs s) d v }) (cd-tag d))
              ≡ FlatMachine.polar {FS} true (FlatMachine.tag-test {FS} (just v))
  head-test al s d v rd = trans (cong (λ b → FlatMachine.polar {FS} true (ifRd b (FlatMachine.tag-test {FS} (just (readReg (writeReg (LocState.regs s) d v) d))))) (head-rd s d v rd))
                                (cong (λ x → FlatMachine.polar {FS} true (FlatMachine.tag-test {FS} (just x))) (wr-read d v (LocState.regs s)))

------------------------------------------------------------------------
-- The pop: the class's head block handed out, its link the new head
------------------------------------------------------------------------

module Pop (prog : AbstractTrace) (x : FlatState) (h b n j₀ : ℕ) (d : AbstractReg) (Ld Lb : LabelId) (w : StoredValue FS)
           (f₀ : fetch prog (fpc x) ≡ just (instr-load (s-word (p-rec h)) d))
           (f₁ : fetch prog (1 + fpc x) ≡ just (instr-ctrl (c-branch-reg (cd-tag d) true Lb)))
           (f₂ : fetch prog (2 + fpc x) ≡ just (instr-list (l-next d h)))
           (f₃ : fetch prog (3 + fpc x) ≡ just (instr-reg-op (r-dead d)))
           (f₄ : fetch prog (4 + fpc x) ≡ just (instr-ctrl (c-jmp Ld)))
           (fl : find-label prog Ld ≡ just j₀)
           (f₅ : fetch prog j₀ ≡ just (instr-ctrl (c-label Ld)))
           (hx : LocState.halted (floc x) ≡ false) (nx : AllocState.next-heap-ref (falloc x) ≡ suc n) (rd : regIn FS d ≡ true)
           (hd : LocState.heapMem (floc x) (rec-loc h) ≡ just (blk b))
           (lnk : LocState.heapMem (floc x) (heap-loc (mkHeapRef b) 0) ≡ just w) where

  x₁ = record x  { floc = record (floc x) { regs = writeReg (LocState.regs (floc x)) d (blk b) } ; fpc = suc (fpc x) }
  x₂ = record x₁ { fpc = suc (fpc x₁) }
  x₃ = record x₂ { floc = writeLocToHeap (floc x₂) (rec-loc h) w ; fpc = suc (fpc x₂) }
  x₄ = record x₃ { floc = record (floc x₃) { regs = dropScratch d (LocState.regs (floc x₃)) } ; fpc = suc (fpc x₃) }
  x₅ = record x₄ { fpc = j₀ }
  x₆ = record x₅ { fpc = suc j₀ }

  private
    rdd : regRd (floc x₁) d ≡ true
    rdd = head-rd (floc x) d (blk b) rd

  run : FlatSteps prog 6 x x₆
  run = FlatSteps-++ (run-load-rec-r prog x d h n (blk b) nx rd hx f₀ hd)
       (FlatSteps-++ (run-branch-not prog x₁ (cd-tag d) true Lb (head-test (falloc x) (floc x) d (blk b) rd) hx f₁)
       (FlatSteps-++ (run-next prog x₂ d h n b w nx hx f₂ rdd (wr-read d (blk b) (LocState.regs (floc x))) lnk)
       (FlatSteps-++ (run-dead prog x₃ d hx f₃)
       (FlatSteps-++ (run-jmp prog x₄ Ld j₀ fl hx f₄)
                     (run-label prog x₅ Ld hx f₅)))))

  -- what it leaves: the registers as the primitive's, the head the link
  out-regs : After d (blk b) (LocState.regs (floc x)) (LocState.regs (floc x₆))
  out-regs = after-pop d (blk b) (LocState.regs (floc x))

  out-head : LocState.heapMem (floc x₆) (rec-loc h) ≡ just w
  out-head = hw-same (LocState.heapMem (floc x)) (rec-loc h) w

  out-other : ∀ q → ¬ q ≡ rec-loc h → LocState.heapMem (floc x₆) q ≡ LocState.heapMem (floc x) q
  out-other q n₁ = hw-other (LocState.heapMem (floc x)) (rec-loc h) q w (λ e → n₁ (sym e))

------------------------------------------------------------------------
-- The bump: the list empty (its head null), the counter's block
------------------------------------------------------------------------

module Bump (prog : AbstractTrace) (x : FlatState) (h n j₁ m : ℕ) (t : Bool) (d : AbstractReg) (Lb Ld : LabelId)
            (f₀ : fetch prog (fpc x) ≡ just (instr-load (s-word (p-rec h)) d))
            (f₁ : fetch prog (1 + fpc x) ≡ just (instr-ctrl (c-branch-reg (cd-tag d) true Lb)))
            (fl : find-label prog Lb ≡ just j₁)
            (f₂ : fetch prog j₁ ≡ just (instr-ctrl (c-label Lb)))
            (f₃ : fetch prog (1 + j₁) ≡ just (allocI t d m))
            (f₄ : fetch prog (2 + j₁) ≡ just (instr-ctrl (c-label Ld)))
            (hx : LocState.halted (floc x) ≡ false) (nx : AllocState.next-heap-ref (falloc x) ≡ suc n) (rd : regIn FS d ≡ true)
            (hd : LocState.heapMem (floc x) (rec-loc h) ≡ just (SV-Tag 0)) where

  x₁ = record x  { floc = record (floc x) { regs = writeReg (LocState.regs (floc x)) d (SV-Tag 0) } ; fpc = suc (fpc x) }
  x₂ = record x₁ { fpc = j₁ }
  x₃ = record x₂ { fpc = suc j₁ }
  x₄ = record x₃ { floc = record (floc x₃) { regs = writeReg (dropScratch d (LocState.regs (floc x₃))) d (blk (AllocState.next-heap-ref (falloc x₃))) }
                 ; falloc = record (falloc x₃) { next-heap-ref = suc (AllocState.next-heap-ref (falloc x₃))
                                               ; block-size = size-with m (AllocState.next-heap-ref (falloc x₃)) (AllocState.block-size (falloc x₃)) }
                 ; fpc = suc (fpc x₃) }
  x₅ = record x₄ { fpc = suc (fpc x₄) }

  run : FlatSteps prog 5 x x₅
  run = FlatSteps-++ (run-load-rec-r prog x d h n (SV-Tag 0) nx rd hx f₀ hd)
       (FlatSteps-++ (run-branch-taken prog x₁ (cd-tag d) true Lb j₁ (head-test (falloc x) (floc x) d (SV-Tag 0) rd) fl hx f₁)
       (FlatSteps-++ (run-label prog x₂ Lb hx f₂)
       (FlatSteps-++ (run-allocB prog x₃ t d m rd hx f₃)
                     (run-label prog x₄ Ld hx f₄))))

  -- the registers as the primitive's
  out-regs : After d (blk (AllocState.next-heap-ref (falloc x))) (LocState.regs (floc x)) (LocState.regs (floc x₅))
  out-regs = after-bump d (SV-Tag 0) (blk (AllocState.next-heap-ref (falloc x))) (LocState.regs (floc x))

------------------------------------------------------------------------
-- The renaming extended at the new block
------------------------------------------------------------------------

open import Data.Nat using (_<_; _≤_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties
open import Once.CCC.Codegen.AllocExpandRen {FS} using (rv; rhl)
open import Once.CCC.Codegen.AllocExpandStep {FS} using (module L)
open import Once.CCC.Codegen.AllocExpandRel {FS} using (Live)
import Once.CCC.Machine.FlatStoreWF
private
  module WF = Once.CCC.Machine.FlatStoreWF FS

ext : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
ext ρ p b r = Data.Bool.if r ≡ᵇ p then b else ρ r

private
  ≡ᵇ-refl : ∀ r → (r ≡ᵇ r) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc r) = ≡ᵇ-refl r

  ≡ᵇ-miss : ∀ a b → ¬ a ≡ b → (a ≡ᵇ b) ≡ false
  ≡ᵇ-miss zero    zero    ne = ⊥-elim (ne refl)
  ≡ᵇ-miss zero    (suc b) ne = refl
  ≡ᵇ-miss (suc a) zero    ne = refl
  ≡ᵇ-miss (suc a) (suc b) ne = ≡ᵇ-miss a b (λ e → ne (cong suc e))

ext-at : ∀ ρ p b → ext ρ p b p ≡ b
ext-at ρ p b = cong (λ t → Data.Bool.if t then b else ρ p) (≡ᵇ-refl p)

ext-off : ∀ ρ p b r → ¬ r ≡ p → ext ρ p b r ≡ ρ r
ext-off ρ p b r ne = cong (λ t → Data.Bool.if t then b else ρ r) (≡ᵇ-miss r p ne)

-- below the new block, the extended renaming is the old one
ext-below : ∀ ρ p b r → r < p → ext ρ p b r ≡ ρ r
ext-below ρ p b r lt = ext-off ρ p b r (λ e → Data.Nat.Properties.<-irrefl e lt)

-- a value below the counter is renamed alike
rv-agree : ∀ (ρ ρ′ : ℕ → ℕ) n v → (∀ r → r < n → ρ′ r ≡ ρ r) → WF.sv-below n v → rv ρ′ v ≡ rv ρ v
rv-agree ρ ρ′ n (SV-Ptr (AtDynamic (heap-loc (mkHeapRef r) o))) ag b =
  cong (λ z → SV-Ptr (AtDynamic (heap-loc (mkHeapRef z) o))) (ag r b)
rv-agree ρ ρ′ n (SV-Ptr (AtStack _ _)) ag b = refl
rv-agree ρ ρ′ n (SV-Tag _) ag b = refl
rv-agree ρ ρ′ n (SV-Lit _ _) ag b = refl
rv-agree ρ ρ′ n (SV-Code _) ag b = refl

mrv-agree : ∀ (ρ ρ′ : ℕ → ℕ) n mv → (∀ r → r < n → ρ′ r ≡ ρ r) → WF.svm-below n mv
          → Data.Maybe.map (rv ρ′) mv ≡ Data.Maybe.map (rv ρ) mv
mrv-agree ρ ρ′ n (just v) ag b = cong just (rv-agree ρ ρ′ n v ag b)
mrv-agree ρ ρ′ n nothing  ag b = refl

-- the LocState relation, by a renaming that agrees below the counter
lrel-ρ : ∀ {ρ ρ′ : ℕ → ℕ} {Lv : ℕ → Set} {inj inj′} {s t} n
       → (∀ r → r < n → ρ′ r ≡ ρ r) → WF.StoreWF n s → (∀ r → Lv r → r < n)
       → L.LRel ρ Lv inj s t → L.LRel ρ′ Lv inj′ s t
lrel-ρ {ρ} {ρ′} {Lv} {s = s} {t} n ag wf lb R = record
  { l-regs = λ r ok → trans (L.LRel.l-regs R r ok) (sym (rv-agree ρ ρ′ n (readReg (LocState.regs s) r) ag (WF.StoreWF.wf-regs wf r)))
  ; l-stack = λ f k → trans (L.LRel.l-stack R f k) (sym (mrv-agree ρ ρ′ n (LocState.stackMem s f k) ag (WF.StoreWF.wf-stack wf f k)))
  ; l-heap = λ hl v l e → trans (cong (LocState.heapMem t) (hl-agree hl l))
                           (trans (L.LRel.l-heap R hl v l e)
                                  (cong just (sym (rv-agree ρ ρ′ n v ag (subst (WF.svm-below n) e (WF.StoreWF.wf-heap wf hl))))))
  ; l-live = L.LRel.l-live R
  ; l-halt = L.LRel.l-halt R ; l-fault = L.LRel.l-fault R ; l-left = L.LRel.l-left R ; l-log = L.LRel.l-log R ; l-ok = L.LRel.l-ok R }
  where
    hl-agree : ∀ hl → Lv (ref-of hl) → rhl ρ′ hl ≡ rhl ρ hl
    hl-agree hl l = cong (λ z → heap-loc (mkHeapRef z) (HeapLocation.heap-offset hl)) (ag (ref-of hl) (lb (ref-of hl) l))

------------------------------------------------------------------------
-- ★ The alloc's step
------------------------------------------------------------------------

open import Once.CCC.Codegen.AllocExpandRel {FS} using (Rel; module Rel; Chain; chain-frame)
open import Once.CCC.Codegen.AllocExpandPc {FS} using (off; off-suc; fetch-exp; own-labelB; scan-bumpB; scan-doneB)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Once.CCC.Label using (module LabelId)
import Data.Sum
open FlatMachine {FS} using (fl-go)

-- liveness after an alloc: before, and the new block
module Fresh (al : AllocState {FS}) (k : ℕ) where
  p = AllocState.next-heap-ref al
  al′ = record al { next-heap-ref = suc p ; block-size = size-with k p (AllocState.block-size al) }

  live-new : ∀ r → Live al′ r → Live al r Data.Sum.⊎ r ≡ p
  live-new r (pos , lt , fr) = by (Data.Nat.Properties.m≤n⇒m<n∨m≡n (Data.Nat.Properties.≤-pred lt))
    where
      by : r < p Data.Sum.⊎ r ≡ p → Live al r Data.Sum.⊎ r ≡ p
      by (Data.Sum.inj₁ lt′) = Data.Sum.inj₁ (pos , lt′ , fr)
      by (Data.Sum.inj₂ e)   = Data.Sum.inj₂ e

  live-old : ∀ r → Live al r → Live al′ r
  live-old r (pos , lt , fr) = pos , Data.Nat.Properties.m<n⇒m<1+n lt , fr

  live-p : 0 < p → AllocState.freed al p ≡ false → Live al′ p
  live-p pos fr = pos , Data.Nat.Properties.n<1+n p , fr

  size-p : AllocState.block-size al′ p ≡ k
  size-p = go (p Data.Nat.≟ p)
    where
      go : ∀ (d : Relation.Nullary.Dec (p ≡ p)) → size-with-aux k {p} {p} (AllocState.block-size al) d ≡ k
      go (yes _) = refl
      go (no ne) = ⊥-elim (ne refl)

  size-old : ∀ r → ¬ r ≡ p → AllocState.block-size al′ r ≡ AllocState.block-size al r
  size-old r ne = go (r Data.Nat.≟ p)
    where
      go : ∀ (d : Relation.Nullary.Dec (r ≡ p)) → size-with-aux k {r} {p} (AllocState.block-size al) d ≡ AllocState.block-size al r
      go (yes e) = ⊥-elim (ne e)
      go (no _)  = refl

module AStep (C : Classes) (P : AbstractTrace) (Sz : ℕ → Set)
             (uniform  : ∀ k k′ → Sz k → Sz k′ → cls C k ≡ cls C k′ → bsz C k ≡ bsz C k′)
             (fits     : ∀ k → k ≤ bsz C k)
             (in-range : ∀ k → cls C k < count C)
             (sz-alloc : ∀ n t r k → fetch P n ≡ just (allocI t r k) → Sz k)
             (img      : ∀ n m → fetch P n ≡ just (instr-ctrl (c-label m)) → ImgL m) where
  open Rel

  E = expand C P

  -- a number below another: the other is a successor
  succ-of : ∀ {a m} → a < m → Σ ℕ λ n → m ≡ suc n
  succ-of {m = suc n} _ = n , refl

  -- (D834 option a) either allocation's code, by its kind: the class's bump (`false`) or the pushed one (`true`)
  exp-alloc : ∀ t site d k → expand-at C site (allocI t d k) ≡ alloc-codeB C t site d k
  exp-alloc false site d k = refl
  exp-alloc true  site d k = refl

  -- …and either one's primitive step, its write check passed: the same update
  exec-alloc : ∀ {fs} t d k → regIn FS d ≡ true → flat-exec-instr (allocI t d k) P fs ≡ FlatMachine.straight-at {FS} true (instr-alloc-heap d k) fs
  exec-alloc {fs} false d k rd = cong (λ b′ → FlatMachine.straight-at {FS} b′ (instr-alloc-heap d k) fs) rd
  exec-alloc {fs} true  d k rd = cong (λ b′ → FlatMachine.straight-at {FS} b′ (instr-list (l-bumpt d k)) fs) rd

  module Setup {fs gs} (R : Rel C P Sz fs gs) (t : Bool) (d : AbstractReg) (k : ℕ) (f : fetch P (fpc fs) ≡ just (allocI t d k))
               (hx : LocState.halted (floc fs) ≡ false) where
    c₀ = cls C k
    h = head-word c₀
    pc = fpc fs
    site = pc + 0
    p = AllocState.next-heap-ref (falloc fs)

    fe : ∀ j i → fetch (alloc-codeB C t site d k) j ≡ just i → fetch E (j + fpc gs) ≡ just i
    fe j i e′ = subst (λ z → fetch E z ≡ just i)
                      (trans (Data.Nat.Properties.+-comm (off C 0 P pc) j) (cong (j +_) (sym (r-pc R))))
                      (fetch-exp C 0 P pc (allocI t d k) f j i (subst (λ c → fetch c j ≡ just i) (sym (exp-alloc t site d k)) e′))

    -- the alloc's own labels, by its site
    at-gs : ∀ j → j + (0 + off C 0 P pc) ≡ j + fpc gs
    at-gs j = cong (j +_) (sym (r-pc R))
    fl-done : find-label E (lb-done site) ≡ just (7 + fpc gs)
    fl-done = trans (own-labelB C 0 P pc t d k (lb-done site) 7 f (1 , s≤s z≤n , refl) (scan-doneB C t site d k) img 0) (cong just (at-gs 7))
    fl-bump : find-label E (lb-bump site) ≡ just (5 + fpc gs)
    fl-bump = trans (own-labelB C 0 P pc t d k (lb-bump site) 5 f (0 , z≤n , refl) (scan-bumpB C t site d k) img 0) (cong just (at-gs 5))

    hg : LocState.halted (floc gs) ≡ false
    hg = trans (L.LRel.l-halt (r-loc R)) hx
    n = proj₁ (succ-of (r-next R))
    nx = proj₂ (succ-of (r-next R))
    hds = r-heads R c₀ (in-range k)
    v₀ = proj₁ hds

    -- the pc after: past the alloc's code
    pc-after : ∀ m → m ≡ 8 + fpc gs → m ≡ off C 0 P (suc pc)
    pc-after m e′ = trans e′ (trans (cong (8 +_) (r-pc R))
                      (sym (trans (off-suc C 0 P pc (allocI t d k) f)
                             (trans (cong (λ c → off C 0 P pc + length c) (exp-alloc t site d k)) (Data.Nat.Properties.+-comm (off C 0 P pc) 8)))))

    -- the primitive's step, its write check passed (`Flat.free-ok`)
    step : FlatState
    step = FlatMachine.straight-at {FS} true (instr-alloc-heap d k) fs

    step-is : regIn FS d ≡ true → flat-exec-instr (allocI t d k) P fs ≡ step
    step-is rd = exec-alloc t d k rd

    -- the general registers, related before (renamed alike below the counter)
    gp-rel : WF.StoreWF p (floc fs) → ∀ ρ′ → (∀ r → r < p → ρ′ r ≡ ρ R r)
           → ∀ i → ¬ Gp i ≡ d → reg-ok (LocState.regs (floc fs)) (Gp i) ≡ true
           → readReg (LocState.regs (floc gs)) (Gp i) ≡ rv ρ′ (readReg (LocState.regs (floc fs)) (Gp i))
    gp-rel wf ρ′ ag i ne ok = trans (L.LRel.l-regs (r-loc R) (Gp i) ok) (sym (rv-agree (ρ R) ρ′ p _ ag (WF.StoreWF.wf-regs wf (Gp i))))

  -- ★ the pop: the class's head block renamed to the new one
  module PopStep {fs gs} (R : Rel C P Sz fs gs) (t : Bool) (d : AbstractReg) (k : ℕ) (f : fetch P (fpc fs) ≡ just (allocI t d k))
                 (hx : LocState.halted (floc fs) ≡ false) (rd : regIn FS d ≡ true)
                 (wf : WF.StoreWF (AllocState.next-heap-ref (falloc fs)) (floc fs))
                 (cw : WF.sv-below (AllocState.next-heap-ref (falloc fs)) (fclosure fs))
                 (b : ℕ) (bs : List ℕ) (eL : lists R (cls C k) ≡ b ∷ bs) where
    open Setup R t d k f hx
    private
      module FA = Fresh (falloc fs) k

    ch : Chain (LocState.heapMem (floc gs)) (b ∷ bs) v₀
    ch = subst (λ l → Chain (LocState.heapMem (floc gs)) l v₀) eL (proj₂ (proj₂ hds))
    w = proj₁ (proj₂ ch)
    lnk = proj₁ (proj₂ (proj₂ ch))
    chw = proj₂ (proj₂ (proj₂ ch))
    hd : LocState.heapMem (floc gs) (rec-loc h) ≡ just (blk b)
    hd = trans (proj₁ (proj₂ hds)) (cong just (proj₁ ch))
    b∈ : b ∈ lists R c₀
    b∈ = subst (b ∈_) (sym eL) (here refl)
    b≢0 : ¬ b ≡ 0
    b≢0 e′ = Data.Nat.Properties.<-irrefl (sym e′) (r-lpos R c₀ b b∈)

    module PP = Pop E gs h b n (7 + fpc gs) d (lb-done site) (lb-bump site) w
                  (fe 0 (instr-load (s-word (p-rec h)) d) refl) (fe 1 (instr-ctrl (c-branch-reg (cd-tag d) true (lb-bump site))) refl)
                  (fe 2 (instr-list (l-next d h)) refl) (fe 3 (instr-reg-op (r-dead d)) refl) (fe 4 (instr-ctrl (c-jmp (lb-done site))) refl)
                  fl-done (fe 7 (instr-ctrl (c-label (lb-done site))) refl)
                  hg nx rd hd lnk
    G = PP.x₆

    ρ′ = ext (ρ R) p b
    fs′ = step

    -- the lists after: the class's tail
    popl : ∀ {c : ℕ} → Relation.Nullary.Dec (c ≡ c₀) → List ℕ → List ℕ
    popl (yes _) l = bs
    popl (no _)  l = l
    lists′ : ℕ → List ℕ
    lists′ c = popl (c Data.Nat.≟ c₀) (lists R c)

    uniq₀ : Unique (b ∷ bs)
    uniq₀ = subst Unique eL (r-luniq R c₀)
    b∉bs : All (λ y → ¬ b ≡ y) bs
    b∉bs = Data.List.Relation.Unary.AllPairs.head uniq₀
      where import Data.List.Relation.Unary.AllPairs

    popl-mem : ∀ c (d : Relation.Nullary.Dec (c ≡ c₀)) b′ → b′ ∈ popl d (lists R c) → b′ ∈ lists R c × (c ≡ c₀ → ¬ b′ ≡ b)
    popl-mem c (yes refl) b′ m = subst (b′ ∈_) (sym eL) (there m) , λ _ e′ → Data.List.Relation.Unary.All.lookup b∉bs m (sym e′)
    popl-mem c (no ne)    b′ m = m , λ e′ → ⊥-elim (ne e′)

    -- the primitive's live blocks and their renaming
    p-pos : 0 < p
    p-pos = r-pnext R
    ag : ∀ r → r < p → ρ′ r ≡ ρ R r
    ag r lt = ext-below (ρ R) p b r lt
    lv-below : ∀ r → Live (falloc fs) r → r < p
    lv-below r l = proj₁ (proj₂ l)
    -- the class's head block is no live block's
    b-free : ∀ r → Live (falloc fs) r → ¬ ρ R r ≡ b
    b-free r l = r-not-free R r c₀ b l b∈

    ρ′-old : ∀ r → Live (falloc fs) r → ρ′ r ≡ ρ R r
    ρ′-old r l = ag r (lv-below r l)

    inj′ : ∀ r r′ → Live (falloc fs′) r → Live (falloc fs′) r′ → ρ′ r ≡ ρ′ r′ → r ≡ r′
    inj′ r r′ l l′ e′ = by (FA.live-new r l) (FA.live-new r′ l′)
      where
        by : Live (falloc fs) r Data.Sum.⊎ r ≡ p → Live (falloc fs) r′ Data.Sum.⊎ r′ ≡ p → r ≡ r′
        by (Data.Sum.inj₁ a) (Data.Sum.inj₁ a′) = r-inj R r r′ a a′ (trans (sym (ρ′-old r a)) (trans e′ (ρ′-old r′ a′)))
        by (Data.Sum.inj₁ a) (Data.Sum.inj₂ refl) = ⊥-elim (b-free r a (trans (sym (ρ′-old r a)) (trans e′ (ext-at (ρ R) p b))))
        by (Data.Sum.inj₂ refl) (Data.Sum.inj₁ a′) = ⊥-elim (b-free r′ a′ (trans (sym (ρ′-old r′ a′)) (trans (sym e′) (ext-at (ρ R) p b))))
        by (Data.Sum.inj₂ refl) (Data.Sum.inj₂ refl) = refl

    -- the expanded words no old live block is renamed to: past the record
    kept : ∀ q → 0 < ref-of q → LocState.heapMem (floc G) q ≡ LocState.heapMem (floc gs) q
    kept q pos = PP.out-other q (rq h)
      where
        rq : ∀ j → ¬ q ≡ rec-loc j
        rq j e′ = Data.Nat.Properties.<-irrefl (sym (cong ref-of e′)) pos

    -- a block of a list, past the record
    lpos′ : ∀ c b′ → b′ ∈ lists R c → 0 < ref-of (heap-loc (mkHeapRef b′) 0)
    lpos′ c b′ m = r-lpos R c b′ m

    chain-G : ∀ c v l → (∀ y → y ∈ l → y ∈ lists R c)
            → Chain (LocState.heapMem (floc gs)) l v → Chain (LocState.heapMem (floc G)) l v
    chain-G c v l sub = chain-frame (LocState.heapMem (floc gs)) (LocState.heapMem (floc G)) l v
                          (λ y m → kept (heap-loc (mkHeapRef y) 0) (lpos′ c y (sub y m)))

    size′ : ∀ r → r < suc p → AllocState.block-size (falloc fs′) r ≤ AllocState.block-size (falloc G) (ρ′ r)
    size′ r lt = by (Data.Nat.Properties.m≤n⇒m<n∨m≡n (Data.Nat.Properties.≤-pred lt))
      where
        by : r < p Data.Sum.⊎ r ≡ p → AllocState.block-size (falloc fs′) r ≤ AllocState.block-size (falloc G) (ρ′ r)
        by (Data.Sum.inj₁ lt′) = Relation.Binary.PropositionalEquality.subst₂ _≤_ (sym (FA.size-old r (λ e′ → Data.Nat.Properties.<-irrefl e′ lt′))) (cong (AllocState.block-size (falloc gs)) (sym (ag r lt′)))
                                   (r-size R r lt′)
        by (Data.Sum.inj₂ refl) = Relation.Binary.PropositionalEquality.subst₂ _≤_ (sym FA.size-p) (cong (AllocState.block-size (falloc gs)) (sym (ext-at (ρ R) p b)))
                                    (Data.Nat.Properties.≤-trans (fits k) (r-lsize R c₀ b b∈ k (sz-alloc pc t d k f) refl))

    R′ : Rel C P Sz fs′ G
    R′ = record
      { ρ = ρ′ ; lists = lists′
      ; r-pc = pc-after (suc (7 + fpc gs)) refl
      ; r-ret = r-ret R ; r-link = r-link R
      ; r-frame = r-frame R ; r-saved = r-saved R ; r-slots = r-slots R ; r-next-slot = r-next-slot R ; r-marks = r-marks R
      ; r-inj = inj′
      ; r-loc = record
          { l-regs = proj₁ (after-rel (rv ρ′) (after-alloc d (blk p) (LocState.regs (floc fs))) PP.out-regs (cong blk (sym (ext-at (ρ R) p b)))
                                      (gp-rel wf ρ′ ag) (λ i _ → L.LRel.l-ok (r-loc R) (Gp i)))
          ; l-stack = λ f′ k′ → trans (L.LRel.l-stack (r-loc R) f′ k′) (sym (mrv-agree (ρ R) ρ′ p (LocState.stackMem (floc fs) f′ k′) ag (WF.StoreWF.wf-stack wf f′ k′)))
          ; l-heap = heap′
          ; l-live = λ hl v e′ → FA.live-old (ref-of hl) (L.LRel.l-live (r-loc R) hl v e′)
          ; l-halt = L.LRel.l-halt (r-loc R) ; l-fault = L.LRel.l-fault (r-loc R)
          ; l-left = L.LRel.l-left (r-loc R) ; l-log = L.LRel.l-log (r-loc R)
          ; l-ok = proj₂ (after-rel (rv ρ′) (after-alloc d (blk p) (LocState.regs (floc fs))) PP.out-regs (cong blk (sym (ext-at (ρ R) p b)))
                                    (gp-rel wf ρ′ ag) (λ i _ → L.LRel.l-ok (r-loc R) (Gp i))) }
      ; r-clo = trans (r-clo R) (sym (rv-agree (ρ R) ρ′ p (fclosure fs) ag cw))
      ; r-size = size′
      ; r-below = λ r l → below′ r (FA.live-new r l)
      ; r-not-free = λ r c b′ l m → nfree′ r c b′ (FA.live-new r l) (popl-mem c (c Data.Nat.≟ c₀) b′ m)
      ; r-heads = heads′
      ; r-lpos = λ c b′ m → r-lpos R c b′ (proj₁ (popl-mem c (c Data.Nat.≟ c₀) b′ m))
     
      ; r-lbelow = λ c b′ m → r-lbelow R c b′ (proj₁ (popl-mem c (c Data.Nat.≟ c₀) b′ m))
      ; r-luniq = λ c → luniq′ c (c Data.Nat.≟ c₀)
      ; r-lone = λ c c′ b′ m m′ → r-lone R c c′ b′ (proj₁ (popl-mem c (c Data.Nat.≟ c₀) b′ m)) (proj₁ (popl-mem c′ (c′ Data.Nat.≟ c₀) b′ m′))
      ; r-next = r-next R
      ; r-pnext = s≤s z≤n
      ; r-pfresh = λ r le → r-pfresh R r (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n p) le)
      ; r-ρbelow = λ r lt → ρbelow′ r (Data.Nat.Properties.m≤n⇒m<n∨m≡n (Data.Nat.Properties.≤-pred lt))
      ; r-nofree = r-nofree R
      ; r-unsized = λ r le → trans (FA.size-old r (λ e′ → Data.Nat.Properties.<-irrefl (sym e′) le)) (r-unsized R r (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n p) le))
      ; r-rec0 = trans (FA.size-old 0 (λ e′ → Data.Nat.Properties.<-irrefl e′ p-pos)) (r-rec0 R)
      ; r-csize = λ r l → csize′ r (FA.live-new r l)
      ; r-lsize = λ c b′ m k′ z e′ → r-lsize R c b′ (proj₁ (popl-mem c (c Data.Nat.≟ c₀) b′ m)) k′ z e′ }
      where
        heap′ : ∀ hl v → Live (falloc fs′) (ref-of hl) → LocState.heapMem (floc fs′) hl ≡ just v
              → LocState.heapMem (floc G) (rhl ρ′ hl) ≡ just (rv ρ′ v)
        heap′ hl v l e′ = by (FA.live-new (ref-of hl) l)
          where
            by : Live (falloc fs) (ref-of hl) Data.Sum.⊎ ref-of hl ≡ p → LocState.heapMem (floc G) (rhl ρ′ hl) ≡ just (rv ρ′ v)
            by (Data.Sum.inj₂ eq) = ⊥-elim (nothing≢ (trans (sym (WF.StoreWF.wf-fresh wf hl (Data.Nat.Properties.≤-reflexive (sym eq)))) e′))
              where
                nothing≢ : ¬ (nothing ≡ just v)
                nothing≢ ()
            by (Data.Sum.inj₁ a) =
              trans (cong (LocState.heapMem (floc G)) (cong (λ z → heap-loc (mkHeapRef z) (HeapLocation.heap-offset hl)) (ρ′-old (ref-of hl) a)))
                (trans (kept (rhl (ρ R) hl) (proj₁ (r-below R (ref-of hl) a)))
                  (trans (L.LRel.l-heap (r-loc R) hl v a e′)
                         (cong just (sym (rv-agree (ρ R) ρ′ p v ag (subst (WF.svm-below p) e′ (WF.StoreWF.wf-heap wf hl)))))))
        below′ : ∀ r → Live (falloc fs) r Data.Sum.⊎ r ≡ p → 0 < ρ′ r × ρ′ r < AllocState.next-heap-ref (falloc G)
        below′ r (Data.Sum.inj₁ a) = subst (λ z → 0 < z × z < AllocState.next-heap-ref (falloc gs)) (sym (ρ′-old r a)) (r-below R r a)
        below′ r (Data.Sum.inj₂ refl) = subst (λ z → 0 < z × z < AllocState.next-heap-ref (falloc gs)) (sym (ext-at (ρ R) p b))
                                          (r-lpos R c₀ b b∈ , r-lbelow R c₀ b b∈)
        nfree′ : ∀ r c b′ → Live (falloc fs) r Data.Sum.⊎ r ≡ p → b′ ∈ lists R c × (c ≡ c₀ → ¬ b′ ≡ b) → ¬ ρ′ r ≡ b′
        nfree′ r c b′ (Data.Sum.inj₁ a) (m , _) e′ = r-not-free R r c b′ a m (trans (sym (ρ′-old r a)) e′)
        nfree′ r c b′ (Data.Sum.inj₂ refl) (m , ne) e′ = ne (r-lone R c c₀ b′ m (subst (_∈ lists R c₀) bb b∈)) (sym bb)
          where bb = trans (sym (ext-at (ρ R) p b)) e′
        ρbelow′ : ∀ r → r < p Data.Sum.⊎ r ≡ p → ρ′ r < AllocState.next-heap-ref (falloc G)
        ρbelow′ r (Data.Sum.inj₁ lt) = subst (_< AllocState.next-heap-ref (falloc gs)) (sym (ag r lt)) (r-ρbelow R r lt)
        ρbelow′ r (Data.Sum.inj₂ refl) = subst (_< AllocState.next-heap-ref (falloc gs)) (sym (ext-at (ρ R) p b)) (r-lbelow R c₀ b b∈)
        csize′ : ∀ r → Live (falloc fs) r Data.Sum.⊎ r ≡ p → bsz C (AllocState.block-size (falloc fs′) r) ≤ AllocState.block-size (falloc G) (ρ′ r)
        csize′ r (Data.Sum.inj₁ a) = Relation.Binary.PropositionalEquality.subst₂ (λ m₁ m₂ → bsz C m₁ ≤ m₂)
                                       (sym (FA.size-old r (λ e′ → Data.Nat.Properties.<-irrefl e′ (lv-below r a))))
                                       (cong (AllocState.block-size (falloc gs)) (sym (ρ′-old r a))) (r-csize R r a)
        csize′ r (Data.Sum.inj₂ refl) = Relation.Binary.PropositionalEquality.subst₂ (λ m₁ m₂ → bsz C m₁ ≤ m₂) (sym FA.size-p)
                                          (cong (AllocState.block-size (falloc gs)) (sym (ext-at (ρ R) p b)))
                                          (r-lsize R c₀ b b∈ k (sz-alloc pc t d k f) refl)
        luniq′ : ∀ c (d : Relation.Nullary.Dec (c ≡ c₀)) → Unique (popl d (lists R c))
        luniq′ c (yes refl) = Data.List.Relation.Unary.AllPairs.tail uniq₀
          where import Data.List.Relation.Unary.AllPairs
        luniq′ c (no _) = r-luniq R c
        heads′ : ∀ c → c < count C → Σ (StoredValue FS) λ v → LocState.heapMem (floc G) (rec-loc (head-word c)) ≡ just v
                                                           × Chain (LocState.heapMem (floc G)) (lists′ c) v
        heads′ c c< = hd′ (c Data.Nat.≟ c₀)
          where
            hd′ : ∀ (d : Relation.Nullary.Dec (c ≡ c₀)) → Σ (StoredValue FS) λ v → LocState.heapMem (floc G) (rec-loc (head-word c)) ≡ just v
                                                                              × Chain (LocState.heapMem (floc G)) (popl d (lists R c)) v
            hd′ (yes refl) = w , PP.out-head
                           , chain-G c₀ w bs (λ y m → subst (y ∈_) (sym eL) (there m)) chw
            hd′ (no ne) = old (r-heads R c c<)
              where
                old : (Σ (StoredValue FS) λ v → LocState.heapMem (floc gs) (rec-loc (head-word c)) ≡ just v
                                              × Chain (LocState.heapMem (floc gs)) (lists R c) v)
                    → Σ (StoredValue FS) λ v → LocState.heapMem (floc G) (rec-loc (head-word c)) ≡ just v
                                              × Chain (LocState.heapMem (floc G)) (lists R c) v
                old (v , e′ , chv) = v , trans (PP.out-other (rec-loc (head-word c)) (λ e″ → ne (sinj (sinj (sinj (cong HeapLocation.heap-offset e″)))))) e′
                                   , chain-G c v (lists R c) (λ y m → m) chv
                  where
                    sinj : ∀ {a b′} → suc a ≡ suc b′ → a ≡ b′
                    sinj refl = refl

  -- ★ the bump: the list empty, the new block renamed to the expanded counter's
  module BumpStep {fs gs} (R : Rel C P Sz fs gs) (t : Bool) (d : AbstractReg) (k : ℕ) (f : fetch P (fpc fs) ≡ just (allocI t d k))
                  (hx : LocState.halted (floc fs) ≡ false) (rd : regIn FS d ≡ true)
                  (wf : WF.StoreWF (AllocState.next-heap-ref (falloc fs)) (floc fs))
                  (cw : WF.sv-below (AllocState.next-heap-ref (falloc fs)) (fclosure fs))
                  (eL : lists R (cls C k) ≡ []) where
    open Setup R t d k f hx
    private
      module FA = Fresh (falloc fs) k
    q = AllocState.next-heap-ref (falloc gs)
    private
      module FG = Fresh (falloc gs) (bsz C k)

    ch : Chain (LocState.heapMem (floc gs)) [] v₀
    ch = subst (λ l → Chain (LocState.heapMem (floc gs)) l v₀) eL (proj₂ (proj₂ hds))
    hd : LocState.heapMem (floc gs) (rec-loc h) ≡ just (SV-Tag 0)
    hd = trans (proj₁ (proj₂ hds)) (cong just ch)

    module BB = Bump E gs h n (5 + fpc gs) (bsz C k) t d (lb-bump site) (lb-done site)
                  (fe 0 (instr-load (s-word (p-rec h)) d) refl) (fe 1 (instr-ctrl (c-branch-reg (cd-tag d) true (lb-bump site))) refl) fl-bump
                  (fe 5 (instr-ctrl (c-label (lb-bump site))) refl) (fe 6 (bumpI t d (bsz C k)) refl)
                  (fe 7 (instr-ctrl (c-label (lb-done site))) refl)
                  hg nx rd hd
    G = BB.x₅

    ρ′ = ext (ρ R) p q
    fs′ = step

    p-pos : 0 < p
    p-pos = r-pnext R
    ag : ∀ r → r < p → ρ′ r ≡ ρ R r
    ag r lt = ext-below (ρ R) p q r lt
    lv-below : ∀ r → Live (falloc fs) r → r < p
    lv-below r l = proj₁ (proj₂ l)
    ρ′-old : ∀ r → Live (falloc fs) r → ρ′ r ≡ ρ R r
    ρ′-old r l = ag r (lv-below r l)
    -- the counter's block is no old block's renaming
    q-new : ∀ r → r < p → ¬ ρ R r ≡ q
    q-new r lt e′ = Data.Nat.Properties.<-irrefl e′ (r-ρbelow R r lt)
    q-pos : 0 < q
    q-pos = r-next R

    inj′ : ∀ r r′ → Live (falloc fs′) r → Live (falloc fs′) r′ → ρ′ r ≡ ρ′ r′ → r ≡ r′
    inj′ r r′ l l′ e′ = by (FA.live-new r l) (FA.live-new r′ l′)
      where
        by : Live (falloc fs) r Data.Sum.⊎ r ≡ p → Live (falloc fs) r′ Data.Sum.⊎ r′ ≡ p → r ≡ r′
        by (Data.Sum.inj₁ a) (Data.Sum.inj₁ a′) = r-inj R r r′ a a′ (trans (sym (ρ′-old r a)) (trans e′ (ρ′-old r′ a′)))
        by (Data.Sum.inj₁ a) (Data.Sum.inj₂ refl) = ⊥-elim (q-new r (lv-below r a) (trans (sym (ρ′-old r a)) (trans e′ (ext-at (ρ R) p q))))
        by (Data.Sum.inj₂ refl) (Data.Sum.inj₁ a′) = ⊥-elim (q-new r′ (lv-below r′ a′) (trans (sym (ρ′-old r′ a′)) (trans (sym e′) (ext-at (ρ R) p q))))
        by (Data.Sum.inj₂ refl) (Data.Sum.inj₂ refl) = refl

    kept : ∀ x → 0 < ref-of x → LocState.heapMem (floc G) x ≡ LocState.heapMem (floc gs) x
    kept x pos = refl

    -- the sizes of the expanded blocks before the counter's: as they were
    size-before : ∀ y → y < q → AllocState.block-size (falloc G) y ≡ AllocState.block-size (falloc gs) y
    size-before y lt = FG.size-old y (λ e′ → Data.Nat.Properties.<-irrefl e′ lt)

    chain-G : ∀ c v → Chain (LocState.heapMem (floc gs)) (lists R c) v → Chain (LocState.heapMem (floc G)) (lists R c) v
    chain-G c v chv = chv

    R′ : Rel C P Sz fs′ G
    R′ = record
      { ρ = ρ′ ; lists = lists R
      ; r-pc = pc-after (fpc G) refl
      ; r-ret = r-ret R ; r-link = r-link R
      ; r-frame = r-frame R ; r-saved = r-saved R ; r-slots = r-slots R ; r-next-slot = r-next-slot R ; r-marks = r-marks R
      ; r-inj = inj′
      ; r-loc = record
          { l-regs = proj₁ (after-rel (rv ρ′) (after-alloc d (blk p) (LocState.regs (floc fs))) BB.out-regs (cong blk (sym (ext-at (ρ R) p q)))
                                      (gp-rel wf ρ′ ag) (λ i _ → L.LRel.l-ok (r-loc R) (Gp i)))
          ; l-stack = λ f′ k′ → trans (L.LRel.l-stack (r-loc R) f′ k′) (sym (mrv-agree (ρ R) ρ′ p (LocState.stackMem (floc fs) f′ k′) ag (WF.StoreWF.wf-stack wf f′ k′)))
          ; l-heap = heap′
          ; l-live = λ hl v e′ → FA.live-old (ref-of hl) (L.LRel.l-live (r-loc R) hl v e′)
          ; l-halt = L.LRel.l-halt (r-loc R) ; l-fault = L.LRel.l-fault (r-loc R)
          ; l-left = L.LRel.l-left (r-loc R) ; l-log = L.LRel.l-log (r-loc R)
          ; l-ok = proj₂ (after-rel (rv ρ′) (after-alloc d (blk p) (LocState.regs (floc fs))) BB.out-regs (cong blk (sym (ext-at (ρ R) p q)))
                                    (gp-rel wf ρ′ ag) (λ i _ → L.LRel.l-ok (r-loc R) (Gp i))) }
      ; r-clo = trans (r-clo R) (sym (rv-agree (ρ R) ρ′ p (fclosure fs) ag cw))
      ; r-size = size′
      ; r-below = λ r l → below′ r (FA.live-new r l)
      ; r-not-free = λ r c b′ l m → nfree′ r c b′ (FA.live-new r l) m
      ; r-heads = λ c c< → hd′ (r-heads R c c<)
      ; r-lpos = r-lpos R
      ; r-lbelow = λ c b′ m → Data.Nat.Properties.m<n⇒m<1+n (r-lbelow R c b′ m)
      ; r-luniq = r-luniq R ; r-lone = r-lone R
      ; r-next = s≤s z≤n
      ; r-pnext = s≤s z≤n
      ; r-pfresh = λ r le → r-pfresh R r (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n p) le)
      ; r-ρbelow = λ r lt → ρbelow′ r (Data.Nat.Properties.m≤n⇒m<n∨m≡n (Data.Nat.Properties.≤-pred lt))
      ; r-nofree = r-nofree R
      ; r-unsized = λ r le → trans (FA.size-old r (λ e′ → Data.Nat.Properties.<-irrefl (sym e′) le)) (r-unsized R r (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n p) le))
      ; r-rec0 = trans (FA.size-old 0 (λ e′ → Data.Nat.Properties.<-irrefl e′ p-pos)) (r-rec0 R)
      ; r-csize = λ r l → csize′ r (FA.live-new r l)
      ; r-lsize = λ c b′ m k′ z e′ → subst (bsz C k′ ≤_) (sym (size-before b′ (r-lbelow R c b′ m))) (r-lsize R c b′ m k′ z e′) }
      where
        heap′ : ∀ hl v → Live (falloc fs′) (ref-of hl) → LocState.heapMem (floc fs′) hl ≡ just v
              → LocState.heapMem (floc G) (rhl ρ′ hl) ≡ just (rv ρ′ v)
        heap′ hl v l e′ = by (FA.live-new (ref-of hl) l)
          where
            by : Live (falloc fs) (ref-of hl) Data.Sum.⊎ ref-of hl ≡ p → LocState.heapMem (floc G) (rhl ρ′ hl) ≡ just (rv ρ′ v)
            by (Data.Sum.inj₂ eq) = ⊥-elim (nothing≢ (trans (sym (WF.StoreWF.wf-fresh wf hl (Data.Nat.Properties.≤-reflexive (sym eq)))) e′))
              where
                nothing≢ : ¬ (nothing ≡ just v)
                nothing≢ ()
            by (Data.Sum.inj₁ a) =
              trans (cong (LocState.heapMem (floc G)) (cong (λ z → heap-loc (mkHeapRef z) (HeapLocation.heap-offset hl)) (ρ′-old (ref-of hl) a)))
                (trans (kept (rhl (ρ R) hl) (proj₁ (r-below R (ref-of hl) a)))
                  (trans (L.LRel.l-heap (r-loc R) hl v a e′)
                         (cong just (sym (rv-agree (ρ R) ρ′ p v ag (subst (WF.svm-below p) e′ (WF.StoreWF.wf-heap wf hl)))))))
        size′ : ∀ r → r < suc p → AllocState.block-size (falloc fs′) r ≤ AllocState.block-size (falloc G) (ρ′ r)
        size′ r lt = by (Data.Nat.Properties.m≤n⇒m<n∨m≡n (Data.Nat.Properties.≤-pred lt))
          where
            by : r < p Data.Sum.⊎ r ≡ p → AllocState.block-size (falloc fs′) r ≤ AllocState.block-size (falloc G) (ρ′ r)
            by (Data.Sum.inj₁ lt′) = Relation.Binary.PropositionalEquality.subst₂ _≤_ (sym (FA.size-old r (λ e′ → Data.Nat.Properties.<-irrefl e′ lt′)))
                                       (trans (sym (size-before (ρ R r) (r-ρbelow R r lt′))) (cong (AllocState.block-size (falloc G)) (sym (ag r lt′))))
                                       (r-size R r lt′)
            by (Data.Sum.inj₂ refl) = Relation.Binary.PropositionalEquality.subst₂ _≤_ (sym FA.size-p)
                                        (trans (sym FG.size-p) (cong (AllocState.block-size (falloc G)) (sym (ext-at (ρ R) p q)))) (fits k)
        below′ : ∀ r → Live (falloc fs) r Data.Sum.⊎ r ≡ p → 0 < ρ′ r × ρ′ r < AllocState.next-heap-ref (falloc G)
        below′ r (Data.Sum.inj₁ a) = subst (λ z → 0 < z × z < suc q) (sym (ρ′-old r a))
                                       (proj₁ (r-below R r a) , Data.Nat.Properties.m<n⇒m<1+n (proj₂ (r-below R r a)))
        below′ r (Data.Sum.inj₂ refl) = subst (λ z → 0 < z × z < suc q) (sym (ext-at (ρ R) p q)) (q-pos , Data.Nat.Properties.n<1+n q)
        nfree′ : ∀ r c b′ → Live (falloc fs) r Data.Sum.⊎ r ≡ p → b′ ∈ lists R c → ¬ ρ′ r ≡ b′
        nfree′ r c b′ (Data.Sum.inj₁ a) m e′ = r-not-free R r c b′ a m (trans (sym (ρ′-old r a)) e′)
        nfree′ r c b′ (Data.Sum.inj₂ refl) m e′ = Data.Nat.Properties.<-irrefl (sym (trans (sym (ext-at (ρ R) p q)) e′)) (r-lbelow R c b′ m)
        ρbelow′ : ∀ r → r < p Data.Sum.⊎ r ≡ p → ρ′ r < AllocState.next-heap-ref (falloc G)
        ρbelow′ r (Data.Sum.inj₁ lt) = subst (_< suc q) (sym (ag r lt)) (Data.Nat.Properties.m<n⇒m<1+n (r-ρbelow R r lt))
        ρbelow′ r (Data.Sum.inj₂ refl) = subst (_< suc q) (sym (ext-at (ρ R) p q)) (Data.Nat.Properties.n<1+n q)
        csize′ : ∀ r → Live (falloc fs) r Data.Sum.⊎ r ≡ p → bsz C (AllocState.block-size (falloc fs′) r) ≤ AllocState.block-size (falloc G) (ρ′ r)
        csize′ r (Data.Sum.inj₁ a) = Relation.Binary.PropositionalEquality.subst₂ (λ m₁ m₂ → bsz C m₁ ≤ m₂)
                                       (sym (FA.size-old r (λ e′ → Data.Nat.Properties.<-irrefl e′ (lv-below r a))))
                                       (trans (sym (size-before (ρ R r) (proj₂ (r-below R r a)))) (cong (AllocState.block-size (falloc G)) (sym (ρ′-old r a))))
                                       (r-csize R r a)
        csize′ r (Data.Sum.inj₂ refl) = Relation.Binary.PropositionalEquality.subst₂ (λ m₁ m₂ → bsz C m₁ ≤ m₂) (sym FA.size-p)
                                          (trans (sym FG.size-p) (cong (AllocState.block-size (falloc G)) (sym (ext-at (ρ R) p q))))
                                          Data.Nat.Properties.≤-refl
        hd′ : ∀ {c} → (Σ (StoredValue FS) λ v → LocState.heapMem (floc gs) (rec-loc (head-word c)) ≡ just v
                                             × Chain (LocState.heapMem (floc gs)) (lists R c) v)
            → Σ (StoredValue FS) λ v → LocState.heapMem (floc G) (rec-loc (head-word c)) ≡ just v
                                     × Chain (LocState.heapMem (floc G)) (lists R c) v
        hd′ {c} (v , e′ , chv) = v , e′ , chain-G c v chv
