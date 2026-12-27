-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.NoLeakFrees — the allocator's bookkeeping along a flat run
-- (plan 0.146 §5 item 2, NoLeak's `frees-live`, D474).
--
-- A step that neither allocates nor frees keeps the counter (`next-heap-ref`)
-- and the freed marks: control moves frames and the pc only, a straight step
-- that faults keeps the allocator, and one that passes changes it only by an
-- allocation or a free.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.Adequacy.NoLeakFrees (FS : FrameSemantics) where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
import Once.CCC.Machine.Locations
import Once.Memory.HeapAddress
import Once.Type
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Footprint using (HeapOpView; heapOpView; ho-alloc; ho-free; ho-chain; ho-none; no-alloc-of; no-free-of; heap-of)
open AbstractExec {FS} using (exec-abstract)
open AllocState using (next-heap-ref; freed; block-size)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS}
open FlatState using (floc; falloc; fclosure; fret)

-- a step keeps the allocator's heap bookkeeping
HK : FlatState → FlatState → Set
HK fs t = (next-heap-ref (falloc t) ≡ next-heap-ref (falloc fs)) × (freed (falloc t) ≡ freed (falloc fs)) × (block-size (falloc t) ≡ block-size (falloc fs))

NoAlloc NoFree : AbstractInstr → Set
NoAlloc i = ∀ n → i ≡ instr-alloc-heap n → ⊥
NoFree  i = (∀ n → i ≡ instr-free-heap n → ⊥) × (∀ n f l → i ≡ instr-free-chain n f l → ⊥)

-- (an instruction with no heap op frees nothing)
no-free-op : ∀ {i} → heap-of i ≡ nothing → NoFree i
no-free-op h = no-free-of h , no-chain h
  where
    jn : ∀ {A : Set} {x : A} → just x ≡ nothing → ⊥
    jn ()
    no-chain : ∀ {i} → heap-of i ≡ nothing → ∀ n f l → i ≡ instr-free-chain n f l → ⊥
    no-chain h n f l refl = jn h

abs-hk : ∀ i (s : LocState FS) (al : AllocState {FS}) → NoAlloc i → NoFree i
       → (next-heap-ref (proj₂ (exec-abstract i s al)) ≡ next-heap-ref al) × (freed (proj₂ (exec-abstract i s al)) ≡ freed al) × (block-size (proj₂ (exec-abstract i s al)) ≡ block-size al)
abs-hk (instr-load _ _) s al na nf = refl , refl , refl
abs-hk (instr-store _ _) s al na nf = refl , refl , refl
abs-hk (instr-alloc-heap ar n) s al na nf = ⊥-elim (na n refl)
abs-hk (instr-free-heap n)  s al na nf = ⊥-elim (proj₁ nf n refl)
abs-hk (instr-free-chain n f l) s al na nf = ⊥-elim (proj₂ nf n f l refl)
abs-hk instr-call-closure s al na nf = refl , refl , refl
abs-hk (instr-sigop _) s al na nf = refl , refl , refl
abs-hk instr-save-closure-reg s al na nf = refl , refl , refl
abs-hk (instr-reg-op _) s al na nf = refl , refl , refl
abs-hk (instr-room _) s al na nf = refl , refl , refl
abs-hk (instr-ctrl _) s al na nf = refl , refl , refl

------------------------------------------------------------------------
-- ★ The flat step
------------------------------------------------------------------------

private
  leave-hk : ∀ (ss : List _) (al : AllocState {FS}) → (next-heap-ref (leave-frame-aux ss al) ≡ next-heap-ref al) × (freed (leave-frame-aux ss al) ≡ freed al) × (block-size (leave-frame-aux ss al) ≡ block-size al)
  leave-hk []      al = refl , refl , refl
  leave-hk (_ ∷ _) al = refl , refl , refl

  jump-hk : ∀ (mj : Maybe ℕ) fs → HK fs (do-jump mj fs)
  jump-hk (just _) fs = refl , refl , refl
  jump-hk nothing  fs = refl , refl , refl

  branch-at-hk : ∀ b (mj : Maybe ℕ) fs → HK fs (do-branch-at b mj fs)
  branch-at-hk true  mj fs = jump-hk mj fs
  branch-at-hk false mj fs = refl , refl , refl

  test-hk : ∀ (mb : Maybe Bool) n prog fs → HK fs (do-branch-test mb n prog fs)
  test-hk (just b) n prog fs = branch-at-hk b (find-label prog n) fs
  test-hk nothing  n prog fs = refl , refl , refl

  call-at-hk : ∀ (mj : Maybe ℕ) fs → HK fs (do-call-at mj fs)
  call-at-hk (just _) fs = refl , refl , refl
  call-at-hk nothing  fs = refl , refl , refl

  call-code-hk : ∀ prog (mv : Maybe (StoredValue FS)) fs → HK fs (do-call-code prog mv fs)
  call-code-hk prog (just (SV-Code ℓ))  fs = call-at-hk (find-thunk prog ℓ) fs
  call-code-hk prog (just (SV-Tag _))   fs = refl , refl , refl
  call-code-hk prog (just (SV-Lit _ _)) fs = refl , refl , refl
  call-code-hk prog (just (SV-Ptr _))   fs = refl , refl , refl
  call-code-hk prog nothing             fs = refl , refl , refl

  call-sv-hk : ∀ prog (v : StoredValue FS) fs → HK fs (do-call-sv prog v fs)
  call-sv-hk prog (SV-Ptr (Once.CCC.Machine.Locations.AtDynamic hl)) fs = call-code-hk prog (LocState.heapMem (floc fs) (Once.Memory.HeapAddress.sucHL hl)) fs
  call-sv-hk prog (SV-Ptr (Once.CCC.Machine.Locations.AtStack _ _))  fs = refl , refl , refl
  call-sv-hk prog (SV-Tag _)    fs = refl , refl , refl
  call-sv-hk prog (SV-Lit _ _)  fs = refl , refl , refl
  call-sv-hk prog (SV-Code _)   fs = refl , refl , refl

  nz-hk : ∀ (v : StoredValue FS) fs → HK fs (do-nz v fs)
  nz-hk (SV-Lit Once.Type.fits-int _)   fs = straight-keeps (HK fs) (instr-reg-op out-nz) fs (abs-hk (instr-reg-op out-nz) (floc fs) (falloc fs) (λ _ ()) ((λ _ ()) , (λ _ ()))) (refl , refl , refl)
  nz-hk (SV-Lit Once.Type.fits-float _) fs = refl , refl , refl
  nz-hk (SV-Tag _)  fs = refl , refl , refl
  nz-hk (SV-Ptr _)  fs = refl , refl , refl
  nz-hk (SV-Code _) fs = refl , refl , refl

  -- a step that leaves a frame: the abstract step, then the frame left
  leave-step-hk : ∀ i fs → NoAlloc i → NoFree i
                → (next-heap-ref (leave-frame (proj₂ (exec-abstract i (floc fs) (falloc fs)))) ≡ next-heap-ref (falloc fs))
                × (freed (leave-frame (proj₂ (exec-abstract i (floc fs) (falloc fs)))) ≡ freed (falloc fs))
                × (block-size (leave-frame (proj₂ (exec-abstract i (floc fs) (falloc fs)))) ≡ block-size (falloc fs))
  leave-step-hk i fs na nf =
    let x = proj₂ (exec-abstract i (floc fs) (falloc fs))
        (a₁ , b₁ , c₁) = leave-hk (AllocState.saved-frames x) x
        (a₂ , b₂ , c₂) = abs-hk i (floc fs) (falloc fs) na nf
    in trans a₁ a₂ , trans b₁ b₂ , trans c₁ c₂

step-hk : ∀ i prog fs → NoAlloc i → NoFree i → HK fs (flat-exec-instr i prog fs)
step-hk (instr-load src r) prog fs na nf = straight-keeps (HK fs) (instr-load src r) fs (abs-hk (instr-load src r) (floc fs) (falloc fs) na nf) (refl , refl , refl)
step-hk (instr-store r p) prog fs na nf = straight-keeps (HK fs) (instr-store r p) fs (abs-hk (instr-store r p) (floc fs) (falloc fs) na nf) (refl , refl , refl)
step-hk (instr-alloc-heap ar n) prog fs na nf = ⊥-elim (na n refl)
step-hk (instr-free-heap n)  prog fs na nf = ⊥-elim (proj₁ nf n refl)
step-hk (instr-free-chain n f l) prog fs na nf = ⊥-elim (proj₂ nf n f l refl)
step-hk (instr-ctrl (c-label _))           prog fs na nf = refl , refl , refl
step-hk (instr-ctrl (c-entry _ b))         prog fs na nf = refl , refl , refl
step-hk (instr-ctrl (c-start b rsv))           prog fs na nf = refl , refl , refl
step-hk (instr-ctrl c-leave)               prog fs na nf = refl , refl , refl
step-hk (instr-ctrl (c-call-fn f))         prog fs na nf = call-at-hk (find-fn prog f) fs
step-hk (instr-ctrl (c-ret b))             prog fs na nf = do-ret-keeps (HK fs) b (fret fs) fs (refl , refl , refl) (λ _ _ _ _ → leave-hk (AllocState.saved-frames (falloc fs)) (falloc fs))
step-hk (instr-ctrl (c-jmp n))             prog fs na nf = jump-hk (find-label prog n) fs
step-hk (instr-ctrl (c-branch-tag-zero n)) prog fs na nf = test-hk (tag-test (flat-read-tag (falloc fs) (floc fs))) n prog fs
step-hk (instr-reg-op out-nz)              prog fs na nf = nz-hk (readReg (LocState.regs (floc fs)) Output) fs
step-hk (instr-reg-op (r-sigop si as d))   prog fs na nf =
  straight-keeps (HK fs) (instr-reg-op (r-sigop si as d)) fs (abs-hk (instr-reg-op (r-sigop si as d)) (floc fs) (falloc fs) na nf) (refl , refl , refl)
step-hk (instr-ctrl (c-branch-reg r z n))  prog fs na nf = test-hk (polar z (reg-test (falloc fs) (floc fs) r)) n prog fs
step-hk instr-call-closure                 prog fs na nf = call-sv-hk prog (fclosure fs) fs
step-hk instr-save-closure-reg             prog fs na nf = refl , refl , refl
step-hk (instr-sigop si) prog fs na nf = straight-keeps (HK fs) (instr-sigop si) fs (abs-hk (instr-sigop si) (floc fs) (falloc fs) na nf) (refl , refl , refl)
step-hk (instr-room k) prog fs na nf = straight-keeps (HK fs) (instr-room k) fs (abs-hk (instr-room k) (floc fs) (falloc fs) na nf) (refl , refl , refl)

------------------------------------------------------------------------
-- ★ Any step: the counter moves only by an allocation (by one); a block's
-- freed mark is set only by a free of the block `Input1` points into
------------------------------------------------------------------------

open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (Σ)
import Data.Product
import Data.Nat.Properties
import Relation.Binary.PropositionalEquality
import Data.Bool
import Relation.Nullary
open import Data.Nat using (suc)
open import Data.Bool using (_∨_)
open MemOps {FS} using ()
open AbstractExec {FS} using (heapRefOf)

-- the chain free changes the allocator's marks alone
chain-al : ∀ n f l fs → Σ (ℕ → Bool) λ m → proj₂ (exec-abstract (instr-free-chain n f l) (floc fs) (falloc fs)) ≡ record (falloc fs) { freed = m }
chain-al n f l fs = AbstractExec.chain-alloc {FS} n (suc (next-heap-ref (falloc fs))) (readReg (LocState.regs (floc fs)) f)
                  (readReg (LocState.regs (floc fs)) l) (floc fs) (falloc fs)

-- (an instruction is an allocation, a free, or neither: D528, `Footprint.heapOpView`)

step-next : ∀ i prog fs → (next-heap-ref (falloc (flat-exec-instr i prog fs)) ≡ next-heap-ref (falloc fs))
                        ⊎ (Σ ℕ λ n → (i ≡ instr-alloc-heap n) × (next-heap-ref (falloc (flat-exec-instr i prog fs)) ≡ suc (next-heap-ref (falloc fs))))
step-next i prog fs = by (heapOpView i)
  where
    by : HeapOpView i → (next-heap-ref (falloc (flat-exec-instr i prog fs)) ≡ next-heap-ref (falloc fs))
                  ⊎ (Σ ℕ λ n → (i ≡ instr-alloc-heap n) × (next-heap-ref (falloc (flat-exec-instr i prog fs)) ≡ suc (next-heap-ref (falloc fs))))
    by (ho-alloc n) = straight-keeps P (instr-alloc-heap ar n) fs (inj₂ (n , refl , refl)) (inj₁ refl)
      where P = λ t → (next-heap-ref (falloc t) ≡ next-heap-ref (falloc fs)) ⊎ (Σ ℕ λ m → (instr-alloc-heap n ≡ instr-alloc-heap m) × (next-heap-ref (falloc t) ≡ suc (next-heap-ref (falloc fs))))
    by (ho-free n) = inj₁ (straight-keeps (λ t → next-heap-ref (falloc t) ≡ next-heap-ref (falloc fs)) (instr-free-heap n) fs refl refl)
    by (ho-chain n f l) = inj₁ (straight-keeps (λ t → next-heap-ref (falloc t) ≡ next-heap-ref (falloc fs)) (instr-free-chain n f l) fs
                        (cong next-heap-ref (proj₂ (chain-al n f l fs))) refl)
    by (ho-none h) = inj₁ (Data.Product.proj₁ (step-hk i prog fs (no-alloc-of h) (no-free-op h)))

-- a mark set by the step: the free's block, or a chain free's
step-freed : ∀ i prog fs r → freed (falloc (flat-exec-instr i prog fs)) r ≡ true
           → (freed (falloc fs) r ≡ true) ⊎ ((Σ ℕ λ n → (i ≡ instr-free-heap n) × (heapRefOf (readReg (LocState.regs (floc fs)) Input1) ≡ just r))
                                           ⊎ (Σ ℕ λ n → Σ AbstractReg λ f → Σ AbstractReg λ l → i ≡ instr-free-chain n f l))
step-freed i prog fs r e = by (heapOpView i) e
  where
    R = (freed (falloc fs) r ≡ true) ⊎ ((Σ ℕ λ n → (i ≡ instr-free-heap n) × (heapRefOf (readReg (LocState.regs (floc fs)) Input1) ≡ just r))
                                      ⊎ (Σ ℕ λ n → Σ AbstractReg λ f → Σ AbstractReg λ l → i ≡ instr-free-chain n f l))
    mark : ∀ n (mr : Maybe ℕ) → heapRefOf (readReg (LocState.regs (floc fs)) Input1) ≡ mr
         → AbstractExec.freeAtMark {FS} mr (freed (falloc fs)) r ≡ true
         → (freed (falloc fs) r ≡ true) ⊎ (Σ ℕ λ m → (instr-free-heap n ≡ instr-free-heap m) × (heapRefOf (readReg (LocState.regs (floc fs)) Input1) ≡ just r))
    mark n nothing  _  e′ = inj₁ e′
    mark n (just q) hq e′ = or (r Data.Nat.≡ᵇ q) refl e′
      where
        or : ∀ b → (r Data.Nat.≡ᵇ q) ≡ b → (b ∨ freed (falloc fs) r) ≡ true
           → (freed (falloc fs) r ≡ true) ⊎ (Σ ℕ λ m → (instr-free-heap n ≡ instr-free-heap m) × (heapRefOf (readReg (LocState.regs (floc fs)) Input1) ≡ just r))
        or true  eq _  = inj₂ (n , refl , trans hq (Relation.Binary.PropositionalEquality.cong just
                            (Relation.Binary.PropositionalEquality.sym (Data.Nat.Properties.≡ᵇ⇒≡ r q (Relation.Binary.PropositionalEquality.subst Data.Bool.T (Relation.Binary.PropositionalEquality.sym eq) _)))))
        or false _  e″ = inj₁ e″
    by : HeapOpView i → freed (falloc (flat-exec-instr i prog fs)) r ≡ true → R
    by (ho-alloc n) e′ = inj₁ (trans (Relation.Binary.PropositionalEquality.sym (straight-keeps (λ t → freed (falloc t) r ≡ freed (falloc fs) r) (instr-alloc-heap ar n) fs refl refl)) e′)
    by (ho-free n) e′ = straight-keeps (λ t → freed (falloc t) r ≡ true → R) (instr-free-heap n) fs
                          (λ e″ → Data.Sum.map₂ inj₁ (mark n (heapRefOf (readReg (LocState.regs (floc fs)) Input1)) refl e″)) inj₁ e′
    by (ho-chain n f l) e′ = inj₂ (inj₂ (n , f , l , refl))
    by (ho-none h) e′ = inj₁ (trans (Relation.Binary.PropositionalEquality.sym (Relation.Binary.PropositionalEquality.cong (λ f → f r) (Data.Product.proj₁ (Data.Product.proj₂ (step-hk i prog fs (no-alloc-of h) (no-free-op h)))))) e′)

-- a block's size is changed by the step only if it allocates that block (the counter's)
step-size : ∀ i prog fs r → (block-size (falloc (flat-exec-instr i prog fs)) r ≡ block-size (falloc fs) r)
                          ⊎ (Σ ℕ λ n → (i ≡ instr-alloc-heap n) × (next-heap-ref (falloc fs) ≡ r))
step-size i prog fs r = by (heapOpView i)
  where
    R = (block-size (falloc (flat-exec-instr i prog fs)) r ≡ block-size (falloc fs) r) ⊎ (Σ ℕ λ n → (i ≡ instr-alloc-heap n) × (next-heap-ref (falloc fs) ≡ r))
    sw : ∀ n (d : Relation.Nullary.Dec (r ≡ next-heap-ref (falloc fs)))
       → (size-with-aux n {r} {next-heap-ref (falloc fs)} (block-size (falloc fs)) d ≡ block-size (falloc fs) r)
         ⊎ (Σ ℕ λ m → (instr-alloc-heap n ≡ instr-alloc-heap m) × (next-heap-ref (falloc fs) ≡ r))
    sw n (Relation.Nullary.yes e) = inj₂ (n , refl , Relation.Binary.PropositionalEquality.sym e)
    sw n (Relation.Nullary.no _)  = inj₁ refl
    by : HeapOpView i → R
    by (ho-alloc n) = straight-keeps (λ t → (block-size (falloc t) r ≡ block-size (falloc fs) r) ⊎ (Σ ℕ λ m → (instr-alloc-heap n ≡ instr-alloc-heap m) × (next-heap-ref (falloc fs) ≡ r)))
                        (instr-alloc-heap ar n) fs (sw n (r Data.Nat.Properties.≟ next-heap-ref (falloc fs))) (inj₁ refl)
    by (ho-free n) = inj₁ (straight-keeps (λ t → block-size (falloc t) r ≡ block-size (falloc fs) r) (instr-free-heap n) fs refl refl)
    by (ho-chain n f l) = inj₁ (straight-keeps (λ t → block-size (falloc t) r ≡ block-size (falloc fs) r) (instr-free-chain n f l) fs
                        (cong (λ a → block-size a r) (proj₂ (chain-al n f l fs))) refl)
    by (ho-none h) = inj₁ (Relation.Binary.PropositionalEquality.cong (λ f → f r) (Data.Product.proj₂ (Data.Product.proj₂ (step-hk i prog fs (no-alloc-of h) (no-free-op h)))))

-- a freed mark stays through any step
step-freed-mono : ∀ i prog fs r → freed (falloc fs) r ≡ true → freed (falloc (flat-exec-instr i prog fs)) r ≡ true
step-freed-mono i prog fs r e = by (heapOpView i)
  where
    by : HeapOpView i → freed (falloc (flat-exec-instr i prog fs)) r ≡ true
    by (ho-alloc n) = trans (straight-keeps (λ t → freed (falloc t) r ≡ freed (falloc fs) r) (instr-alloc-heap ar n) fs refl refl) e
    by (ho-free n) = straight-keeps (λ t → freed (falloc t) r ≡ true) (instr-free-heap n) fs
                       (AbstractExec.freeMark-mono {FS} (readReg (LocState.regs (floc fs)) Input1) (freed (falloc fs)) r e) e
    by (ho-chain n f l) = straight-keeps (λ t → freed (falloc t) r ≡ true) (instr-free-chain n f l) fs
                        (AbstractExec.chain-ind {FS} (λ _ al → freed al r ≡ true) (λ v _ al → AbstractExec.freeMark-mono {FS} v (freed al) r) (λ _ _ p → p)
                           n (suc (next-heap-ref (falloc fs))) (readReg (LocState.regs (floc fs)) f) (readReg (LocState.regs (floc fs)) l) (floc fs) (falloc fs) e) e
    by (ho-none h) = trans (Relation.Binary.PropositionalEquality.cong (λ f → f r) (Data.Product.proj₁ (Data.Product.proj₂ (step-hk i prog fs (no-alloc-of h) (no-free-op h))))) e
