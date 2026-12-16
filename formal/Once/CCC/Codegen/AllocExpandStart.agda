-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandStart — the start's set-up, and the first relation (D470, 3c3b).
--
-- After `c-start` the expansion saves Output in a scratch word of the record,
-- makes every head null (the tag 0) and puts Output back.
-- The primitive's state after `c-start` and the expanded one after the set-up
-- are related: nothing is live, so the renaming is the identity and the lists
-- are empty.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandStart {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false)
import Data.Bool
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef; module HeapLocation)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; fetch-++-left; fetch-++-right)
open FlatState
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.CCC.Codegen.AllocExpandRen {FS} using (rec-loc; blk)
open import Once.CCC.Codegen.AllocExpandRun {FS}
open import Once.CCC.Codegen.AllocExpandFree {FS} using (hw-same; hw-other)
open MemOps {FS} using (writeLocToHeap)

module SetupRun (C : Classes) (prog : AbstractTrace) (x : FlatState)
                (fe : ∀ j i → fetch (setup C) j ≡ just i → fetch prog (j + fpc x) ≡ just i)
                (hx : LocState.halted (floc x) ≡ false) (nx : AllocState.next-heap-ref (falloc x) ≡ 1) where

  O = readReg (LocState.regs (floc x)) Output
  -- D769: Output's bit, saved and restored with it (at the entry it is not set)
  bO = Registers.out-ok (LocState.regs (floc x))

  y₁ = record x  { floc = rec-put (floc x) w-s1 bO O ; fpc = suc (fpc x) }
  y₂ = record y₁ { floc = record (floc y₁) { regs = writeReg (LocState.regs (floc y₁)) Output (SV-Tag 0) } ; fpc = suc (fpc y₁) }

  run₂ : FlatSteps prog 2 x y₂
  run₂ = FlatSteps-++ (run-store-rec prog x w-s1 0 nx hx (fe 0 (store-rec w-s1) refl))
                      (run-tag prog y₁ 0 hx (fe 1 (instr-load-tag-lit 0) refl))

  rest = load-rec w-s1 ∷ []

  -- the heads, from the null in Output
  fe-heads : ∀ j i → fetch (heads C (count C)) j ≡ just i → fetch prog (j + fpc y₂) ≡ just i
  fe-heads j i e = subst (λ z → fetch prog z ≡ just i)
                     (trans (cong (_+ fpc x) (Data.Nat.Properties.+-comm 2 j)) (Data.Nat.Properties.+-assoc j 2 (fpc x)))
                     (fe (2 + j) i (fetch-++-left (heads C (count C)) rest j i e))

  HR = heads-run C prog y₂ (count C) 0 nx refl hx fe-heads
  z  = proj₁ HR
  stH = proj₁ (proj₂ HR)
  H  = proj₂ (proj₂ HR)
  open HeadsOut

  heads-len : ∀ c → length (heads C c) ≡ c
  heads-len zero    = refl
  heads-len (suc c) = cong suc (heads-len c)

  -- the fetch past the heads
  fe-rest : ∀ j i → fetch rest j ≡ just i → fetch prog (j + fpc z) ≡ just i
  fe-rest j i e =
    subst (λ q → fetch prog q ≡ just i)
          (trans (cong (λ t → (2 + (t + j)) + fpc x) (heads-len (count C)))
                 (trans (shuffle (count C) j (fpc x)) (cong (j +_) (sym (h-pc H)))))
          (fe (2 + (length (heads C (count C)) + j)) i (trans (fetch-++-right (heads C (count C)) rest j) e))
    where
      shuffle : ∀ c j′ x′ → (2 + (c + j′)) + x′ ≡ j′ + (c + (2 + x′))
      shuffle = solve-∀

  hz : LocState.halted (floc z) ≡ false
  hz = trans (proj₁ (h-flags H)) hx
  nz : AllocState.next-heap-ref (falloc z) ≡ 1
  nz = trans (cong AllocState.next-heap-ref (h-alloc H)) nx

  z₁ = record z { floc = record (floc z) { regs = restore (LocState.regs (floc z)) bO O } ; fpc = suc (fpc z) }

  private
    head≢ : ∀ k → k < 3 → ∀ c′ → ¬ rec-loc k ≡ rec-loc (head-word c′)
    head≢ k lt c′ e = Data.Nat.Properties.<-irrefl (cong HeapLocation.heap-offset e)
                        (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.m≤m+n 3 c′))

  -- the scratch word, read back past the heads
  s1 : LocState.heapMem (floc z) (rec-loc w-s1) ≡ cell-of bO O
  s1 = trans (h-other H (rec-loc w-s1) (λ c′ _ → head≢ 1 (s≤s (s≤s z≤n)) c′))
             (pc-same bO (LocState.heapMem (floc x)) (rec-loc w-s1) O)

  -- stored dead, it is marked so (the heads keep the marks)
  d1 : bO ≡ false → LocState.rdead (floc z) w-s1 ≡ true
  d1 e = trans (cong (λ d → d w-s1) (h-dead H))
               (subst (λ c → dead-upd c w-s1 (LocState.rdead (floc x)) w-s1 ≡ true) (sym e) (du-same w-s1 (LocState.rdead (floc x))))

  run : FlatSteps prog (2 + (count C + 1)) x z₁
  run = FlatSteps-++ run₂ (FlatSteps-++ stH (run-load-saved prog z w-s1 0 bO O nz hz (fe-rest 0 (load-rec w-s1) refl) s1 d1))

------------------------------------------------------------------------
-- ★ The first relation
------------------------------------------------------------------------

open import Once.CCC.Codegen.AllocExpandRen {FS} using (rv)
open import Once.CCC.Codegen.AllocExpandRel {FS} using (Rel; Live)
open import Once.CCC.Codegen.AllocExpandStep {FS} using (module L)
open import Once.CCC.Codegen.AllocExpandPc {FS} using (off; off-suc)
open import Data.List.Relation.Unary.AllPairs using ([])
import Data.Maybe

rv-id : ∀ v → rv (λ r → r) v ≡ v
rv-id (SV-Ptr (AtStack _ _)) = refl
rv-id (SV-Ptr (AtDynamic (heap-loc (mkHeapRef r) o))) = refl
rv-id (SV-Tag _) = refl
rv-id (SV-Lit _ _) = refl
rv-id (SV-Code _) = refl

mrv-id : ∀ mv → Data.Maybe.map (rv (λ r → r)) mv ≡ mv
mrv-id (just v) = cong just (rv-id v)
mrv-id nothing  = refl

-- the primitive's start: nothing allocated past the record, nothing held
record Start (s : FlatState) : Set where
  field
    s-heap  : ∀ hl → LocState.heapMem (floc s) hl ≡ nothing
    s-next  : AllocState.next-heap-ref (falloc s) ≡ 1
    s-free  : ∀ r → AllocState.freed (falloc s) r ≡ false
    s-size  : ∀ r → AllocState.block-size (falloc s) r ≡ 0
    s-ret   : fret s ≡ []
    s-halt  : LocState.halted (floc s) ≡ false

module First (C : Classes) (P : AbstractTrace) (Sz : ℕ → Set) (x : FlatState) (S : Start x)
             (fe : ∀ j i → fetch (setup C) j ≡ just i → fetch (expand C P) (j + fpc x) ≡ just i)
             (pc1 : fpc x ≡ 1) (link : flink x ≡ nothing)
             (b rsv : ℕ) (st : fetch P 0 ≡ just (instr-ctrl (c-start b rsv))) where
  open Start S
  module SR = SetupRun C (expand C P) x fe s-halt s-next
  open SR using (z; z₁; H; O)
  open HeadsOut

  -- the setup's length: the expanded pc after it
  setup-len : length (setup C) ≡ 2 + (count C + 1)
  setup-len = cong (2 +_) (trans (Data.List.Properties.length-++ (heads C (count C))) (cong (_+ 1) (SR.heads-len (count C))))
    where import Data.List.Properties

  R₀ : Rel C P Sz x z₁
  R₀ = record
    { ρ = λ r → r ; lists = λ _ → []
    ; r-pc = trans (cong suc (h-pc H))
               (trans (cong (λ t → suc (count C + (2 + t))) pc1)
                 (trans (arith (count C))
                   (sym (trans (cong (off C 0 P) pc1) (trans (off-suc C 0 P 0 (instr-ctrl (c-start b rsv)) st)
                               (trans (cong (_+ length (expand-at C 0 (instr-ctrl (c-start b rsv)))) (off-zero P))
                                      (cong suc setup-len)))))))
    ; r-ret = trans (proj₁ (h-rest H)) (trans s-ret (cong (Data.List.map (off C 0 P)) (sym s-ret)))
    ; r-link = trans (proj₂ (proj₂ (h-rest H))) (trans link (cong (Data.Maybe.map (off C 0 P)) (sym link)))
    ; r-frame = cong AllocState.current-frame (h-alloc H) ; r-saved = cong AllocState.saved-frames (h-alloc H)
    ; r-slots = cong AllocState.frame-slots (h-alloc H) ; r-next-slot = cong AllocState.next-slot (h-alloc H) ; r-marks = cong AllocState.marks (h-alloc H)
    ; r-inj = λ r r′ l → ⊥-elim (none r l)
    ; r-loc = record
        { l-regs = λ { Input1 _ → trans (cong (λ rs → readReg rs Input1) (h-regs H)) (sym (rv-id _))
                     ; Output ok → trans (cong (λ c → Data.Bool.if c then O else Registers.output (LocState.regs (floc z))) ok) (sym (rv-id O))
                     ; (Gp i) _ → trans (cong (λ rs → readReg rs (Gp i)) (h-regs H)) (sym (rv-id _)) }
        ; l-stack = λ f k → trans (cong (λ m → m f k) (h-stack H)) (sym (mrv-id (LocState.stackMem (floc x) f k)))
        ; l-heap = λ hl v l e → ⊥-elim (nothing≢ (trans (sym (s-heap hl)) e))
        ; l-live = λ hl v e → ⊥-elim (nothing≢ (trans (sym (s-heap hl)) e))
        ; l-halt = proj₁ (h-flags H) ; l-fault = proj₁ (proj₂ (h-flags H))
        ; l-left = proj₁ (proj₂ (proj₂ (h-flags H))) ; l-log = proj₂ (proj₂ (proj₂ (h-flags H)))
        ; l-ok = λ { Input1 → cong (λ rs → reg-ok rs Input1) (h-regs H) ; Output → refl ; (Gp i) → cong (λ rs → reg-ok rs (Gp i)) (h-regs H) } }
    ; r-clo = trans (proj₁ (proj₂ (h-rest H))) (sym (rv-id (fclosure x)))
    ; r-size = λ r _ → subst (_≤ AllocState.block-size (falloc z₁) r) (sym (s-size r)) z≤n
    ; r-below = λ r l → ⊥-elim (none r l)
    ; r-not-free = λ r c b l → ⊥-elim (none r l)
    ; r-heads = λ c c< → SV-Tag 0 , h-head H c c< , refl
    ; r-lpos = λ c b ()
    ; r-lbelow = λ c b ()
    ; r-luniq = λ c → []
    ; r-lone = λ c c′ b ()
    ; r-next = subst (0 <_) (sym SR.nz) (s≤s z≤n)
    ; r-pnext = subst (0 <_) (sym s-next) (s≤s z≤n)
    ; r-pfresh = λ r _ → s-free r
    ; r-ρbelow = λ r lt → subst (r <_) (sym (cong AllocState.next-heap-ref (h-alloc H))) lt
    ; r-nofree = λ r → trans (cong (λ al → AllocState.freed al r) (h-alloc H)) (s-free r)
    ; r-unsized = λ r _ → s-size r
    ; r-rec0 = s-size 0
    ; r-csize = λ r l → ⊥-elim (none r l)
    ; r-lsize = λ c b () }
    where
      arith : ∀ c → suc (c + (2 + 1)) ≡ 0 + suc (2 + (c + 1))
      arith = solve-∀
      off-zero : ∀ Q → off C 0 Q 0 ≡ 0
      off-zero []      = refl
      off-zero (_ ∷ _) = refl
      nothing≢ : ∀ {v : StoredValue FS} → ¬ (nothing ≡ just v)
      nothing≢ ()
      none : ∀ r → ¬ Live (falloc x) r
      none r (pos , lt , _) = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans pos (Data.Nat.Properties.≤-pred (subst (r <_) s-next lt)))
