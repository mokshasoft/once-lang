-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandRun — the expansion's instructions, one step each (D470, 3c3b).
--
-- What one step of each instruction the expansion emits does, from a state
-- where it is fetched and the run goes on: the record's words read and
-- written (the record handed out: the counter past ref 0), a block's first
-- word, the register moves. The alloc's and the free's runs are these, in
-- order.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandRun {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Data.Maybe.Base using (Maybe; nothing)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
import Data.Sum
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Data.Bool.Base
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef; _≟HL_)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; flat-exec-instr)
open FlatState
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (FlatSteps; _∷_; []; FlatSteps-++)
open import Once.CCC.Codegen.AllocExpandRen {FS} using (rec-loc; blk)
open MemOps {FS} using (writeLoc; writeLocToHeap; readLoc; writeHeapMem; writeHeapMem-aux; forgetHeapMem; forgetHeapMem-aux)

-- a heap write is a write of the heap
dyn-write : ∀ (s : LocState FS) hl v → writeLoc s (AtDynamic hl) v ≡ writeLocToHeap s hl v
dyn-write s hl (SV-Ptr (AtStack _ _)) = refl
dyn-write s hl (SV-Ptr (AtDynamic _)) = refl
dyn-write s hl (SV-Tag _)             = refl
dyn-write s hl (SV-Lit _ _)           = refl
dyn-write s hl (SV-Code _)            = refl

------------------------------------------------------------------------
-- D769 (plan 0.111 S3a): a record word stored from a register WITH ITS BIT.
-- A set bit stores the value; a cleared one stores no word and marks the word
-- stored dead (`rdead`), so loading it back clears the register's bit
-- (`restore`). The expansion saves and restores a role so, whatever its bit.
------------------------------------------------------------------------

put-cell : Bool → HeapMem FS → HeapLocation → StoredValue FS → HeapMem FS
put-cell true  m hl v = writeHeapMem m hl v
put-cell false m hl v = forgetHeapMem m hl

dead-upd : Bool → ℕ → (ℕ → Bool) → ℕ → Bool
dead-upd true  k d = d
dead-upd false k d = gp-upd k true d

rec-put : LocState FS → ℕ → Bool → StoredValue FS → LocState FS
rec-put s k b v = record s { heapMem = put-cell b (LocState.heapMem s) (rec-loc k) v ; rdead = dead-upd b k (LocState.rdead s) }

cell-of : Bool → StoredValue FS → Maybe (StoredValue FS)
cell-of true  v = just v
cell-of false v = nothing

-- Output := a saved word: the value with the bit set, or the bit cleared
restore : Registers FS → Bool → StoredValue FS → Registers FS
restore rg b v = record rg { output = if b then v else Registers.output rg ; out-ok = b }

pc-same : ∀ b (m : HeapMem FS) hl v → put-cell b m hl v hl ≡ cell-of b v
pc-same true m hl v = go (hl ≟HL hl)
  where
    go : ∀ (d : Dec (hl ≡ hl)) → writeHeapMem-aux {hl = hl} {hl' = hl} d (m hl) v ≡ just v
    go (yes _) = refl
    go (no ne) = ⊥-elim (ne refl)
pc-same false m hl v = go (hl ≟HL hl)
  where
    go : ∀ (d : Dec (hl ≡ hl)) → forgetHeapMem-aux {hl = hl} {hl' = hl} d (m hl) ≡ nothing
    go (yes _) = refl
    go (no ne) = ⊥-elim (ne refl)

pc-other : ∀ b (m : HeapMem FS) hl q v → ¬ hl ≡ q → put-cell b m hl v q ≡ m q
pc-other true m hl q v ne = go (hl ≟HL q)
  where
    go : ∀ (d : Dec (hl ≡ q)) → writeHeapMem-aux {hl = hl} {hl' = q} d (m q) v ≡ m q
    go (yes e) = ⊥-elim (ne e)
    go (no _)  = refl
pc-other false m hl q v ne = go (hl ≟HL q)
  where
    go : ∀ (d : Dec (hl ≡ q)) → forgetHeapMem-aux {hl = hl} {hl' = q} d (m q) ≡ m q
    go (yes e) = ⊥-elim (ne e)
    go (no _)  = refl

-- the word stored dead is marked so
du-same : ∀ k (d : ℕ → Bool) → dead-upd false k d k ≡ true
du-same k d = gp-upd-same k true d

-- …and a mark elsewhere kept
du-other : ∀ b k j (d : ℕ → Bool) → ¬ j ≡ k → dead-upd b k d j ≡ d j
du-other true  k j d ne = refl
du-other false k j d ne = gp-upd-other k j true d ne

-- the machine's record store, at the record's word, is `rec-put`
rs-put : ∀ (s : LocState FS) k b v → ExecFinal.rec-store {FS} k (just (AtDynamic (rec-loc k))) b v s ≡ rec-put s k b v
rs-put s k true  v = dyn-write s (rec-loc k) v
rs-put s k false v = refl

module _ (prog : AbstractTrace) where

  -- one step, by its end state
  one : ∀ {x y} {i : AbstractInstr} → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just i
      → flat-exec-instr i prog x ≡ y → FlatSteps prog 1 x y
  one {x} {y} {i} h f e = (h , f) ∷ subst (λ z → FlatSteps prog 0 z y) (sym e) []

  -- the record's word k, written from Output with its bit (the record handed out)
  run-store-rec : ∀ x k n → AllocState.next-heap-ref (falloc x) ≡ suc n → LocState.halted (floc x) ≡ false
                → fetch prog (fpc x) ≡ just (store-rec k)
                → FlatSteps prog 1 x (record x { floc = rec-put (floc x) k (Registers.out-ok (LocState.regs (floc x))) (readReg (LocState.regs (floc x)) Output)
                                               ; fpc = suc (fpc x) })
  run-store-rec x k n nx h f =
    one h f (trans (cong (λ m → record x { floc = ExecFinal.rec-store {FS} k (ExecFinal.rec-at {FS} m k) (Registers.out-ok (LocState.regs (floc x))) (readReg (LocState.regs (floc x)) Output) (floc x)
                                         ; fpc = suc (fpc x) }) nx)
                   (cong (λ l → record x { floc = l ; fpc = suc (fpc x) }) (rs-put (floc x) k (Registers.out-ok (LocState.regs (floc x))) (readReg (LocState.regs (floc x)) Output))))

  -- …from a written Output: the value
  run-store-rec-live : ∀ x k n → AllocState.next-heap-ref (falloc x) ≡ suc n → Registers.out-ok (LocState.regs (floc x)) ≡ true
                     → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (store-rec k)
                     → FlatSteps prog 1 x (record x { floc = writeLocToHeap (floc x) (rec-loc k) (readReg (LocState.regs (floc x)) Output)
                                                    ; fpc = suc (fpc x) })
  run-store-rec-live x k n nx oo h f =
    subst (λ b → FlatSteps prog 1 x (record x { floc = rec-put (floc x) k b (readReg (LocState.regs (floc x)) Output) ; fpc = suc (fpc x) }))
          oo (run-store-rec x k n nx h f)

  -- Output := the record's word k (which holds a value)
  run-load-rec : ∀ x k n v → AllocState.next-heap-ref (falloc x) ≡ suc n → LocState.halted (floc x) ≡ false
               → fetch prog (fpc x) ≡ just (load-rec k) → LocState.heapMem (floc x) (rec-loc k) ≡ just v
               → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = writeReg (LocState.regs (floc x)) Output v }
                                              ; fpc = suc (fpc x) })
  run-load-rec x k n v nx h f e =
    one h f (trans (cong (λ m → record x { floc = ExecFinal.rec-load {FS} Output k (ExecFinal.rec-at {FS} m k) (floc x)
                                         ; fpc = suc (fpc x) }) nx)
                   (cong (λ mv → record x { floc = ExecFinal.rec-load-value {FS} Output mv (LocState.rdead (floc x) k) (floc x) ; fpc = suc (fpc x) }) e))

  -- Output := the record's word k as saved from a register with bit `b`
  -- (a word stored dead: the bit cleared)
  run-load-saved : ∀ x k n b v → AllocState.next-heap-ref (falloc x) ≡ suc n → LocState.halted (floc x) ≡ false
                 → fetch prog (fpc x) ≡ just (load-rec k) → LocState.heapMem (floc x) (rec-loc k) ≡ cell-of b v
                 → (b ≡ false → LocState.rdead (floc x) k ≡ true)
                 → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = restore (LocState.regs (floc x)) b v }
                                                ; fpc = suc (fpc x) })
  run-load-saved x k n true v nx h f e _ = run-load-rec x k n v nx h f e
  run-load-saved x k n false v nx h f e d =
    one h f (trans (cong (λ m → record x { floc = ExecFinal.rec-load {FS} Output k (ExecFinal.rec-at {FS} m k) (floc x)
                                         ; fpc = suc (fpc x) }) nx)
            (trans (cong (λ mv → record x { floc = ExecFinal.rec-load-value {FS} Output mv (LocState.rdead (floc x) k) (floc x) ; fpc = suc (fpc x) }) e)
                   (cong (λ dd → record x { floc = ExecFinal.rec-load-value {FS} Output nothing dd (floc x) ; fpc = suc (fpc x) }) (d refl))))

  -- the register moves
  run-mov-out : ∀ x → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just mov-to-output
              → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = mv-reg (LocState.regs (floc x)) Input1 Output }
                                             ; fpc = suc (fpc x) })
  run-mov-out x h f = one h f refl

  run-mov-in : ∀ x → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just mov-to-input
             → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = mv-reg (LocState.regs (floc x)) Output Input1 }
                                            ; fpc = suc (fpc x) })
  run-mov-in x h f = one h f refl

  open FlatMachine {FS} using (find-label)

  -- a block's first word, written from Output (Input1 the block, live to the store gate)
  run-store-at0 : ∀ x b → readReg (LocState.regs (floc x)) Input1 ≡ blk b
                → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc x)) (AtDynamic (heap-loc (mkHeapRef b) 0)) ≡ true
                → Registers.out-ok (LocState.regs (floc x)) ≡ true → Registers.in1-ok (LocState.regs (floc x)) ≡ true
                → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (store-at 0)
                → FlatSteps prog 1 x (record x { floc = writeLocToHeap (floc x) (heap-loc (mkHeapRef b) 0) (readReg (LocState.regs (floc x)) Output)
                                               ; fpc = suc (fpc x) })
  run-store-at0 x b i ib oo io h f =
    one h f (trans (cong (λ g → record x { floc = AbstractExec.reg-guard {FS} g (floc x) (AbstractExec.store-place {FS} Output (p-at Input1 0) (floc x) (falloc x))
                                         ; fpc = suc (fpc x) }) (cong₂ Data.Bool.Base._∧_ oo io))
            (trans (cong (λ v → record x { floc = ExecFinal.exec-store-at-resolved {FS} (ExecFinal.live-size {FS} (falloc x)) 0
                                                    (ExecFinal.frame-gate {FS} (falloc x) 0 (sv-as-loc v)) (readReg (LocState.regs (floc x)) Output) (floc x)
                                         ; fpc = suc (fpc x) }) i)
            (trans (cong (λ g → record x { floc = ExecFinal.exec-store-in-block {FS} g (AtDynamic (heap-loc (mkHeapRef b) 0)) (readReg (LocState.regs (floc x)) Output) (floc x)
                                         ; fpc = suc (fpc x) }) ib)
                   (cong (λ l → record x { floc = l ; fpc = suc (fpc x) }) (dyn-write (floc x) (heap-loc (mkHeapRef b) 0) (readReg (LocState.regs (floc x)) Output))))))

  -- D813: the record's word `k`, written from any register `r` the machine has and the run wrote
  run-store-rec-r : ∀ x r k n → AllocState.next-heap-ref (falloc x) ≡ suc n → regRd (floc x) r ≡ true
                  → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-store r (p-rec k))
                  → FlatSteps prog 1 x (record x { floc = writeLocToHeap (floc x) (rec-loc k) (readReg (LocState.regs (floc x)) r)
                                                 ; fpc = suc (fpc x) })
  run-store-rec-r x r k n nx rd h f =
    one h f (trans (cong (λ g → record x { floc = AbstractExec.reg-guard {FS} g (floc x) (AbstractExec.store-place {FS} r (p-rec k) (floc x) (falloc x))
                                         ; fpc = suc (fpc x) }) (cong (Data.Bool.Base._∧ true) (∧-l (regIn FS r) _ rd)))
            (trans (cong (λ m → record x { floc = ExecFinal.rec-store {FS} k (ExecFinal.rec-at {FS} m k) (reg-ok (LocState.regs (floc x)) r) (readReg (LocState.regs (floc x)) r) (floc x)
                                         ; fpc = suc (fpc x) }) nx)
            (trans (cong (λ b → record x { floc = ExecFinal.rec-store {FS} k (just (AtDynamic (rec-loc k))) b (readReg (LocState.regs (floc x)) r) (floc x)
                                         ; fpc = suc (fpc x) }) (∧-r (regIn FS r) _ rd))
                   (cong (λ l → record x { floc = l ; fpc = suc (fpc x) }) (rs-put (floc x) k true (readReg (LocState.regs (floc x)) r))))))
    where
      ∧-l : ∀ a b → (a Data.Bool.Base.∧ b) ≡ true → a ≡ true
      ∧-l true b _ = refl
      ∧-r : ∀ a b → (a Data.Bool.Base.∧ b) ≡ true → b ≡ true
      ∧-r true b e = e

  -- D813: `l-link r h`: the record's word `h` (holding `v`) into the first word of `r`'s block (live to the store gate)
  run-link : ∀ x r h n b v → AllocState.next-heap-ref (falloc x) ≡ suc n → LocState.halted (floc x) ≡ false
           → fetch prog (fpc x) ≡ just (instr-list (l-link r h)) → LocState.heapMem (floc x) (rec-loc h) ≡ just v
           → regRd (floc x) r ≡ true → readReg (LocState.regs (floc x)) r ≡ blk b
           → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc x)) (AtDynamic (heap-loc (mkHeapRef b) 0)) ≡ true
           → FlatSteps prog 1 x (record x { floc = writeLocToHeap (floc x) (heap-loc (mkHeapRef b) 0) v ; fpc = suc (fpc x) })
  run-link x r h n b v nx h₀ f hd rd ir ib =
    one h₀ f (trans (cong (λ g → FlatMachine.straight-at {FS} g (instr-list (l-link r h)) x) (∧-r (regIn FS r) _ rd))
             (trans (cong (λ m → record x { floc = AbstractExec.linkRec {FS} r h (ExecFinal.rec-at {FS} m h) (floc x) (ExecFinal.live-size {FS} (falloc x))
                                          ; fpc = suc (fpc x) }) nx)
             (trans (cong (λ mv → record x { floc = AbstractExec.linkVal {FS} r mv (floc x) (ExecFinal.live-size {FS} (falloc x)) ; fpc = suc (fpc x) }) hd)
             (trans (cong (λ g → record x { floc = AbstractExec.reg-guard {FS} g (floc x)
                                                     (ExecFinal.exec-store-at-resolved {FS} (ExecFinal.live-size {FS} (falloc x)) free-link
                                                        (ExecFinal.heap-gate {FS} (sv-as-loc (readReg (LocState.regs (floc x)) r))) v (floc x))
                                          ; fpc = suc (fpc x) }) rd)
             (trans (cong (λ w → record x { floc = ExecFinal.exec-store-at-resolved {FS} (ExecFinal.live-size {FS} (falloc x)) free-link
                                                     (ExecFinal.heap-gate {FS} (sv-as-loc w)) v (floc x)
                                          ; fpc = suc (fpc x) }) ir)
             (trans (cong (λ g → record x { floc = ExecFinal.exec-store-in-block {FS} g (AtDynamic (heap-loc (mkHeapRef b) 0)) v (floc x)
                                          ; fpc = suc (fpc x) }) ib)
                    (cong (λ l → record x { floc = l ; fpc = suc (fpc x) }) (dyn-write (floc x) (heap-loc (mkHeapRef b) 0) v))))))))
    where
      ∧-r : ∀ a b → (a Data.Bool.Base.∧ b) ≡ true → b ≡ true
      ∧-r true b e = e

  -- a register's branch, by its test's answer
  run-branch-taken : ∀ x c z l j → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc x) (floc x) c) ≡ just true
                   → find-label prog l ≡ just j
                   → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-ctrl (c-branch-reg c z l))
                   → FlatSteps prog 1 x (record x { fpc = j })
  run-branch-taken x c z l j t fl h f =
    one h f (trans (cong (λ mb → FlatMachine.do-branch-test {FS} mb l prog x) t) (cong (λ mj → FlatMachine.do-jump {FS} mj x) fl))

  run-branch-not : ∀ x c z l → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc x) (floc x) c) ≡ just false
                 → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-ctrl (c-branch-reg c z l))
                 → FlatSteps prog 1 x (record x { fpc = suc (fpc x) })
  run-branch-not x c z l t h f = one h f (cong (λ mb → FlatMachine.do-branch-test {FS} mb l prog x) t)

  run-jmp : ∀ x l j → find-label prog l ≡ just j → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-ctrl (c-jmp l))
          → FlatSteps prog 1 x (record x { fpc = j })
  run-jmp x l j fl h f = one h f (cong (λ mj → FlatMachine.do-jump {FS} mj x) fl)

  run-label : ∀ x l → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-ctrl (c-label l))
            → FlatSteps prog 1 x (record x { fpc = suc (fpc x) })
  run-label x l h f = one h f refl

  -- the bump: the counter's block, of the size asked
  run-alloc : ∀ x d n → regIn FS d ≡ true → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-alloc-heap d n)
            → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = writeReg (dropScratch d (LocState.regs (floc x))) d (blk (AllocState.next-heap-ref (falloc x))) }
                                           ; falloc = record (falloc x) { next-heap-ref = suc (AllocState.next-heap-ref (falloc x))
                                                                        ; block-size = size-with n (AllocState.next-heap-ref (falloc x)) (AllocState.block-size (falloc x)) }
                                           ; fpc = suc (fpc x) })
  run-alloc x d n rd h f = one h f (cong (λ b → FlatMachine.straight-at {FS} b (instr-alloc-heap d n) x) rd)

  -- Input1 := the record's word k (which holds a value)
  run-load-rec-in : ∀ x k n v → AllocState.next-heap-ref (falloc x) ≡ suc n → LocState.halted (floc x) ≡ false
                  → fetch prog (fpc x) ≡ just (instr-load (s-word (p-rec k)) Input1) → LocState.heapMem (floc x) (rec-loc k) ≡ just v
                  → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = writeReg (LocState.regs (floc x)) Input1 v }
                                                 ; fpc = suc (fpc x) })
  run-load-rec-in x k n v nx h f e =
    one h f (trans (cong (λ m → record x { floc = ExecFinal.rec-load {FS} Input1 k (ExecFinal.rec-at {FS} m k) (floc x)
                                         ; fpc = suc (fpc x) }) nx)
                   (cong (λ mv → record x { floc = ExecFinal.rec-load-value {FS} Input1 mv (LocState.rdead (floc x) k) (floc x) ; fpc = suc (fpc x) }) e))

  -- d := Input1, a written word, into a register of the arch
  mov-ok : ∀ (s : LocState FS) d → Registers.in1-ok (LocState.regs s) ≡ true → regIn FS d ≡ true
         → AbstractExec.load-ok? {FS} (s-reg Input1) d s ≡ true
  mov-ok s Input1 ok rd = cong (λ b → b Data.Bool.Base.∧ true) ok
  mov-ok s Output ok rd = refl
  mov-ok s (Gp i) ok rd = cong₂ Data.Bool.Base._∧_ ok rd

  run-mov-to : ∀ x d → Registers.in1-ok (LocState.regs (floc x)) ≡ true → regIn FS d ≡ true
             → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-load (s-reg Input1) d)
             → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = mv-reg (LocState.regs (floc x)) Input1 d }
                                            ; fpc = suc (fpc x) })
  run-mov-to x d ok rd h f =
    one h f (cong (λ l → record x { floc = l ; fpc = suc (fpc x) }) (AbstractExec.load-pass {FS} (s-reg Input1) d (floc x) (falloc x) (mov-ok (floc x) d ok rd)))

  -- the ghost: the scratch registers other than d dropped
  run-dead : ∀ x d → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-reg-op (r-dead d))
           → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = dropScratch d (LocState.regs (floc x)) }
                                          ; fpc = suc (fpc x) })
  run-dead x d h f = one h f refl

  -- Output := a block's first word (Input1 the block, its word a value)
  run-load-at0 : ∀ x b w → readReg (LocState.regs (floc x)) Input1 ≡ blk b
               → LocState.heapMem (floc x) (heap-loc (mkHeapRef b) 0) ≡ just w
               → Registers.in1-ok (LocState.regs (floc x)) ≡ true
               → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (load-at 0)
               → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = writeReg (LocState.regs (floc x)) Output w } ; fpc = suc (fpc x) })
  run-load-at0 x b w i e io h f =
    one h f (trans (cong (λ g → record x { floc = AbstractExec.reg-guard {FS} g (floc x) (AbstractExec.load-src {FS} (s-word (p-at Input1 0)) Output (floc x) (falloc x))
                                         ; fpc = suc (fpc x) }) (cong (λ z → z Data.Bool.Base.∧ true) io))
            (trans (cong (λ v → record x { floc = ExecFinal.exec-load-at-resolved {FS} 0 Output (ExecFinal.frame-gate {FS} (falloc x) 0 (sv-as-loc v)) (floc x)
                                         ; fpc = suc (fpc x) }) i)
                   (cong (λ mv → record x { floc = ExecFinal.exec-load-with-value {FS} Output mv (floc x) ; fpc = suc (fpc x) }) e)))

  -- Output := a tag
  run-tag : ∀ x n → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (instr-load-tag-lit n)
          → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = writeReg (LocState.regs (floc x)) Output (SV-Tag n) } ; fpc = suc (fpc x) })
  run-tag x n h f = one h f refl

-- ★ the start's heads: every head word written from Output
open import Data.Nat using (_+_; _<_)
open import Data.Product.Base using (Σ; _×_)
open import Relation.Nullary using (¬_)
open import Once.Memory.HeapAddress using (_≟HL_; module HeapLocation)
open import Once.CCC.Codegen.AllocExpand using (Classes; heads; head-word; allocI)

private
  hw-same′ : ∀ (h : HeapMem FS) hl v → writeHeapMem h hl v hl ≡ just v
  hw-same′ h hl v = go (hl ≟HL hl)
    where
      go : ∀ (d : Relation.Nullary.Dec (hl ≡ hl)) → writeHeapMem-aux {hl = hl} {hl' = hl} d (h hl) v ≡ just v
      go (Relation.Nullary.yes _) = refl
      go (Relation.Nullary.no ne) = Data.Empty.⊥-elim (ne refl)
        where import Data.Empty

  hw-other′ : ∀ (h : HeapMem FS) hl q v → ¬ hl ≡ q → writeHeapMem h hl v q ≡ h q
  hw-other′ h hl q v ne = go (hl ≟HL q)
    where
      go : ∀ (d : Relation.Nullary.Dec (hl ≡ q)) → writeHeapMem-aux {hl = hl} {hl' = q} d (h q) v ≡ h q
      go (Relation.Nullary.yes e) = Data.Empty.⊥-elim (ne e)
        where import Data.Empty
      go (Relation.Nullary.no _)  = refl

record HeadsOut (x y : FlatState) (c : ℕ) : Set where
  field
    h-pc    : fpc y ≡ c + fpc x
    h-regs  : LocState.regs (floc y) ≡ LocState.regs (floc x)
    h-stack : LocState.stackMem (floc y) ≡ LocState.stackMem (floc x)
    h-flags : (LocState.halted (floc y) ≡ LocState.halted (floc x)) × (LocState.faulted (floc y) ≡ LocState.faulted (floc x))
            × (LocState.left (floc y) ≡ LocState.left (floc x)) × (LocState.ev-log (floc y) ≡ LocState.ev-log (floc x))
    h-alloc : falloc y ≡ falloc x
    h-dead  : LocState.rdead (floc y) ≡ LocState.rdead (floc x)
    h-rest  : (fret y ≡ fret x) × (fclosure y ≡ fclosure x) × (flink y ≡ flink x)
    h-head  : ∀ c′ → c′ < c → LocState.heapMem (floc y) (rec-loc (head-word c′)) ≡ just (readReg (LocState.regs (floc x)) Output)
    h-other : ∀ q → (∀ c′ → c′ < c → ¬ q ≡ rec-loc (head-word c′)) → LocState.heapMem (floc y) q ≡ LocState.heapMem (floc x) q

heads-run : ∀ (C : Classes) prog (x : FlatState) c n → AllocState.next-heap-ref (falloc x) ≡ suc n
          → Registers.out-ok (LocState.regs (floc x)) ≡ true → LocState.halted (floc x) ≡ false
          → (∀ j i → fetch (heads C c) j ≡ just i → fetch prog (j + fpc x) ≡ just i)
          → Σ FlatState λ y → FlatSteps prog c x y × HeadsOut x y c
heads-run C prog x zero n nx oo hx fe = x , [] , record
  { h-pc = refl ; h-regs = refl ; h-stack = refl ; h-flags = refl , refl , refl , refl ; h-alloc = refl ; h-dead = refl ; h-rest = refl , refl , refl
  ; h-head = λ c′ () ; h-other = λ q _ → refl }
heads-run C prog x (suc c) n nx oo hx fe = go (heads-run C prog x₁ c n nx oo hx (λ j i e → trans (cong (fetch prog) (Data.Nat.Properties.+-suc j (fpc x))) (fe (suc j) i e)))
  where
    import Data.Nat.Properties
    v = readReg (LocState.regs (floc x)) Output
    x₁ = record x { floc = writeLocToHeap (floc x) (rec-loc (head-word c)) v ; fpc = suc (fpc x) }
    st₁ = run-store-rec-live prog x (head-word c) n nx oo hx (fe 0 (store-rec (head-word c)) refl)
    go : (Σ FlatState λ y → FlatSteps prog c x₁ y × HeadsOut x₁ y c) → Σ FlatState λ y → FlatSteps prog (suc c) x y × HeadsOut x y (suc c)
    go (y , st , H) = y , FlatSteps-++ st₁ st , record
      { h-pc = trans (HeadsOut.h-pc H) (Data.Nat.Properties.+-suc c (fpc x))
      ; h-regs = HeadsOut.h-regs H ; h-stack = HeadsOut.h-stack H
      ; h-flags = HeadsOut.h-flags H ; h-alloc = HeadsOut.h-alloc H ; h-dead = HeadsOut.h-dead H ; h-rest = HeadsOut.h-rest H
      ; h-head = hd
      ; h-other = λ q ne → trans (HeadsOut.h-other H q (λ c′ lt → ne c′ (Data.Nat.Properties.m<n⇒m<1+n lt)))
                                 (hw-other′ (LocState.heapMem (floc x)) (rec-loc (head-word c)) q v (λ e → ne c (Data.Nat.Properties.n<1+n c) (sym e))) }
      where
        hd : ∀ c′ → c′ < suc c → LocState.heapMem (floc y) (rec-loc (head-word c′)) ≡ just v
        hd c′ lt = by (Data.Nat.Properties.m≤n⇒m<n∨m≡n (Data.Nat.Properties.≤-pred lt))
          where
            by : c′ < c Data.Sum.⊎ c′ ≡ c → LocState.heapMem (floc y) (rec-loc (head-word c′)) ≡ just v
            by (Data.Sum.inj₁ lt′) = HeadsOut.h-head H c′ lt′
            by (Data.Sum.inj₂ refl) = trans (HeadsOut.h-other H (rec-loc (head-word c)) (λ c′ lt′ e → Data.Nat.Properties.<-irrefl (sym (suc-inj (suc-inj (suc-inj (cong HeapLocation.heap-offset e))))) lt′))
                                            (hw-same′ (LocState.heapMem (floc x)) (rec-loc (head-word c)) v)
              where
                suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
                suc-inj refl = refl

-- (D833 option a) either allocation, the class's bump or the pushed one: one flat step, the same update
module _ (prog : AbstractTrace) where
  run-allocB : ∀ x t d n → regIn FS d ≡ true → LocState.halted (floc x) ≡ false → fetch prog (fpc x) ≡ just (allocI t d n)
             → FlatSteps prog 1 x (record x { floc = record (floc x) { regs = writeReg (dropScratch d (LocState.regs (floc x))) d (blk (AllocState.next-heap-ref (falloc x))) }
                                            ; falloc = record (falloc x) { next-heap-ref = suc (AllocState.next-heap-ref (falloc x))
                                                                         ; block-size = size-with n (AllocState.next-heap-ref (falloc x)) (AllocState.block-size (falloc x)) }
                                            ; fpc = suc (fpc x) })
  run-allocB x false d n rd h f = run-alloc prog x d n rd h f
  run-allocB x true  d n rd h f = one prog h f (cong (λ b → FlatMachine.straight-at {FS} b (instr-list (l-bumpt d n)) x) rd)
