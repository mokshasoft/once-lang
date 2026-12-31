-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FlatPtrBounds   (Plan 0.54 rung D, item 5)
--
-- EVERY DYNAMIC POINTER IN THE STATE ADDRESSES A CELL OF ITS BLOCK
-- (`heap-offset hl < block-size (ref-id (heap-ref hl))`).
--
-- The correspondence needs a pointer's pointee to be mapped (the tag branch
-- on a node pointer, `FlatCorr.dom-sized`). A store at an offset checks its
-- own cell (D385), and a load at one reads a written, so mapped, cell.
--
-- plan 0.123 B.4 α (D385): it was the PAIR form (the cell AND the next one),
-- true while every pointer was a 2-cell block's start. A flat value's
-- component is addressed INSIDE its container (`addr-at`), possibly at the
-- block's last word, so the invariant is the cell alone; `addr-at` keeps it by
-- faulting past its block, and `instr-alloc-heap` by `n ≥ 1`.
--
-- WHY IT IS AN INVARIANT: `block-size` is written ONLY by `instr-alloc-heap`
-- (`size-with` — the fresh ref gets `n`, older refs keep their sizes), and the
-- freshness half of `FlatStoreWF` says no live value references the fresh ref
-- (every pointer's ref-id is BELOW the frontier, and the fresh block IS the
-- frontier's) — so an allocation cannot shrink the block under any pointer
-- the state holds. That is why the preservation lemma takes `StoreWF` as a
-- hypothesis; ConcFlatSim carries both invariants through one `Reachable`
-- induction.
--
-- The per-instruction premise `1 ≤ n` at an alloc site is the EMITTER's
-- discipline (`Once.CCC.Codegen.AllocMin` — every emitted `instr-alloc-heap`
-- has a block of one word at least). (`lea-indexed`, the one instruction
-- that could fabricate an interior pointer, was retired by plan 0.135.)
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.CCC.Machine.FlatPtrBounds (FS : FrameSemantics) where

open import Once.CCC.Label using (LabelId)

open import Data.Nat using (ℕ; suc; _<_; _≤_; _≟_)
open import Data.Nat.Properties using (<⇒≢; <ᵇ⇒<)
open import Data.Bool.Base using (Bool; true; false; T; not)
open import Data.Bool using () renaming (_∨_ to _∨_)
open import Data.Empty using (⊥-elim)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List; _++_)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst; trans)

open import Once.Memory.HeapAddress
  using (HeapLocation; heap-loc; mkHeapRef; offsetHL; _≟HL_; module HeapRef; module HeapLocation)
open HeapLocation using (heap-offset; heap-ref)
open HeapRef using (ref-id)
open import Once.SigOp.Info using (SigOpInfo; effect; EffectShape; Pure; Emits; Halts; Answers; semM)
open import Once.Res using (Res; stopped; returns)
open import Once.Type using (FitsInReg; fits-in-reg?; fits-int; fits-float)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.DropScratch
open AllocState using (block-size; next-heap-ref; current-frame)
open LocState using (regs; heapMem; stackMem; ev-log)
open import Once.CCC.Machine.Locations using (AtDynamic; AtStack; Slot; ValueLocation)
open FrameSemantics FS using (Frame; _≟F_)
open MemOps {FS}
open ExecFinal {FS}
open AbstractExec {FS}
open import Once.CCC.Machine.FrameFree using (EmittableI; ImageI)
open import Once.CCC.Machine.AllocMin using (AllocMinI)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
import Once.CCC.Machine.PushPop
private module PP = Once.CCC.Machine.PushPop {FS}
open FlatState using (falloc; floc; fret; fclosure)
-- the shared bricks: the register read-after-write enumeration and the
-- `writeLoc` fold-back
open import Once.CCC.Machine.FlatStoreWF FS
  using (StoreWF; sv-below; svm-below; module StoreWF; drop-read)
open StoreWF using (wf-heap; wf-stack; wf-regs)

-- Reading back a register after a write: either you get the written value, or
-- the write missed you (`SMCore.writeReg-read`).
readReg-write : ∀ (rf : Registers FS) (x r : AbstractReg) (v : StoredValue FS)
              → (readReg (writeReg rf x v) r ≡ v) ⊎ (readReg (writeReg rf x v) r ≡ readReg rf r)
readReg-write rf x r v = writeReg-read rf x r v

-- `writeLoc`'s `AtDynamic` clauses are ENUMERATED on the value (the store
-- guard); fold them back into the one heap write they all are now.
writeLoc-dyn : ∀ (ls : LocState FS) (hl : HeapLocation) (v : StoredValue FS)
             → writeLoc ls (AtDynamic hl) v ≡ writeLocToHeap ls hl v
writeLoc-dyn ls hl (SV-Ptr (AtStack f k))   = refl
writeLoc-dyn ls hl (SV-Ptr (AtDynamic hl')) = refl
writeLoc-dyn ls hl (SV-Tag t)               = refl
writeLoc-dyn ls hl (SV-Lit p x)             = refl
writeLoc-dyn ls hl (SV-Code c)              = refl

------------------------------------------------------------------------
-- The per-value predicate, over the block-size map alone (it reads NOTHING
-- from the LocState: there is no anchor to transport).
-- Trivial on every non-heap-pointer shape (enumerated, so a new
-- StoredValue constructor must be classified here).
------------------------------------------------------------------------
PtrB : (ℕ → ℕ) → StoredValue FS → Set
PtrB bs (SV-Ptr (AtDynamic hl)) = heap-offset hl < bs (ref-id (heap-ref hl))
PtrB bs (SV-Ptr (AtStack _ _))  = ⊤
PtrB bs (SV-Tag _)              = ⊤
PtrB bs (SV-Lit _ _)            = ⊤
PtrB bs (SV-Code _)             = ⊤

PtrB? : (ℕ → ℕ) → Maybe (StoredValue FS) → Set
PtrB? bs (just v) = PtrB bs v
PtrB? bs nothing  = ⊤

------------------------------------------------------------------------
-- The state invariant: registers, heap cells and stack cells alike (a load
-- moves memory into a register). Stated over the LocState with the block-size
-- map explicit; `PtrBoundsWF` is its FlatState instance.
------------------------------------------------------------------------
record PBInv (bs : ℕ → ℕ) (ls : LocState FS) : Set where
  constructor mkPtrBounds
  field
    pb-regs  : ∀ (r : AbstractReg) → PtrB bs (readReg (regs ls) r)
    pb-heap  : ∀ (hl : HeapLocation) → PtrB? bs (heapMem ls hl)
    pb-stack : ∀ (f : Frame) (k : Slot) → PtrB? bs (stackMem ls f k)
open PBInv

PtrBoundsWF : FlatState → Set
PtrBoundsWF fs = PBInv (block-size (falloc fs)) (floc fs)

------------------------------------------------------------------------
-- THE USE-SITE FORM: a register that holds a dynamic pointer addresses a cell
-- of its block.
------------------------------------------------------------------------
ptr-bounds-cell : ∀ (fs : FlatState) (r : AbstractReg) (hl : HeapLocation)
                → PtrBoundsWF fs
                → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
                → heap-offset hl < block-size (falloc fs) (ref-id (heap-ref hl))
ptr-bounds-cell fs r hl wf eq = subst (PtrB _) eq (pb-regs wf r)

-- D385: what `in-block?` accepts is a cell of its block
in-block-ptrb : ∀ (bs : ℕ → ℕ) (loc : ValueLocation FS) → in-block? bs loc ≡ true → PtrB bs (SV-Ptr loc)
in-block-ptrb bs (AtStack _ _)  _ = tt
in-block-ptrb bs (AtDynamic hl) e = <ᵇ⇒< (heap-offset hl) (bs (ref-id (heap-ref hl))) (subst T (sym e) tt)

------------------------------------------------------------------------
-- THE EXTENSION LEMMAS for `instr-alloc-heap`. `size-with n st bs` gives the
-- fresh ref `n` and keeps every other size; `sv-below st` (FlatStoreWF's
-- freshness) is what puts every live pointer's ref STRICTLY below `st`.
------------------------------------------------------------------------
size-with-new : ∀ (n st : ℕ) (bs : ℕ → ℕ) → size-with n st bs st ≡ n
size-with-new n st bs with st ≟ st
... | yes _  = refl
... | no ¬p  = ⊥-elim (¬p refl)

size-with-old : ∀ (n st : ℕ) (bs : ℕ → ℕ) (r : ℕ) → ¬ (r ≡ st)
              → size-with n st bs r ≡ bs r
size-with-old n st bs r ne with r ≟ st
... | yes p = ⊥-elim (ne p)
... | no _  = refl

ptrb-ext : ∀ (n st : ℕ) (bs : ℕ → ℕ) (v : StoredValue FS)
         → sv-below st v → PtrB bs v → PtrB (size-with n st bs) v
ptrb-ext n st bs (SV-Ptr (AtDynamic hl)) fr b =
  subst (heap-offset hl <_)
        (sym (size-with-old n st bs (ref-id (heap-ref hl)) (<⇒≢ fr))) b
ptrb-ext n st bs (SV-Ptr (AtStack _ _)) _ _ = tt
ptrb-ext n st bs (SV-Tag _)             _ _ = tt
ptrb-ext n st bs (SV-Lit _ _)           _ _ = tt
ptrb-ext n st bs (SV-Code _)            _ _ = tt

pbm-ext : ∀ (n st : ℕ) (bs : ℕ → ℕ) (mv : Maybe (StoredValue FS))
        → svm-below st mv → PtrB? bs mv → PtrB? (size-with n st bs) mv
pbm-ext n st bs (just v) fr b = ptrb-ext n st bs v fr b
pbm-ext n st bs nothing  _ _  = tt

------------------------------------------------------------------------
-- BRICKS. `PtrB` reads nothing from the LocState, so — unlike `SPInv` — no
-- anchor transports: each brick is the read-back case split alone.
------------------------------------------------------------------------
pb-halt : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (b : Bool)
        → PBInv bs ls → PBInv bs (record ls { halted = b })
pb-halt bs ls b wf = record
  { pb-regs = pb-regs wf ; pb-heap = pb-heap wf ; pb-stack = pb-stack wf }

-- D367: …and so does faulting.
pb-fault : ∀ (bs : ℕ → ℕ) (ls : LocState FS)
         → PBInv bs ls → PBInv bs (record ls { halted = true ; faulted = true })
pb-fault bs ls wf = record
  { pb-regs = pb-regs wf ; pb-heap = pb-heap wf ; pb-stack = pb-stack wf }

pb-write-reg : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (x : AbstractReg) (v : StoredValue FS)
             → PtrB bs v → PBInv bs ls
             → PBInv bs (record ls { regs = writeReg (regs ls) x v })
pb-write-reg bs ls x v ok wf = record
  { pb-regs  = λ r → go r (readReg-write (regs ls) x r v)
  ; pb-heap  = pb-heap wf
  ; pb-stack = pb-stack wf }
  where
    go : ∀ (r : AbstractReg)
       → (readReg (writeReg (regs ls) x v) r ≡ v)
       ⊎ (readReg (writeReg (regs ls) x v) r ≡ readReg (regs ls) r)
       → PtrB bs (readReg (writeReg (regs ls) x v) r)
    go r (inj₁ eq) rewrite eq = ok
    go r (inj₂ eq) rewrite eq = pb-regs wf r

pb-write-reg-halt : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (x : AbstractReg)
                      (v : StoredValue FS) (b fl : Bool) (es : List SigOpEvent)
                  → PtrB bs v → PBInv bs ls
                  → PBInv bs (record ls { regs = writeReg (regs ls) x v ; halted = b ; faulted = fl ; ev-log = es })
-- The invariant reads no flag and no log, so its fields carry over as they are.
pb-write-reg-halt bs ls x v b fl es ok wf =
  let w = pb-write-reg bs ls x v ok wf in
  record { pb-regs = pb-regs w ; pb-heap = pb-heap w ; pb-stack = pb-stack w }

pb-wsm-aux : ∀ {bs : ℕ → ℕ} {f f' : Frame} {k k' : Slot}
             (df : Dec (f ≡ f')) (dk : Dec (k ≡ k'))
             (old : Maybe (StoredValue FS)) (v : StoredValue FS)
           → PtrB? bs old → PtrB bs v
           → PtrB? bs (writeStackMem-aux df dk old v)
pb-wsm-aux (no _)  _       old v po pv = po
pb-wsm-aux (yes _) (yes _) old v po pv = pv
pb-wsm-aux (yes _) (no _)  old v po pv = po

pb-whm-aux : ∀ {bs : ℕ → ℕ} {hl hl' : HeapLocation}
             (d : Dec (hl ≡ hl'))
             (old : Maybe (StoredValue FS)) (v : StoredValue FS)
           → PtrB? bs old → PtrB bs v
           → PtrB? bs (writeHeapMem-aux d old v)
pb-whm-aux (yes _) old v po pv = pv
pb-whm-aux (no _)  old v po pv = po

pb-write-stack : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (f : Frame) (k : Slot) (v : StoredValue FS)
               → PtrB bs v → PBInv bs ls
               → PBInv bs (writeLocToStack ls f k v)
pb-write-stack bs ls f k v ok wf = record
  { pb-regs  = pb-regs wf
  ; pb-heap  = pb-heap wf
  ; pb-stack = λ f' k' → pb-wsm-aux (f ≟F f') (k ≟ k') (stackMem ls f' k') v
                                    (pb-stack wf f' k') ok }

pb-write-heap : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (hl : HeapLocation) (v : StoredValue FS)
              → PtrB bs v → PBInv bs ls
              → PBInv bs (writeLocToHeap ls hl v)
pb-write-heap bs ls hl v ok wf = record
  { pb-regs  = pb-regs wf
  ; pb-heap  = λ hl' → pb-whm-aux (hl ≟HL hl') (heapMem ls hl') v
                                  (pb-heap wf hl') ok
  ; pb-stack = pb-stack wf }

pb-write-mem : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (loc : ValueLocation FS) (v : StoredValue FS)
             → PtrB bs v → PBInv bs ls
             → PBInv bs (writeLoc ls loc v)
pb-write-mem bs ls (AtStack f k)  v ok wf = pb-write-stack bs ls f k v ok wf
pb-write-mem bs ls (AtDynamic hl) v ok wf =
  subst (PBInv bs) (sym (writeLoc-dyn ls hl v)) (pb-write-heap bs ls hl v ok wf)

pb-read-loc : ∀ (bs : ℕ → ℕ) (ls : LocState FS) → PBInv bs ls
            → ∀ (loc : ValueLocation FS) → PtrB? bs (readLoc ls loc)
pb-read-loc bs ls wf (AtStack f k)  = pb-stack wf f k
pb-read-loc bs ls wf (AtDynamic hl) = pb-heap wf hl

------------------------------------------------------------------------
-- The aux-style helpers `exec-abstract` routes through.
------------------------------------------------------------------------
pb-load-value : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (dst : AbstractReg)
                  (mv : Maybe (StoredValue FS))
              → PtrB? bs mv → PBInv bs ls
              → PBInv bs (exec-load-with-value dst mv ls)
pb-load-value bs ls dst (just v) ok wf = pb-write-reg bs ls dst v ok wf
pb-load-value bs ls dst nothing  ok wf = pb-fault bs ls wf

pb-load-resolved : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (dst : AbstractReg)
                     (ml : Maybe (ValueLocation FS))
                 → PBInv bs ls
                 → PBInv bs (exec-load-via-resolved dst ml ls)
pb-load-resolved bs ls dst nothing    wf = pb-fault bs ls wf
pb-load-resolved bs ls dst (just loc) wf =
  pb-load-value bs ls dst (readLoc ls loc) (pb-read-loc bs ls wf loc) wf

pb-store-resolved : ∀ (bs : ℕ → ℕ) (ls : LocState FS)
                      (ml : Maybe (ValueLocation FS)) (v : StoredValue FS)
                  → PtrB bs v → PBInv bs ls
                  → PBInv bs (exec-store-via-resolved ml v ls)
pb-store-resolved bs ls nothing    v ok wf = pb-fault bs ls wf
pb-store-resolved bs ls (just loc) v ok wf = pb-write-mem bs ls loc v ok wf

-- D769: a role move carries the bit; its values are a write's (`mv-reg-read`)
pb-mv : ∀ (bs : ℕ → ℕ) (ls : LocState FS) r′ r → PBInv bs ls → PBInv bs (record ls { regs = mv-reg (regs ls) r′ r })
pb-mv bs ls r′ r wf =
  let w = pb-write-reg bs ls r (readReg (regs ls) r′) (pb-regs wf r′) wf in
  record { pb-regs = λ x → subst (PtrB bs) (sym (mv-reg-read (regs ls) r′ r x)) (pb-regs w x)
         ; pb-heap = pb-heap wf ; pb-stack = pb-stack wf }

-- D769: the record's words: a cleared bit, a forgotten word
pb-rec-load : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (dst : AbstractReg) k (ml : Maybe (ValueLocation FS))
            → PBInv bs ls → PBInv bs (rec-load dst k ml ls)
pb-rec-load bs ls dst k nothing    wf = pb-fault bs ls wf
pb-rec-load bs ls dst k (just loc) wf = go (readLoc ls loc) (LocState.rdead ls k) (pb-read-loc bs ls wf loc)
  where
    go : ∀ mv d → PtrB? bs mv → PBInv bs (rec-load-value dst mv d ls)
    go (just v) d     ok = pb-write-reg bs ls dst v ok wf
    go nothing  false _  = pb-fault bs ls wf
    go nothing  true  _  = record { pb-regs = λ y → subst (PtrB bs) (sym (drop-read (regs ls) dst y)) (pb-regs wf y)
                                  ; pb-heap = pb-heap wf ; pb-stack = pb-stack wf }

pb-rec-store : ∀ (bs : ℕ → ℕ) (ls : LocState FS) k (ml : Maybe (ValueLocation FS)) (b : Bool) (v : StoredValue FS)
             → PtrB bs v → PBInv bs ls → PBInv bs (rec-store k ml b v ls)
pb-rec-store bs ls k ml true  v ok wf = pb-store-resolved bs ls ml v ok wf
pb-rec-store bs ls k (just (AtDynamic hl)) false v ok wf =
  record { pb-regs = pb-regs wf ; pb-stack = pb-stack wf ; pb-heap = λ q → fh q (hl ≟HL q) }
  where
    fh : ∀ q (d : Dec (hl ≡ q)) → PtrB? bs (forgetHeapMem-aux d (heapMem ls q))
    fh q (yes _) = tt
    fh q (no _)  = pb-heap wf q
pb-rec-store bs ls k (just (AtStack _ _)) false v ok wf = pb-fault bs ls wf
pb-rec-store bs ls k nothing              false v ok wf = pb-fault bs ls wf

-- plan 0.123 B.4 α: the offset forms move a stored value like the others
pb-load-at-resolved : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (k : ℕ) (dst : AbstractReg)
                        (ml : Maybe (ValueLocation FS))
                    → PBInv bs ls
                    → PBInv bs (exec-load-at-resolved k dst ml ls)
pb-load-at-resolved bs ls k dst nothing    wf = pb-fault bs ls wf
pb-load-at-resolved bs ls k dst (just loc) wf =
  pb-load-value bs ls dst (readLoc ls (offsetLoc loc k))
                (pb-read-loc bs ls wf (offsetLoc loc k)) wf

pb-store-in-block : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (ok : Bool)
                      (loc : ValueLocation FS) (v : StoredValue FS)
                  → PtrB bs v → PBInv bs ls
                  → PBInv bs (exec-store-in-block ok loc v ls)
pb-store-in-block bs ls true  loc v ok wf = pb-write-mem bs ls loc v ok wf
pb-store-in-block bs ls false loc v ok wf = pb-fault bs ls wf

pb-store-at-resolved : ∀ (bs bs′ : ℕ → ℕ) (ls : LocState FS) (k : ℕ)
                         (ml : Maybe (ValueLocation FS)) (v : StoredValue FS)
                     → PtrB bs v → PBInv bs ls
                     → PBInv bs (exec-store-at-resolved bs′ k ml v ls)
pb-store-at-resolved bs bs′ ls k nothing    v ok wf = pb-fault bs ls wf
pb-store-at-resolved bs bs′ ls k (just loc) v ok wf =
  pb-store-in-block bs ls (in-block? bs′ (offsetLoc loc k)) (offsetLoc loc k) v ok wf

-- D813: `l-link` stores a heap word (the record's head), bounded as every word the state holds
pb-link : ∀ (bs bs′ : ℕ → ℕ) (ls : LocState FS) r h (ml : Maybe (ValueLocation FS))
        → PBInv bs ls → PBInv bs (linkRec r h ml ls bs′)
pb-link bs bs′ ls r h nothing    wf = pb-fault bs ls wf
pb-link bs bs′ ls r h (just loc) wf = go (readLoc ls loc) (pb-read-loc bs ls wf loc)
  where
    go : ∀ mv → PtrB? bs mv → PBInv bs (linkVal r mv ls bs′)
    go (just v) ok = guard-keeps (PBInv bs) (reg-rd ls r) ls _ (pb-fault bs ls wf)
                       (pb-store-at-resolved bs bs′ ls free-link (heap-gate (sv-as-loc (readReg (regs ls) r))) v ok wf)
    go nothing  _  = pb-fault bs ls wf

-- (the hand-gap sweep S3) `l-next` stores a heap word too (the block's link), at the record's word
pb-next : ∀ (bs : ℕ → ℕ) (ls : LocState FS) r (g : Maybe (ValueLocation FS)) → PBInv bs ls → PBInv bs (nextRec r g ls)
pb-next bs ls r g wf = guard-keeps (PBInv bs) (reg-rd ls r) ls _ (pb-fault bs ls wf) (at (heap-gate (sv-as-loc (readReg (regs ls) r))))
  where
    val : ∀ mv → PtrB? bs mv → PBInv bs (nextVal g mv ls)
    val (just v) ok = pb-store-resolved bs ls g v ok wf
    val nothing  _  = pb-fault bs ls wf
    at : ∀ ml → PBInv bs (nextAt g ml ls)
    at (just loc) = val (readLoc ls (offsetLoc loc free-link)) (pb-read-loc bs ls wf (offsetLoc loc free-link))
    at nothing    = pb-fault bs ls wf

-- D385: an address at an offset is a cell of its block, or a fault
pb-addr-in-block : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (dst : AbstractReg) (ok : Bool) (loc : ValueLocation FS)
                 → ok ≡ in-block? bs loc → PBInv bs ls
                 → PBInv bs (exec-addr-in-block dst ok loc ls)
pb-addr-in-block bs ls dst true  loc e wf = pb-write-reg bs ls dst (SV-Ptr loc) (in-block-ptrb bs loc (sym e)) wf
pb-addr-in-block bs ls dst false loc e wf = pb-fault bs ls wf

pb-addr-at-resolved : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (dst : AbstractReg) (k : ℕ) (ml : Maybe (ValueLocation FS))
                    → PBInv bs ls
                    → PBInv bs (exec-addr-at-resolved dst bs k ml ls)
pb-addr-at-resolved bs ls dst k nothing    wf = pb-fault bs ls wf
pb-addr-at-resolved bs ls dst k (just loc) wf =
  pb-addr-in-block bs ls dst (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) refl wf

pb-from-slot : ∀ (ls : LocState FS) (alloc : AllocState {FS}) (mv : Maybe (StoredValue FS))
             → PtrB? (block-size alloc) mv
             → PBInv (block-size alloc) ls
             → PBInv (block-size (proj₂ (exec-load-from-slot-with-value mv ls alloc)))
                     (proj₁ (exec-load-from-slot-with-value mv ls alloc))
pb-from-slot ls alloc (just v) ok wf = pb-write-reg (block-size alloc) ls Output v ok wf
pb-from-slot ls alloc nothing  ok wf = pb-fault (block-size alloc) ls wf

pb-restore : ∀ (ls : LocState FS) (alloc : AllocState {FS}) (mv : Maybe (StoredValue FS))
           → PtrB? (block-size alloc) mv
           → PBInv (block-size alloc) ls
           → PBInv (block-size (proj₂ (exec-restore-input-with-value mv ls alloc)))
                   (proj₁ (exec-restore-input-with-value mv ls alloc))
pb-restore ls alloc (just v) ok wf = pb-write-reg (block-size alloc) ls Input1 v ok wf
pb-restore ls alloc nothing  ok wf = pb-fault (block-size alloc) ls wf

-- `sv-nz` produces a TAG on every input shape (plan 0.108).
pb-nz : ∀ (bs : ℕ → ℕ) (v : StoredValue FS) → PtrB bs (sv-nz v)
pb-nz bs (SV-Tag m)            = tt
pb-nz bs (SV-Ptr l)            = tt
pb-nz bs (SV-Lit fits-int x)   = tt
pb-nz bs (SV-Lit fits-float x) = tt
pb-nz bs (SV-Code c)           = tt

-- `sv-z` too (a tag flipped)
pb-z : ∀ (bs : ℕ → ℕ) (v : StoredValue FS) → PtrB bs (sv-z v)
pb-z bs (SV-Tag m)            = tt
pb-z bs (SV-Ptr l)            = tt
pb-z bs (SV-Lit fits-int x)   = tt
pb-z bs (SV-Lit fits-float x) = tt
pb-z bs (SV-Code c)           = tt

-- D626: a register SigOp's answer is a literal, whatever it read
pb-rres : ∀ (bs : ℕ → ℕ) {B} (fitB : FitsInReg B) (r : Res ⟦ B ⟧) → PtrB bs (rSigopRes {FS} fitB r)
pb-rres bs fitB (returns v) = tt
pb-rres bs fitB stopped     = tt

pb-rsig : ∀ (bs : ℕ → ℕ) {A B} (si : SigOpInfo A B) e mf (ma : Maybe (⟦ A ⟧ × List (StoredValue FS)))
        → PtrB bs (rSigopVal si e mf ma)
pb-rsig bs si Pure      (just fitB) (just (a , _)) = pb-rres bs fitB (semM (fs-ffi FS) si (fs-numerics FS) a)
pb-rsig bs si Pure      (just fitB) nothing        = tt
pb-rsig bs si Pure      nothing     ma             = tt
pb-rsig bs si (Emits _) mf          ma             = tt
pb-rsig bs si (Halts _) mf          ma             = tt
pb-rsig bs si Answers   mf          ma             = tt

pb-reg-op : ∀ (bs : ℕ → ℕ) (ls : LocState FS) (op : RegOp)
          → PBInv bs ls → PBInv bs (exec-reg-op op ls)
-- plan 0.108: `out-nz` writes a tag to Output.
pb-reg-op bs ls out-nz             wf =
  pb-write-reg bs ls Output (sv-nz (readReg (regs ls) Output))
               (pb-nz bs (readReg (regs ls) Output)) wf
-- the ghost drop: no word changes
pb-reg-op bs ls (r-dead d) wf = mkPtrBounds (λ r → subst (PtrB bs) (sym (Once.CCC.Machine.DropScratch.drop-read d (regs ls) r)) (pb-regs wf r)) (pb-heap wf) (pb-stack wf)
-- `out-z` writes a tag to Output
pb-reg-op bs ls out-z wf =
  pb-write-reg bs ls Output (sv-z (readReg (regs ls) Output)) (pb-z bs (readReg (regs ls) Output)) wf
-- `r-bit` writes a tag to its register
pb-reg-op bs ls (r-bit d) wf =
  pb-write-reg bs ls d (sv-nz (readReg (regs ls) d)) (pb-nz bs (readReg (regs ls) d)) wf
-- (decision b) after the kill, which touches the bits alone
pb-reg-op bs ls (r-sigop {B = B} si as d) wf =
  pb-write-reg bs (record ls { regs = rkill (FrameSemantics.fs-rkill FS si (ropndLits as)) (regs ls) }) d _
    (pb-rsig bs si (effect si) (fits-in-reg? B) (decodeM (SigOpInfo.baseA si) (opndWords ls as)))
    (mkPtrBounds (λ r → subst (PtrB bs) (sym (rkill-read (FrameSemantics.fs-rkill FS si (ropndLits as)) (regs ls) r)) (pb-regs wf r)) (pb-heap wf) (pb-stack wf))

------------------------------------------------------------------------
-- THE SIGOP OUTPUT: `Emits`/`Halts` produce `unit-storedvalue`; a `Pure`
-- SigOp's register-fittable output is a literal; the non-fittable case gets
-- the companion axiom below — the same trusted base as
-- `structured-pure-sigop-output` itself (D061), and the same shape as
-- `FlatStoreWF.structured-pure-sigop-below` / `FlatStackPtr`'s `-no-stack`.
------------------------------------------------------------------------
-- (D451: a structured answer is in memory; `Output` keeps its address, which
-- the invariant covers, so the companion axiom is gone.)

-- plan 0.98: `res-sv` dispatches on the `Res`, so a Pure SigOp's output is
-- not a literal on the nose any more and `PtrB bs …` cannot reduce. Split the
-- result: neither `SV-Lit` nor `unit-storedvalue` is a heap pointer.
res-sv-pb : ∀ (bs : ℕ → ℕ) {B} (fitB : FitsInReg B) (r : Res ⟦ B ⟧)
          → PtrB bs (res-sv fitB r)
res-sv-pb bs fitB (returns v) = tt
res-sv-pb bs fitB stopped     = tt

sigop-output-pb : ∀ (bs : ℕ → ℕ) {A B} (si : SigOpInfo A B) (ls : LocState FS) → PBInv bs ls
                → PtrB bs (exec-sigop-output si ls)
sigop-output-pb bs {A} {B} si ls wf = go (effect si)
  where
    pov : ∀ (fitB : FitsInReg B) (ma : Maybe ⟦ A ⟧)
        → PtrB bs (pure-sigop-out-val si fitB ma)
    pov fitB (just a) = res-sv-pb bs fitB (semM (fs-ffi FS) si (fs-numerics FS) a)
    pov fitB nothing  = tt
    aux : ∀ (mf : Maybe (FitsInReg B)) (ml : Maybe (ValueLocation FS))
        → PtrB bs (pure-sigop-out-aux si ls mf ml)
    aux (just fitB) (just in-loc) = pov fitB (readTyped A in-loc ls)
    aux (just fitB) nothing       = pov fitB (readReg-typed A (readReg (regs ls) Input1))
    aux nothing     _             = pb-regs wf Output
    go : ∀ (e : EffectShape B) → PtrB bs (exec-sigop-output-of e si ls)
    go Pure      = aux (fits-in-reg? B) (sv-as-loc (readReg (regs ls) Input1))
    go (Emits _) = tt
    go (Halts _) = tt
    go Answers   = cv (fits-in-reg? B)
      where
        cv : ∀ (mf : Maybe (FitsInReg B)) → PtrB bs (call-sigop-val si ls mf)
        cv (just f) = ans (call-sigop-dec si)
          where ans : ∀ d → PtrB bs (call-sigop-ans si ls f d)
                ans (yes p) = at (decode-at (SigOpInfo.baseA si) (readReg (regs ls) Input1) ls)
                  where at : ∀ ma → PtrB bs (call-sigop-ans-at si ls f p ma)
                        at (just _) = tt
                        at nothing  = tt
                ans (no _)  = tt
        cv nothing  = pb-regs wf Output

-- D451: a structured answer's words, written in place, are no pointers
pb-plain : ∀ (bs : ℕ → ℕ) {w} → PlainWord w → PtrB bs w
pb-plain bs pw-lit = tt
pb-plain bs pw-tag = tt

pb-sigop-store : ∀ (bs : ℕ → ℕ) {A B} (si : SigOpInfo A B) (ls : LocState FS) → PBInv bs ls → PBInv bs (sigop-store si ls)
pb-sigop-store bs si ls wf = sigop-store-keeps (PBInv bs) (λ s loc w pw p → pb-write-mem bs s loc w (pb-plain bs pw) p) si ls wf

-- the SigOp step: the stored state's memory, the old state's registers
-- (D769: the SigOp's register update, `sigop-regs`, changes validity bits only)
pb-write-reg-halt-on : ∀ (bs : ℕ → ℕ) (ls : LocState FS) {A B} (si : SigOpInfo A B) (x : AbstractReg)
                         (v : StoredValue FS) (b fl : Bool) (es : List SigOpEvent)
                     → PtrB bs v → PBInv bs ls → ∀ {ls₀} → PBInv bs ls₀
                     → PBInv bs (record ls { regs = sigop-regs si (Registers.out-ok (regs ls)) (writeReg (regs ls) x v) ; stackMem = stackMem ls₀ ; heapMem = heapMem ls₀ ; halted = b ; faulted = fl ; ev-log = es })
pb-write-reg-halt-on bs ls si x v b fl es ok wf wf₀ =
  let w = pb-write-reg bs ls x v ok wf in
  record { pb-regs = λ r → subst (PtrB bs) (sym (sigop-regs-read si (Registers.out-ok (regs ls)) (writeReg (regs ls) x v) r)) (pb-regs w r)
         ; pb-heap = pb-heap wf₀ ; pb-stack = pb-stack wf₀ }

-- D527: a load or a store keeps the bounds, by its operand and whichever
-- registers it uses (a stack pointer is unconstrained by this invariant)
pb-src : ∀ (src : Src) (r : AbstractReg) (ls : LocState FS) (alloc : AllocState {FS})
       → PBInv (block-size alloc) ls → PBInv (block-size alloc) (load-src src r ls alloc)
pb-src (s-reg r′) r ls alloc wf = pb-mv _ ls r′ r wf
pb-src (s-word (p-slot k)) r ls alloc wf =
  pb-load-value _ ls r (readLoc ls (AtStack (current-frame alloc) k)) (pb-read-loc _ ls wf (AtStack (current-frame alloc) k)) wf
pb-src (s-word (p-at r′ k)) r ls alloc wf =
  pb-load-at-resolved _ ls k r (frame-gate alloc k (sv-as-loc (readReg (regs ls) r′))) wf
pb-src (s-word (p-rec k)) r ls alloc wf = pb-rec-load _ ls r k (rec-gate alloc k) wf
pb-src (s-addr-slot k) r ls alloc wf = pb-write-reg _ ls r (SV-Ptr (AtStack (current-frame alloc) k)) tt wf
pb-src (s-addr-at r′ k) r ls alloc wf = pb-addr-at-resolved _ ls r k (heap-gate (sv-as-loc (readReg (regs ls) r′))) wf
pb-src (s-tag n) r ls alloc wf = pb-write-reg _ ls r (SV-Tag n) tt wf
pb-src (s-const p v) r ls alloc wf = pb-write-reg _ ls r (SV-Lit p (lit-value p v)) tt wf
pb-src (s-code ℓ) r ls alloc wf = pb-write-reg _ ls r (SV-Code ℓ) tt wf

pb-place : ∀ (r : AbstractReg) (pl : Place) (ls : LocState FS) (alloc : AllocState {FS})
         → PBInv (block-size alloc) ls → PBInv (block-size alloc) (store-place r pl ls alloc)
pb-place r (p-slot k) ls alloc wf =
  pb-write-mem _ ls (AtStack (current-frame alloc) k) (readReg (regs ls) r) (pb-regs wf r) wf
pb-place r (p-at r′ k) ls alloc wf =
  pb-store-at-resolved _ _ ls k (frame-gate alloc k (sv-as-loc (readReg (regs ls) r′))) (readReg (regs ls) r) (pb-regs wf r) wf
pb-place r (p-rec k) ls alloc wf =
  pb-rec-store _ ls k (rec-gate alloc k) (reg-ok (regs ls) r) (readReg (regs ls) r) (pb-regs wf r) wf

-- THE PRODUCER: fresh block start, `n ≥ 1` cells (the emitter premise);
-- everything old keeps its size (`StoreWF` freshness + `size-with-old`).
pb-fresh-block : ∀ ar n (ls : LocState FS) (alloc : AllocState {FS}) → 1 ≤ n → StoreWF (next-heap-ref alloc) ls → PBInv (block-size alloc) ls
               → PBInv (block-size (proj₂ (exec-abstract (instr-alloc-heap ar n) ls alloc)))
                       (proj₁ (exec-abstract (instr-alloc-heap ar n) ls alloc))
pb-fresh-block ar n ls alloc am wfS wf = record
  { pb-regs  = λ r → go r (readReg-write (dropScratch ar (regs ls)) ar r fresh)
  ; pb-heap  = λ hl → pbm-ext n st bs (heapMem ls hl) (wf-heap wfS hl) (pb-heap wf hl)
  ; pb-stack = λ f k → pbm-ext n st bs (stackMem ls f k) (wf-stack wfS f k) (pb-stack wf f k) }
  where
    st = next-heap-ref alloc
    bs = block-size alloc
    fresh : StoredValue FS
    fresh = SV-Ptr (AtDynamic (heap-loc (mkHeapRef st) 0))
    fresh-ok : PtrB (size-with n st bs) fresh
    fresh-ok = subst (0 <_) (sym (size-with-new n st bs)) am
    go : ∀ (r : AbstractReg)
       → (readReg (writeReg (dropScratch ar (regs ls)) ar fresh) r ≡ fresh)
       ⊎ (readReg (writeReg (dropScratch ar (regs ls)) ar fresh) r ≡ readReg (dropScratch ar (regs ls)) r)
       → PtrB (size-with n st bs) (readReg (writeReg (dropScratch ar (regs ls)) ar fresh) r)
    go r (inj₁ eq) = subst (PtrB (size-with n st bs)) (sym eq) fresh-ok
    go r (inj₂ eq) = subst (PtrB (size-with n st bs)) (sym (trans eq (Once.CCC.Machine.DropScratch.drop-read ar (regs ls) r)))
                       (ptrb-ext n st bs (readReg (regs ls) r) (wf-regs wfS r) (pb-regs wf r))

------------------------------------------------------------------------
-- THE PER-INSTRUCTION PRESERVATION over the structured semantics. The one
-- clause with content is `instr-alloc-heap`: the fresh pointer is the pair
-- start of an `n ≥ 1` block (the emitter premise), and every OLD value keeps
-- its bound because its ref lies below the frontier (the `StoreWF` premise) —
-- `size-with` only writes the frontier's ref.
------------------------------------------------------------------------
pb-abstract : ∀ (i : AbstractInstr) (ls : LocState FS) (alloc : AllocState {FS})
            → EmittableI i
            → AllocMinI i
            → StoreWF (next-heap-ref alloc) ls
            → PBInv (block-size alloc) ls
            → PBInv (block-size (proj₂ (exec-abstract i ls alloc)))
                    (proj₁ (exec-abstract i ls alloc))
-- the frame ops are unemittable — `⊥` in `FrameFreeI`
-- D470: a free clears its block's cells and keeps every size
pb-abstract (instr-load src r) ls alloc ff am wfS wf =
  guard-keeps (PBInv (block-size alloc)) (load-ok? src r ls) ls (load-src src r ls alloc) (pb-fault (block-size alloc) ls wf) (pb-src src r ls alloc wf)
pb-abstract (instr-store r pl) ls alloc ff am wfS wf =
  guard-keeps (PBInv (block-size alloc)) (store-ok? r pl ls) ls (store-place r pl ls alloc) (pb-fault (block-size alloc) ls wf) (pb-place r pl ls alloc wf)
pb-abstract (instr-free-heap n)     ls alloc ff am wfS wf =
  mkPtrBounds (pb-regs wf)
              (λ hl → freeMem-keeps (PtrB? (block-size alloc)) (readReg (regs ls) Input1) (heapMem ls) hl tt (pb-heap wf hl))
              (pb-stack wf)
-- D633: a chain free is block frees and a fault; each keeps every size (`freed` alone moves)
pb-abstract (instr-free-chain n cf cl)    ls alloc ff am wfS wf =
  chain-ind (λ s al → PBInv (block-size al) s)
    (λ v s al p → mkPtrBounds (pb-regs p) (λ hl → freeMem-keeps (PtrB? (block-size al)) v (heapMem s) hl tt (pb-heap p hl)) (pb-stack p))
    (λ s al p → mkPtrBounds (pb-regs p) (pb-heap p) (pb-stack p))
    n (suc (next-heap-ref alloc)) (readReg (regs ls) cf) (readReg (regs ls) cl) ls alloc wf
pb-abstract (instr-room n)     ls alloc ff am wfS wf = wf
-- the case is unemittable since item 6 (`case` compiles to flat control)
pb-abstract instr-call-closure    ls alloc ff am wfS wf = wf
pb-abstract (instr-sigop si) ls alloc ff am wfS wf =
  pb-write-reg-halt-on _ ls si Output (exec-sigop-output si ls) (exec-sigop-halts si ls ∨ not (sigop-gate alloc si ls)) (exec-sigop-faults si ls ∨ (not (sigop-gate alloc si ls) ∨ LocState.faulted ls)) (ev-log ls ++ sigop-events si ls)
                    (sigop-output-pb _ si ls wf) wf (pb-sigop-store _ si ls wf)
pb-abstract instr-save-closure-reg   ls alloc ff am wfS wf = wf
pb-abstract (instr-alloc-heap ar n) ls alloc ff am wfS wf = pb-fresh-block ar n ls alloc am wfS wf
-- plan 0.159 C3: a list's head taken is null here, a bump is an allocation
pb-abstract (instr-list (l-take d n))  ls alloc ff am wfS wf = pb-write-reg _ ls d (SV-Tag 0) tt wf
pb-abstract (instr-list (l-give r n))  ls alloc ff am wfS wf = wf
pb-abstract (instr-list (l-bump r n))  ls alloc ff am wfS wf = pb-fresh-block r n ls alloc am wfS wf
pb-abstract (instr-list (l-bumpt r n)) ls alloc ff am wfS wf = pb-fresh-block r n ls alloc am wfS wf
pb-abstract (instr-list l-fits)        ls alloc ff am wfS wf = wf
pb-abstract (instr-list (l-room n))    ls alloc ff am wfS wf = wf
pb-abstract (instr-list (l-link r h))  ls alloc ff am wfS wf = pb-link (block-size alloc) (live-size alloc) ls r h (rec-gate alloc h) wf
pb-abstract (instr-list (l-next r h))  ls alloc ff am wfS wf = pb-next (block-size alloc) ls r (rec-gate alloc h) wf
pb-abstract (instr-reg-op op)        ls alloc ff am wfS wf =
  pb-reg-op _ ls op wf
pb-abstract (instr-ctrl c)           ls alloc ff am wfS wf = wf

------------------------------------------------------------------------
-- Lifted to the FLAT machine. The control cases move `fpc`/`halted` only;
-- the straight-line cases are `pb-abstract`; the unemittable instructions and
-- the case are `⊥`-elim / excluded. Enumerated — a catch-all would not reduce
-- `flat-exec-instr`'s own catch-all in the case tree.
------------------------------------------------------------------------
pb-jump : ∀ (mpc : Maybe ℕ) (fs : FlatState)
        → PtrBoundsWF fs → PtrBoundsWF (do-jump mpc fs)
pb-jump (just pc') fs wf = wf
pb-jump nothing    fs wf = pb-halt _ (floc fs) true wf

-- Plan 0.63: a return releases the body's frame and pops the return stack
-- (or halts). `PtrBoundsWF` is indexed by the heap's `block-size`, which a
-- frame move leaves alone (0.61's `leave-frame-block-size`), and no
-- POINTER moves — so this is `wf` or its halt transport, modulo that one
-- transport. Stated (rather than routed through `()`) because it is true
-- independently of the producer question, so step 2c inherits it.
pb-ret : ∀ (b : ℕ) (r : List ℕ) (fs : FlatState)
       → PtrBoundsWF fs → PtrBoundsWF (do-ret b r fs)
pb-ret b r fs wf =
  do-ret-keeps PtrBoundsWF b r fs (pb-fault _ (floc fs) wf)
    (λ _ _ _ _ → subst (λ bs → PBInv bs (floc fs)) (sym (leave-frame-block-size (falloc fs))) wf)

-- Plan 0.54 rung D: a body ENTRY grows the frame — which `grow-frame` does by
-- a record update on the frame fields alone, so `block-size` is unchanged
-- DEFINITIONALLY and no transport is needed (contrast `pb-ret`) — and CLEARS
-- the entered frame, which does move `stackMem`, so the record is REBUILT.
-- The cleared cells are `nothing`, which `PtrB?` accepts outright.
pb-thunk : ∀ (b : ℕ) (fs : FlatState)
         → PtrBoundsWF fs → PtrBoundsWF (do-thunk b fs)
pb-thunk b fs wf = mkPtrBounds (pb-regs wf) (pb-heap wf) cleared
  where
    cleared : ∀ (f : Frame) (k : Slot)
            → PtrB? (block-size (falloc fs)) (stackMem (floc (do-thunk b fs)) f k)
    cleared f k with (FrameSemantics.shift-frame FS (current-frame (falloc fs)) b) ≟F f
                   | Data.Nat.Properties._<?_ k b
    ... | yes _ | yes _ = tt
    ... | yes _ | no  _ = pb-stack wf f k
    ... | no  _ | _     = pb-stack wf f k

pb-branch : ∀ (b : Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState)
          → PtrBoundsWF fs → PtrBoundsWF (do-branch b m prog fs)
pb-branch true  m prog fs wf = pb-jump (find-label prog m) fs wf
pb-branch false m prog fs wf = wf

-- D367: the guarded tag branch and `out-nz`
pb-test : ∀ (mb : Maybe Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState)
        → PtrBoundsWF fs → PtrBoundsWF (do-branch-test mb m prog fs)
pb-test (just b) m prog fs wf = pb-branch b m prog fs wf
pb-test nothing  m prog fs wf = pb-fault _ (floc fs) wf

pb-nz-step : ∀ (v : StoredValue FS) (fs : FlatState) → PtrBoundsWF fs → PtrBoundsWF (do-nz v fs)
pb-nz-step (SV-Lit fits-int _)   fs wf = straight-keeps PtrBoundsWF (instr-reg-op out-nz) fs (pb-reg-op _ (floc fs) out-nz wf) (pb-fault _ (floc fs) wf)
pb-nz-step (SV-Lit fits-float _) fs wf = pb-fault _ (floc fs) wf
pb-nz-step (SV-Tag _)            fs wf = pb-fault _ (floc fs) wf
pb-nz-step (SV-Ptr _)            fs wf = pb-fault _ (floc fs) wf
pb-nz-step (SV-Code _)           fs wf = pb-fault _ (floc fs) wf

-- D092: THE CALL. `enter-call` is a record update on the frame fields alone,
-- so `block-size` is unchanged DEFINITIONALLY and no transport is needed
-- (contrast `pb-ret`, which goes through `leave-frame`). No pointer moves.
pb-call : ∀ (prog : AbstractTrace) (fs : FlatState)
        → PtrBoundsWF fs → PtrBoundsWF (do-call prog fs)
pb-call prog fs wf = go (callView prog fs)
  where go : CallPost prog fs → PtrBoundsWF (do-call prog fs)
        go (cp-fault e) rewrite e = pb-fault _ (floc fs) wf
        go (cp-enter ℓ j hl ce he fq e) rewrite e = wf

-- D245: a direct call, likewise — control only.
pb-call-at : ∀ (mj : Maybe ℕ) (fs : FlatState)
           → PtrBoundsWF fs → PtrBoundsWF (do-call-at mj fs)
pb-call-at (just j) fs wf = wf
pb-call-at nothing  fs wf = pb-fault _ (floc fs) wf

-- plan 0.159 P1: a push writes a word of the state to the new frame; a pop reads its frame's one word
pb-push : ∀ v (fs : FlatState) → PtrB (block-size (falloc fs)) v → PtrBoundsWF fs → PtrBoundsWF (push-word v fs)
pb-push v fs ok wf = pb-write-stack _ (floc fs) (current-frame (enter-frame 1 (falloc fs))) 0 v ok wf

pb-pop-mem : ∀ (bs : ℕ → ℕ) r (mv : Maybe (StoredValue FS)) (ls : LocState FS) → PtrB? bs mv → PBInv bs ls → PBInv bs (pop-mem r mv ls)
pb-pop-mem bs r (just v) ls ok wf = pb-write-reg bs ls r v ok wf
pb-pop-mem bs r nothing  ls ok wf = pb-fault bs ls wf

-- an operand in memory
pb-word-reg : ∀ (bs : ℕ → ℕ) (ls : LocState FS) r → PBInv bs ls → PtrB? bs (opndWord ls (ro-reg r))
pb-word-reg bs ls r wf = rd (regRd ls r)
  where
    rd : ∀ b → PtrB? bs (ifRd b (just (readReg (regs ls) r)))
    rd true  = pb-regs wf r
    rd false = tt

pb-word-at : ∀ (bs : ℕ → ℕ) (ls : LocState FS) r k → PBInv bs ls → PtrB? bs (opndWord ls (ro-at r k))
pb-word-at bs ls r k wf = rd (regRd ls r) (at (readReg (regs ls) r))
  where
    at : ∀ v → PtrB? bs (atWord ls k v)
    at (SV-Ptr (AtStack f j))  = pb-stack wf f (k Data.Nat.+ j)
    at (SV-Ptr (AtDynamic hl)) = pb-heap wf (offsetHL hl k)
    at (SV-Tag _)              = tt
    at (SV-Lit _ _)            = tt
    at (SV-Code _)             = tt
    rd : ∀ b {m} → PtrB? bs m → PtrB? bs (ifRd b m)
    rd true  p = p
    rd false p = tt

flat-ptr-bounds : ∀ (i : AbstractInstr) (prog : AbstractTrace) (fs : FlatState)
                → ImageI i
                → AllocMinI i
                → StoreWF (next-heap-ref (falloc fs)) (floc fs)
                → PtrBoundsWF fs → PtrBoundsWF (flat-exec-instr i prog fs)
flat-ptr-bounds (instr-load src r) prog fs ff am wfS wf = straight-keeps PtrBoundsWF (instr-load src r) fs (pb-abstract (instr-load src r) (floc fs) (falloc fs) ff am wfS wf) (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-store r pl) prog fs ff am wfS wf = straight-keeps PtrBoundsWF (instr-store r pl) fs (pb-abstract (instr-store r pl) (floc fs) (falloc fs) ff am wfS wf) (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-ctrl (c-label m))               prog fs ff am wfS wf = wf
flat-ptr-bounds (instr-ctrl (c-entry m b))             prog fs ff am wfS wf =
  pb-thunk b fs wf
flat-ptr-bounds (instr-ctrl (c-start b rsv))             prog fs ff am wfS wf =
  pb-thunk b fs wf
flat-ptr-bounds (instr-ctrl c-leave)                   prog fs ff am wfS wf =
  record { pb-regs = pb-regs wf ; pb-heap = pb-heap wf ; pb-stack = pb-stack wf }
flat-ptr-bounds (instr-ctrl (c-call-fn f))             prog fs ff am wfS wf =
  pb-call-at (find-fn prog f) fs wf
flat-ptr-bounds (instr-ctrl (c-ret b))                 prog fs ff am wfS wf =
  pb-ret b (fret fs) fs wf
flat-ptr-bounds (instr-ctrl (c-jmp m))                 prog fs ff am wfS wf =
  pb-jump (find-label prog m) fs wf
flat-ptr-bounds (instr-ctrl (c-branch-tag-zero m))     prog fs ff am wfS wf =
  pb-test (tag-test (flat-read-tag (falloc fs) (floc fs))) m prog fs wf
flat-ptr-bounds (instr-free-heap n)     prog fs ff am wfS wf =
  straight-keeps PtrBoundsWF (instr-free-heap n) fs
    (pb-abstract (instr-free-heap n) (floc fs) (falloc fs) ff am wfS wf)
    (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-room n)     prog fs ff am wfS wf = pb-abstract (instr-room n) (floc fs) (falloc fs) ff am wfS wf
flat-ptr-bounds instr-call-closure       prog fs ff am wfS wf = pb-call prog fs wf
flat-ptr-bounds (instr-sigop si)         prog fs ff am wfS wf =
  pb-abstract (instr-sigop si) (floc fs) (falloc fs) ff am wfS wf
flat-ptr-bounds instr-save-closure-reg   prog fs ff am wfS wf =
  save-keeps PtrBoundsWF (regRd (floc fs) Input1) fs (pb-abstract instr-save-closure-reg (floc fs) (falloc fs) ff am wfS wf) (pb-fault _ (floc fs) wf)
flat-ptr-bounds (instr-alloc-heap ar k)     prog fs ff am wfS wf =
  straight-keeps PtrBoundsWF (instr-alloc-heap ar k) fs (pb-abstract (instr-alloc-heap ar k) (floc fs) (falloc fs) ff am wfS wf) (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-reg-op out-nz)    prog fs ff am wfS wf =
  pb-nz-step (readReg (regs (floc fs)) Output) fs wf
flat-ptr-bounds (instr-reg-op out-z)    prog fs ff am wfS wf =
  straight-keeps PtrBoundsWF (instr-reg-op out-z) fs (pb-abstract (instr-reg-op out-z) (floc fs) (falloc fs) ff am wfS wf) (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-reg-op (r-dead d₀)) prog fs ff am wfS wf =
  straight-keeps PtrBoundsWF (instr-reg-op (r-dead d₀)) fs (pb-abstract (instr-reg-op (r-dead d₀)) (floc fs) (falloc fs) ff am wfS wf) (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-reg-op (r-sigop si as d)) prog fs ff am wfS wf =
  straight-keeps PtrBoundsWF (instr-reg-op (r-sigop si as d)) fs
    (pb-abstract (instr-reg-op (r-sigop si as d)) (floc fs) (falloc fs) ff am wfS wf)
    (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-reg-op (r-bit d₀)) prog fs ff am wfS wf =
  straight-keeps PtrBoundsWF (instr-reg-op (r-bit d₀)) fs
    (pb-abstract (instr-reg-op (r-bit d₀)) (floc fs) (falloc fs) ff am wfS wf)
    (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-list k) prog fs ff am wfS wf =
  straight-keeps PtrBoundsWF (instr-list k) fs
    (pb-abstract (instr-list k) (floc fs) (falloc fs) ff am wfS wf)
    (pb-fault (block-size (falloc fs)) (floc fs) wf)
flat-ptr-bounds (instr-ctrl (c-push r))      prog fs ff am wfS wf =
  PP.push-keeps PtrBoundsWF r fs
    (λ v e → pb-push v fs (subst (PtrB? (block-size (falloc fs))) e (pb-word-reg _ (floc fs) r wf)) wf)
    (pb-fault _ (floc fs) wf)
flat-ptr-bounds (instr-ctrl (c-keep r))      prog fs ff am wfS wf =
  PP.push-keeps PtrBoundsWF r fs
    (λ v e → pb-push v fs (subst (PtrB? (block-size (falloc fs))) e (pb-word-reg _ (floc fs) r wf)) wf)
    (pb-fault _ (floc fs) wf)
flat-ptr-bounds (instr-ctrl (c-push-at r k)) prog fs ff am wfS wf =
  PP.push-at-keeps PtrBoundsWF r k fs
    (λ v e → pb-push v fs (subst (PtrB? (block-size (falloc fs))) e (pb-word-at _ (floc fs) r k wf)) wf)
    wf (pb-fault _ (floc fs) wf)
flat-ptr-bounds (instr-ctrl (c-pop r))       prog fs ff am wfS wf =
  PP.pop-keeps PtrBoundsWF r fs
    (λ _ → subst (λ bs → PBInv bs _) (sym (leave-frame-block-size (falloc fs)))
             (pb-pop-mem _ r (stackMem (floc fs) (current-frame (falloc fs)) 0) (floc fs) (pb-stack wf (current-frame (falloc fs)) 0) wf))
    (pb-fault _ (floc fs) wf)
flat-ptr-bounds (instr-ctrl (c-call-top f))  prog fs ff am wfS wf = pb-call-at (find-fn prog f) fs wf
flat-ptr-bounds (instr-ctrl (c-branch-reg r z m)) prog fs ff am wfS wf =
  pb-test (polar z (reg-test (falloc fs) (floc fs) r)) m prog fs wf
flat-ptr-bounds (instr-free-chain n cf cl)     prog fs ff am wfS wf =
  straight-keeps PtrBoundsWF (instr-free-chain n cf cl) fs
    (pb-abstract (instr-free-chain n cf cl) (floc fs) (falloc fs) ff am wfS wf)
    (pb-fault (block-size (falloc fs)) (floc fs) wf)

------------------------------------------------------------------------
-- D818: THE CLOSURE REGISTER'S POINTER IS IN BOUNDS TOO — a closure call reads through it. `fclosure` is a
-- `FlatState` field, outside `PBInv`'s `LocState`, so it is said separately, as `FlatStoreWF.cl-step` says its
-- `sv-below`: its one writer takes `Input1` (`pb-regs`), and an allocation sizes only the fresh block, which a value
-- below the frontier does not reference.
------------------------------------------------------------------------
ClosB : FlatState → Set
ClosB fs = PtrB (block-size (falloc fs)) (fclosure fs)

-- one abstract instruction keeps the bound of a value below the frontier
bs-keep : ∀ (i : AbstractInstr) (ls : LocState FS) (alloc : AllocState {FS}) v → sv-below (next-heap-ref alloc) v
        → PtrB (block-size alloc) v → PtrB (block-size (proj₂ (exec-abstract i ls alloc))) v
bs-keep (instr-load src r)        ls alloc v sb p = p
bs-keep (instr-store r pl)        ls alloc v sb p = p
bs-keep (instr-free-heap n)       ls alloc v sb p = p
bs-keep (instr-free-chain n f l)  ls alloc v sb p =
  subst (λ a → PtrB (block-size a) v) (sym (proj₂ (chain-alloc n (suc (next-heap-ref alloc)) (readReg (regs ls) f) (readReg (regs ls) l) ls alloc))) p
bs-keep (instr-list (l-take d n)) ls alloc v sb p = p
bs-keep (instr-list (l-give r n)) ls alloc v sb p = p
bs-keep (instr-list l-fits)       ls alloc v sb p = p
bs-keep (instr-list (l-room n))   ls alloc v sb p = p
bs-keep (instr-list (l-link r h)) ls alloc v sb p = p
bs-keep (instr-list (l-next r h)) ls alloc v sb p = p
bs-keep (instr-list (l-bump r n)) ls alloc v sb p = ptrb-ext n (next-heap-ref alloc) (block-size alloc) v sb p
bs-keep (instr-list (l-bumpt r n)) ls alloc v sb p = ptrb-ext n (next-heap-ref alloc) (block-size alloc) v sb p
bs-keep (instr-room n)            ls alloc v sb p = p
bs-keep instr-call-closure        ls alloc v sb p = p
bs-keep (instr-sigop si)          ls alloc v sb p = p
bs-keep instr-save-closure-reg    ls alloc v sb p = p
bs-keep (instr-alloc-heap r n)    ls alloc v sb p = ptrb-ext n (next-heap-ref alloc) (block-size alloc) v sb p
bs-keep (instr-reg-op op)         ls alloc v sb p = p
bs-keep (instr-ctrl c)            ls alloc v sb p = p

private
  clb-straight : ∀ i (fs : FlatState) → sv-below (next-heap-ref (falloc fs)) (fclosure fs) → ClosB fs → ClosB (flat-step-straight i fs)
  clb-straight i fs sb b = straight-keeps ClosB i fs (bs-keep i (floc fs) (falloc fs) (fclosure fs) sb b) b

  clb-jump : ∀ (mpc : Maybe ℕ) (fs : FlatState) → ClosB fs → ClosB (do-jump mpc fs)
  clb-jump (just _) fs b = b
  clb-jump nothing  fs b = b

  clb-test : ∀ (mb : Maybe Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState) → ClosB fs → ClosB (do-branch-test mb m prog fs)
  clb-test (just true)  m prog fs b = clb-jump (find-label prog m) fs b
  clb-test (just false) m prog fs b = b
  clb-test nothing      m prog fs b = b

  clb-nz : ∀ (v : StoredValue FS) (fs : FlatState) → sv-below (next-heap-ref (falloc fs)) (fclosure fs) → ClosB fs → ClosB (do-nz v fs)
  clb-nz (SV-Lit fits-int _)   fs sb b = clb-straight (instr-reg-op out-nz) fs sb b
  clb-nz (SV-Lit fits-float _) fs sb b = b
  clb-nz (SV-Tag _)            fs sb b = b
  clb-nz (SV-Ptr _)            fs sb b = b
  clb-nz (SV-Code _)           fs sb b = b

  clb-ret : ∀ (bb : ℕ) (r : List ℕ) (fs : FlatState) → ClosB fs → ClosB (do-ret bb r fs)
  clb-ret bb r fs b = do-ret-keeps ClosB bb r fs b
    (λ _ _ _ _ → subst (λ bs → PtrB bs (fclosure fs)) (sym (leave-frame-block-size (falloc fs))) b)

  clb-call : ∀ (prog : AbstractTrace) (fs : FlatState) → ClosB fs → ClosB (do-call prog fs)
  clb-call prog fs b = go (callView prog fs)
    where go : CallPost prog fs → ClosB (do-call prog fs)
          go (cp-fault e) = subst ClosB (sym e) b
          go (cp-enter ℓ j hl ce he fq e) = subst ClosB (sym e) b

  clb-call-at : ∀ (mj : Maybe ℕ) (fs : FlatState) → ClosB fs → ClosB (do-call-at mj fs)
  clb-call-at (just _) fs b = b
  clb-call-at nothing  fs b = b

clb-step : ∀ (i : AbstractInstr) (prog : AbstractTrace) (fs : FlatState) → PtrBoundsWF fs
         → sv-below (next-heap-ref (falloc fs)) (fclosure fs) → ClosB fs → ClosB (flat-exec-instr i prog fs)
clb-step (instr-ctrl (c-label m))           prog fs wf sb b = b
clb-step (instr-ctrl (c-entry m bb))        prog fs wf sb b = b
clb-step (instr-ctrl (c-start bb rsv))      prog fs wf sb b = b
clb-step (instr-ctrl c-leave)               prog fs wf sb b = b
clb-step (instr-ctrl (c-call-fn f))         prog fs wf sb b = clb-call-at (find-fn prog f) fs b
clb-step (instr-ctrl (c-call-top f))        prog fs wf sb b = clb-call-at (find-fn prog f) fs b
clb-step (instr-ctrl (c-ret bb))            prog fs wf sb b = clb-ret bb (fret fs) fs b
clb-step (instr-ctrl (c-jmp m))             prog fs wf sb b = clb-jump (find-label prog m) fs b
clb-step (instr-ctrl (c-branch-tag-zero m)) prog fs wf sb b = clb-test (tag-test (flat-read-tag (falloc fs) (floc fs))) m prog fs b
clb-step (instr-ctrl (c-branch-reg r z m))  prog fs wf sb b = clb-test (polar z (reg-test (falloc fs) (floc fs) r)) m prog fs b
clb-step (instr-ctrl (c-push r))            prog fs wf sb b = PP.push-keeps ClosB r fs (λ _ _ → b) b
clb-step (instr-ctrl (c-keep r))            prog fs wf sb b = PP.push-keeps ClosB r fs (λ _ _ → b) b
clb-step (instr-ctrl (c-push-at r k))       prog fs wf sb b = PP.push-at-keeps ClosB r k fs (λ _ _ → b) b b
clb-step (instr-ctrl (c-pop r))             prog fs wf sb b =
  PP.pop-keeps ClosB r fs (λ _ → subst (λ bs → PtrB bs (fclosure fs)) (sym (leave-frame-block-size (falloc fs))) b) b
clb-step instr-call-closure                 prog fs wf sb b = clb-call prog fs b
-- the ONE writer: the register takes `Input1`, whose bound is `pb-regs`
clb-step instr-save-closure-reg             prog fs wf sb b = save-keeps ClosB (regRd (floc fs) Input1) fs (pb-regs wf Input1) b
clb-step (instr-reg-op out-nz)              prog fs wf sb b = clb-nz (readReg (regs (floc fs)) Output) fs sb b
clb-step (instr-reg-op out-z)               prog fs wf sb b = clb-straight (instr-reg-op out-z) fs sb b
clb-step (instr-reg-op (r-dead d))          prog fs wf sb b = clb-straight (instr-reg-op (r-dead d)) fs sb b
clb-step (instr-reg-op (r-bit d))           prog fs wf sb b = clb-straight (instr-reg-op (r-bit d)) fs sb b
clb-step (instr-reg-op (r-sigop si as d))   prog fs wf sb b = clb-straight (instr-reg-op (r-sigop si as d)) fs sb b
clb-step (instr-load src r)                 prog fs wf sb b = clb-straight (instr-load src r) fs sb b
clb-step (instr-store r pl)                 prog fs wf sb b = clb-straight (instr-store r pl) fs sb b
clb-step (instr-free-heap n)                prog fs wf sb b = clb-straight (instr-free-heap n) fs sb b
clb-step (instr-free-chain n f l)           prog fs wf sb b = clb-straight (instr-free-chain n f l) fs sb b
clb-step (instr-list k)                     prog fs wf sb b = clb-straight (instr-list k) fs sb b
clb-step (instr-room n)                     prog fs wf sb b = clb-straight (instr-room n) fs sb b
clb-step (instr-sigop si)                   prog fs wf sb b = clb-straight (instr-sigop si) fs sb b
clb-step (instr-alloc-heap ar k)            prog fs wf sb b = clb-straight (instr-alloc-heap ar k) fs sb b
