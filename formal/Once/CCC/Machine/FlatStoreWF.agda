-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FlatStoreWF
--
-- STORE WELL-FORMEDNESS of the abstract machine: "no forward pointers".
--
-- Every value the machine holds (in a register, a heap cell or a stack slot)
-- references only blocks the allocator has ALREADY handed out (ref-id below
-- `next-heap-ref`), and no cell of a not-yet-allocated block has ever been
-- written. This is a property of the ABSTRACT machine alone — no target, no
-- correspondence — and it is exactly what an allocation step needs: the block
-- about to be handed out is referenced by nothing, so extending the target's
-- address map at that block is invisible to every existing value
-- (`Adequacy.ArchCorrectness.X86-64.FlatCorrespondence.enc-ext`), and its cells
-- are unwritten on the abstract side.
--
-- Proved by induction over `exec-abstract` and `exec-trace`, bundled with
-- frontier-MONOTONICITY (`next-heap-ref` never decreases). Lifted to the flat machine's `flat-exec-instr` at the end.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.CCC.Machine.FlatStoreWF (FS : FrameSemantics) where

open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _≟_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <-irrefl; n≤1+n)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Bool using () renaming (_∨_ to _∨_)
open import Data.Empty using (⊥-elim)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)

open import Once.CCC.Label using (LabelId)
open import Once.Spec.Type using (Type; var; Unit; Void; _*_; _+_; _⇒[_]_; μ; ν; Int; Float; Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
import Data.Nat
open import Once.SigOp.Words using (Words; LitWord; ResWord; IM; atTarget-word; semM-of-word; Leaves; ResLeaves; atTarget-leaves; semM-of-leaves)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.Word using (module WidthLaws)
open import Data.Nat.Properties using (m^n>0)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef; _≟HL_; module HeapRef; module HeapLocation; offsetHL)
open HeapLocation using (heap-ref)
open HeapRef using (ref-id)
open import Once.SigOp.Info using (SigOpInfo; effect; EffectShape; Pure; Emits; Halts; Answers; semM)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.Res using (Res; stopped; returns)
open import Once.Type using (FitsInReg; fits-in-reg?; fits-int; fits-float)
open import Once.Semantics.Machine using (LitPayload; module Value)
open Value using (⟦_⟧)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.DropScratch
import Once.CCC.Machine.PushPop as PP
open AllocState using (next-heap-ref; current-frame)
open LocState using (regs; heapMem; stackMem; halted; ev-log)
open import Once.CCC.Machine.Locations using (ValueLocation; AtDynamic; AtStack; Slot)
open FrameSemantics FS using (Frame; _≟F_)
open MemOps {FS}
open ExecFinal {FS}
open AbstractExec {FS}
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (falloc; floc; fclosure; fret)

------------------------------------------------------------------------
-- "Below the allocation frontier": a value/location references no block the
-- allocator has not handed out yet. Non-pointers are unconstrained.
------------------------------------------------------------------------
-- the target's `Int` modulus, `2 ^ (8 · frame-word)`
IMfs : ℕ
IMfs = IM (fs-numerics FS)

0<IMfs : 0 < IMfs
0<IMfs = m^n>0 2 (8 Data.Nat.* FrameSemantics.frame-word FS)
  where import Data.Nat

loc-below : ℕ → ValueLocation FS → Set
loc-below n (AtDynamic hl)  = ref-id (heap-ref hl) < n
loc-below n (AtStack _ _)   = ⊤

sv-below : ℕ → StoredValue FS → Set
sv-below n (SV-Ptr loc)   = loc-below n loc
sv-below n (SV-Tag _)     = ⊤
-- D397: a literal is a WORD — an `Int` below the target's modulus (its ops
-- `norm`, its literals are `fromℤ`, the world's answers are read at the
-- target). An arith block's `/ −1` and `%` read their dividend as one.
sv-below n (SV-Lit p v)   = LitWord IMfs p v
sv-below n (SV-Code _)    = ⊤

-- the unit sentinel (`SV-Lit fits-int 0`) is a word
unit-below : ∀ (n : ℕ) → sv-below n unit-storedvalue
unit-below n = 0<IMfs

svm-below : ℕ → Maybe (StoredValue FS) → Set
svm-below n (just v) = sv-below n v
svm-below n nothing  = ⊤

mloc-below : ℕ → Maybe (ValueLocation FS) → Set
mloc-below n (just loc) = loc-below n loc
mloc-below n nothing    = ⊤

-- D470: the record's word is below any frontier past it
rec-below : ∀ n k → mloc-below n (rec-at n k)
rec-below zero    k = tt
rec-below (suc _) k = Data.Nat.s≤s Data.Nat.z≤n

-- Monotone in the frontier (which only grows).
loc-mono : ∀ {m n} (loc : ValueLocation FS) → m ≤ n → loc-below m loc → loc-below n loc
loc-mono (AtDynamic hl) m≤n lt = ≤-trans lt m≤n
loc-mono (AtStack _ _)  _   _  = tt

sv-mono : ∀ {m n} (v : StoredValue FS) → m ≤ n → sv-below m v → sv-below n v
sv-mono (SV-Ptr loc) m≤n b = loc-mono loc m≤n b
sv-mono (SV-Tag _)   _   _ = tt
sv-mono (SV-Lit _ _) _   b = b
sv-mono (SV-Code _)  _   _ = tt

svm-mono : ∀ {m n} (mv : Maybe (StoredValue FS)) → m ≤ n → svm-below m mv → svm-below n mv
svm-mono (just v) m≤n b = sv-mono v m≤n b
svm-mono nothing  _   _ = tt

-- `sv-as-loc` never invents a pointer (stated directly on `sv-as-loc v`, so the
-- call sites need no equation to rewrite with).
sv-as-loc-below : ∀ (n : ℕ) (v : StoredValue FS) → sv-below n v → mloc-below n (sv-as-loc v)
sv-as-loc-below n (SV-Ptr (AtDynamic hl)) b = b
sv-as-loc-below n (SV-Ptr (AtStack f k))  b = tt
sv-as-loc-below n (SV-Tag _)              _ = tt
sv-as-loc-below n (SV-Lit _ _)            _ = tt
sv-as-loc-below n (SV-Code _)             _ = tt

-- D454: the frame gate passes a location or faults
stack-gate-below : ∀ (n : ℕ) (ok : Bool) (loc : ValueLocation FS) → loc-below n loc → mloc-below n (stack-gate ok loc)
stack-gate-below n true  loc b = b
stack-gate-below n false loc b = tt

gate-below : ∀ (n : ℕ) (al : AllocState {FS}) (k : ℕ) (ml : Maybe (ValueLocation FS)) → mloc-below n ml → mloc-below n (frame-gate al k ml)
gate-below n al k (just (AtStack f j))  b = stack-gate-below n (in-window (live-frames al) f (k Data.Nat.+ j)) (AtStack f j) b
gate-below n al k (just (AtDynamic hl)) b = b
gate-below n al k nothing               b = b

heap-gate-below : ∀ (n : ℕ) (ml : Maybe (ValueLocation FS)) → mloc-below n ml → mloc-below n (heap-gate ml)
heap-gate-below n (just (AtDynamic hl)) b = b
heap-gate-below n (just (AtStack f j))  b = tt
heap-gate-below n nothing               b = b

-- Same block ⇒ same ref-id, so offsets stay below.
sucLoc-below : ∀ (n : ℕ) (loc : ValueLocation FS) → loc-below n loc → loc-below n (sucLoc loc)
sucLoc-below n (AtDynamic (heap-loc r o)) b = b
sucLoc-below n (AtStack f k)              _ = tt

offsetLoc-below : ∀ (n : ℕ) (loc : ValueLocation FS) (i : ℕ)
                → loc-below n loc → loc-below n (offsetLoc loc i)
offsetLoc-below n (AtDynamic (heap-loc r o)) i b = b
offsetLoc-below n (AtStack f k)              i _ = tt

-- plan 0.108: `out-nz` writes a tag, whatever it read.
sv-nz-below : ∀ (n : ℕ) (v : StoredValue FS) → sv-below n (sv-nz v)
sv-nz-below n (SV-Tag _)            = tt
sv-nz-below n (SV-Ptr _)            = tt
sv-nz-below n (SV-Lit fits-int _)   = tt
sv-nz-below n (SV-Lit fits-float _) = tt
sv-nz-below n (SV-Code _)           = tt

-- (out-z, the braiding of Bool) a flipped tag is a tag
sv-z-below : ∀ (n : ℕ) (v : StoredValue FS) → sv-below n (sv-z v)
sv-z-below n (SV-Tag _)            = tt
sv-z-below n (SV-Ptr _)            = tt
sv-z-below n (SV-Lit fits-int _)   = tt
sv-z-below n (SV-Lit fits-float _) = tt
sv-z-below n (SV-Code _)           = tt

------------------------------------------------------------------------
-- The invariant.
------------------------------------------------------------------------
-- Indexed by the FRONTIER (`next-heap-ref`), not by the AllocState: the many
-- instructions that update `next-slot`/`current-frame` leave the frontier alone,
-- and a record indexed by the whole AllocState would not transport across them.
record StoreWF (n : ℕ) (ls : LocState FS) : Set where
  field
    wf-regs  : ∀ (r : AbstractReg) → sv-below n (readReg (regs ls) r)
    wf-heap  : ∀ (hl : HeapLocation) → svm-below n (heapMem ls hl)
    wf-stack : ∀ (f : Frame) (k : Slot) → svm-below n (stackMem ls f k)
    -- Cells of blocks the allocator has NOT handed out are untouched.
    wf-fresh : ∀ (hl : HeapLocation) → n ≤ ref-id (heap-ref hl)
             → heapMem ls hl ≡ nothing
open StoreWF

------------------------------------------------------------------------
-- Structural helpers: one machine effect at a time.
------------------------------------------------------------------------

-- read-after-write: the written value or the old one (`writeReg-read`)
rw-below : ∀ (n : ℕ) (rf : Registers FS) (x y : AbstractReg) (v : StoredValue FS)
         → sv-below n v → sv-below n (readReg rf y)
         → sv-below n (readReg (writeReg rf x v) y)
rw-below n rf x y v bv bo = by (writeReg-read rf x y v)
  where
    by : (readReg (writeReg rf x v) y ≡ v) ⊎ (readReg (writeReg rf x v) y ≡ readReg rf y)
       → sv-below n (readReg (writeReg rf x v) y)
    by (inj₁ e) = subst (sv-below n) (sym e) bv
    by (inj₂ e) = subst (sv-below n) (sym e) bo

wf-write-reg : ∀ {n ls} (x : AbstractReg) (v : StoredValue FS)
             → StoreWF n ls → sv-below (n) v
             → StoreWF n (record ls { regs = writeReg (regs ls) x v })
wf-write-reg {n} {ls} x v wf bv = record
  { wf-regs  = λ y → rw-below (n) (regs ls) x y v bv (wf-regs wf y)
  ; wf-heap  = wf-heap wf ; wf-stack = wf-stack wf ; wf-fresh = wf-fresh wf }

-- halting touches only the `halted` flag.
wf-halt : ∀ {n ls} → StoreWF n ls → StoreWF n (record ls { halted = true })
wf-halt wf = record { wf-regs = wf-regs wf ; wf-heap = wf-heap wf
                    ; wf-stack = wf-stack wf ; wf-fresh = wf-fresh wf }

-- D367: faulting touches only the two flags.
wf-fault : ∀ {n ls} → StoreWF n ls → StoreWF n (record ls { halted = true ; faulted = true })
wf-fault wf = record { wf-regs = wf-regs wf ; wf-heap = wf-heap wf
                     ; wf-stack = wf-stack wf ; wf-fresh = wf-fresh wf }

-- leaving (D320) touches only the two flags.
wf-leave : ∀ {n ls} → StoreWF n ls → StoreWF n (record ls { halted = true ; left = true })
wf-leave wf = record { wf-regs = wf-regs wf ; wf-heap = wf-heap wf
                     ; wf-stack = wf-stack wf ; wf-fresh = wf-fresh wf }

-- the SigOp shape: one register write AND a halt-flag update.
-- (The SigOp step also extends the event log, which holds no pointer.)
wf-write-reg-halt : ∀ {n ls} (x : AbstractReg) (v : StoredValue FS) (b fl : Bool) (es : List SigOpEvent)
                  → StoreWF n ls → sv-below (n) v
                  → StoreWF n (record ls { regs = writeReg (regs ls) x v ; halted = b ; faulted = fl ; ev-log = es })
wf-write-reg-halt {n} {ls} x v b fl es wf bv = record
  { wf-regs  = λ y → rw-below (n) (regs ls) x y v bv (wf-regs wf y)
  ; wf-heap  = wf-heap wf ; wf-stack = wf-stack wf ; wf-fresh = wf-fresh wf }

-- STACK write: only the written slot changes, and it gets a below value.
wsm-below : ∀ (n : ℕ) {f f' : Frame} {k k' : Slot}
            (df : Dec (f ≡ f')) (dk : Dec (k ≡ k'))
            (old : Maybe (StoredValue FS)) (v : StoredValue FS)
          → svm-below n old → sv-below n v
          → svm-below n (writeStackMem-aux df dk old v)
wsm-below n (no _)  _       old v bo _  = bo
wsm-below n (yes _) (yes _) old v _  bv = bv
wsm-below n (yes _) (no _)  old v bo _  = bo

wf-write-stack : ∀ {n ls} (f : Frame) (k : Slot) (v : StoredValue FS)
               → StoreWF n ls → sv-below (n) v
               → StoreWF n (writeLocToStack ls f k v)
wf-write-stack {n} {ls} f k v wf bv = record
  { wf-regs = wf-regs wf ; wf-heap = wf-heap wf ; wf-fresh = wf-fresh wf
  ; wf-stack = λ f' k' → wsm-below (n) (f ≟F f') (k ≟ k')
                           (stackMem ls f' k') v (wf-stack wf f' k') bv }

-- HEAP write at a cell BELOW the frontier.
whm-below : ∀ (n : ℕ) {hl hl' : HeapLocation} (d : Dec (hl ≡ hl'))
            (old : Maybe (StoredValue FS)) (v : StoredValue FS)
          → svm-below n old → sv-below n v → svm-below n (writeHeapMem-aux d old v)
whm-below n (yes _) old v _  bv = bv
whm-below n (no _)  old v bo _  = bo

whm-fresh : ∀ (n : ℕ) {hl hl' : HeapLocation} (d : Dec (hl ≡ hl'))
            (old : Maybe (StoredValue FS)) (v : StoredValue FS)
          → ref-id (heap-ref hl) < n → n ≤ ref-id (heap-ref hl') → old ≡ nothing
          → writeHeapMem-aux d old v ≡ nothing
whm-fresh n {hl} (yes refl) old v lt le _ = ⊥-elim (<-irrefl refl (≤-trans lt le))
whm-fresh n (no _)  old v _  _  o = o

wf-write-heap : ∀ {n ls} (hl : HeapLocation) (v : StoredValue FS)
              → StoreWF n ls → ref-id (heap-ref hl) < n
              → sv-below (n) v
              → StoreWF n (writeLocToHeap ls hl v)
wf-write-heap {n} {ls} hl v wf lt bv = record
  { wf-regs = wf-regs wf ; wf-stack = wf-stack wf
  ; wf-heap = λ hl' → whm-below (n) (hl ≟HL hl')
                        (heapMem ls hl') v (wf-heap wf hl') bv
  ; wf-fresh = λ hl' le → whm-fresh (n) (hl ≟HL hl')
                            (heapMem ls hl') v lt le (wf-fresh wf hl' le) }

-- A `writeLoc` at ANY below-frontier location (the stack branch and the heap
-- branch; since 2026-07-31 a stack pointer stored into a heap cell is an
-- ordinary heap write, not a no-op — `sv-below` holds of it vacuously, since it
-- references no block at all).
wf-write-loc : ∀ {n ls} (loc : ValueLocation FS) (v : StoredValue FS)
             → StoreWF n ls → loc-below (n) loc
             → sv-below (n) v
             → StoreWF n (writeLoc ls loc v)
wf-write-loc (AtStack f k)  v                        wf _  bv = wf-write-stack f k v wf bv
wf-write-loc (AtDynamic hl) (SV-Ptr (AtStack f k))   wf lt bv = wf-write-heap hl _ wf lt bv
wf-write-loc (AtDynamic hl) (SV-Ptr (AtDynamic hl')) wf lt bv = wf-write-heap hl _ wf lt bv
wf-write-loc (AtDynamic hl) (SV-Tag t)               wf lt bv = wf-write-heap hl _ wf lt bv
wf-write-loc (AtDynamic hl) (SV-Lit p x)             wf lt bv = wf-write-heap hl _ wf lt bv
wf-write-loc (AtDynamic hl) (SV-Code c)              wf lt bv = wf-write-heap hl _ wf lt bv

-- reading a below-frontier location yields a below-frontier value.
readLoc-below : ∀ {n ls} (loc : ValueLocation FS) → StoreWF n ls
              → svm-below (n) (readLoc ls loc)
readLoc-below (AtStack f k)  wf = wf-stack wf f k
readLoc-below (AtDynamic hl) wf = wf-heap wf hl

------------------------------------------------------------------------
-- The resolved load/store helpers.
------------------------------------------------------------------------
wf-load-value : ∀ {n ls} (dst : AbstractReg) (mv : Maybe (StoredValue FS))
              → StoreWF n ls → svm-below (n) mv
              → StoreWF n (exec-load-with-value dst mv ls)
wf-load-value dst (just v) wf b = wf-write-reg dst v wf b
wf-load-value dst nothing  wf _ = wf-fault wf

wf-load-resolved : ∀ {n ls} (dst : AbstractReg) (mloc : Maybe (ValueLocation FS))
                 → StoreWF n ls → mloc-below (n) mloc
                 → StoreWF n (exec-load-via-resolved dst mloc ls)
wf-load-resolved dst (just loc) wf _ = wf-load-value dst (readLoc _ loc) wf (readLoc-below loc wf)
wf-load-resolved dst nothing    wf _ = wf-fault wf

wf-store-resolved : ∀ {n ls} (mloc : Maybe (ValueLocation FS)) (v : StoredValue FS)
                  → StoreWF n ls → mloc-below (n) mloc
                  → sv-below (n) v
                  → StoreWF n (exec-store-via-resolved mloc v ls)
wf-store-resolved (just loc) v wf b bv = wf-write-loc loc v wf b bv
wf-store-resolved nothing    v wf _ _  = wf-fault wf

-- D769 (plan 0.111 S3a): the record's words carry a register's bit
-- (`rec-load`, `rec-store`): a cleared bit or a forgotten word keeps every
-- value as it was
drop-read : ∀ (rg : Registers FS) dst y → readReg (drop-bit rg dst) y ≡ readReg rg y
drop-read rg Input1 Input1 = refl
drop-read rg Input1 Output = refl
drop-read rg Input1 (Gp i) = refl
drop-read rg Output Input1 = refl
drop-read rg Output Output = refl
drop-read rg Output (Gp i) = refl
drop-read rg (Gp j) Input1 = refl
drop-read rg (Gp j) Output = refl
drop-read rg (Gp j) (Gp i) = refl

wf-rec-value : ∀ {n ls} (dst : AbstractReg) (mv : Maybe (StoredValue FS)) (d : Bool)
             → StoreWF n ls → svm-below (n) mv
             → StoreWF n (rec-load-value dst mv d ls)
wf-rec-value dst (just v) d wf b = wf-write-reg dst v wf b
wf-rec-value dst nothing false wf _ = wf-fault wf
wf-rec-value {n} {ls} dst nothing true wf _ = record
  { wf-regs  = λ y → subst (sv-below n) (sym (drop-read (regs ls) dst y)) (wf-regs wf y)
  ; wf-heap  = wf-heap wf ; wf-stack = wf-stack wf ; wf-fresh = wf-fresh wf }

wf-rec-load : ∀ {n ls} (dst : AbstractReg) k (mloc : Maybe (ValueLocation FS))
            → StoreWF n ls → StoreWF n (rec-load dst k mloc ls)
wf-rec-load {ls = ls} dst k (just loc) wf = wf-rec-value dst (readLoc _ loc) (LocState.rdead ls k) wf (readLoc-below loc wf)
wf-rec-load dst k nothing    wf = wf-fault wf

wf-forget : ∀ {n ls} k (mloc : Maybe (ValueLocation FS)) → StoreWF n ls → StoreWF n (rec-forget k mloc ls)
wf-forget {n} {ls} k (just (AtDynamic hl)) wf = record
  { wf-regs = wf-regs wf ; wf-stack = wf-stack wf
  ; wf-heap = λ q → fh q (hl ≟HL q)
  ; wf-fresh = λ q le → ff q (hl ≟HL q) (wf-fresh wf q le) }
  where
    fh : ∀ q (d : Dec (hl ≡ q)) → svm-below n (forgetHeapMem-aux d (heapMem ls q))
    fh q (yes _) = tt
    fh q (no _)  = wf-heap wf q
    ff : ∀ q (d : Dec (hl ≡ q)) → heapMem ls q ≡ nothing → forgetHeapMem-aux d (heapMem ls q) ≡ nothing
    ff q (yes _) _ = refl
    ff q (no _)  e = e
wf-forget k (just (AtStack _ _)) wf = wf-fault wf
wf-forget k nothing              wf = wf-fault wf

wf-rec-store : ∀ {n ls} k (mloc : Maybe (ValueLocation FS)) (b : Bool) (v : StoredValue FS)
             → StoreWF n ls → mloc-below (n) mloc → sv-below (n) v
             → StoreWF n (rec-store k mloc b v ls)
wf-rec-store k mloc true  v wf bl bv = wf-store-resolved mloc v wf bl bv
wf-rec-store k mloc false v wf bl bv = wf-forget k mloc wf

-- Plan 0.123 B.4 R1: the offset forms (same block ⇒ same ref-id).
wf-load-at-resolved : ∀ {n ls} (k : ℕ) (dst : AbstractReg) (mloc : Maybe (ValueLocation FS))
                    → StoreWF n ls → mloc-below (n) mloc
                    → StoreWF n (exec-load-at-resolved k dst mloc ls)
wf-load-at-resolved {n} {ls} k dst (just loc) wf b =
  wf-load-value dst (readLoc ls (offsetLoc loc k)) wf (readLoc-below (offsetLoc loc k) wf)
wf-load-at-resolved k dst nothing wf _ = wf-fault wf

wf-store-in-block : ∀ {n ls} (ok : Bool) (loc : ValueLocation FS) (v : StoredValue FS)
                  → StoreWF n ls → loc-below n loc → sv-below (n) v
                  → StoreWF n (exec-store-in-block ok loc v ls)
wf-store-in-block true  loc v wf b bv = wf-write-loc loc v wf b bv
wf-store-in-block false loc v wf _ _  = wf-fault wf

wf-store-at-resolved : ∀ {n ls} (bs : ℕ → ℕ) (k : ℕ) (mloc : Maybe (ValueLocation FS)) (v : StoredValue FS)
                     → StoreWF n ls → mloc-below (n) mloc
                     → sv-below (n) v
                     → StoreWF n (exec-store-at-resolved bs k mloc v ls)
wf-store-at-resolved {n} {ls} bs k (just loc) v wf b bv =
  wf-store-in-block (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) v wf (offsetLoc-below n loc k b) bv
wf-store-at-resolved bs k nothing v wf _ _ = wf-fault wf

wf-addr-in-block : ∀ {n ls} (dst : AbstractReg) (ok : Bool) (loc : ValueLocation FS)
                 → StoreWF n ls → loc-below n loc
                 → StoreWF n (exec-addr-in-block dst ok loc ls)
wf-addr-in-block dst true  loc wf b = wf-write-reg dst (SV-Ptr loc) wf b
wf-addr-in-block dst false loc wf _ = wf-fault wf

wf-addr-at-resolved : ∀ {n ls} (dst : AbstractReg) (bs : ℕ → ℕ) (k : ℕ) (mloc : Maybe (ValueLocation FS))
                    → StoreWF n ls → mloc-below (n) mloc
                    → StoreWF n (exec-addr-at-resolved dst bs k mloc ls)
wf-addr-at-resolved {n} dst bs k (just loc) wf b =
  wf-addr-in-block dst (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) wf (offsetLoc-below n loc k b)
wf-addr-at-resolved dst bs k nothing wf _ = wf-fault wf

-- load-from-slot / restore-input share this shape (they also thread `alloc`).
wf-slot-load : ∀ {n ls} (dst : AbstractReg) (mv : Maybe (StoredValue FS))
             → StoreWF n ls → svm-below (n) mv
             → StoreWF n (exec-load-with-value dst mv ls)
wf-slot-load = wf-load-value

------------------------------------------------------------------------
-- The SigOp output. `Emits`/`Halts` produce `unit-storedvalue`; a `Pure`
-- SigOp's output is a literal (`SV-Lit`) except for the postulated
-- non-register-fittable case, which gets the companion axiom below — the same
-- trusted base as `structured-pure-sigop-output` itself (D061).
------------------------------------------------------------------------
-- (D451: a structured answer is in memory; `Output` keeps its address, so
-- the companion axiom is gone.)

-- plan 0.98: a Pure SigOp's output is `res-sv fitB (semM …)`, and `res-sv`
-- dispatches on the `Res`. D397: a returned value is a word when the SigOp's
-- value is (`SigOp.Words.semM-of-word`); the unit sentinel is one.
res-sv-below : ∀ (n : ℕ) {B} (fitB : FitsInReg B) (r : Res ⟦ B ⟧)
             → ResWord IMfs fitB r → sv-below n (res-sv fitB r)
res-sv-below n fitB (returns v) w = w
res-sv-below n fitB stopped     _ = unit-below n

-- a value read from the store, its `Int` leaves words
WordsM : (A : Type) → Maybe ⟦ A ⟧ → Set
WordsM A (just v) = Words IMfs A v
WordsM A nothing  = ⊤

pure-out-val-below : ∀ (n : ℕ) {A B} (si : SigOpInfo A B) (fitB : FitsInReg B) (ma : Maybe ⟦ A ⟧)
                   → WordsM A ma → sv-below n (pure-sigop-out-val si fitB ma)
pure-out-val-below n si fitB (just a) w =
  res-sv-below n fitB (semM (fs-ffi FS) si (fs-numerics FS) a)
    (semM-of-word (fs-numerics FS) (fs-ffi FS) (SigOpInfo.name si) (SigOpInfo.sem si) fitB a w)
pure-out-val-below n si fitB nothing  _ = unit-below n

-- READS KEEP WORDS: what the flat reader returns from a well-formed store
private
  int-words : ∀ {n} (m : Maybe (StoredValue FS)) → svm-below n m → WordsM Int (readTyped-int m)
  int-words (just (SV-Lit fits-int v))   b = b
  int-words (just (SV-Lit fits-float _)) _ = tt
  int-words (just (SV-Ptr _))            _ = tt
  int-words (just (SV-Tag _))            _ = tt
  int-words (just (SV-Code _))           _ = tt
  int-words nothing                      _ = tt

  float-words : ∀ (m : Maybe ⟦ Float {0} ⟧) → WordsM Float m
  float-words (just _) = tt
  float-words nothing  = tt

  sum-words : ∀ {A B : Type} (m : Maybe ⟦ A + B ⟧) → WordsM (A + B) m
  sum-words (just _) = tt
  sum-words nothing  = tt

  pair-words : ∀ {A B : Type} (ma : Maybe ⟦ A ⟧) (mb : Maybe ⟦ B ⟧)
             → WordsM A ma → WordsM B mb → WordsM (A * B) (combine-typed ma mb)
  pair-words (just a) (just b) wa wb = wa , wb
  pair-words (just a) nothing  _  _  = tt
  pair-words nothing  _        _  _  = tt

readTyped-words : ∀ {n ls} → StoreWF n ls → ∀ (A : Type) (loc : ValueLocation FS)
                → WordsM A (readTyped A loc ls)
readTyped-words wf Unit       loc = tt
readTyped-words {ls = ls} wf Int loc = int-words (readLoc ls loc) (readLoc-below loc wf)
readTyped-words {ls = ls} wf Float loc = float-words (readTyped-float (readLoc ls loc))
readTyped-words {ls = ls} wf (A * B) loc =
  pair-words (readTyped A loc ls) (readTyped B (offsetLoc loc (tsize A)) ls)
    (readTyped-words wf A loc) (readTyped-words wf B (offsetLoc loc (tsize A)))
readTyped-words {ls = ls} wf (A + B) loc = sum-words {A} {B} (readTyped (A + B) loc ls)
readTyped-words wf (var _)    loc = tt
readTyped-words wf Void       loc = tt
readTyped-words wf (_ ⇒[ _ ] _) loc = tt
readTyped-words wf (μ _)      loc = tt
readTyped-words wf (ν _ _)    loc = tt

readReg-words : ∀ {n} (A : Type) (v : StoredValue FS) → sv-below n v → WordsM A (readReg-typed A v)
readReg-words Unit  v                       _ = tt
readReg-words Int   (SV-Lit fits-int w)     b = b
readReg-words Int   (SV-Lit fits-float _)   _ = tt
readReg-words Int   (SV-Ptr _)              _ = tt
readReg-words Int   (SV-Tag _)              _ = tt
readReg-words Int   (SV-Code _)             _ = tt
readReg-words Float v                       _ = float-words (readReg-typed Float v)
readReg-words (A * B) v                     _ = tt
readReg-words (A + B) v                     _ = tt
readReg-words (var _) v                     _ = tt
readReg-words Void  v                       _ = tt
readReg-words (_ ⇒[ _ ] _) v                _ = tt
readReg-words (μ _) v                       _ = tt
readReg-words (ν _ _) v                     _ = tt

sigop-output-below : ∀ (n : ℕ) {A B} (si : SigOpInfo A B) (ls : LocState FS)
                   → StoreWF n ls → sv-below n (exec-sigop-output si ls)
sigop-output-below n {A} {B} si ls wf = go (effect si)
  where
    aux : ∀ (mf : Maybe (FitsInReg B)) (ml : Maybe (ValueLocation FS))
        → sv-below n (pure-sigop-out-aux si ls mf ml)
    aux (just fitB) (just in-loc) = pure-out-val-below n si fitB (readTyped A in-loc ls) (readTyped-words wf A in-loc)
    aux (just fitB) nothing       = pure-out-val-below n si fitB (readReg-typed A (readReg (regs ls) Input1))
                                      (readReg-words A (readReg (regs ls) Input1) (wf-regs wf Input1))
    aux nothing     _             = wf-regs wf Output
    go : ∀ (e : EffectShape B) → sv-below n (exec-sigop-output-of e si ls)
    go Pure      = aux (fits-in-reg? B) (sv-as-loc (readReg (regs ls) Input1))
    go (Emits _) = unit-below n
    go (Halts _) = unit-below n
    go Answers   = call-below (fits-in-reg? B)
      where
        call-below : ∀ (mf : Maybe (FitsInReg B)) → sv-below n (call-sigop-val si ls mf)
        call-below (just f) = ans (call-sigop-dec si)
          where ans : ∀ d → sv-below n (call-sigop-ans si ls f d)
                ans (yes p) = at (decode-at (SigOpInfo.baseA si) (readReg (regs ls) Input1) ls)
                  where at : ∀ ma → sv-below n (call-sigop-ans-at si ls f p ma)
                        -- D397: the answer is read at the target
                        at (just _) = atTarget-word (fs-numerics FS) f _
                        at nothing  = unit-below n
                ans (no _)  = unit-below n
        call-below nothing  = wf-regs wf Output

------------------------------------------------------------------------
-- D451: A STRUCTURED ANSWER WRITTEN IN PLACE keeps the store well formed:
-- its words are its leaves (an `Int` a word, a tag none), at a location below.
------------------------------------------------------------------------
wf-zeros : ∀ {n ls} (k : ℕ) (loc : ValueLocation FS) → loc-below n loc
         → StoreWF n ls → StoreWF n (writeZeros k loc ls)
wf-zeros {n} zero    loc b wf = wf
wf-zeros {n} (suc k) loc b wf = wf-zeros k (sucLoc loc) (sucLoc-below n loc b) (wf-write-loc loc zero-word wf b 0<IMfs)

wf-writeTyped : ∀ {n ls} (A : Type) (v : ⟦ A ⟧) (loc : ValueLocation FS)
              → StoreWF n ls → loc-below n loc → Leaves IMfs A v
              → StoreWF n (writeTyped A v loc ls)
wf-writeTyped Unit         v        loc wf b l = wf
wf-writeTyped Int          v        loc wf b l = wf-write-loc loc (SV-Lit fits-int v) wf b l
wf-writeTyped Float        v        loc wf b l = wf-write-loc loc (SV-Lit fits-float v) wf b tt
wf-writeTyped {n} (A * B)  (x , y)  loc wf b (lx , ly) =
  wf-writeTyped B y (offsetLoc loc (tsize A)) (wf-writeTyped A x loc wf b lx) (offsetLoc-below n loc (tsize A) b) ly
wf-writeTyped {n} (A + B)  (inj₁ x) loc wf b l =
  wf-zeros ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize A) (offsetLoc loc (suc (tsize A))) (offsetLoc-below n loc (suc (tsize A)) b)
    (wf-writeTyped A x (sucLoc loc) (wf-write-loc loc (SV-Tag 0) wf b tt) (sucLoc-below n loc b) l)
wf-writeTyped {n} (A + B)  (inj₂ y) loc wf b l =
  wf-zeros ((tsize A Data.Nat.⊔ tsize B) Data.Nat.∸ tsize B) (offsetLoc loc (suc (tsize B))) (offsetLoc-below n loc (suc (tsize B)) b)
    (wf-writeTyped B y (sucLoc loc) (wf-write-loc loc (SV-Tag 1) wf b tt) (sucLoc-below n loc b) l)
wf-writeTyped (var _)      v        loc wf b l = wf
wf-writeTyped Void         v        loc wf b l = wf
wf-writeTyped (_ ⇒[ _ ] _) v        loc wf b l = wf
wf-writeTyped (μ _)        v        loc wf b l = wf
wf-writeTyped (ν _ _)      v        loc wf b l = wf

-- an answer the machine may hold: its leaves words
MLeaves : (B : Type) → Maybe ⟦ B ⟧ → Set
MLeaves B (just v) = Leaves IMfs B v
MLeaves B nothing  = ⊤

private
  res-just-leaves : ∀ {B : Type} (r : Res ⟦ B ⟧) → ResLeaves IMfs B r → MLeaves B (res-just r)
  res-just-leaves (returns v) l = l
  res-just-leaves stopped     _ = tt

  answer-leaves : ∀ {A B} (si : SigOpInfo A B) (ls : LocState FS) → fits-in-reg? B ≡ nothing
                → ∀ (e : EffectShape B) → MLeaves B (sigop-answer-of e si ls)
  answer-leaves {A} {B} si ls nf Pure = pure (decode-at (SigOpInfo.baseA si) (readReg (regs ls) Input1) ls)
    where pure : ∀ ma → MLeaves B (pure-ans-at si ma)
          pure (just a) = res-just-leaves (semM (fs-ffi FS) si (fs-numerics FS) a)
                            (semM-of-leaves (fs-numerics FS) (fs-ffi FS) (SigOpInfo.name si) (SigOpInfo.sem si) a nf)
          pure nothing  = tt
  answer-leaves {A} {B} si ls nf Answers = ans (call-sigop-dec si) (decode-at (SigOpInfo.baseA si) (readReg (regs ls) Input1) ls)
    where ans : ∀ d ma → MLeaves B (call-ans-at si ls d ma)
          ans (yes p) (just a) = atTarget-leaves (fs-numerics FS) B _
          ans (yes p) nothing  = tt
          ans (no _)  _        = tt
  answer-leaves si ls nf (Emits _) = tt
  answer-leaves si ls nf (Halts _) = tt

  store-at-wf : ∀ {n ls} {B : Type} (mf : Bool) → in-memory? B ≡ mf
              → ∀ (ml : Maybe (ValueLocation FS)) → mloc-below n ml
              → ∀ (ma : Maybe ⟦ B ⟧) → (fits-in-reg? B ≡ nothing → MLeaves B ma)
              → StoreWF n ls → StoreWF n (sigop-store-at mf ml ma ls)
  store-at-wf         false _  _          _ _        _ wf = wf
  store-at-wf {B = B} true  eq (just loc) b (just v) l wf = wf-writeTyped B v loc wf b (l (in-memory-nofit B eq))
  store-at-wf         true  _  (just loc) _ nothing  _ wf = wf
  store-at-wf         true  _  nothing    _ _        _ wf = wf

wf-sigop-store : ∀ {n ls} {A B} (si : SigOpInfo A B) → StoreWF n ls → StoreWF n (sigop-store si ls)
wf-sigop-store {n} {ls} {B = B} si wf =
  store-at-wf (in-memory? B) refl (sv-as-loc (readReg (regs ls) Output))
    (sv-as-loc-below n (readReg (regs ls) Output) (wf-regs wf Output))
    (sigop-answer si ls) (λ nf → answer-leaves si ls nf (effect si)) wf

-- the SigOp step: the stored state's memory, the old state's registers
-- (D769: the SigOp's register update, `sigop-regs`, changes validity bits only)
wf-write-reg-halt-on : ∀ {n ls ls₀} {A B} (si : SigOpInfo A B) (x : AbstractReg) (v : StoredValue FS) (b fl : Bool) (es : List SigOpEvent)
                     → StoreWF n ls → StoreWF n ls₀ → sv-below (n) v
                     → StoreWF n (record ls { regs = sigop-regs si (Registers.out-ok (regs ls)) (writeReg (regs ls) x v) ; stackMem = stackMem ls₀ ; heapMem = heapMem ls₀ ; halted = b ; faulted = fl ; ev-log = es })
wf-write-reg-halt-on {n} {ls} si x v b fl es wf wf₀ bv = record
  { wf-regs  = λ y → subst (sv-below n) (sym (sigop-regs-read si (Registers.out-ok (regs ls)) (writeReg (regs ls) x v) y)) (rw-below (n) (regs ls) x y v bv (wf-regs wf y))
  ; wf-heap  = wf-heap wf₀ ; wf-stack = wf-stack wf₀ ; wf-fresh = wf-fresh wf₀ }

------------------------------------------------------------------------
-- Slot loads (they thread `alloc` through, so they need their own shape).
------------------------------------------------------------------------
wf-slot-load-out : ∀ (mv : Maybe (StoredValue FS)) (ls : LocState FS) (alloc : AllocState {FS})
                 → StoreWF (next-heap-ref alloc) ls → svm-below (next-heap-ref alloc) mv
                 → StoreWF (next-heap-ref (proj₂ (exec-load-from-slot-with-value mv ls alloc)))
                           (proj₁ (exec-load-from-slot-with-value mv ls alloc))
                   × (next-heap-ref alloc
                      ≤ next-heap-ref (proj₂ (exec-load-from-slot-with-value mv ls alloc)))
wf-slot-load-out (just v) ls alloc wf b = wf-write-reg Output v wf b , ≤-refl
wf-slot-load-out nothing  ls alloc wf _ = wf-fault wf , ≤-refl

wf-slot-load-in1 : ∀ (mv : Maybe (StoredValue FS)) (ls : LocState FS) (alloc : AllocState {FS})
                 → StoreWF (next-heap-ref alloc) ls → svm-below (next-heap-ref alloc) mv
                 → StoreWF (next-heap-ref (proj₂ (exec-restore-input-with-value mv ls alloc)))
                           (proj₁ (exec-restore-input-with-value mv ls alloc))
                   × (next-heap-ref alloc
                      ≤ next-heap-ref (proj₂ (exec-restore-input-with-value mv ls alloc)))
wf-slot-load-in1 (just v) ls alloc wf b = wf-write-reg Input1 v wf b , ≤-refl
wf-slot-load-in1 nothing  ls alloc wf _ = wf-fault wf , ≤-refl

------------------------------------------------------------------------
-- THE INVARIANT IS PRESERVED, bundled with frontier monotonicity.
------------------------------------------------------------------------
Preserves : (ls : LocState FS) (alloc : AllocState {FS})
          → LocState FS × AllocState {FS} → Set
Preserves ls alloc (ls' , alloc') =
  StoreWF (next-heap-ref alloc') ls' × (next-heap-ref alloc ≤ next-heap-ref alloc')

-- D113/D054: the machine materialises a literal at its own width (`fromℤ`)
lit-word : ∀ {A} (p : FitsInReg A) (v : LitPayload p) → LitWord IMfs p (lit-value p v)
lit-word fits-int   z = WidthLaws.fromℤ-in-range (8 Data.Nat.* FrameSemantics.frame-word FS) z
  where import Data.Nat
lit-word fits-float d = tt

-- D527: a load or a store keeps the store well-formed, by its operand and
-- whichever registers it uses
wf-src : ∀ (src : Src) (r : AbstractReg) (ls : LocState FS) (alloc : AllocState {FS})
       → StoreWF (next-heap-ref alloc) ls → StoreWF (next-heap-ref alloc) (load-src src r ls alloc)
wf-src (s-reg r′) r ls alloc wf = record
  { wf-regs  = λ y → subst (sv-below (next-heap-ref alloc)) (sym (mv-reg-read (regs ls) r′ r y))
                       (rw-below (next-heap-ref alloc) (regs ls) r y (readReg (regs ls) r′) (wf-regs wf r′) (wf-regs wf y))
  ; wf-heap  = wf-heap wf ; wf-stack = wf-stack wf ; wf-fresh = wf-fresh wf }
wf-src (s-word (p-slot k)) r ls alloc wf =
  wf-slot-load r (readLoc ls (AtStack (current-frame alloc) k)) wf (readLoc-below (AtStack (current-frame alloc) k) wf)
wf-src (s-word (p-at r′ k)) r ls alloc wf =
  wf-load-at-resolved k r (frame-gate alloc k (sv-as-loc (readReg (regs ls) r′))) wf
    (gate-below (next-heap-ref alloc) alloc k (sv-as-loc (readReg (regs ls) r′)) (sv-as-loc-below (next-heap-ref alloc) (readReg (regs ls) r′) (wf-regs wf r′)))
wf-src (s-word (p-rec k)) r ls alloc wf = wf-rec-load r k (rec-gate alloc k) wf
wf-src (s-addr-slot k) r ls alloc wf = wf-write-reg r (SV-Ptr (AtStack (current-frame alloc) k)) wf tt
wf-src (s-addr-at r′ k) r ls alloc wf =
  wf-addr-at-resolved r (AllocState.block-size alloc) k (heap-gate (sv-as-loc (readReg (regs ls) r′))) wf
    (heap-gate-below (next-heap-ref alloc) (sv-as-loc (readReg (regs ls) r′)) (sv-as-loc-below (next-heap-ref alloc) (readReg (regs ls) r′) (wf-regs wf r′)))
wf-src (s-tag n) r ls alloc wf = wf-write-reg r (SV-Tag n) wf tt
-- D113: `exec-abstract` MATERIALISES the literal (`lit-value`), so the cell
-- holds the target's representation, not the payload. Mirrors the machine.
wf-src (s-const p v) r ls alloc wf = wf-write-reg r (SV-Lit p (lit-value p v)) wf (lit-word p v)
wf-src (s-code ℓ) r ls alloc wf = wf-write-reg r (SV-Code ℓ) wf tt

wf-place : ∀ (r : AbstractReg) (pl : Place) (ls : LocState FS) (alloc : AllocState {FS})
         → StoreWF (next-heap-ref alloc) ls → StoreWF (next-heap-ref alloc) (store-place r pl ls alloc)
wf-place r (p-slot k) ls alloc wf =
  wf-write-loc (AtStack (current-frame alloc) k) (readReg (regs ls) r) wf tt (wf-regs wf r)
wf-place r (p-at r′ k) ls alloc wf =
  wf-store-at-resolved (live-size alloc) k (frame-gate alloc k (sv-as-loc (readReg (regs ls) r′))) (readReg (regs ls) r) wf
    (gate-below (next-heap-ref alloc) alloc k (sv-as-loc (readReg (regs ls) r′)) (sv-as-loc-below (next-heap-ref alloc) (readReg (regs ls) r′) (wf-regs wf r′))) (wf-regs wf r)
wf-place r (p-rec k) ls alloc wf =
  wf-rec-store k (rec-gate alloc k) (reg-ok (regs ls) r) (readReg (regs ls) r) wf (rec-below (next-heap-ref alloc) k) (wf-regs wf r)

-- D813: `l-link` stores the record's head word, a heap word, at the free cell's link: the head below the
-- frontier (a well-formed record word), the cell a gated heap location of a register's pointer
wf-link-val : ∀ {n ls} (r : AbstractReg) (mv : Maybe (StoredValue FS)) (bs : ℕ → ℕ)
            → StoreWF n ls → svm-below n mv → StoreWF n (linkVal r mv ls bs)
wf-link-val {n} {ls} r (just v) bs wf bv =
  guard-keeps (StoreWF n) (reg-rd ls r) ls _ (wf-fault wf)
    (wf-store-at-resolved bs free-link (heap-gate (sv-as-loc (readReg (regs ls) r))) v wf
      (heap-gate-below n (sv-as-loc (readReg (regs ls) r)) (sv-as-loc-below n (readReg (regs ls) r) (wf-regs wf r))) bv)
wf-link-val r nothing bs wf _ = wf-fault wf

wf-link : ∀ {n ls} (r : AbstractReg) h (mloc : Maybe (ValueLocation FS)) (bs : ℕ → ℕ)
        → StoreWF n ls → mloc-below n mloc → StoreWF n (linkRec r h mloc ls bs)
wf-link r h (just loc) bs wf _ = wf-link-val r (readLoc _ loc) bs wf (readLoc-below loc wf)
wf-link r h nothing    bs wf _ = wf-fault wf

-- (the hand-gap sweep S3) `l-next` stores the block's link, a heap word, at the record's word
wf-next : ∀ {n ls} (r : AbstractReg) (g : Maybe (ValueLocation FS)) → StoreWF n ls → mloc-below n g → StoreWF n (nextRec r g ls)
wf-next {n} {ls} r g wf bl = guard-keeps (StoreWF n) (reg-rd ls r) ls _ (wf-fault wf) (at (heap-gate (sv-as-loc (readReg (regs ls) r))))
  where
    val : ∀ mv → svm-below n mv → StoreWF n (nextVal g mv ls)
    val (just v) bv = wf-store-resolved g v wf bl bv
    val nothing  _  = wf-fault wf
    at : ∀ ml → StoreWF n (nextAt g ml ls)
    at (just loc) = val (readLoc ls (offsetLoc loc free-link)) (readLoc-below (offsetLoc loc free-link) wf)
    at nothing    = wf-fault wf

------------------------------------------------------------------------
-- ★ D628/D635: a register SigOp's answer is below the frontier. Its operands' words are (a register's,
-- or a word in memory: a cell of a well-formed store), so their decoding's `Int` leaves are words, so
-- the SigOp's answer is one (`semM-of-word`); an argument that does not decode answers the sentinel.
------------------------------------------------------------------------
WsBelow : ℕ → List (StoredValue FS) → Set
WsBelow n []       = ⊤
WsBelow n (w ∷ ws) = sv-below n w × WsBelow n ws

WsM : ℕ → Maybe (List (StoredValue FS)) → Set
WsM n (just ws) = WsBelow n ws
WsM n nothing   = ⊤

DecOK : ℕ → ∀ {A : Type} → Maybe (⟦ A ⟧ × List (StoredValue FS)) → Set
DecOK n {A} (just (a , ws)) = Words IMfs A a × WsBelow n ws
DecOK n     nothing         = ⊤

private
  atWord-below : ∀ {n} (ls : LocState FS) (k : ℕ) (v : StoredValue FS) → StoreWF n ls → svm-below n (atWord ls k v)
  atWord-below ls k (SV-Ptr (AtStack f j))  wf = wf-stack wf f (k Data.Nat.+ j)
  atWord-below ls k (SV-Ptr (AtDynamic hl)) wf = wf-heap wf (offsetHL hl k)
  atWord-below ls k (SV-Tag _)              wf = tt
  atWord-below ls k (SV-Lit _ _)            wf = tt
  atWord-below ls k (SV-Code _)             wf = tt

  ifRd-below : ∀ {n} b (m : Maybe (StoredValue FS)) → svm-below n m → svm-below n (ifRd b m)
  ifRd-below true  m p = p
  ifRd-below false m p = tt

-- an operand's word is below (also a compare-and-branch's, at the arch layer)
opnd-below : ∀ {n} (ls : LocState FS) (o : ROpnd) → StoreWF n ls → svm-below n (opndWord ls o)
opnd-below ls (ro-reg r)  wf = ifRd-below (regRd ls r) _ (wf-regs wf r)
opnd-below ls (ro-at r k) wf = ifRd-below (regRd ls r) _ (atWord-below ls k (readReg (regs ls) r) wf)
opnd-below ls (ro-lit n)  wf = atTarget-word (fs-numerics FS) {Int} fits-int n

private
  cons-below : ∀ {n} (mw : Maybe (StoredValue FS)) (mws : Maybe (List (StoredValue FS)))
             → svm-below n mw → WsM n mws → WsM n (consW mw mws)
  cons-below (just w) (just ws) b bs = b , bs
  cons-below (just w) nothing   b bs = tt
  cons-below nothing  _         b bs = tt

  words-below : ∀ {n} (ls : LocState FS) (os : List ROpnd) → StoreWF n ls → WsM n (opndWords ls os)
  words-below ls []       wf = tt
  words-below ls (o ∷ os) wf = cons-below (opndWord ls o) (opndWords ls os) (opnd-below ls o wf) (words-below ls os wf)

  dec-pair2 : ∀ {n A B} (a : ⟦ A ⟧) → Words IMfs A a → (mb : Maybe (⟦ B ⟧ × List (StoredValue FS)))
            → DecOK n {B} mb → DecOK n {A * B} (decPair2 a mb)
  dec-pair2 a wa (just (b , ws)) (wb , bs) = (wa , wb) , bs
  dec-pair2 a wa nothing         _         = tt

  dec-ok : ∀ {n A} (b : Base ∅ₖ A) (ws : List (StoredValue FS)) → WsBelow n ws → DecOK n {A} (decodeWs b ws)
  dec-pair : ∀ {n A B} (br : Base ∅ₖ B) (ma : Maybe (⟦ A ⟧ × List (StoredValue FS)))
           → DecOK n {A} ma → DecOK n {A * B} (decPair (decodeWs br) ma)
  dec-ok (b-var _)   ws bs = tt
  dec-ok b-Unit      ws bs = tt , bs
  dec-ok b-Void      ws bs = tt
  dec-ok b-Int       []                          bs       = tt
  dec-ok b-Int       (SV-Lit fits-int v ∷ ws)    (b , bs) = b , bs
  dec-ok b-Int       (SV-Lit fits-float _ ∷ ws)  bs       = tt
  dec-ok b-Int       (SV-Ptr _ ∷ ws)             bs       = tt
  dec-ok b-Int       (SV-Tag _ ∷ ws)             bs       = tt
  dec-ok b-Int       (SV-Code _ ∷ ws)            bs       = tt
  dec-ok b-Float     []                          bs       = tt
  dec-ok b-Float     (SV-Lit fits-float v ∷ ws)  (_ , bs) = tt , bs
  dec-ok b-Float     (SV-Lit fits-int _ ∷ ws)    bs       = tt
  dec-ok b-Float     (SV-Ptr _ ∷ ws)             bs       = tt
  dec-ok b-Float     (SV-Tag _ ∷ ws)             bs       = tt
  dec-ok b-Float     (SV-Code _ ∷ ws)            bs       = tt
  dec-ok (b-* bl br) ws bs = dec-pair br (decodeWs bl ws) (dec-ok bl ws bs)
  dec-ok (b-+ _ _)   ws bs = tt
  dec-pair br (just (a , ws)) (wa , bs) = dec-pair2 a wa (decodeWs br ws) (dec-ok br ws bs)
  dec-pair br nothing         _         = tt

  dec-okM : ∀ {n A} (b : Base ∅ₖ A) (mws : Maybe (List (StoredValue FS))) → WsM n mws → DecOK n {A} (decodeM b mws)
  dec-okM b (just ws) bs = dec-ok b ws bs
  dec-okM b nothing   _  = tt

  rres-below : ∀ (n : ℕ) {B} (fitB : FitsInReg B) (r : Res ⟦ B ⟧) → ResWord IMfs fitB r → sv-below n (rSigopRes fitB r)
  rres-below n fitB (returns v) w = w
  rres-below n fitB stopped     _ = unit-below n

  rsig-below : ∀ (n : ℕ) {A B} (si : SigOpInfo A B) (e : EffectShape B) (mf : Maybe (FitsInReg B))
             (md : Maybe (⟦ A ⟧ × List (StoredValue FS))) → DecOK n {A} md → sv-below n (rSigopVal si e mf md)
  rsig-below n si Pure      (just fitB) (just (a , _)) (w , _) =
    rres-below n fitB (semM (fs-ffi FS) si (fs-numerics FS) a)
      (semM-of-word (fs-numerics FS) (fs-ffi FS) (SigOpInfo.name si) (SigOpInfo.sem si) fitB a w)
  rsig-below n si Pure      (just fitB) nothing        _ = unit-below n
  rsig-below n si Pure      nothing     md             _ = unit-below n
  rsig-below n si (Emits _) mf          md             _ = unit-below n
  rsig-below n si (Halts _) mf          md             _ = unit-below n
  rsig-below n si Answers   mf          md             _ = unit-below n

------------------------------------------------------------------------
-- ★ D633: the chain free keeps the store well formed: each step frees one block (as `instr-free-heap`),
-- a fault only halts; the frontier stays
------------------------------------------------------------------------
wf-free : ∀ (v : StoredValue FS) (ls : LocState FS) (alloc : AllocState {FS})
        → StoreWF (next-heap-ref alloc) ls → StoreWF (next-heap-ref alloc) (proj₁ (freeBlock v ls alloc))
wf-free v ls alloc wf =
  record { wf-regs  = wf-regs wf
         ; wf-heap  = λ hl → freeMem-keeps (svm-below (next-heap-ref alloc)) v (heapMem ls) hl tt (wf-heap wf hl)
         ; wf-stack = wf-stack wf
         ; wf-fresh = λ hl le → freeMem-keeps (λ m → m ≡ nothing) v (heapMem ls) hl refl (wf-fresh wf hl le) }

wf-chainFree : ∀ (n f : ℕ) (v l : StoredValue FS) (ls : LocState FS) (alloc : AllocState {FS})
             → StoreWF (next-heap-ref alloc) ls → Preserves ls alloc (chainFree n f v l ls alloc)
wf-chainStep : ∀ (n f : ℕ) (v l : StoredValue FS) (g b : Bool) (mn : Maybe (StoredValue FS)) (ls : LocState FS)
               (alloc : AllocState {FS}) → StoreWF (next-heap-ref alloc) ls → Preserves ls alloc (chainStep n f v l g b mn ls alloc)
wf-chainFree n zero    v l ls alloc wf = wf-fault wf , ≤-refl
wf-chainFree n (suc f) v l ls alloc wf =
  wf-chainStep n f v l (baseOk n v alloc) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v ls) ls alloc wf
wf-chainStep n f v l false b     mn        ls alloc wf = wf-fault wf , ≤-refl
wf-chainStep n f v l true  true  mn        ls alloc wf = wf-free v ls alloc wf , ≤-refl
wf-chainStep n f v l true  false (just nx) ls alloc wf =
  wf-chainFree n f nx l (proj₁ (freeBlock v ls alloc)) (proj₂ (freeBlock v ls alloc)) (wf-free v ls alloc wf)
wf-chainStep n f v l true  false nothing   ls alloc wf = wf-fault wf , ≤-refl

-- (decision b) a register SigOp's kill touches the bits alone, so the words are as well formed as before it
wf-rkill : ∀ {n} {ls : LocState FS} k → StoreWF n ls → StoreWF n (record ls { regs = rkill k (regs ls) })
wf-rkill {n} {ls} k wf = record { wf-regs = λ r → subst (sv-below n) (sym (rkill-read k (regs ls) r)) (wf-regs wf r) ; wf-heap = λ hl → wf-heap wf hl ; wf-stack = λ f j → wf-stack wf f j ; wf-fresh = λ hl le → wf-fresh wf hl le }

-- a fresh block handed out, its address in a register
wf-fresh-block : ∀ ar n (ls : LocState FS) (alloc : AllocState {FS}) → StoreWF (next-heap-ref alloc) ls
               → Preserves ls alloc (exec-abstract (instr-alloc-heap ar n) ls alloc)
wf-fresh-block ar n ls alloc wf =
  record
    { wf-regs = λ y → rw-below (suc (next-heap-ref alloc)) (dropScratch ar (regs ls)) ar y
                        (SV-Ptr (AtDynamic (heap-loc (mkHeapRef (next-heap-ref alloc)) 0)))
                        ≤-refl (subst (sv-below (suc (next-heap-ref alloc))) (sym (Once.CCC.Machine.DropScratch.drop-read ar (regs ls) y))
                                 (sv-mono (readReg (regs ls) y) (n≤1+n (next-heap-ref alloc)) (wf-regs wf y)))
    ; wf-heap = λ hl → svm-mono (heapMem ls hl) (n≤1+n (next-heap-ref alloc)) (wf-heap wf hl)
    ; wf-stack = λ f k → svm-mono (stackMem ls f k) (n≤1+n (next-heap-ref alloc)) (wf-stack wf f k)
    ; wf-fresh = λ hl le → wf-fresh wf hl (≤-trans (n≤1+n (next-heap-ref alloc)) le)
    } , n≤1+n (next-heap-ref alloc)

mutual
  wf-abstract : ∀ (i : AbstractInstr) (ls : LocState FS) (alloc : AllocState {FS})
              → StoreWF (next-heap-ref alloc) ls → Preserves ls alloc (exec-abstract i ls alloc)
  -- Plan 0.63: the frame ops no longer touch the LocState at all (the
  -- `stackSlot` mirror is gone), so these are the identity on the store.
  -- D470: a free clears its block's cells — an empty cell points nowhere and is fresh
  wf-abstract (instr-load src r) ls alloc wf =
    guard-keeps (StoreWF (next-heap-ref alloc)) (load-ok? src r ls) ls (load-src src r ls alloc) (wf-fault wf) (wf-src src r ls alloc wf) , ≤-refl
  wf-abstract (instr-store r pl) ls alloc wf =
    guard-keeps (StoreWF (next-heap-ref alloc)) (store-ok? r pl ls) ls (store-place r pl ls alloc) (wf-fault wf) (wf-place r pl ls alloc wf) , ≤-refl
  wf-abstract (instr-free-heap n) ls alloc wf =
    record { wf-regs  = wf-regs wf
           ; wf-heap  = λ hl → freeMem-keeps (svm-below (next-heap-ref alloc)) (readReg (regs ls) Input1) (heapMem ls) hl tt (wf-heap wf hl)
           ; wf-stack = wf-stack wf
           ; wf-fresh = λ hl le → freeMem-keeps (λ m → m ≡ nothing) (readReg (regs ls) Input1) (heapMem ls) hl refl (wf-fresh wf hl le) } , ≤-refl
  wf-abstract (instr-room n) ls alloc wf = wf , ≤-refl
  wf-abstract instr-call-closure ls alloc wf = wf , ≤-refl
  wf-abstract (instr-sigop si) ls alloc wf =
    wf-write-reg-halt-on si Output (exec-sigop-output si ls) (exec-sigop-halts si ls ∨ not (sigop-gate alloc si ls)) (exec-sigop-faults si ls ∨ (not (sigop-gate alloc si ls) ∨ LocState.faulted ls)) (ev-log ls ++ sigop-events si ls) wf
      (wf-sigop-store si wf) (sigop-output-below (next-heap-ref alloc) si ls wf) , ≤-refl
  wf-abstract instr-save-closure-reg ls alloc wf = wf , ≤-refl
  -- THE ALLOCATION: the fresh block is handed out (its ref is the OLD frontier,
  -- so it is below the NEW one), and every pre-existing value stays below by
  -- monotonicity. `wf-fresh` shrinks to the cells beyond the new frontier.
  wf-abstract (instr-alloc-heap ar n) ls alloc wf = wf-fresh-block ar n ls alloc wf
  wf-abstract (instr-list (l-take d n)) ls alloc wf = wf-write-reg d (SV-Tag 0) wf tt , ≤-refl
  wf-abstract (instr-list (l-give r n)) ls alloc wf = wf , ≤-refl
  wf-abstract (instr-list (l-bump r n)) ls alloc wf = wf-fresh-block r n ls alloc wf
  wf-abstract (instr-list (l-bumpt r n)) ls alloc wf = wf-fresh-block r n ls alloc wf
  wf-abstract (instr-list l-fits) ls alloc wf = wf , ≤-refl
  wf-abstract (instr-list (l-room n)) ls alloc wf = wf , ≤-refl
  wf-abstract (instr-list (l-link r h)) ls alloc wf = wf-link r h (rec-gate alloc h) (live-size alloc) wf (rec-below (next-heap-ref alloc) h) , ≤-refl
  wf-abstract (instr-list (l-next r h)) ls alloc wf = wf-next r (rec-gate alloc h) wf (rec-below (next-heap-ref alloc) h) , ≤-refl
  wf-abstract (instr-reg-op (r-bit d)) ls alloc wf =
    wf-write-reg d (sv-nz (readReg (regs ls) d)) wf (sv-nz-below (next-heap-ref alloc) (readReg (regs ls) d)) , ≤-refl
  wf-abstract (instr-reg-op out-nz) ls alloc wf =
    wf-write-reg Output (sv-nz (readReg (regs ls) Output)) wf
      (sv-nz-below (next-heap-ref alloc) (readReg (regs ls) Output)) , ≤-refl
  wf-abstract (instr-reg-op out-z) ls alloc wf =
    wf-write-reg Output (sv-z (readReg (regs ls) Output)) wf
      (sv-z-below (next-heap-ref alloc) (readReg (regs ls) Output)) , ≤-refl
  -- the ghost drop: no word changes
  wf-abstract (instr-reg-op (r-dead d)) ls alloc wf =
    record { wf-regs = λ y → subst (sv-below (next-heap-ref alloc)) (sym (Once.CCC.Machine.DropScratch.drop-read d (regs ls) y)) (wf-regs wf y)
           ; wf-heap = wf-heap wf ; wf-stack = wf-stack wf ; wf-fresh = wf-fresh wf } , ≤-refl
  wf-abstract (instr-ctrl c) ls alloc wf = wf , ≤-refl
  wf-abstract (instr-reg-op (r-sigop {B = B} si as d)) ls alloc wf =
    wf-write-reg d _ (wf-rkill (FrameSemantics.fs-rkill FS si (ropndLits as)) wf) (rsig-below (next-heap-ref alloc) si (effect si) (fits-in-reg? B) (decodeM (SigOpInfo.baseA si) (opndWords ls as))
                          (dec-okM (SigOpInfo.baseA si) (opndWords ls as) (words-below ls as wf))) , ≤-refl
  wf-abstract (instr-free-chain n f l) ls alloc wf =
    wf-chainFree n (suc (next-heap-ref alloc)) (readReg (regs ls) f) (readReg (regs ls) l) ls alloc wf

  wf-trace : ∀ (t : AbstractTrace) (ls : LocState FS) (alloc : AllocState {FS})
           → StoreWF (next-heap-ref alloc) ls → Preserves ls alloc (exec-trace t ls alloc)
  wf-trace [] ls alloc wf = wf , ≤-refl
  wf-trace (i ∷ is) ls alloc wf with halted ls
  ... | true  = wf , ≤-refl
  ... | false =
    let step = wf-abstract i ls alloc wf
        rest = wf-trace is (proj₁ (exec-abstract i ls alloc)) (proj₂ (exec-abstract i ls alloc))
                        (proj₁ step)
    in proj₁ rest , ≤-trans (proj₂ step) (proj₂ rest)

------------------------------------------------------------------------
-- Lifted to the FLAT machine: the same invariant, indexed by a FlatState.
------------------------------------------------------------------------
FlatWF : FlatState → Set
FlatWF fs = StoreWF (next-heap-ref (falloc fs)) (floc fs)

wf-jump : ∀ (mpc : Maybe ℕ) (fs : FlatState) → FlatWF fs → FlatWF (do-jump mpc fs)
wf-jump (just pc') fs wf = wf
wf-jump nothing    fs wf = wf-halt wf

wf-branch : ∀ (b : Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState)
          → FlatWF fs → FlatWF (do-branch b m prog fs)
wf-branch true  m prog fs wf = wf-jump (find-label prog m) fs wf
wf-branch false m prog fs wf = wf

-- D367: the guarded tag branch and `out-nz` — the halt arm touches nothing.
wf-test : ∀ (mb : Maybe Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState)
        → FlatWF fs → FlatWF (do-branch-test mb m prog fs)
wf-test (just b) m prog fs wf = wf-branch b m prog fs wf
wf-test nothing  m prog fs wf = wf-fault wf

wf-nz : ∀ (v : StoredValue FS) (fs : FlatState) → FlatWF fs → FlatWF (do-nz v fs)
wf-nz (SV-Lit fits-int _)   fs wf = straight-keeps FlatWF (instr-reg-op out-nz) fs (proj₁ (wf-abstract (instr-reg-op out-nz) (floc fs) (falloc fs) wf)) (wf-fault wf)
wf-nz (SV-Lit fits-float _) fs wf = wf-fault wf
wf-nz (SV-Tag _)            fs wf = wf-fault wf
wf-nz (SV-Ptr _)            fs wf = wf-fault wf
wf-nz (SV-Code _)           fs wf = wf-fault wf

-- Plan 0.63: a RETURN releases the body's frame and pops the ghost return
-- stack (or halts on an empty one). Neither touches the STORE; the frame
-- move is invisible to `StoreWF`, which is indexed by the allocation
-- FRONTIER and quantifies over all frames — only the frontier term has to
-- be transported through `leave-frame`, exactly as the dealloc-stack
-- clause below does.
wf-ret : ∀ (b : ℕ) (r : List ℕ) (fs : FlatState) → FlatWF fs → FlatWF (do-ret b r fs)
wf-ret b r fs wf =
  do-ret-keeps FlatWF b r fs (wf-fault wf)
    (λ _ _ _ _ → subst (λ n → StoreWF n (floc fs)) (sym (leave-frame-heap-ref (falloc fs))) wf)

-- `grow-frame` is a plain record update on the frame fields, so the frontier is
-- unchanged definitionally. Plan 0.54 rung D: `do-thunk` now also CLEARS the
-- entered frame's slots, which the store invariant survives trivially — every
-- field but `wf-stack` is untouched, and `wf-stack` is a BELOW-bound on each
-- cell, which `nothing` satisfies vacuously (`svm-below _ nothing = ⊤`).
wf-thunk : ∀ (b : ℕ) (fs : FlatState) → FlatWF fs → FlatWF (do-thunk b fs)
wf-thunk b fs wf = record
  { wf-regs  = wf-regs wf
  ; wf-heap  = wf-heap wf
  ; wf-stack = cleared
  ; wf-fresh = wf-fresh wf }
  where
    cleared : ∀ (f : Frame) (k : Slot)
            → svm-below (next-heap-ref (falloc fs))
                (stackMem (floc (do-thunk b fs)) f k)
    cleared f k with (FrameSemantics.shift-frame FS (current-frame (falloc fs)) b) ≟F f | Data.Nat.Properties._<?_ k b
    ... | yes _ | yes _ = tt
    ... | yes _ | no  _ = wf-stack wf f k
    ... | no  _ | _     = wf-stack wf f k

-- D092: THE CALL. It writes NO store — the return address goes on the ghost
-- `fret`, and `enter-call` is a record update on the frame fields, so the
-- allocation frontier `StoreWF` is indexed by is unchanged definitionally. The
-- malformed rows halt. Both outcomes come from the machine's own read-back
-- (`callView`), so the twelve-row dispatch is not repeated here.
wf-call : ∀ (prog : AbstractTrace) (fs : FlatState) → FlatWF fs → FlatWF (do-call prog fs)
wf-call prog fs wf = go (callView prog fs)
  where go : CallPost prog fs → FlatWF (do-call prog fs)
        go (cp-fault e) rewrite e = wf-fault wf
        go (cp-enter ℓ j hl ce he fq e) rewrite e = wf

-- D245: a DIRECT call is the same transfer with the target named statically.
wf-call-at : ∀ (mj : Maybe ℕ) (fs : FlatState) → FlatWF fs → FlatWF (do-call-at mj fs)
wf-call-at (just j) fs wf = wf
wf-call-at nothing  fs wf = wf-fault wf

-- D097: THE CLOSURE REGISTER STAYS BELOW THE FRONTIER. `fclosure` is a
-- `FlatState` field, so `StoreWF` (indexed by the `LocState`) says nothing
-- about it — and the correspondence now needs it: the register's ENCODING has
-- to survive an allocation extending the heap view, and `enc-ext` asks exactly
-- this. It changes at ONE instruction (`instr-save-closure-reg`, to `Input1`,
-- which `wf-regs` covers) and the frontier only ever grows, so every other row
-- is `sv-mono` over `wf-abstract`'s own monotonicity component.
cl-jump : ∀ (mpc : Maybe ℕ) (fs : FlatState)
        → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
        → sv-below (next-heap-ref (falloc (do-jump mpc fs))) (fclosure (do-jump mpc fs))
cl-jump (just pc') fs b = b
cl-jump nothing    fs b = b

cl-branch : ∀ (c : Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState)
          → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
          → sv-below (next-heap-ref (falloc (do-branch c m prog fs))) (fclosure (do-branch c m prog fs))
cl-branch true  m prog fs b = cl-jump (find-label prog m) fs b
cl-branch false m prog fs b = b

cl-test : ∀ (mb : Maybe Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState)
        → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
        → sv-below (next-heap-ref (falloc (do-branch-test mb m prog fs))) (fclosure (do-branch-test mb m prog fs))
cl-test (just c) m prog fs b = cl-branch c m prog fs b
cl-test nothing  m prog fs b = b

cl-nz : ∀ (v : StoredValue FS) (fs : FlatState) → FlatWF fs
      → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
      → sv-below (next-heap-ref (falloc (do-nz v fs))) (fclosure (do-nz v fs))
cl-nz (SV-Lit fits-int _)   fs wf b = straight-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) (instr-reg-op out-nz) fs (sv-mono (fclosure fs) (proj₂ (wf-abstract (instr-reg-op out-nz) (floc fs) (falloc fs) wf)) b) b
cl-nz (SV-Lit fits-float _) fs wf b = b
cl-nz (SV-Tag _)            fs wf b = b
cl-nz (SV-Ptr _)            fs wf b = b
cl-nz (SV-Code _)           fs wf b = b

cl-ret : ∀ (bb : ℕ) (r : List ℕ) (fs : FlatState)
       → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
       → sv-below (next-heap-ref (falloc (do-ret bb r fs))) (fclosure (do-ret bb r fs))
cl-ret bb r fs b =
  do-ret-keeps (λ s → sv-below (next-heap-ref (falloc s)) (fclosure s)) bb r fs b
    (λ _ _ _ _ → subst (λ n → sv-below n (fclosure fs)) (sym (leave-frame-heap-ref (falloc fs))) b)

cl-call : ∀ (prog : AbstractTrace) (fs : FlatState)
        → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
        → sv-below (next-heap-ref (falloc (do-call prog fs))) (fclosure (do-call prog fs))
cl-call prog fs b = go (callView prog fs)
  where go : CallPost prog fs
           → sv-below (next-heap-ref (falloc (do-call prog fs))) (fclosure (do-call prog fs))
        go (cp-fault e) rewrite e = b
        go (cp-enter ℓ j hl ce he fq e) rewrite e = b

cl-call-at : ∀ (mj : Maybe ℕ) (fs : FlatState)
           → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
           → sv-below (next-heap-ref (falloc (do-call-at mj fs))) (fclosure (do-call-at mj fs))
cl-call-at (just j) fs b = b
cl-call-at nothing  fs b = b

-- B1.7b (D458): a slot instruction's step is the plain one or, out of the
-- frame, the fault; both keep the store well formed and the closure below
wf-slot : ∀ (i : AbstractInstr) (fs : FlatState) → FlatWF fs → FlatWF (flat-step-straight i fs)
wf-slot i fs wf = straight-keeps FlatWF i fs (proj₁ (wf-abstract i (floc fs) (falloc fs) wf)) (wf-fault wf)

cl-slot : ∀ (i : AbstractInstr) (fs : FlatState) → FlatWF fs
        → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
        → sv-below (next-heap-ref (falloc (flat-step-straight i fs))) (fclosure (flat-step-straight i fs))
cl-slot i fs wf b = straight-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) i fs
                      (sv-mono (fclosure fs) (proj₂ (wf-abstract i (floc fs) (falloc fs) wf)) b) b

-- a word pushed (plan 0.159): the one slot of the frame entered; and a word popped
wf-push : ∀ v fs → sv-below (next-heap-ref (falloc fs)) v → FlatWF fs → FlatWF (push-word v fs)
wf-push v fs bv wf = wf-write-stack (current-frame (enter-frame 1 (falloc fs))) 0 v wf bv

wf-pop-mem : ∀ {n ls} r (mv : Maybe (StoredValue FS)) → StoreWF n ls → svm-below n mv → StoreWF n (pop-mem r mv ls)
wf-pop-mem r (just v) wf bv = wf-write-reg r v wf bv
wf-pop-mem r nothing  wf _  = wf-fault wf

cl-step : ∀ (i : AbstractInstr) (prog : AbstractTrace) (fs : FlatState) → FlatWF fs
        → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
        → sv-below (next-heap-ref (falloc (flat-exec-instr i prog fs)))
                   (fclosure (flat-exec-instr i prog fs))
cl-step (instr-load src r) prog fs wf b = cl-slot (instr-load src r) fs wf b
cl-step (instr-store r pl) prog fs wf b = cl-slot (instr-store r pl) fs wf b
cl-step (instr-ctrl (c-label m))               prog fs wf b = b
cl-step (instr-ctrl (c-entry m bb))            prog fs wf b = b
cl-step (instr-ctrl (c-start bb rsv))            prog fs wf b = b
cl-step (instr-ctrl c-leave)                  prog fs wf b = b
cl-step (instr-ctrl (c-call-fn f))             prog fs wf b = cl-call-at (find-fn prog f) fs b
cl-step (instr-ctrl (c-ret bb))                prog fs wf b = cl-ret bb (fret fs) fs b
cl-step (instr-ctrl (c-jmp m))                 prog fs wf b = cl-jump (find-label prog m) fs b
cl-step (instr-ctrl (c-branch-tag-zero m))     prog fs wf b =
  cl-test (tag-test (flat-read-tag (falloc fs) (floc fs))) m prog fs b
cl-step instr-call-closure                     prog fs wf b = cl-call prog fs b
-- the ONE writer: the register takes `Input1`, whose bound is `wf-regs`
cl-step instr-save-closure-reg                 prog fs wf b = save-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) (regRd (floc fs) Input1) fs (wf-regs wf Input1) b
cl-step (instr-sigop si)         prog fs wf b = sv-mono (fclosure fs) (proj₂ (wf-abstract (instr-sigop si) (floc fs) (falloc fs) wf)) b
cl-step (instr-alloc-heap ar k)     prog fs wf b = straight-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) (instr-alloc-heap ar k) fs (sv-mono (fclosure fs) (proj₂ (wf-abstract (instr-alloc-heap ar k) (floc fs) (falloc fs) wf)) b) b
cl-step (instr-reg-op out-nz)    prog fs wf b = cl-nz (readReg (regs (floc fs)) Output) fs wf b
cl-step (instr-reg-op (r-dead d₀)) prog fs wf b = straight-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) (instr-reg-op (r-dead d₀)) fs (sv-mono (fclosure fs) (proj₂ (wf-abstract (instr-reg-op (r-dead d₀)) (floc fs) (falloc fs) wf)) b) b
cl-step (instr-reg-op out-z)     prog fs wf b = straight-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) (instr-reg-op out-z) fs (sv-mono (fclosure fs) (proj₂ (wf-abstract (instr-reg-op out-z) (floc fs) (falloc fs) wf)) b) b
cl-step (instr-free-heap n)      prog fs wf b = cl-slot (instr-free-heap n) fs wf b
cl-step (instr-room n)           prog fs wf b = sv-mono (fclosure fs) (proj₂ (wf-abstract (instr-room n) (floc fs) (falloc fs) wf)) b
-- D629/D628/D633: a register's test, a register SigOp, the chain free
cl-step (instr-ctrl (c-branch-reg r z m)) prog fs wf b =
  cl-test (polar z (reg-test (falloc fs) (floc fs) r)) m prog fs b
cl-step (instr-reg-op (r-sigop si as d)) prog fs wf b = cl-slot (instr-reg-op (r-sigop si as d)) fs wf b
cl-step (instr-free-chain n f l)     prog fs wf b = cl-slot (instr-free-chain n f l) fs wf b
cl-step (instr-ctrl (c-push r))      prog fs wf b = PP.push-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) r fs (λ _ _ → b) b
cl-step (instr-ctrl (c-keep r))      prog fs wf b = PP.push-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) r fs (λ _ _ → b) b
cl-step (instr-ctrl (c-push-at r k)) prog fs wf b =
  PP.push-at-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) r k fs (λ _ _ → b) b b
cl-step (instr-ctrl (c-pop r))       prog fs wf b =
  PP.pop-keeps (λ t → sv-below (next-heap-ref (falloc t)) (fclosure t)) r fs
    (λ _ → subst (λ n → sv-below n (fclosure fs)) (sym (leave-frame-heap-ref (falloc fs))) b) b
cl-step (instr-ctrl (c-call-top f))  prog fs wf b = cl-call-at (find-fn prog f) fs b
cl-step (instr-reg-op (r-bit d₀))    prog fs wf b = cl-slot (instr-reg-op (r-bit d₀)) fs wf b
cl-step (instr-list k)               prog fs wf b = cl-slot (instr-list k) fs wf b

-- ONE flat step preserves store well-formedness. Control flow only moves the
-- pc (or halts); everything else is `exec-abstract`, i.e. `wf-abstract`.
flat-wf-step : ∀ (i : AbstractInstr) (prog : AbstractTrace) (fs : FlatState)
             → FlatWF fs → FlatWF (flat-exec-instr i prog fs)
flat-wf-step (instr-load src r) prog fs wf = wf-slot (instr-load src r) fs wf
flat-wf-step (instr-store r pl) prog fs wf = wf-slot (instr-store r pl) fs wf
flat-wf-step (instr-ctrl (c-label m))               prog fs wf = wf
flat-wf-step (instr-ctrl (c-entry m b))             prog fs wf = wf-thunk b fs wf
flat-wf-step (instr-ctrl (c-start b rsv))             prog fs wf = wf-thunk b fs wf
flat-wf-step (instr-ctrl c-leave)                   prog fs wf = wf-leave wf
flat-wf-step (instr-ctrl (c-call-fn f))             prog fs wf = wf-call-at (find-fn prog f) fs wf
flat-wf-step (instr-ctrl (c-ret b))                 prog fs wf = wf-ret b (fret fs) fs wf
flat-wf-step (instr-ctrl (c-jmp m))                 prog fs wf = wf-jump (find-label prog m) fs wf
flat-wf-step (instr-ctrl (c-branch-tag-zero m))     prog fs wf =
  wf-test (tag-test (flat-read-tag (falloc fs) (floc fs))) m prog fs wf
-- Plan 0.61: the flat machine MOVES THE FRAME on dealloc-stack / pop-frame.
-- `StoreWF` is indexed by the allocation FRONTIER and quantifies over ALL
-- frames, so the move is invisible to it — only the frontier term has to be
-- transported through `leave-frame` (`enter-frame` is a record update, so
-- alloc-stack / push-frame need nothing).
flat-wf-step instr-call-closure       prog fs wf = wf-call prog fs wf
flat-wf-step (instr-sigop si)         prog fs wf = proj₁ (wf-abstract (instr-sigop si) (floc fs) (falloc fs) wf)
flat-wf-step instr-save-closure-reg   prog fs wf = save-keeps FlatWF (regRd (floc fs) Input1) fs wf (wf-fault wf)
flat-wf-step (instr-alloc-heap ar k)     prog fs wf = straight-keeps FlatWF (instr-alloc-heap ar k) fs (proj₁ (wf-abstract (instr-alloc-heap ar k) (floc fs) (falloc fs) wf)) (wf-fault wf)
flat-wf-step (instr-reg-op out-nz)    prog fs wf = wf-nz (readReg (regs (floc fs)) Output) fs wf
flat-wf-step (instr-reg-op (r-dead d₀)) prog fs wf = straight-keeps FlatWF (instr-reg-op (r-dead d₀)) fs (proj₁ (wf-abstract (instr-reg-op (r-dead d₀)) (floc fs) (falloc fs) wf)) (wf-fault wf)
flat-wf-step (instr-reg-op out-z)     prog fs wf = straight-keeps FlatWF (instr-reg-op out-z) fs (proj₁ (wf-abstract (instr-reg-op out-z) (floc fs) (falloc fs) wf)) (wf-fault wf)
flat-wf-step (instr-free-heap n)      prog fs wf = wf-slot (instr-free-heap n) fs wf
flat-wf-step (instr-room n)           prog fs wf = proj₁ (wf-abstract (instr-room n) (floc fs) (falloc fs) wf)
flat-wf-step (instr-ctrl (c-branch-reg r z m)) prog fs wf =
  wf-test (polar z (reg-test (falloc fs) (floc fs) r)) m prog fs wf
flat-wf-step (instr-reg-op (r-sigop si as d)) prog fs wf = wf-slot (instr-reg-op (r-sigop si as d)) fs wf
flat-wf-step (instr-free-chain n f l)     prog fs wf = wf-slot (instr-free-chain n f l) fs wf
flat-wf-step (instr-ctrl (c-push r))      prog fs wf =
  PP.push-keeps FlatWF r fs
    (λ v e → wf-push v fs (subst (svm-below (next-heap-ref (falloc fs))) e (opnd-below (floc fs) (ro-reg r) wf)) wf) (wf-fault wf)
flat-wf-step (instr-ctrl (c-keep r))      prog fs wf =
  PP.push-keeps FlatWF r fs
    (λ v e → wf-push v fs (subst (svm-below (next-heap-ref (falloc fs))) e (opnd-below (floc fs) (ro-reg r) wf)) wf) (wf-fault wf)
flat-wf-step (instr-ctrl (c-push-at r k)) prog fs wf =
  PP.push-at-keeps FlatWF r k fs
    (λ v e → wf-push v fs (subst (svm-below (next-heap-ref (falloc fs))) e (opnd-below (floc fs) (ro-at r k) wf)) wf)
    wf (wf-fault wf)
flat-wf-step (instr-ctrl (c-pop r))       prog fs wf =
  PP.pop-keeps FlatWF r fs
    (λ _ → subst (λ n → StoreWF n _) (sym (leave-frame-heap-ref (falloc fs)))
             (wf-pop-mem r (stackMem (floc fs) (current-frame (falloc fs)) 0) wf (wf-stack wf (current-frame (falloc fs)) 0)))
    (wf-fault wf)
flat-wf-step (instr-ctrl (c-call-top f))  prog fs wf = wf-call-at (find-fn prog f) fs wf
flat-wf-step (instr-reg-op (r-bit d₀))    prog fs wf = wf-slot (instr-reg-op (r-bit d₀)) fs wf
flat-wf-step (instr-list k)               prog fs wf = wf-slot (instr-list k) fs wf
