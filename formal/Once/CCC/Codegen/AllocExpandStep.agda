-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandStep — the renaming through memory (D470, 3c3b).
--
-- The memory half of the expansion's simulation, below the instructions: the
-- renaming commutes with offsets and fixes every non-pointer value; a write at a
-- live cell, done at its renamed cell, keeps the live cells related (the
-- renaming is injective on the live blocks) and leaves every other expanded word
-- — the record, the sentinel, the free blocks — as it was.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandStep {FS : FrameSemantics} where

open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Nat using (ℕ; _+_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef; module HeapLocation; module HeapRef; offsetHL; _≟HL_)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Codegen.AllocExpandRen {FS} using (ref-of; rhl; rloc; rv)
open MemOps {FS} using (writeHeapMem; writeHeapMem-aux)

------------------------------------------------------------------------
-- The renaming on addresses and values
------------------------------------------------------------------------

rhl-off : ∀ ρ (hl : HeapLocation) k → rhl ρ (offsetHL hl k) ≡ offsetHL (rhl ρ hl) k
rhl-off ρ (heap-loc r o) k = refl

ref-off : ∀ (hl : HeapLocation) k → ref-of (offsetHL hl k) ≡ ref-of hl
ref-off (heap-loc r o) k = refl

-- the renamed cell of a block is the block's renamed ref at the same offset
rhl-at : ∀ ρ r o → rhl ρ (heap-loc (mkHeapRef r) o) ≡ heap-loc (mkHeapRef (ρ r)) o
rhl-at ρ r o = refl

-- distinct live cells stay distinct (the renaming injective on their refs)
rhl-apart : ∀ ρ (hl hl′ : HeapLocation) → (ref-of hl ≡ ref-of hl′ → ¬ HeapLocation.heap-offset hl ≡ HeapLocation.heap-offset hl′)
          → (ρ (ref-of hl) ≡ ρ (ref-of hl′) → ref-of hl ≡ ref-of hl′)
          → ¬ rhl ρ hl ≡ rhl ρ hl′
rhl-apart ρ (heap-loc (mkHeapRef r) o) (heap-loc (mkHeapRef r′) o′) off inj e =
  off (inj (cong (λ x → HeapRef.ref-id (HeapLocation.heap-ref x)) e)) (cong HeapLocation.heap-offset e)

-- cells are equal when their refs and offsets are
hl-eq : ∀ (hl hl′ : HeapLocation) → ref-of hl ≡ ref-of hl′ → HeapLocation.heap-offset hl ≡ HeapLocation.heap-offset hl′ → hl ≡ hl′
hl-eq (heap-loc (mkHeapRef r) o) (heap-loc (mkHeapRef .r) .o) refl refl = refl

------------------------------------------------------------------------
-- A write, done on both sides
------------------------------------------------------------------------

module _ (ρ : ℕ → ℕ) (Lv : ℕ → Set)
         (inj : ∀ r r′ → Lv r → Lv r′ → ρ r ≡ ρ r′ → r ≡ r′) where

  -- the live cells of `h` are `g`'s at their renamed cells
  HeapR : HeapMem FS → HeapMem FS → Set
  HeapR h g = ∀ hl v → Lv (ref-of hl) → h hl ≡ just v → g (rhl ρ hl) ≡ just (rv ρ v)

  private
    w-same : ∀ (h : HeapMem FS) hl v → writeHeapMem h hl v hl ≡ just v
    w-same h hl v = w-same-aux (hl ≟HL hl)
      where
        w-same-aux : ∀ (d : Relation.Nullary.Dec (hl ≡ hl)) → writeHeapMem-aux {hl = hl} {hl' = hl} d (h hl) v ≡ just v
        w-same-aux (yes _) = refl
        w-same-aux (no ne) = Data.Empty.⊥-elim (ne refl)
          where import Data.Empty

    w-other : ∀ (h : HeapMem FS) hl hl′ v → ¬ hl ≡ hl′ → writeHeapMem h hl v hl′ ≡ h hl′
    w-other h hl hl′ v ne = w-other-aux (hl ≟HL hl′)
      where
        w-other-aux : ∀ (d : Relation.Nullary.Dec (hl ≡ hl′)) → writeHeapMem-aux {hl = hl} {hl' = hl′} d (h hl′) v ≡ h hl′
        w-other-aux (yes e) = Data.Empty.⊥-elim (ne e)
          where import Data.Empty
        w-other-aux (no _)  = refl

  -- ★ a write at a live cell, and at its renamed cell, keeps the live cells related
  heap-write : ∀ {h g} hl₀ v → Lv (ref-of hl₀) → HeapR h g
             → HeapR (writeHeapMem h hl₀ v) (writeHeapMem g (rhl ρ hl₀) (rv ρ v))
  heap-write {h} {g} hl₀ v₀ lv₀ R hl v lv e = go (hl₀ ≟HL hl)
    where
      go : Relation.Nullary.Dec (hl₀ ≡ hl) → writeHeapMem g (rhl ρ hl₀) (rv ρ v₀) (rhl ρ hl) ≡ just (rv ρ v)
      go (yes refl) = trans (w-same g (rhl ρ hl₀) (rv ρ v₀)) (cong (λ z → just (rv ρ z)) (just-inj (trans (sym (w-same h hl₀ v₀)) e)))
        where
          just-inj : ∀ {a b : StoredValue FS} → just a ≡ just b → a ≡ b
          just-inj refl = refl
      go (no ne) =
        trans (w-other g (rhl ρ hl₀) (rhl ρ hl) (rv ρ v₀)
                 (rhl-apart ρ hl₀ hl (λ er eo → ne (hl-eq hl₀ hl er eo)) (inj (ref-of hl₀) (ref-of hl) lv₀ lv)))
              (R hl v lv (trans (sym (w-other h hl₀ hl v₀ ne)) e))

  -- ★ a write at a renamed live cell leaves an expanded word no live block is renamed to
  heap-write-off : ∀ (g : HeapMem FS) hl₀ v (q : HeapLocation) → Lv (ref-of hl₀)
                 → (∀ r → Lv r → ¬ ρ r ≡ ref-of q)
                 → writeHeapMem g (rhl ρ hl₀) v q ≡ g q
  heap-write-off g hl₀ v q lv₀ miss = w-other g (rhl ρ hl₀) q v (λ e → miss (ref-of hl₀) lv₀ (cong ref-of e))

------------------------------------------------------------------------
-- ★ The LocState relation: registers and stack by the renaming, the live
-- heap by `HeapR`, the flags and the log equal
------------------------------------------------------------------------

open MemOps {FS} using (writeStackMem; writeStackMem-aux; writeLocToStack; readLoc; writeLoc)
open import Data.Bool using (Bool)
import Data.Bool


∧-l : ∀ {a b : Data.Bool.Bool} → a Data.Bool.∧ b ≡ Data.Bool.true → a ≡ Data.Bool.true
∧-l {Data.Bool.true} _ = refl
∧-l {Data.Bool.false} ()

∧-r : ∀ {a b : Data.Bool.Bool} → a Data.Bool.∧ b ≡ Data.Bool.true → b ≡ Data.Bool.true
∧-r {Data.Bool.true} e = e
∧-r {Data.Bool.false} ()

-- a write leaves every other register's bit
ok-other : ∀ (rg : Registers FS) r₀ r′ v → ¬ r′ ≡ r₀ → reg-ok (writeReg rg r₀ v) r′ ≡ reg-ok rg r′
ok-other rg Input1 Input1 v ne = Data.Empty.⊥-elim (ne refl)
  where import Data.Empty
ok-other rg Input1 Output v ne = refl
ok-other rg Input1 (Gp _) v ne = refl
ok-other rg Output Input1 v ne = refl
ok-other rg Output Output v ne = Data.Empty.⊥-elim (ne refl)
  where import Data.Empty
ok-other rg Output (Gp _) v ne = refl
ok-other rg (Gp i) Input1 v ne = refl
ok-other rg (Gp i) Output v ne = refl
ok-other rg (Gp i) (Gp j) v ne = gp-upd-other i j Data.Bool.true (Registers.gp-ok rg) (λ e → ne (cong Gp e))

module L (ρ : ℕ → ℕ) (Lv : ℕ → Set) (inj : ∀ r r′ → Lv r → Lv r′ → ρ r ≡ ρ r′ → r ≡ r′) where

  record LRel (s t : LocState FS) : Set where
    field
      -- D769: a register the primitive side has written; an unwritten one
      -- holds a stale word on one side and a restored one on the other (the
      -- expansion's save and restore of a role carry its bit, not its word)
      l-regs  : ∀ r → reg-ok (LocState.regs s) r ≡ Data.Bool.true → readReg (LocState.regs t) r ≡ rv ρ (readReg (LocState.regs s) r)
      l-stack : ∀ f k → LocState.stackMem t f k ≡ Data.Maybe.map (rv ρ) (LocState.stackMem s f k)
      l-heap  : HeapR ρ Lv inj (LocState.heapMem s) (LocState.heapMem t)
      l-live  : ∀ hl v → LocState.heapMem s hl ≡ just v → Lv (ref-of hl)
      l-halt  : LocState.halted t ≡ LocState.halted s
      l-fault : LocState.faulted t ≡ LocState.faulted s
      l-left  : LocState.left t ≡ LocState.left s
      l-log   : LocState.ev-log t ≡ LocState.ev-log s
      -- plan 0.159 R4 (D530): the registers' validity bits agree (a move's check reads them)
      l-ok    : ∀ r → reg-ok (LocState.regs t) r ≡ reg-ok (LocState.regs s) r
  open LRel

  -- a register written on both sides, with the renamed value
  lrel-reg : ∀ {s t} r v → LRel s t
           → LRel (record s { regs = writeReg (LocState.regs s) r v }) (record t { regs = writeReg (LocState.regs t) r (rv ρ v) })
  lrel-reg {s} {t} r v R = record
    { l-regs = regs′ r ; l-stack = l-stack R ; l-heap = l-heap R ; l-live = l-live R
    ; l-halt = l-halt R ; l-fault = l-fault R ; l-left = l-left R ; l-log = l-log R
    ; l-ok = writeReg-ok (LocState.regs s) (LocState.regs t) r v (rv ρ v) (l-ok R) }
    where
      by : ∀ r₀ r′ → Dec (r′ ≡ r₀) → reg-ok (writeReg (LocState.regs s) r₀ v) r′ ≡ Data.Bool.true
         → readReg (writeReg (LocState.regs t) r₀ (rv ρ v)) r′ ≡ rv ρ (readReg (writeReg (LocState.regs s) r₀ v) r′)
      by r₀ .r₀ (yes refl) _ =
        trans (writeReg-same (LocState.regs t) r₀ (rv ρ v)) (cong (rv ρ) (sym (writeReg-same (LocState.regs s) r₀ v)))
      by r₀ r′ (no ne) ok =
        trans (writeReg-preserves (LocState.regs t) r₀ r′ (rv ρ v) ne)
              (trans (l-regs R r′ (trans (sym (ok-other (LocState.regs s) r₀ r′ v ne)) ok)) (cong (rv ρ) (sym (writeReg-preserves (LocState.regs s) r₀ r′ v ne))))
      regs′ : ∀ r₀ r′ → reg-ok (writeReg (LocState.regs s) r₀ v) r′ ≡ Data.Bool.true
            → readReg (writeReg (LocState.regs t) r₀ (rv ρ v)) r′ ≡ rv ρ (readReg (writeReg (LocState.regs s) r₀ v) r′)
      regs′ r₀ r′ = by r₀ r′ (r′ ≟R r₀)

  -- (plan 0.159, the x86 divide) a register SigOp's kill on both sides: the role registers' bits cleared alike
  kill-regs : ∀ {s t} → LRel s t → ∀ k r → reg-ok (rkill k (LocState.regs s)) r ≡ Data.Bool.true
            → readReg (rkill k (LocState.regs t)) r ≡ rv ρ (readReg (rkill k (LocState.regs s)) r)
  kill-regs R Data.Bool.false r h = l-regs R r h
  kill-regs R Data.Bool.true (Gp i) h = l-regs R (Gp i) h

  kill-ok : ∀ {s t} → LRel s t → ∀ k r → reg-ok (rkill k (LocState.regs t)) r ≡ reg-ok (rkill k (LocState.regs s)) r
  kill-ok R Data.Bool.false r      = l-ok R r
  kill-ok R Data.Bool.true Input1  = refl
  kill-ok R Data.Bool.true Output  = refl
  kill-ok R Data.Bool.true (Gp i)  = l-ok R (Gp i)

  lrel-kill : ∀ {s t} k → LRel s t → LRel (record s { regs = rkill k (LocState.regs s) }) (record t { regs = rkill k (LocState.regs t) })
  lrel-kill k R = record
    { l-regs = kill-regs R k ; l-stack = l-stack R ; l-heap = l-heap R ; l-live = l-live R
    ; l-halt = l-halt R ; l-fault = l-fault R ; l-left = l-left R ; l-log = l-log R ; l-ok = kill-ok R k }

  -- a fault on both sides
  lrel-fault : ∀ {s t} → LRel s t → LRel (record s { halted = Data.Bool.true ; faulted = Data.Bool.true })
                                          (record t { halted = Data.Bool.true ; faulted = Data.Bool.true })
  lrel-fault R = record
    { l-regs = l-regs R ; l-stack = l-stack R ; l-heap = l-heap R ; l-live = l-live R
    ; l-halt = refl ; l-fault = refl ; l-left = l-left R ; l-log = l-log R ; l-ok = l-ok R }
    where import Data.Bool

  -- a stack slot written on both sides
  lrel-stack-write : ∀ {s t} f k v → LRel s t
                   → LRel (writeLocToStack s f k v) (writeLocToStack t f k (rv ρ v))
  lrel-stack-write {s} {t} f k v R = record
    { l-regs = l-regs R ; l-stack = stk ; l-heap = l-heap R ; l-live = l-live R
    ; l-halt = l-halt R ; l-fault = l-fault R ; l-left = l-left R ; l-log = l-log R ; l-ok = l-ok R }
    where
      stk : ∀ f′ k′ → writeStackMem (LocState.stackMem t) f k (rv ρ v) f′ k′
                    ≡ Data.Maybe.map (rv ρ) (writeStackMem (LocState.stackMem s) f k v f′ k′)
      stk f′ k′ = aux (FrameSemantics._≟F_ FS f f′) (k Data.Nat.≟ k′)
        where
          aux : ∀ (df : Relation.Nullary.Dec (f ≡ f′)) (dk : Relation.Nullary.Dec (k ≡ k′))
              → writeStackMem-aux df dk (LocState.stackMem t f′ k′) (rv ρ v)
                ≡ Data.Maybe.map (rv ρ) (writeStackMem-aux df dk (LocState.stackMem s f′ k′) v)
          aux (no _)  _       = l-stack R f′ k′
          aux (yes _) (yes _) = refl
          aux (yes _) (no _)  = l-stack R f′ k′

  -- plan 0.159 R4 (D530): a move's register check agrees on both sides (it reads only the validity bits)
  private
    module AE = AbstractExec {FS}
  rd-agree : ∀ {s t} x → LRel s t → AE.reg-rd t x ≡ AE.reg-rd s x
  rd-agree x R = cong (λ b → AE.reg-in x Data.Bool.∧ b) (l-ok R x)

  place-agree : ∀ {s t} p → LRel s t → AE.place-rd p t ≡ AE.place-rd p s
  place-agree (p-at r _) R = rd-agree r R
  place-agree (p-slot _) R = refl
  place-agree (p-rec _)  R = refl

  src-agree : ∀ {s t} src → LRel s t → AE.src-rd src t ≡ AE.src-rd src s
  src-agree (s-reg r)       R = rd-agree r R
  src-agree (s-word p)      R = place-agree p R
  src-agree (s-addr-at r _) R = rd-agree r R
  src-agree (s-addr-slot _) R = refl
  src-agree (s-tag _)       R = refl
  src-agree (s-const _ _)   R = refl
  src-agree (s-code _)      R = refl

  -- D769: a move's check (the role registers' moves read unchecked)
  mv-agree : ∀ {s t} r′ r → LRel s t → AE.mv-rd t r′ r ≡ AE.mv-rd s r′ r
  mv-agree Input1 Input1 R = rd-agree Input1 R
  mv-agree Input1 Output R = refl
  mv-agree Input1 (Gp _) R = rd-agree Input1 R
  mv-agree Output Input1 R = refl
  mv-agree Output Output R = rd-agree Output R
  mv-agree Output (Gp _) R = rd-agree Output R
  mv-agree (Gp i) r      R = rd-agree (Gp i) R

  src-to-agree : ∀ {s t} src r → LRel s t → AE.src-rd-to src r t ≡ AE.src-rd-to src r s
  src-to-agree (s-reg r′)      r R = mv-agree r′ r R
  src-to-agree (s-word p)      r R = place-agree p R
  src-to-agree (s-addr-at r′ _) r R = rd-agree r′ R
  src-to-agree (s-addr-slot _) r R = refl
  src-to-agree (s-tag _)       r R = refl
  src-to-agree (s-const _ _)   r R = refl
  src-to-agree (s-code _)      r R = refl

  load-ok-agree : ∀ {s t} src r → LRel s t → AE.load-ok? src r t ≡ AE.load-ok? src r s
  load-ok-agree src r R = cong (λ b → b Data.Bool.∧ AE.reg-in r) (src-to-agree src r R)

  st-agree : ∀ {s t} r p → LRel s t → AE.st-rd t r p ≡ AE.st-rd s r p
  st-agree r (p-at _ _) R = rd-agree r R
  st-agree r (p-slot _) R = rd-agree r R
  st-agree r (p-rec _)  R = refl

  store-ok-agree : ∀ {s t} r p → LRel s t → AE.store-ok? r p t ≡ AE.store-ok? r p s
  store-ok-agree r p R = cong₂ Data.Bool._∧_ (st-agree r p R) (place-agree p R)

  -- a slot's value, read on both sides
  read-stack : ∀ {s t} f k → LRel s t → readLoc t (AtStack f k) ≡ Data.Maybe.map (rv ρ) (readLoc s (AtStack f k))
  read-stack f k R = l-stack R f k

  ------------------------------------------------------------------------
  -- The register and slot instructions commute with the renaming (the frames
  -- are the same on both sides)
  ------------------------------------------------------------------------

  open AbstractExec {FS} using (load-src; store-place)

  -- the renamed value of a register, as the expanded side reads it
  reg-is : ∀ {s t} r → reg-ok (LocState.regs s) r ≡ Data.Bool.true → LRel s t → readReg (LocState.regs t) r ≡ rv ρ (readReg (LocState.regs s) r)
  reg-is r ok R = l-regs R r ok

  -- a register's value replaced by an equal one
  subst-reg : ∀ {s t} r {v w} → v ≡ w → LRel s (record t { regs = writeReg (LocState.regs t) r v })
            → LRel s (record t { regs = writeReg (LocState.regs t) r w })
  subst-reg r refl R = R

  -- constants: the renaming fixes literals, tags and code
  const-rel : ∀ {s t} v → rv ρ v ≡ v → LRel s t
            → LRel (record s { regs = writeReg (LocState.regs s) Output v }) (record t { regs = writeReg (LocState.regs t) Output v })
  const-rel {s} {t} v fix R = subst-reg {t = t} Output fix (lrel-reg Output v R)

  ------------------------------------------------------------------------
  -- The gates, on renamed pointers
  ------------------------------------------------------------------------

  open ExecFinal {FS} using (frame-gate; heap-gate; live-frames; exec-load-at-resolved; exec-load-with-value)

  as-loc-rv : ∀ v → sv-as-loc (rv ρ v) ≡ Data.Maybe.map (rloc ρ) (sv-as-loc v)
  as-loc-rv (SV-Ptr l)   = refl
  as-loc-rv (SV-Tag _)   = refl
  as-loc-rv (SV-Lit _ _) = refl
  as-loc-rv (SV-Code _)  = refl

  frame-gate-rv : ∀ (al al′ : AllocState {FS}) k → live-frames al′ ≡ live-frames al → ∀ ml
                → frame-gate al′ k (Data.Maybe.map (rloc ρ) ml) ≡ Data.Maybe.map (rloc ρ) (frame-gate al k ml)
  frame-gate-rv al al′ k lf (just (AtStack f j)) = stk (Data.Bool.Bool) (cong (λ w → ExecFinal.in-window {FS} w f (k + j)) lf)
    where
      import Data.Bool
      stk : Set → ExecFinal.in-window {FS} (live-frames al′) f (k + j) ≡ ExecFinal.in-window {FS} (live-frames al) f (k + j)
          → ExecFinal.stack-gate {FS} (ExecFinal.in-window {FS} (live-frames al′) f (k + j)) (AtStack f j)
            ≡ Data.Maybe.map (rloc ρ) (ExecFinal.stack-gate {FS} (ExecFinal.in-window {FS} (live-frames al) f (k + j)) (AtStack f j))
      stk _ e = trans (cong (λ b → ExecFinal.stack-gate {FS} b (AtStack f j)) e) (sg (ExecFinal.in-window {FS} (live-frames al) f (k + j)))
        where
          sg : ∀ b → ExecFinal.stack-gate {FS} b (AtStack f j) ≡ Data.Maybe.map (rloc ρ) (ExecFinal.stack-gate {FS} b (AtStack f j))
          sg Data.Bool.true  = refl
          sg Data.Bool.false = refl
  frame-gate-rv al al′ k lf (just (AtDynamic hl)) = refl
  frame-gate-rv al al′ k lf nothing = refl

  heap-gate-rv : ∀ ml → heap-gate (Data.Maybe.map (rloc ρ) ml) ≡ Data.Maybe.map (rloc ρ) (heap-gate ml)
  heap-gate-rv (just (AtStack _ _))  = refl
  heap-gate-rv (just (AtDynamic _))  = refl
  heap-gate-rv nothing               = refl

  ------------------------------------------------------------------------
  -- ★ A load at an offset: the primitive's, if it does not fault, read a held
  -- cell, whose renamed cell holds the renamed value
  ------------------------------------------------------------------------

  load-val-rel : ∀ {s t} dst mv mw → (∀ v → mv ≡ just v → mw ≡ just (rv ρ v)) → LocState.faulted (exec-load-with-value dst mv s) ≡ Data.Bool.false
               → LRel s t → LRel (exec-load-with-value dst mv s) (exec-load-with-value dst mw t)
  load-val-rel dst (just v) mw f _ R = Relation.Binary.PropositionalEquality.subst (λ m → LRel _ (exec-load-with-value dst m _)) (sym (f v refl)) (lrel-reg dst v R)
    where import Data.Bool
  load-val-rel dst nothing  mw f () R
    where import Data.Bool

  load-at-rel : ∀ {s t} dst k ml → LRel s t
              → LocState.faulted (exec-load-at-resolved k dst ml s) ≡ Data.Bool.false
              → LRel (exec-load-at-resolved k dst ml s) (exec-load-at-resolved k dst (Data.Maybe.map (rloc ρ) ml) t)
  load-at-rel dst k nothing                R ()
    where import Data.Bool
  load-at-rel {s} {t} dst k (just (AtStack f j)) R h =
    load-val-rel dst (readLoc s (AtStack f (k + j))) (readLoc t (AtStack f (k + j)))
      (λ v e → trans (l-stack R f (k + j)) (cong (Data.Maybe.map (rv ρ)) e)) h R
  load-at-rel {s} {t} dst k (just (AtDynamic hl)) R h =
    load-val-rel dst (readLoc s (AtDynamic (offsetHL hl k))) (readLoc t (AtDynamic (offsetHL (rhl ρ hl) k)))
      (λ v e → trans (cong (LocState.heapMem t) (sym (rhl-off ρ hl k)))
                     (l-heap R (offsetHL hl k) v (l-live R (offsetHL hl k) v e) e)) h R

  ------------------------------------------------------------------------
  -- ★ A store at an offset: into a live block's cell, and its renamed cell
  ------------------------------------------------------------------------

  open ExecFinal {FS} using (exec-store-at-resolved; exec-store-in-block; in-block?; exec-addr-at-resolved; exec-addr-in-block)
  open MemOps {FS} using (writeLocToHeap)

  -- a heap write is a write of the heap
  dyn-write : ∀ (s : LocState FS) hl v → writeLoc s (AtDynamic hl) v ≡ writeLocToHeap s hl v
  dyn-write s hl (SV-Ptr (AtStack _ _)) = refl
  dyn-write s hl (SV-Ptr (AtDynamic _)) = refl
  dyn-write s hl (SV-Tag _)             = refl
  dyn-write s hl (SV-Lit _ _)           = refl
  dyn-write s hl (SV-Code _)            = refl

  lrel-heap-write : ∀ {s t} hl v → Lv (ref-of hl) → LRel s t
                  → LRel (writeLocToHeap s hl v) (writeLocToHeap t (rhl ρ hl) (rv ρ v))
  lrel-heap-write {s} {t} hl v lv R = record
    { l-regs = l-regs R ; l-stack = l-stack R
    ; l-heap = heap-write ρ Lv inj {h = LocState.heapMem s} {g = LocState.heapMem t} hl v lv (l-heap R)
    ; l-live = live′
    ; l-halt = l-halt R ; l-fault = l-fault R ; l-left = l-left R ; l-log = l-log R ; l-ok = l-ok R }
    where
      live′ : ∀ hl′ v′ → MemOps.writeHeapMem {FS} (LocState.heapMem s) hl v hl′ ≡ just v′ → Lv (ref-of hl′)
      live′ hl′ v′ e = aux (hl ≟HL hl′) e
        where
          aux : ∀ (d : Relation.Nullary.Dec (hl ≡ hl′)) → MemOps.writeHeapMem-aux {FS} {hl = hl} {hl' = hl′} d (LocState.heapMem s hl′) v ≡ just v′ → Lv (ref-of hl′)
          aux (yes refl) _ = lv
          aux (no _)     e′ = l-live R hl′ v′ e′

  store-at-rel : ∀ {s t} (bs bs′ : ℕ → ℕ) k ml v → LRel s t
               → (∀ hl → in-block? bs (AtDynamic hl) ≡ Data.Bool.true → Lv (ref-of hl))
               → (∀ hl → in-block? bs (AtDynamic hl) ≡ Data.Bool.true → in-block? bs′ (AtDynamic (rhl ρ hl)) ≡ Data.Bool.true)
               → LocState.faulted (exec-store-at-resolved bs k ml v s) ≡ Data.Bool.false
               → LRel (exec-store-at-resolved bs k ml v s) (exec-store-at-resolved bs′ k (Data.Maybe.map (rloc ρ) ml) (rv ρ v) t)
  store-at-rel bs bs′ k nothing v R lv mono ()
    where import Data.Bool
  store-at-rel {s} {t} bs bs′ k (just (AtStack f j)) v R lv mono h = lrel-stack-write f (k + j) v R
  store-at-rel {s} {t} bs bs′ k (just (AtDynamic hl)) v R lv mono h = go (in-block? bs (AtDynamic (offsetHL hl k))) refl h
    where
      import Data.Bool
      go : ∀ b → in-block? bs (AtDynamic (offsetHL hl k)) ≡ b
         → LocState.faulted (exec-store-in-block b (AtDynamic (offsetHL hl k)) v s) ≡ Data.Bool.false
         → LRel (exec-store-in-block b (AtDynamic (offsetHL hl k)) v s)
                (exec-store-in-block (in-block? bs′ (AtDynamic (offsetHL (rhl ρ hl) k))) (AtDynamic (offsetHL (rhl ρ hl) k)) (rv ρ v) t)
      go Data.Bool.false _ ()
      go Data.Bool.true  e _ =
        Relation.Binary.PropositionalEquality.subst
          (λ b′ → LRel (writeLoc s (AtDynamic (offsetHL hl k)) v) (exec-store-in-block b′ (AtDynamic (offsetHL (rhl ρ hl) k)) (rv ρ v) t))
          (sym (trans (cong (λ q → in-block? bs′ (AtDynamic q)) (sym (rhl-off ρ hl k))) (mono (offsetHL hl k) e)))
          (Relation.Binary.PropositionalEquality.subst₂ LRel (sym (dyn-write s (offsetHL hl k) v))
             (sym (trans (dyn-write t (offsetHL (rhl ρ hl) k) (rv ρ v)) (cong (λ q → writeLocToHeap t q (rv ρ v)) (sym (rhl-off ρ hl k)))))
             (lrel-heap-write (offsetHL hl k) v (lv (offsetHL hl k) e) R))

  ------------------------------------------------------------------------
  -- An address at an offset: inside the block on both sides
  ------------------------------------------------------------------------

  addr-at-rel : ∀ {s t} (r : AbstractReg) (bs bs′ : ℕ → ℕ) k ml → LRel s t
              → (∀ hl → in-block? bs (AtDynamic hl) ≡ Data.Bool.true → in-block? bs′ (AtDynamic (rhl ρ hl)) ≡ Data.Bool.true)
              → LocState.faulted (exec-addr-at-resolved r bs k ml s) ≡ Data.Bool.false
              → LRel (exec-addr-at-resolved r bs k ml s) (exec-addr-at-resolved r bs′ k (Data.Maybe.map (rloc ρ) ml) t)
  addr-at-rel r bs bs′ k nothing R mono ()
    where import Data.Bool
  addr-at-rel {s} {t} r bs bs′ k (just (AtStack f j)) R mono h = lrel-reg r (SV-Ptr (AtStack f (k + j))) R
  addr-at-rel {s} {t} r bs bs′ k (just (AtDynamic hl)) R mono h = go (in-block? bs (AtDynamic (offsetHL hl k))) refl h
    where
      import Data.Bool
      go : ∀ b → in-block? bs (AtDynamic (offsetHL hl k)) ≡ b
         → LocState.faulted (exec-addr-in-block r b (AtDynamic (offsetHL hl k)) s) ≡ Data.Bool.false
         → LRel (exec-addr-in-block r b (AtDynamic (offsetHL hl k)) s)
                (exec-addr-in-block r (in-block? bs′ (AtDynamic (offsetHL (rhl ρ hl) k))) (AtDynamic (offsetHL (rhl ρ hl) k)) t)
      go Data.Bool.false _ ()
      go Data.Bool.true  e _ =
        Relation.Binary.PropositionalEquality.subst
          (λ b′ → LRel (record s { regs = writeReg (LocState.regs s) r (SV-Ptr (AtDynamic (offsetHL hl k))) })
                       (exec-addr-in-block r b′ (AtDynamic (offsetHL (rhl ρ hl) k)) t))
          (sym (trans (cong (λ q → in-block? bs′ (AtDynamic q)) (sym (rhl-off ρ hl k))) (mono (offsetHL hl k) e)))
          (Relation.Binary.PropositionalEquality.subst
             (λ q → LRel (record s { regs = writeReg (LocState.regs s) r (SV-Ptr (AtDynamic (offsetHL hl k))) })
                         (record t { regs = writeReg (LocState.regs t) r (SV-Ptr (AtDynamic q)) }))
             (rhl-off ρ hl k)
             (lrel-reg r (SV-Ptr (AtDynamic (offsetHL hl k))) R))

  ------------------------------------------------------------------------
  -- D527: the loads and the stores, generic in the register
  ------------------------------------------------------------------------

  -- a written register's value moved to another
  reg-mov : ∀ {s t} r′ r → reg-ok (LocState.regs s) r′ ≡ Data.Bool.true → LRel s t
          → LRel (record s { regs = writeReg (LocState.regs s) r (readReg (LocState.regs s) r′) })
                 (record t { regs = writeReg (LocState.regs t) r (readReg (LocState.regs t) r′) })
  reg-mov {s} {t} r′ r ok R = subst-reg {t = t} r (sym (reg-is r′ ok R)) (lrel-reg r (readReg (LocState.regs s) r′) R)

  -- D769: a role register moved to the other, its bit with it
  role-mov : ∀ {s t} r′ r → (r′ ≡ Input1 × r ≡ Output) ⊎ (r′ ≡ Output × r ≡ Input1) → LRel s t
           → LRel (record s { regs = mv-reg (LocState.regs s) r′ r }) (record t { regs = mv-reg (LocState.regs t) r′ r })
  role-mov .Input1 .Output (inj₁ (refl , refl)) R = record
    { l-regs = λ { Input1 ok → l-regs R Input1 ok ; Output ok → l-regs R Input1 ok ; (Gp i) ok → l-regs R (Gp i) ok }
    ; l-stack = l-stack R ; l-heap = l-heap R ; l-live = l-live R
    ; l-halt = l-halt R ; l-fault = l-fault R ; l-left = l-left R ; l-log = l-log R
    ; l-ok = λ { Input1 → l-ok R Input1 ; Output → l-ok R Input1 ; (Gp i) → l-ok R (Gp i) } }
  role-mov .Output .Input1 (inj₂ (refl , refl)) R = record
    { l-regs = λ { Input1 ok → l-regs R Output ok ; Output ok → l-regs R Output ok ; (Gp i) ok → l-regs R (Gp i) ok }
    ; l-stack = l-stack R ; l-heap = l-heap R ; l-live = l-live R
    ; l-halt = l-halt R ; l-fault = l-fault R ; l-left = l-left R ; l-log = l-log R
    ; l-ok = λ { Input1 → l-ok R Output ; Output → l-ok R Output ; (Gp i) → l-ok R (Gp i) } }

  -- ★ a move, checked: the role registers' carry the bit, every other a written register's word
  mov-rel : ∀ {s t} r′ r → AE.load-ok? (s-reg r′) r s ≡ Data.Bool.true → LRel s t
          → LRel (record s { regs = mv-reg (LocState.regs s) r′ r }) (record t { regs = mv-reg (LocState.regs t) r′ r })
  mov-rel Input1 Output ok R = role-mov Input1 Output (inj₁ (refl , refl)) R
  mov-rel Output Input1 ok R = role-mov Output Input1 (inj₂ (refl , refl)) R
  mov-rel Input1 Input1 ok R = reg-mov Input1 Input1 (∧-l ok) R
  mov-rel Input1 (Gp j) ok R = reg-mov Input1 (Gp j) (∧-l ok) R
  mov-rel Output Output ok R = reg-mov Output Output (∧-l ok) R
  mov-rel Output (Gp j) ok R = reg-mov Output (Gp j) (∧-l ok) R
  mov-rel {s} (Gp i) r  ok R = reg-mov (Gp i) r (∧-r {i Data.Nat.<ᵇ FrameSemantics.fs-gp FS} (∧-l {_} {AE.reg-in r} ok)) R

  -- a constant the renaming fixes (a tag, a literal, a code address)
  const-to : ∀ {s t} r v → rv ρ v ≡ v → LRel s t
           → LRel (record s { regs = writeReg (LocState.regs s) r v }) (record t { regs = writeReg (LocState.regs t) r v })
  const-to {s} {t} r v fix R = subst-reg {t = t} r fix (lrel-reg r v R)

  -- a value read, or a fault, on both sides
  load-with-rel : ∀ {s t} r mv → LRel s t → LRel (exec-load-with-value r mv s) (exec-load-with-value r (Data.Maybe.map (rv ρ) mv) t)
  load-with-rel r (just v) R = lrel-reg r v R
  load-with-rel r nothing  R = lrel-fault R

  -- the current frame's slots (the frames are the same on both sides)
  module Moves {al al′ : AllocState {FS}} (cf : AllocState.current-frame al′ ≡ AllocState.current-frame al) where
    private
      cf′ = AllocState.current-frame al

    slot-load : ∀ {s t} k r → LRel s t → LRel (load-src (s-word (p-slot k)) r s al) (load-src (s-word (p-slot k)) r t al′)
    slot-load {s} {t} k r R =
      Relation.Binary.PropositionalEquality.subst (λ mv → LRel (exec-load-with-value r (readLoc s (AtStack cf′ k)) s) (exec-load-with-value r mv t))
        (sym (trans (cong (λ f → readLoc t (AtStack f k)) cf) (read-stack cf′ k R)))
        (load-with-rel r (readLoc s (AtStack cf′ k)) R)

    addr-slot : ∀ {s t} k r → LRel s t → LRel (load-src (s-addr-slot k) r s al) (load-src (s-addr-slot k) r t al′)
    addr-slot {s} {t} k r R =
      Relation.Binary.PropositionalEquality.subst (λ f → LRel (record s { regs = writeReg (LocState.regs s) r (SV-Ptr (AtStack cf′ k)) })
                                                             (record t { regs = writeReg (LocState.regs t) r (SV-Ptr (AtStack f k)) }))
        (sym cf) (lrel-reg r (SV-Ptr (AtStack cf′ k)) R)

    slot-store : ∀ {s t} r k → reg-ok (LocState.regs s) r ≡ Data.Bool.true → LRel s t → LRel (store-place r (p-slot k) s al) (store-place r (p-slot k) t al′)
    slot-store {s} {t} r k ok R =
      Relation.Binary.PropositionalEquality.subst₂ (λ f v → LRel (writeLocToStack s cf′ k (readReg (LocState.regs s) r)) (writeLocToStack t f k v))
        (sym cf) (sym (reg-is r ok R))
        (lrel-stack-write cf′ k (readReg (LocState.regs s) r) R)


------------------------------------------------------------------------
-- The relation over two equivalent liveness predicates
------------------------------------------------------------------------

lrel-conv : ∀ {ρ} {Lv Lv′ : ℕ → Set} {inj inj′} {s t}
          → (∀ r → Lv′ r → Lv r) → (∀ r → Lv r → Lv′ r)
          → L.LRel ρ Lv inj s t → L.LRel ρ Lv′ inj′ s t
lrel-conv {ρ} to fro R = record
  { l-regs = L.LRel.l-regs R ; l-stack = L.LRel.l-stack R
  ; l-heap = λ hl v lv e → L.LRel.l-heap R hl v (to _ lv) e
  ; l-live = λ hl v e → fro _ (L.LRel.l-live R hl v e)
  ; l-halt = L.LRel.l-halt R ; l-fault = L.LRel.l-fault R ; l-left = L.LRel.l-left R ; l-log = L.LRel.l-log R ; l-ok = L.LRel.l-ok R }
