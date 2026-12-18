-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.Footprint — plan 0.159 R4-pre, D526 (b) / D528: AN
-- INSTRUCTION'S FOOTPRINT, beyond the registers and words it moves.
--
-- What an instruction reads and writes is its operands (`Src`/`Place`, D527).
-- What else it does is one of three things, each a field here: a CONTROL
-- operation (a label, a jump, a branch, an entry, a call, a return, the start,
-- the leave), a HEAP operation (an allocation or a free of `n` words), or a
-- ROOM check. An instruction with none of the three — a move, a register op,
-- the closure save, a closure call, a SigOp — is OTHER.
--
-- Every classification of an instruction is a function of these fields
-- (`StackBound.opens`, `StackTag.names`, `RoomChecks.room?`,
-- `AllocExpand.site-call`, `StackDepth.kind`, `NoLeakFrees.NoAlloc/NoFree`),
-- and ONE view (`fpView`) replaces the four that each re-split the
-- instructions (`OpView`, `SiteView`, `AFView`, `StackTag.IV`): its OTHER case
-- carries the three `nothing`s, from which each classification follows by
-- `cong` (a catch-all clause does not reduce on a variable instruction; a
-- function of a field does, once the field is known).
------------------------------------------------------------------------

module Once.CCC.Machine.Footprint where

open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; FlatCtrl; Room; instr-load; instr-store; instr-call-closure; instr-sigop;
         instr-save-closure-reg; instr-alloc-heap; instr-reg-op; instr-ctrl; instr-free-heap; instr-room;
         instr-free-chain; instr-list)

-- a heap operation and its size in words (D633: a chain's, its blocks')
data HeapOp : Set where
  h-alloc : ℕ → HeapOp
  h-free  : ℕ → HeapOp
  h-chain : ℕ → HeapOp

ctrl-of : AbstractInstr → Maybe FlatCtrl
ctrl-of (instr-ctrl c) = just c
ctrl-of (instr-load _ _)       = nothing
ctrl-of (instr-store _ _)      = nothing
ctrl-of instr-call-closure     = nothing
ctrl-of (instr-sigop _)        = nothing
ctrl-of instr-save-closure-reg = nothing
ctrl-of (instr-alloc-heap _ _)   = nothing
ctrl-of (instr-reg-op _)       = nothing
ctrl-of (instr-free-heap _)    = nothing
ctrl-of (instr-room _)         = nothing
ctrl-of (instr-free-chain _ _ _)   = nothing
ctrl-of (instr-list _)   = nothing

heap-of : AbstractInstr → Maybe HeapOp
heap-of (instr-alloc-heap _ n) = just (h-alloc n)
heap-of (instr-free-heap n)    = just (h-free n)
heap-of (instr-free-chain n f l)   = just (h-chain n)
heap-of (instr-list _)       = nothing
heap-of (instr-load _ _)       = nothing
heap-of (instr-store _ _)      = nothing
heap-of instr-call-closure     = nothing
heap-of (instr-sigop _)        = nothing
heap-of instr-save-closure-reg = nothing
heap-of (instr-reg-op _)       = nothing
heap-of (instr-ctrl _)         = nothing
heap-of (instr-room _)         = nothing

room-of : AbstractInstr → Maybe Room
room-of (instr-room q)         = just q
room-of (instr-load _ _)       = nothing
room-of (instr-store _ _)      = nothing
room-of instr-call-closure     = nothing
room-of (instr-sigop _)        = nothing
room-of instr-save-closure-reg = nothing
room-of (instr-alloc-heap _ _)   = nothing
room-of (instr-reg-op _)       = nothing
room-of (instr-ctrl _)         = nothing
room-of (instr-free-heap _)    = nothing
room-of (instr-free-chain _ _ _)   = nothing
room-of (instr-list _)   = nothing

-- ★ THE VIEW: an instruction is a control op, a heap op, a room check, or other
data FpView : AbstractInstr → Set where
  fv-ctrl  : ∀ c → FpView (instr-ctrl c)
  fv-alloc : ∀ r n → FpView (instr-alloc-heap r n)
  fv-free  : ∀ n → FpView (instr-free-heap n)
  fv-room  : ∀ q → FpView (instr-room q)
  fv-chain : ∀ n f l → FpView (instr-free-chain n f l)
  fv-other : ∀ {i} → ctrl-of i ≡ nothing → heap-of i ≡ nothing → room-of i ≡ nothing → FpView i

fpView : ∀ i → FpView i
fpView (instr-ctrl c)         = fv-ctrl c
fpView (instr-alloc-heap r n) = fv-alloc r n
fpView (instr-free-heap n)    = fv-free n
fpView (instr-room q)         = fv-room q
fpView (instr-free-chain n f l)   = fv-chain n f l
fpView (instr-list _)       = fv-other refl refl refl
fpView (instr-load _ _)       = fv-other refl refl refl
fpView (instr-store _ _)      = fv-other refl refl refl
fpView instr-call-closure     = fv-other refl refl refl
fpView (instr-sigop _)        = fv-other refl refl refl
fpView instr-save-closure-reg = fv-other refl refl refl
fpView (instr-reg-op _)       = fv-other refl refl refl

-- an instruction with no heap op is no allocation and no free
private
  just≢nothing : ∀ {A : Set} {x : A} → just x ≡ nothing → ⊥
  just≢nothing ()

no-alloc-of : ∀ {i} → heap-of i ≡ nothing → ∀ r n → i ≡ instr-alloc-heap r n → ⊥
no-alloc-of h r n refl = just≢nothing h

no-free-of : ∀ {i} → heap-of i ≡ nothing → ∀ n → i ≡ instr-free-heap n → ⊥
no-free-of h n refl = just≢nothing h

-- ★ …and the view of the heap field alone: an allocation, a free, or neither
-- (what `AllocOutline`'s calls of the sites and `NoLeakFrees`' counts split on)
data HeapOpView : AbstractInstr → Set where
  ho-alloc : ∀ r n → HeapOpView (instr-alloc-heap r n)
  ho-free  : ∀ n → HeapOpView (instr-free-heap n)
  ho-chain : ∀ n f l → HeapOpView (instr-free-chain n f l)
  ho-none  : ∀ {i} → heap-of i ≡ nothing → HeapOpView i

heapOpView : ∀ i → HeapOpView i
heapOpView i = go (fpView i)
  where go : ∀ {i} → FpView i → HeapOpView i
        go (fv-alloc r n)     = ho-alloc r n
        go (fv-free n)        = ho-free n
        go (fv-chain n f l)   = ho-chain n f l
        go (fv-ctrl c)        = ho-none refl
        go (fv-room q)        = ho-none refl
        go (fv-other _ h _)   = ho-none h
