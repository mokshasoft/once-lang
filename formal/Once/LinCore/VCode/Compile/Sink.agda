-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Sink — PROTOTYPE (plan 0.159, the build loop): a pure instruction sunk to
-- just before its first use.
--
-- Within a block's straight-line code, a pure instruction (a pure sigop, a literal, a tag, a code word,
-- a flag, an address) moves down past every instruction that neither reads what it defines nor
-- redefines what it reads, and is no call; a load also past no instruction that writes or frees memory.
-- The walk is from the end, so an instruction's operands' definitions follow it down: a literal lands
-- before its sigop (the immediate), a tag before its branch (the literal branch), a compare before its
-- flag and branch (the compare-and-branch). Its point: a value's definition after its operands' last
-- other uses, so it may take an operand's register (the loop's `n - 1` after the cell's stores of `n`,
-- coalesced with the loop's parameter by the allocator's move preference).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Sink (fmt : TargetNum) where

open import Data.Nat using (ℕ; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map; length; filterᵇ)
import Data.List
import Data.Bool.ListAction
open import Data.Bool.ListAction using (any)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)
open import Once.LinCore.VCode.Compile.WordSig fmt using (wordSig)

-- what may sink: a WORD SigOp alone (plan 0.159 B4, `Compile.WordSig`): the machine runs it by its value, the memory
-- as it was, so a run with it moved is the run without, the environment's order aside. A constant is made at its use
-- by the walk; a load, a literal, a tag test write the registers, so they stay.
data Kind : Set where
  k-pure k-no : Kind

pureK : Bool → Kind
pureK true  = k-pure
pureK false = k-no

kindI : VIns ℕ → Kind
kindI (vop s as rs)  = pureK (wordSig s)
{-# CATCHALL #-}
kindI i              = k-no

-- a load: a sunk instruction is not placed after one (its residue reads the instruction after it, `Trace.Residue.ResL`)
loadI : VIns ℕ → Bool
loadI (vld d p k) = true
{-# CATCHALL #-}
loadI i           = false

-- an instruction a sunk one does not pass: a call, a load (`passK`)
callI : VIns ℕ → Bool
callI (vcall f as rs)    = true
callI (vcallt f as rs)   = true
callI (vcallc c w as rs) = true
{-# CATCHALL #-}
callI i                  = false

anyIn : List ℕ → List ℕ → Bool
anyIn xs ys = any (λ x → memN x ys) xs

-- the name of a constant: a literal, a tag, a code word
constI : VIns ℕ → List ℕ
constI (vlit d v)  = d ∷ []
constI (vtag d t)  = d ∷ []
constI (vcode d ℓ) = d ∷ []
{-# CATCHALL #-}
constI i           = []

-- (plan 0.159 B4: nothing passes a call — the walk makes a constant at its use already, C14 — so a sunk block and its
-- lowering agree from the block's first call on)
passK : Kind → VIns ℕ → VIns ℕ → Bool
passK k-pure i j = not (anyIn (defI i) (useI j)) ∧ not (anyIn (defI j) (useI i)) ∧ not (anyIn (defI j) (defI i)) ∧ not (callI j) ∧ not (loadI j)
passK k-no   i j = false

-- the names a code reads
usesK : VCode ℕ → List ℕ
usesK (i ⨾ c)             = useI i ++ usesK c
usesK (jmp l as)          = as
usesK (brt t l₀ a₀ l₁ a₁) = t ∷ a₀ ++ a₁
usesK (ret xs)            = xs
usesK leave               = []

-- (sinking `i` past `j` extends no live range: each of `i`'s operands is read again at `j` or after)
-- (a constant's name — a literal, a tag, a code word, `ks` — is free to keep: an immediate, or made again)
keeps : List ℕ → VIns ℕ → VIns ℕ → VCode ℕ → Bool
keeps ks i j c = Data.Bool.ListAction.all (λ a → memN a ks ∨ memN a (useI j) ∨ memN a (usesK c)) (useI i)

constK : VCode ℕ → List ℕ
constK (i ⨾ c)             = constI i ++ constK c
constK (jmp l as)          = []
constK (brt t l₀ a₀ l₁ a₁) = []
constK (ret xs)            = []
constK leave               = []

-- ★ (plan 0.159 C11) an instruction of one operand but constants, itself no constant: past its operand's last read it
-- trades its answer's range for the operand's, so nothing more is live, and the answer may take the operand's
-- register (a build's `n - 1`, past the last use of `n`)
trades : List ℕ → VIns ℕ → Bool
trades ks i = isPure (kindI i) ∧ Data.List.null (constI i) ∧ (length (filterᵇ (λ a → not (memN a ks)) (useI i)) ≡ᵇ 1)
  where
    isPure : Kind → Bool
    isPure k-pure = true
    isPure k-no   = false

-- such an instruction, or a constant, past a constant `j` and the instruction `j′` that reads it, at once (nothing sinks
-- between them)
hops : List ℕ → VIns ℕ → VIns ℕ → VIns ℕ → Bool
hops ks i j j′ = (trades ks i ∨ not (Data.List.null (constI i))) ∧ anyIn (constI j) (useI j′) ∧ passK (kindI i) i j ∧ passK (kindI i) i j′

-- `i` placed down `c`, before the first instruction it may not pass (or the jump)
place   : List ℕ → VIns ℕ → VCode ℕ → VCode ℕ
placeIf : List ℕ → Bool → VIns ℕ → VIns ℕ → VCode ℕ → VCode ℕ
-- (prototype) a constant (`constI`) already sits at its use, placed so by the walk: nothing sinks between
-- them (the literal stays the next sigop's immediate, the tag the next branch's)
place ks i (j ⨾ (j′ ⨾ c)) =
  if hops ks i j j′ then j ⨾ (j′ ⨾ place ks i c)
  else placeIf ks (passK (kindI i) i j ∧ (keeps ks i j (j′ ⨾ c) ∨ trades ks i) ∧ Data.List.null (constI j)) i j (j′ ⨾ c)
{-# CATCHALL #-}
place ks i (j ⨾ c) = placeIf ks (passK (kindI i) i j ∧ (keeps ks i j c ∨ trades ks i) ∧ Data.List.null (constI j)) i j c
{-# CATCHALL #-}
place ks i c       = i ⨾ c
placeIf ks true  i j c = j ⨾ place ks i c
placeIf ks false i j c = i ⨾ j ⨾ c

-- ★ the block's stretch before its first call sunk, the code from that call on as it is (B4)
sinkC : List ℕ → VCode ℕ → VCode ℕ
sinkC ks (i ⨾ c)               = if callI i then i ⨾ c else place ks i (sinkC ks c)
sinkC ks (jmp l as)            = jmp l as
sinkC ks (brt t l₀ a₀ l₁ a₁)   = brt t l₀ a₀ l₁ a₁
sinkC ks (ret xs)              = ret xs
sinkC ks leave                 = leave

sinkB : List ℕ → VBlock ℕ → VBlock ℕ
sinkB ks b = vblock (VBlock.params b) (sinkC ks (VBlock.body b))

sinkG : VFun ℕ → List ℕ → VFun ℕ
sinkG f ks = vfun (VFun.name f) (VFun.frame f) (VFun.params f) (sinkC ks (VFun.entry f)) (map (sinkB ks) (VFun.blocks f)) (VFun.retw f)

sinkF : VFun ℕ → VFun ℕ
sinkF f = sinkG f (constK (VFun.entry f) ++ Data.List.concatMap (λ b → constK (VBlock.body b)) (VFun.blocks f))
