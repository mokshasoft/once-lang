-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.InstrSlot   (Plan 0.54 rung D, item 2)
--
-- THE SLOT AN INSTRUCTION ADDRESSES, if any.
--
-- This is what ties a slot-liveness fact to the instruction actually fetched:
-- a claim stated for an *arbitrary* slot at a site is not a weaker assumption,
-- it is an inconsistent one (`slot ≔ frame-slots` refutes it). It lives here, in
-- the machine layer, because BOTH sides of the slot argument need it: the
-- flat↔x86-64 correspondence (`ConcFlatSim.slot-read-in-frame`) and the emitter
-- (`Once.CCC.Codegen.SlotBudget`, which bounds it by the static budget).
--
-- ENUMERATED, with no catch-all, so it REDUCES at the use sites (a catch-all
-- does not survive the case-tree translation).
------------------------------------------------------------------------

module Once.CCC.Machine.InstrSlot where

open import Data.Maybe using (Maybe; just; nothing)

open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (Slot)

-- D527: a load's or a store's slot is its operand's.
place-slot : Place → Maybe Slot
place-slot (p-slot k)  = just k
place-slot (p-at _ _)  = nothing
place-slot (p-rec _)   = nothing

src-slot : Src → Maybe Slot
src-slot (s-reg _)       = nothing
src-slot (s-word p)      = place-slot p
src-slot (s-addr-slot k) = just k
src-slot (s-addr-at _ _) = nothing
src-slot (s-tag _)       = nothing
src-slot (s-const _ _)   = nothing
src-slot (s-code _)      = nothing

slot-of : AbstractInstr → Maybe Slot
slot-of (instr-load s _)       = src-slot s
slot-of (instr-store _ p)      = place-slot p
slot-of instr-call-closure     = nothing
slot-of (instr-sigop _)        = nothing
slot-of instr-save-closure-reg = nothing
slot-of (instr-alloc-heap _ _)   = nothing
slot-of (instr-reg-op _)       = nothing
slot-of (instr-free-heap _)    = nothing
slot-of (instr-free-chain _ _ _)   = nothing
slot-of (instr-list _)   = nothing
slot-of (instr-room _)         = nothing
slot-of (instr-ctrl _)         = nothing
