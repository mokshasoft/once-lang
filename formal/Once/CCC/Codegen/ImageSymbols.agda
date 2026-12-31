-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.ImageSymbols — plan 0.107 phase d, layer 1: THE SYMBOLS
-- AN ABSTRACT IMAGE DEFINES AND REFERENCES.
--
-- `AsmWF` (`Once.CCC.Target.<arch>.File`) is a statement about the symbols of
-- the LOWERED file. Every one of them is the symbol of an abstract instruction,
-- and the rendering is shared by the three targets (`Once.CCC.Label.labelSym`,
-- `Once.Target.Symbol.once-symbol-path`), so the symbols can be read off the
-- ABSTRACT image once, arch-independently. Each arch then proves its lowering
-- is faithful to this reading (`Once.CCC.Target.<arch>.FileSymbols`), and the
-- file's well-formedness becomes a property of the image.
--
-- A `c-label` or a `c-entry` DEFINES a symbol; a jump, a branch, a direct call,
-- a code address, a SigOp call and the Host's `leave` (D320) REFERENCE one.
------------------------------------------------------------------------

module Once.CCC.Codegen.ImageSymbols where

open import Data.List using (List; []; _∷_; _++_)
open import Data.String using (String)

open import Once.CCC.Label using (once; callee; labelSym; thunkSym; e-fn)
open import Once.SigOp.Info using (module SigOpInfo)
open SigOpInfo using (name)
open import Once.Target.Symbol using (once-symbol-path)
import Data.Nat
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; FlatCtrl; module Room; instr-ctrl; instr-sigop; instr-room; Place; p-slot; p-at; p-rec; Src; s-reg; s-word; s-addr-slot; s-addr-at; s-tag; s-const; s-code; instr-load; instr-store; c-label; c-jmp; c-branch-tag-zero; c-branch-reg; c-entry; c-ret; c-call-fn; c-start; c-leave; c-push; c-pop; c-push-at; c-keep; c-call-top; instr-reg-op; r-sigop; ListOp; l-take; l-give; l-bump; l-bumpt; l-fits; l-room; l-link; l-next; instr-list)
open import Once.Target.SymbolFresh using (host-leave-symbol; host-exhausted-symbol; alloc-record-symbol)

-- The program's portable entry (plan 0.123 C.5): the Host's `enter` (Linux:
-- `_start`) sets up the region and jumps here. The compiler emits no data and
-- knows no platform.
entry-symbol : String
entry-symbol = "once_main"

ctrl-defs : FlatCtrl → List String
ctrl-defs (c-label n)   = labelSym (once n) ∷ []
ctrl-defs (c-entry e _) = labelSym (callee e) ∷ []
ctrl-defs (c-jmp _)                 = []
ctrl-defs (c-branch-tag-zero _)     = []
ctrl-defs (c-branch-reg _ _ _)      = []
ctrl-defs (c-ret _)                 = []
ctrl-defs (c-call-fn _)             = []
ctrl-defs (c-start _ _)               = []
ctrl-defs c-leave                   = []
ctrl-defs (c-push _)                = []
ctrl-defs (c-pop _)                 = []
ctrl-defs (c-push-at _ _)           = []
ctrl-defs (c-keep _)                = []
ctrl-defs (c-call-top _)            = []

ctrl-refs : FlatCtrl → List String
ctrl-refs (c-jmp n)                 = labelSym (once n) ∷ []
ctrl-refs (c-branch-tag-zero n)     = labelSym (once n) ∷ []
ctrl-refs (c-branch-reg _ _ n)      = labelSym (once n) ∷ []
ctrl-refs (c-call-fn f)             = labelSym (callee (e-fn f)) ∷ []
-- D488: the start's own check calls `once_exhausted`; it sets the limit in the record
ctrl-refs (c-start _ _)               = host-exhausted-symbol ∷ alloc-record-symbol ∷ []
-- D320: the Host's `leave`.
ctrl-refs c-leave                   = host-leave-symbol ∷ []
ctrl-refs (c-label _)               = []
ctrl-refs (c-entry _ _)             = []
ctrl-refs (c-ret _)                 = []
-- (a push's own check, against the frontier's register)
ctrl-refs (c-push _)                = host-exhausted-symbol ∷ []
ctrl-refs (c-push-at _ _)           = host-exhausted-symbol ∷ []
ctrl-refs (c-keep _)                = []
ctrl-refs (c-call-top f)            = labelSym (callee (e-fn f)) ∷ []
ctrl-refs (c-pop _)                 = []

instr-defs : AbstractInstr → List String
instr-defs (instr-ctrl c) = ctrl-defs c
{-# CATCHALL #-}
instr-defs _              = []

part-refs : Data.Nat.ℕ → List String
part-refs Data.Nat.zero    = []
part-refs (Data.Nat.suc _) = alloc-record-symbol ∷ host-exhausted-symbol ∷ []

-- D491 (the moving limit): a check's stack part, when it has words, reads the limit;
-- when the stack does not fit above it, checks the region (it may call) and stores a
-- lower limit
stack-refs : Data.Nat.ℕ → List String
stack-refs Data.Nat.zero    = []
stack-refs (Data.Nat.suc _) = alloc-record-symbol ∷ host-exhausted-symbol ∷ alloc-record-symbol ∷ []

-- D472: the allocator record is at its own symbol (the file defines it)
place-refs : Place → List String
place-refs (p-slot _) = []
place-refs (p-at _ _) = []
place-refs (p-rec _)  = alloc-record-symbol ∷ []

-- plan 0.53: a closure body's address is its label's
src-refs : Src → List String
src-refs (s-reg _)       = []
src-refs (s-word p)      = place-refs p
src-refs (s-addr-slot _) = []
src-refs (s-addr-at _ _) = []
src-refs (s-tag _)       = []
src-refs (s-const _ _)   = []
src-refs (s-code n)      = thunkSym n ∷ []

-- plan 0.159 C3: a list instruction that checks room calls the Host's `once_exhausted` when there is
-- none (the fit at a loop's end reads the limit in the record); the others are expanded before
list-refs : ListOp → List String
-- (a room no word count fits, riscv64's `out-code`, loads the record first: listed, as a room check's part is, `part-refs`)
list-refs (l-bumpt _ _) = alloc-record-symbol ∷ host-exhausted-symbol ∷ []
list-refs l-fits        = alloc-record-symbol ∷ host-exhausted-symbol ∷ []
list-refs (l-room _)    = alloc-record-symbol ∷ host-exhausted-symbol ∷ []
list-refs (l-take _ _)  = []
list-refs (l-give _ _)  = []
list-refs (l-bump _ _)  = []
list-refs (l-link _ h)  = place-refs (p-rec h)
list-refs (l-next _ h)  = place-refs (p-rec h)

instr-refs : AbstractInstr → List String
instr-refs (instr-ctrl c)           = ctrl-refs c
instr-refs (instr-sigop si)         = once-symbol-path (name si) ∷ []
instr-refs (instr-load s _)         = src-refs s
instr-refs (instr-store _ p)        = place-refs p
instr-refs (instr-list o)           = list-refs o
-- plan 0.123 A.4: the room check calls the Host's `once_exhausted` when it fails.
-- (D488 (a3): each part of a check reads the limit in the record, then may call; a part of
-- no words has no code, D485. D491: the stack part first, as it may lower the limit
-- the cells' part reads)
instr-refs (instr-room r)           = stack-refs (Room.room-s r) ++ part-refs (Room.room-h r)
{-# CATCHALL #-}
instr-refs _                        = []

adefs : AbstractTrace → List String
adefs []       = []
adefs (i ∷ is) = instr-defs i ++ adefs is

arefs : AbstractTrace → List String
arefs []       = []
arefs (i ∷ is) = instr-refs i ++ arefs is
