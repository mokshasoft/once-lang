{-# OPTIONS --safe #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Spec.ABI — WHAT A CALLEE OWES AT A CALL (plan 0.111 S1, D767).
--
-- SPEC. A declaration of Σ is met by machine code that someone else wrote
-- (an Interpretation's stub, FFI out) and that the compiled program calls.
-- This module says, for ANY machine and ANY calling convention, when such a
-- callee meets a meaning `f : ⟦a⟧ᵇ → ⟦b⟧ᵇ`. It is a Hoare-style tracking
-- relation, one statement for every target:
--
--   * the PLACE of a value: a base value is laid out in words
--     (`Spec.ABI.Layout`); a scalar (`int`, `float`) is passed as its one
--     word in a register, a value of no words is not passed at all, and any
--     other value is passed by reference: the register holds the address of
--     its words (`place`, one definition for arguments and answers alike);
--   * the PRECONDITION (`Asks`), over the argument and the answer's
--     destination together (the domain is A ⊗ Dst_b, since a by-reference
--     answer is written where the caller says): the argument is in place, the
--     windows the callee may use are the program's own and pairwise apart,
--     and the stack pointer is aligned;
--   * the POSTCONDITION (`Post`): the callee returns with `f v`, read at the
--     target (`Spec.Boundary.readAt`), in the answer place, and keeps the
--     FRAME (the preserved registers, and every word of the program's own
--     memory outside the two windows it was given); or no answer exists
--     (`b` is empty) and the run ends there; or the run ends out of memory
--     (`exhausted`, which `Spec.Trace`'s `⊑` already lets any run do, D374).
--
-- Nothing else is said: caller-saved registers and flags hold some words
-- afterwards, and memory that is not the program's may change. The event a
-- call makes is not the callee's business: the machine reads it from the
-- argument place at the call (`decode-arg`, D383).
--
-- The environment ending the run at an operation whose answer type is
-- inhabited (a terminating signal, a block that is never answered) is outside
-- this statement, as it is outside `Spec.Observation`'s world, which answers
-- whenever an answer exists: it is the platform's contract (D767).
--
-- The conventions themselves (which register is which, per target) are
-- instances in the target layer (`Once.Target.<arch>.ABI`), as the target's
-- numbers are (`Spec.Numerics`, `Target.Arch.arch-numerics`).
------------------------------------------------------------------------

module Once.Spec.ABI where

open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_; yes)
open import Once.Spec.Signature using (BTy; ⟦_⟧ᵇ; NotEmpty; notEmpty?; unit; void; int; float)
import Once.Spec.Signature as S
open import Once.Spec.Word using (Carrier)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.Spec.Boundary using (readAt)
open import Once.Spec.ABI.Layout using (Cell; Layout; Read; Written; words; readWords)

------------------------------------------------------------------------
-- The machine and the convention
------------------------------------------------------------------------

-- A MACHINE, as a call sees it. A register always holds a word. Memory is read
-- a word at a time at word-aligned byte addresses (`nothing`: not mapped); a
-- write of any width changes only the aligned words it overlaps, so a frame
-- stated over aligned words is stated over every byte.
record Machine (Reg : Set) : Set₁ where
  field
    State   : Set
    reg     : State → Reg → Carrier
    load    : State → Carrier → Maybe Carrier   -- the word at an aligned byte address
    Resumes : State → State → Set               -- s' continues after the call s is at
    Owned   : Carrier → Set                     -- the calling program's own memory

-- A CONVENTION: where the words go, what the callee keeps, what it may use.
record Convention (Reg : Set) : Set where
  field
    word-bytes     : ℕ
    arg dst ret    : Reg      -- the argument; the answer's destination; the answer
    sp             : Reg      -- the stack pointer
    others         : List Reg -- the callee-saved registers besides sp
    call-words     : ℕ        -- the words the call instruction itself writes below the pre-call sp
    sp-align-words : ℕ        -- sp at the call is a multiple of this many words

  -- what the callee keeps: sp first
  preserved : List Reg
  preserved = sp ∷ others

------------------------------------------------------------------------
-- Placement: one rule, for arguments and answers
------------------------------------------------------------------------

data Place : Set where
  absent : Place   -- no words: nothing is passed
  in-reg : Place   -- one scalar word: in the register
  by-ref : Place   -- a block of words: its address in the register

-- By kind (D447): a scalar is its word, a product or a sum is a block (so
-- `Bool` = `unit + unit` is one), and `unit` and `void` are not passed.
place : BTy → Place
place unit      = absent
place void      = absent
place int       = in-reg
place float     = in-reg
place (a S.* b) = by-ref
place (a S.+ b) = by-ref

-- the words a value occupies in memory at a call: its words if it is a block
inMemory : Place → ℕ → ℕ
inMemory absent n = 0
inMemory in-reg n = 0
inMemory by-ref n = n

module Call {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) where
  open Machine M
  open Convention κ

  F = TargetNum.float-format tn

  Aligned : Carrier → Set
  Aligned x = Σ[ k ∈ ℕ ] x ≡ k * word-bytes

  -- the cells ws, from the address a up
  data WordsAt (s : State) : Carrier → List Cell → Set where
    []  : ∀ {a} → WordsAt s a []
    _∷_ : ∀ {a w ws} → load s a ≡ w → WordsAt s (a + word-bytes) ws → WordsAt s a (w ∷ ws)

  -- `At s r base p ws`: the words ws are at place p, by the register r, whose
  -- block (if any) is at base. A block's address is in the register: for an
  -- argument base is the register itself; for an answer base is the
  -- destination the caller gave, and the callee returns it (as C's sret).
  data At (s : State) (r : Reg) (base : Carrier) : Place → List Cell → Set where
    at-none : At s r base absent []
    at-reg  : ∀ {w} → reg s r ≡ w → At s r base in-reg (just w ∷ [])
    at-mem  : ∀ {ws} → reg s r ≡ base → WordsAt s base ws → At s r base by-ref ws

  -- THE ENCODINGS: a state holds v as the argument; a pre/post pair holds v as
  -- the answer (the destination is the pre-state's)
  _⊩ᵃ_∋_ : State → (b : BTy) → ⟦ b ⟧ᵇ → Set
  s ⊩ᵃ b ∋ v = Σ[ ws ∈ List Cell ] (Layout (Read F) b v ws × At s arg (reg s arg) (place b) ws)

  _⨾_⊩ʳ_∋_ : State → State → (b : BTy) → ⟦ b ⟧ᵇ → Set
  s ⨾ s' ⊩ʳ b ∋ v = Σ[ ws ∈ List Cell ] (Layout (Written F) b v ws × At s' ret (reg s dst) (place b) ws)

  -- WINDOWS: a base address and a number of words
  Window : Set
  Window = Carrier × ℕ

  _∈ʷ_ : Carrier → Window → Set
  x ∈ʷ (base , n) = base ≤ x × x < base + n * word-bytes

  -- the window of a callee that uses n words of stack: below the pre-call sp, after
  -- what the call instruction writes (the window is the callee's, not the convention's)
  stack-window : ℕ → State → Window
  stack-window n s = (reg s sp ∸ (call-words + n) * word-bytes , call-words + n)

  arg-window : BTy → State → Window
  arg-window a s = (reg s arg , inMemory (place a) (words a))

  dst-window : BTy → State → Window
  dst-window b s = (reg s dst , inMemory (place b) (words b))

  -- THE PRECONDITION, at the call: argument type a, answer type b, a callee using n words of stack
  record Asks (a b : BTy) (n : ℕ) (s : State) (v : ⟦ a ⟧ᵇ) : Set where
    field
      argument    : s ⊩ᵃ a ∋ v
      sp-aligned  : Σ[ k ∈ ℕ ] reg s sp ≡ k * (sp-align-words * word-bytes)
      arg-aligned : ∀ {x} → x ∈ʷ arg-window a s → Aligned (reg s arg)
      dst-aligned : ∀ {x} → x ∈ʷ dst-window b s → Aligned (reg s dst)
      stack-own   : ∀ {x} → x ∈ʷ stack-window n s → Owned x
      arg-own     : ∀ {x} → x ∈ʷ arg-window a s → Owned x
      dst-own     : ∀ {x} → x ∈ʷ dst-window b s → Owned x
      arg-apart   : ∀ {x} → x ∈ʷ arg-window a s → ¬ (x ∈ʷ stack-window n s)
      dst-apart   : ∀ {x} → x ∈ʷ dst-window b s → ¬ (x ∈ʷ arg-window a s) × ¬ (x ∈ʷ stack-window n s)

  -- THE FRAME: what a callee using n words of stack keeps
  record Frame (b : BTy) (n : ℕ) (s s' : State) : Set where
    field
      resumes : Resumes s s'
      regs    : ∀ r → r ∈ preserved → reg s' r ≡ reg s r
      memory  : ∀ x → Aligned x → Owned x → ¬ (x ∈ʷ stack-window n s) → ¬ (x ∈ʷ dst-window b s)
              → load s' x ≡ load s x

  -- A CALLEE, from the call: it returns, or the run ends (no answer exists),
  -- or the run ends out of memory
  data Outcome : Set where
    returns  : State → Outcome
    halts    : Outcome
    exhausts : Outcome

  -- A CALLEE: its code, from the call, and the words of stack it uses below what
  -- the call writes (its window: every declaration's own, D776)
  record Callee : Set where
    constructor callee
    field
      stack : ℕ
      run   : State → Outcome

  -- THE POSTCONDITION, for the meaning f at the call s
  data Post (b : BTy) (n : ℕ) (s : State) (f : NotEmpty b → ⟦ b ⟧ᵇ) : Outcome → Set where
    -- at the inhabitant the trace asks the world at (`Observation.after`): a sum
    -- type may have two, and an answer may differ between them
    answered : ∀ {s'} (p : NotEmpty b) → notEmpty? b ≡ yes p → s ⨾ s' ⊩ʳ b ∋ readAt tn b (f p) → Frame b n s s'
             → Post b n s f (returns s')
    no-answer : ¬ NotEmpty b → Post b n s f halts
    ran-out   : Post b n s f exhausts

  -- THE CALLEE MEETS f: from every state that asks, the outcome is allowed
  Tracks : (a b : BTy) → (⟦ a ⟧ᵇ → NotEmpty b → ⟦ b ⟧ᵇ) → Callee → Set
  Tracks a b f c = ∀ s v → Asks a b (Callee.stack c) s v → Post b (Callee.stack c) s (f v) (Callee.run c s)

  -- THE OBSERVATION of an argument (D383): the machine reads it at the call;
  -- the callee does not choose it

  -- n cells from the address x up
  loadWords : State → Carrier → ℕ → List Cell
  loadWords s x zero    = []
  loadWords s x (suc n) = load s x ∷ loadWords s (x + word-bytes) n

  -- the argument's cells, at its place
  wordsOf : State → Place → ℕ → List Cell
  wordsOf s absent n = []
  wordsOf s in-reg n = just (reg s arg) ∷ []
  wordsOf s by-ref n = loadWords s (reg s arg) n

  decode-arg : State → (a : BTy) → Maybe ⟦ a ⟧ᵇ
  decode-arg s a = Data.Maybe.map proj₁ (readWords F a (wordsOf s (place a) (words a)))
