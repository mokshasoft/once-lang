-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.Peephole — plan 0.159 (unproved): two rules over a target's instructions, the target's facts in
-- a record (`PeepArch`; both x86 instantiate it, riscv64 has no flags and no scaled address):
--   1. an address formed and a literal added to it are one `lea` (`3x + 1`);
--   2. a test of a word against 0, before a jump on the zero flag alone, is dropped where the flags still are those
--      of the `add`/`sub` that wrote the word: only instructions that leave the flags and the word alone lie between
--      (the loop's `dec; jnz`).
------------------------------------------------------------------------

module Once.CCC.Target.Peephole where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)

record PeepArch : Set₁ where
  field
    Reg Ins : Set
    sameR   : Reg → Reg → Bool
    -- the register whose new word's being 0 is the zero flag after the instruction
    sets    : Ins → Maybe Reg
    -- the register an instruction compares with 0, its only effect the flags
    tests   : Ins → Maybe Reg
    -- a jump that reads the zero flag alone
    zOnly   : Ins → Bool
    -- the flags and the register's word stay
    keeps   : Reg → Ins → Bool
    -- two instructions as one
    fuse    : Ins → Ins → Maybe Ins

module Peep (A : PeepArch) where
  open PeepArch A

  fuseW : Ins → List Ins → List Ins
  fuseW p []       = p ∷ []
  fuseW p (i ∷ is) = maybe′ (λ k → fuseW k is) (p ∷ fuseW i is) (fuse p i)

  nextZ : Bool → List Ins → Bool
  nextZ b []      = false
  nextZ b (j ∷ _) = b ∧ zOnly j

  same : Maybe Reg → Maybe Reg → Bool
  same (just r) (just q) = sameR r q
  same (just r) nothing  = false
  same nothing  _        = false

  -- the flags' word after an instruction
  after : Maybe Reg → Ins → Maybe Reg → Maybe Reg
  after z        i (just r) = just r
  after (just r) i nothing  = if keeps r i then just r else nothing
  after nothing  i nothing  = nothing

  flags : Maybe Reg → List Ins → List Ins
  flags z []       = []
  flags z (i ∷ is) = if nextZ (same z (tests i)) is then flags z is else i ∷ flags (after z i (sets i)) is

  -- ★ the pass
  peep : List Ins → List Ins
  peep []       = []
  peep (i ∷ is) = flags nothing (fuseW i is)
