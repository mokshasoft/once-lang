-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyLoop — plan 0.157 S2 step 7, D513 (2): a list's COPY as a
-- LOOP, the flat code of the image's one copy step (`lcopy`). A layer of
-- `LoopL` (`1 + C * Id`, `1 + Id`) has its one link as its LAST word. The copy
-- allocates post-order (`Values.copy`: the tail's cell first), so the loop
-- goes down REVERSING the lent list's links (D503), the head marked by tag 0
-- (the chain's end), and comes back restoring them, building each copy cell
-- on the copy of the tail. Constant stack, no extra cell; between the image's
-- steps the lent list is as it was (D513: the writes are the step's own).
--
-- The frame's scratch, below the stack's top `bot` (`Layout.peakI`): the
-- copy so far `a` (the result's slot), the cursor `c`, the reversed chain's
-- top `p`, a temporary `t`, a node's words `b…` (its link `q`, the last).
------------------------------------------------------------------------

module Once.LinCore.CopyLoop where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_)
open import Data.List using (List; []; _∷_; _++_)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Machine.SMCore
  using ( AbstractTrace; instr-ctrl; c-label; c-jmp; c-branch-tag-zero; store-at-slot; restore-input
        ; mov-to-input; mov-to-output; instr-alloc-heap; instr-load-tag-lit)
open import Once.LinCore.MoveCode using (mvPS; mvSP; mvSS)

-- the scratch slots, from the buffer `b…` up (`Lower`: `b = bot ∸ (4 + wL)`, so `a = bot ∸ 1`)
module Slots (b wL : ℕ) where
  t p c a q : ℕ
  t = wL + b
  p = suc t
  c = suc p
  a = suc c
  q = (wL ∸ 1) + b

-- the pieces, over the scratch
module Pieces (b wL : ℕ) where
  open Slots b wL

  -- a node's words into the buffer, the buffer into a node
  rd wr : ℕ → AbstractTrace
  rd x = restore-input x ∷ mvPS 0 b wL
  wr x = restore-input x ∷ mvSP b 0 wL

  -- a fresh cell holding the buffer, the copy so far (`Lower`'s `lIn`)
  new : AbstractTrace
  new = instr-alloc-heap (1 ⊔ wL) ∷ mov-to-input ∷ mvSP b 0 wL ++ mov-to-output ∷ store-at-slot a ∷ []

  -- the buffer's tag
  tag : ℕ → AbstractTrace
  tag k = instr-load-tag-lit k ∷ store-at-slot b ∷ []

  -- branch on the tag of the node a slot points at
  br : ℕ → LabelId → AbstractTrace
  br x L = restore-input x ∷ instr-ctrl (c-branch-tag-zero L) ∷ []

  -- the head (a cons): marked by tag 0, the chain's top; the cursor its link
  head : AbstractTrace
  head = rd c ++ mvSS c p 1 ++ mvSS q c 1 ++ tag 0 ++ wr p

  -- a step down: the cursor's link turned to the chain, the cursor onto the chain
  down : AbstractTrace
  down = rd c ++ mvSS q t 1 ++ mvSS p q 1 ++ mvSS c p 1 ++ mvSS t c 1 ++ wr p

  -- a step back: the chain's top's link restored to the cursor, its copy built
  back : AbstractTrace
  back = rd p ++ mvSS q t 1 ++ mvSS c q 1 ++ mvSS p c 1 ++ mvSS t p 1 ++ wr c ++ mvSS a q 1 ++ new

  -- the head, last: its tag and link restored, its copy built
  last : AbstractTrace
  last = rd p ++ tag 1 ++ mvSS c q 1 ++ wr p ++ mvSS a q 1 ++ new

-- ★ the copy of the list `e`'s slot points at, into slot `a`; labels `L 0 … L 5`
copyLoop : (ℕ → LabelId) → (e b wL : ℕ) → AbstractTrace
copyLoop L e b wL =
  mvSS e c 1 ++ br c (L 4)
  ++ head
  ++ instr-ctrl (c-label (L 0)) ∷ br c (L 1)
  ++ down ++ instr-ctrl (c-jmp (L 0)) ∷ []
  ++ instr-ctrl (c-label (L 1)) ∷ rd c ++ new
  ++ instr-ctrl (c-label (L 2)) ∷ br p (L 3)
  ++ back ++ instr-ctrl (c-jmp (L 2)) ∷ []
  ++ instr-ctrl (c-label (L 3)) ∷ last ++ instr-ctrl (c-jmp (L 5)) ∷ []
  ++ instr-ctrl (c-label (L 4)) ∷ rd c ++ new
  ++ instr-ctrl (c-label (L 5)) ∷ []
  where
    open Slots b wL
    open Pieces b wL

-- its labels
copyLabels : ℕ
copyLabels = 6
