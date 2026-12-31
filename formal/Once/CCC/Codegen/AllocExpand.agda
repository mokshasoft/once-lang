-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpand — the cell allocator as abstract code (D470).
--
-- Plan 0.146 B1.6 item 3c2. `expand` takes a flat program whose allocations and
-- frees are the machine's primitives (`instr-alloc-heap k` a fresh block,
-- `instr-free-heap k` its block given back) and lowers them to abstract code over
-- free lists in the abstract heap, so no allocator is written or proved per arch:
--
--   * the RECORD (the reserved ref 0, `load-rec`/`store-rec`): word 0 the
--     frontier (per arch; the flat bump is `next-heap-ref`), words 1 and 2
--     scratch, word `3 + c` the head of class `c`'s list;
--   * a list ends in null (`SV-Tag 0`), an empty one is null: emptiness is a test of the head's register
--     (plan 0.159 C3, as the hand code's; a sentinel block before); a free block's first word links the next;
--   * alloc pops its class's head, or bumps the frontier by the class's block
--     size; free pushes the block on its class's list;
--   * the start (after `c-start`) makes every head null;
--   * a loop may hold a head itself (`instr-list`, plan 0.159 C3): taken, given back, and its fresh blocks bumped.
--
-- Every expansion keeps the registers the primitive keeps (alloc writes Output
-- only, free nothing): Output and Input1 are saved in the scratch words and put
-- back, so the simulation (3c3) relates the registers exactly.
--
-- Two allocators are two choices of `Classes` (D470 amended): `--alloc=slab`
-- (one class per node size, each its exact size) and `--alloc=pool` (one class,
-- the largest node size). The pass runs before the room checks, which count the
-- bump at the class's size.
------------------------------------------------------------------------

module Once.CCC.Codegen.AllocExpand where

open import Data.List using (List; []; _∷_; _++_; map; length)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; instr-ctrl; instr-alloc-heap; instr-reg-op; r-dead; instr-free-heap; instr-free-chain; instr-list; ListOp; l-take; l-give; l-bump; l-bumpt; l-fits; l-room; l-link; l-next; instr-store; free-link; instr-load-tag-lit
        ; load-rec; store-rec; load-at; store-at; mov-to-input; mov-to-output; AbstractReg; Output; s-reg
        ; c-label; c-jmp; c-branch-reg; cd-tag; c-start; c-call-fn; c-entry; c-ret; instr-load; s-word; p-rec; Input1)
open import Once.CCC.Label using (LabelId; mkLabelId; module LabelId; e-fn)
open import Data.Bool using (Bool; true; false)
open import Data.String using () renaming (_++_ to _++ˢ_)
open import Once.Target.Symbol using (showNat)
open import Data.Empty using (⊥)
open import Data.Product using (Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
open import Data.Maybe using (Maybe; just; nothing)
open import Once.CCC.Machine.Footprint using (HeapOp; h-alloc; h-free; h-chain; heap-of)
open import Once.Spec.Name using (canonical; CanonicalName)

------------------------------------------------------------------------
-- The allocator's choice: which list serves a block size, and the size it bumps
------------------------------------------------------------------------

record Classes : Set where
  field
    count : ℕ          -- the number of free lists
    cls   : ℕ → ℕ      -- a block size's list (below `count` for the program's sizes)
    bsz   : ℕ → ℕ      -- the size a block of that size is allocated at (at least it)
open Classes

-- the record's words
w-s1 w-s2 : ℕ
w-s1 = 1
w-s2 = 2

head-word : ℕ → ℕ
head-word c = 3 + c

-- the record's size: frontier, two scratch words, one head per list
rec-words : Classes → ℕ
rec-words C = 3 + count C

------------------------------------------------------------------------
-- Labels: the expansion's own, apart from every image label by their owner
-- (an image's is a block's name, `LinCore.Lower.jl`/`tl`), one pair per
-- allocation site at indices `2·site` and `2·site + 1` (an empty path, so
-- their symbols read back as every image label's: `LabelSymInj`)
------------------------------------------------------------------------

alloc-owner = canonical ("once-alloc" ∷ [])

alloc-label : ℕ → ℕ → LabelId
alloc-label site n = mkLabelId alloc-owner [] (n + (site + site))

lb-bump lb-done : ℕ → LabelId
lb-bump site = alloc-label site 0
lb-done site = alloc-label site 1

-- an image's label: not the expansion's owner
ImgL : LabelId → Set
ImgL m = LabelId.owner m ≡ alloc-owner → ⊥

-- one of a site's two labels
SiteL : LabelId → ℕ → Set
SiteL L s = Σ ℕ λ b → (b ≤ 1) × (L ≡ alloc-label s b)

-- an allocation by its kind (D833 option a): `false` the plain one, its block the frontier's next under the limit
-- (`instr-alloc-heap`); `true` one with words pushed, under the stack pointer (`l-bumpt`); and its bump, the same
allocI bumpI : Bool → AbstractReg → ℕ → AbstractInstr
allocI false d k = instr-alloc-heap d k
allocI true  d k = instr-list (l-bumpt d k)
bumpI = allocI

------------------------------------------------------------------------
-- The expansions
------------------------------------------------------------------------

module _ (C : Classes) where

  -- alloc of size `k` at `site`, the block into `d` (the pop's head, the bump's own write — the hand's `ALLOC2 dst`,
  -- `movq %r14, dst; testq; jz; movq 8(dst), %r14; jmp`). The scratch registers other than `d` are left dropped, the primitive's contract
  -- (`SMCore.dropScratch`): the bump path by the primitive itself, the pop path by the ghost `r-dead d`
  -- (no machine code), so no save and restore through the record's scratch words
  -- (its bump given: the frontier's next block checked against the limit (`instr-alloc-heap`, the room checks before
  -- it), or, in a function with words pushed, against the stack pointer itself (`l-bumpt`, D833 option a: the hand's
  -- `ALLOC3`; the limit checked where the function is left, `l-fits`))
  alloc-with : AbstractInstr → ℕ → AbstractReg → ℕ → AbstractTrace
  alloc-with bump site d k =
      instr-load (s-word (p-rec h)) d                        -- d := the head
    ∷ instr-ctrl (c-branch-reg (cd-tag d) true (lb-bump site)) -- null: the list is empty
    ∷ instr-list (l-next d h)                                -- head := the block's link
    ∷ instr-reg-op (r-dead d)                                -- the scratch words not to be read
    ∷ instr-ctrl (c-jmp (lb-done site))
    ∷ instr-ctrl (c-label (lb-bump site))
    ∷ bump                                                   -- the frontier's next block
    ∷ instr-ctrl (c-label (lb-done site))
    ∷ []
    where h = head-word (cls C k)

  alloc-code : ℕ → AbstractReg → ℕ → AbstractTrace
  alloc-code site d k = alloc-with (instr-alloc-heap d (bsz C k)) site d k

  -- (an allocation's code by its kind: `false` the plain one, `true` with words pushed (`l-bumpt`))
  alloc-codeB : Bool → ℕ → AbstractReg → ℕ → AbstractTrace
  alloc-codeB t site d k = alloc-with (bumpI t d (bsz C k)) site d k

  -- free of a size-`k` block (Input1 := it; Output and Input1 kept)
  free-code : ℕ → AbstractTrace
  free-code k =
      store-rec w-s1                                         -- save Output
    ∷ load-rec h ∷ store-at 0                                -- the block's link := the head
    ∷ mov-to-output ∷ store-rec h                            -- head := the block
    ∷ load-rec w-s1                                          -- Output back
    ∷ []
    where h = head-word (cls C k)

  -- ★ D633: a chain of size-`k` blocks freed whole (Output := its first, Input1 := its last; both
  -- kept): its last block's link := the head, the head := its first. The chain already links at
  -- `free-link`, its list's word, so the blocks between are not touched (the hand code's `SPLICE2`).
  -- D813 (PROTOTYPE): the first and the last in registers `f`, `l` (operands), the head where the arch keeps the
  -- record's word (x86-64: `%r14`): two moves, the hand's `SPLICE2`; no register but the head written
  chain-code : ℕ → AbstractReg → AbstractReg → AbstractTrace
  chain-code k f l =
      instr-list (l-link l h)                                -- the last's link := the head
    ∷ instr-store f (p-rec h)                                -- head := the first
    ∷ []
    where h = head-word (cls C k)

  -- the start's set-up: every head null (Output kept)
  heads : ℕ → AbstractTrace
  heads zero    = []
  heads (suc c) = store-rec (head-word c) ∷ heads c

  setup : AbstractTrace
  setup =
      store-rec w-s1 ∷ instr-load-tag-lit 0                  -- save Output; null
    ∷ heads (count C)
    ++ load-rec w-s1                                         -- Output back
    ∷ []

  -- a loop's hold on a list (plan 0.159 C3)
  list-code : ListOp → AbstractTrace
  list-code (l-take d k) = instr-load (s-word (p-rec (head-word (cls C k)))) d ∷ []
  list-code (l-give r k) = instr-store r (p-rec (head-word (cls C k))) ∷ []
  list-code (l-bump d k) = instr-alloc-heap d (bsz C k) ∷ []
  list-code (l-bumpt d k) = instr-list (l-bumpt d (bsz C k)) ∷ []
  list-code l-fits        = instr-list l-fits ∷ []
  list-code (l-room n)    = instr-list (l-room n) ∷ []
  list-code (l-link r h)  = instr-list (l-link r h) ∷ []
  list-code (l-next r h)  = instr-list (l-next r h) ∷ []

  -- one instruction at its site (its index in the program)
  expand-at : ℕ → AbstractInstr → AbstractTrace
  expand-at site (instr-alloc-heap d k)   = alloc-code site d k
  expand-at site (instr-free-heap k)      = free-code k
  expand-at site (instr-free-chain k f l) = chain-code k f l
  -- (D833 option a: an allocation with words pushed, popped or bumped as any, its bump against the stack pointer)
  expand-at site (instr-list (l-bumpt d k)) = alloc-codeB true site d k
  expand-at site (instr-list (l-take d k)) = list-code (l-take d k)
  expand-at site (instr-list (l-give r k)) = list-code (l-give r k)
  expand-at site (instr-list (l-bump d k)) = list-code (l-bump d k)
  expand-at site (instr-list l-fits)       = list-code l-fits
  expand-at site (instr-list (l-room n))   = list-code (l-room n)
  expand-at site (instr-list (l-link r h)) = list-code (l-link r h)
  expand-at site (instr-list (l-next r h)) = list-code (l-next r h)
  expand-at site (instr-ctrl (c-start b rsv)) = instr-ctrl (c-start b rsv) ∷ setup
  {-# CATCHALL #-}
  expand-at site i                        = i ∷ []

  expand-from : ℕ → AbstractTrace → AbstractTrace
  expand-from site []      = []
  expand-from site (i ∷ t) = expand-at site i ++ expand-from (suc site) t

  expand : AbstractTrace → AbstractTrace
  expand = expand-from 0

------------------------------------------------------------------------
-- ★ D482: THE ALLOCATOR AS A CALL, as the expansion of an OUTLINED program.
-- `outline ks P` is `P` with each allocation and free a call, in place, and one
-- primitive alloc and free routine per size of `ks` right after the start,
-- jumped over (`c-jmp skip-label … c-label skip-label`): the program's own code
-- keeps its order and its end, shifted by the routines' length. Its expansion
-- (`expand C (outline ks P)`) is the call mode: each routine's primitive becomes
-- the inline code once. The skip label's owner
-- is no block's and not the expansion's (`ImgL`).
------------------------------------------------------------------------

alloc-fn free-fn : ℕ → CanonicalName
alloc-fn k = canonical ("once-alloc" ∷ ("a" ++ˢ showNat k) ∷ [])
free-fn  k = canonical ("once-alloc" ∷ ("f" ++ˢ showNat k) ∷ [])

-- a site, called
-- (D528: a function of the footprint's heap op)
site-at : Maybe HeapOp → AbstractInstr → AbstractInstr
site-at (just (h-alloc k)) _ = instr-ctrl (c-call-fn (alloc-fn k))
site-at (just (h-free k))  _ = instr-ctrl (c-call-fn (free-fn k))
-- (D633: a chain's splice stays in place: five instructions, no routine)
site-at (just (h-chain k)) i = i
site-at nothing            i = i

site-call : AbstractInstr → AbstractInstr
site-call i = site-at (heap-of i) i

-- an instruction with no heap op is its own site
site-none : ∀ {i} → heap-of i ≡ nothing → site-call i ≡ i
site-none {i} h = cong (λ m → site-at m i) h

-- a size's two primitive routines
prim-routine : ℕ → AbstractTrace
prim-routine k =
    instr-ctrl (c-entry (e-fn (alloc-fn k)) 0) ∷ instr-alloc-heap Output k ∷ instr-ctrl (c-ret 0)
  ∷ instr-ctrl (c-entry (e-fn (free-fn k)) 0)  ∷ instr-free-heap k  ∷ instr-ctrl (c-ret 0) ∷ []

prim-routines : List ℕ → AbstractTrace
prim-routines []       = []
prim-routines (k ∷ ks) = prim-routine k ++ prim-routines ks

skip-label : LabelId
skip-label = mkLabelId (canonical ("once-outline" ∷ [])) [] 0

-- the routines, jumped over
skip : List ℕ → AbstractTrace
skip ks = instr-ctrl (c-jmp skip-label) ∷ prim-routines ks ++ instr-ctrl (c-label skip-label) ∷ []

-- the start, the routines, then the program's own code with its sites called
outline : List ℕ → AbstractTrace → AbstractTrace
outline ks []      = []
outline ks (i ∷ T) = i ∷ skip ks ++ map site-call T

-- the mode: inline (`--inline-alloc`) or by call (the default), over the program's sizes `ks`
expandₘ : Bool → Classes → List ℕ → AbstractTrace → AbstractTrace
expandₘ true  C ks P = expand C P
expandₘ false C ks P = expand C (outline ks P)
