-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.Machine (was `Image`, T4b) — plan 0.146 B1.4a: the stack machine with FINITE code.
--
-- A16's `Machine` expands a fold, a loop, an observation, a closure's body
-- and a deep copy or free when it reaches them; an image's code is finite.
-- Here code CALLS BLOCKS, each named by what it runs (`Key`):
--
--   * a closure's body (the `Lam` the run's closure value holds is its code
--     word), a fold of an algebra, an observation of a ν, and the copy and
--     the free of a type;
--   * a block's code is a FUNCTION of its key, at a closed shape (D434):
--     compiled once, called from anywhere, in a frame of its own (A16's
--     `enter … leave`): a configuration holding the caller's top view and the
--     argument; a fold's block calls itself on each child;
--   * the values are the run's (`Events.Semantics.MV`): a cell's code word is its
--     `Lam`, so applying, copying or freeing a closure or a ν dispatches on
--     what its cell holds: a call of the cell's TRAMPOLINE (D436), a block
--     that does the cell's part and calls the block above, as the flat run
--     does (`Lower.tramp`), frame for frame;
--   * the loop is a structured instruction over its round's finite code.
--
-- Finiteness — a program reaches finitely many keys (its subterms and their
-- types) — is B1.4b's, where the keys are numbered into labels.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; Σ; _,_)
import Data.Bool
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.Any as Any
import Data.Unit
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Image.Machine
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV; bswap)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.IR.Semantics.Trace using (T; call)
open Sg using (dom; cod)
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; see; Cfg; _∥_)
open import Once.SourcePath using (SrcPath)

------------------------------------------------------------------------
-- 1. BLOCKS, NAMED BY WHAT THEY RUN.
------------------------------------------------------------------------

-- a block's signature: the environment's top it reads (if any), its operand
-- and its result
record BSig : Set where
  constructor bsig
  field
    top : Maybe LTy
    dom : LTy
    cod : LTy
open BSig

-- the environment stack a block sees: its top, over the caller's
_⊳_ : Maybe LTy → List LTy → List LTy
nothing ⊳ Es = Es
just E  ⊳ Es = E ∷ Es

data Key : BSig → Set where
  -- a closure's body: one-shot (it owns its environment beside the
  -- argument), many-use (it reads it lent)
  kbody1 : ∀ {Γ g X A B} → Defs Γ → (b : Tm Γ One (X ⊗t A) B) → Gd g b → Key (bsig nothing (X ⊗t A) B)
  kbodyω : ∀ {Γ g X A B} → Defs Γ → (b : Tm Γ X A B) → Gd g b → Key (bsig (just X) A B)
  -- a fold of an algebra: the node's cell freed, each child folded (the
  -- block calling itself), the algebra on the layer. (plan 0.159 T3b S2, D768: `at`, the
  -- `lcata`'s source path, copied; the block's code does not read it, only `--report` does
  -- (`Compile.Report`); a fold's self-call names its own key, `at` included)
  kfold  : ∀ {Γ} {at : SrcPath} → Defs Γ → ∀ F {E A} → Tm Γ E (LF∙ F A) A → Key (bsig (just E) (μt F) A)
  -- ★ D520: a LENT fold: the node in the top view beside `E`, each child folded lent (the
  -- block calling itself), the algebra on `E` and the layer lent; nothing freed
  kbfold : ∀ {Γ} {at : SrcPath} → Defs Γ → ∀ F {E A} → lentOn ≡ Data.Bool.true
         → Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A → Key (bsig (just (μt F ⊗t E)) One A)
  -- a ν's observation: `obsT` on its coalgebra and seed
  kobs   : ∀ {Γ} → Defs Γ → ∀ F S → Key (bsig nothing (Coalg F S ⊗t S) (LF∙ F (Nu F)))
  -- a COPY of the value the top view sees (`dup`'s, D422: deep), and the
  -- FREE of every cell of the operand (`drop`'s)
  kcopy  : ∀ A → Key (bsig (just A) One A)
  kfree  : ∀ A → Key (bsig nothing A One)
  -- ★ D436: a TRAMPOLINE, the block a cell's code word names: the cell's
  -- part (its contents out, the cell freed or kept), then the block above,
  -- in a frame of its own — the flat run's (`Lower.tramp`), frame for frame.
  -- A copy's and a free's are per contents type `X` (the cell's type `C`
  -- only types the frame)
  ktr1   : ∀ {Γ g X A B} → Defs Γ → (b : Tm Γ One (X ⊗t A) B) → Gd g b → Key (bsig nothing (Fn once g A B ⊗t A) B)
  ktrω   : ∀ {Γ g X A B} → Defs Γ → (b : Tm Γ X A B) → Gd g b → Key (bsig (just (Fn many g A B)) A B)
  ktro   : ∀ {Γ} → Defs Γ → ∀ F (S : LTy) → Key (bsig nothing (Nu F) (LF∙ F (Nu F)))
  ktrc   : ∀ (X C : LTy) → Key (bsig (just C) One C)
  ktrf   : ∀ (X C : LTy) → Key (bsig nothing C One)

-- the block a closure's code word names
key-of : ∀ {k g X A B} → Lam k g X A B → Σ BSig Key
key-of (c1 ds b γ) = _ , kbody1 ds b γ
key-of (cω ds b γ) = _ , kbodyω ds b γ
key-of (cωᶜ ds b₀ γ) = _ , kbodyω ds (cin b₀) (cin-gd b₀ γ)

-- ★ D480: the owned body's block a cell's word 4 names (a one-shot closure's: its body; a many-use
-- one's: its owned body), the block of the one-shot closure it becomes (`once-of`)
okey : ∀ {k g X A B} → Lam k g X A B → Σ BSig Key
okey (c1 ds b γ)   = _ , kbody1 ds b γ
okey (cω ds b γ)   = _ , kbody1 ds (ownω b) (own-gdb b γ)
okey (cωᶜ ds b₀ γ) = _ , kbody1 ds b₀ γ

-- ★ D480: a many-use closure's owned body's block (its owned entry calls it)

-- the trampoline a closure's code word enters
tr1 : ∀ {g X A B} → Lam once g X A B → Key (bsig nothing (Fn once g A B ⊗t A) B)
tr1 (c1 ds b γ) = ktr1 ds b γ

trω : ∀ {g X A B} → Lam many g X A B → Key (bsig (just (Fn many g A B)) A B)
trω (cω ds b γ) = ktrω ds b γ
trω (cωᶜ ds b₀ γ) = ktrω ds (cin b₀) (cin-gd b₀ γ)

------------------------------------------------------------------------
-- 2. THE INSTRUCTIONS: A16's, with calls in place of expansion.
------------------------------------------------------------------------

data Codeᴵ : Sh → Sh → Set
data Insᴵ : Sh → Sh → Set where
  unpair  : ∀ {Es A B S} → Insᴵ (Es ∣ (A ⊗t B) ∷ S) (Es ∣ A ∷ B ∷ S)
  pair    : ∀ {Es A B S} → Insᴵ (Es ∣ A ∷ B ∷ S) (Es ∣ (A ⊗t B) ∷ S)
  swap    : ∀ {Es A B S} → Insᴵ (Es ∣ A ∷ B ∷ S) (Es ∣ B ∷ A ∷ S)
  unit    : ∀ {Es S} → Insᴵ (Es ∣ S) (Es ∣ One ∷ S)
  -- a generator that touches at most one cell and calls nothing: one step
  prim    : ∀ {Γ} (ds : Defs Γ) {Es A B S} → LTm Γ A B → Insᴵ (Es ∣ A ∷ S) (Es ∣ B ∷ S)
  untag   : ∀ {Es l X A S} → Insᴵ (Es ∣ (Ct l X ⊗t A) ∷ S) (Es ∣ (X ⊗t A) ∷ S)
  untag₁  : ∀ {Es l X S} → Insᴵ (Es ∣ Ct l X ∷ S) (Es ∣ X ∷ S)
  tag₁    : ∀ {Es l X S} → Insᴵ (Es ∣ X ∷ S) (Es ∣ Ct l X ∷ S)
  -- the views (A16's); `dup` lends its operand (a lend's slot owns it) to copy it
  elend   : ∀ {E Es X A S} → Insᴵ (E ∷ Es ∣ (X ⊗t A) ∷ S) ((E ⊗t X) ∷ E ∷ Es ∣ A ∷ S)
  eunlend : ∀ {E Es X B S} → Insᴵ ((E ⊗t X) ∷ E ∷ Es ∣ B ∷ S) (E ∷ Es ∣ (X ⊗t B) ∷ S)
  elift   : ∀ {Es S} → Insᴵ (Es ∣ S) (One ∷ Es ∣ S)
  efst    : ∀ {E₁ E₂ Es S} → Insᴵ ((E₁ ⊗t E₂) ∷ Es ∣ S) (E₁ ∷ (E₁ ⊗t E₂) ∷ Es ∣ S)
  esnd    : ∀ {E₁ E₂ Es S} → Insᴵ ((E₁ ⊗t E₂) ∷ Es ∣ S) (E₂ ∷ (E₁ ⊗t E₂) ∷ Es ∣ S)
  eout    : ∀ {F Es S} → Insᴵ (μt F ∷ Es ∣ S) (LF∙ F (μt F) ∷ μt F ∷ Es ∣ S)
  eoutq   : ∀ {F Es S} → Insᴵ (μt F ∷ Es ∣ S) (LF∙ F (μt F) ∷ μt F ∷ Es ∣ S)   -- no event: a copy's read
  eapp    : ∀ {l X Es S} → Insᴵ (Ct l X ∷ Es ∣ S) (X ∷ Ct l X ∷ Es ∣ S)
  epop    : ∀ {E Es S} → Insᴵ (E ∷ Es ∣ S) (Es ∣ S)
  eword   : ∀ {b Es S} → Insᴵ (Bt b ∷ Es ∣ One ∷ S) (Bt b ∷ Es ∣ Bt b ∷ S)
  -- ★ D520: a PAIR of views: the top view beside the second part of an entry below (a view
  -- is words, a μ's a pointer: its words copied, no cell, no event)
  epair   : ∀ {E Y X Es S} → lentOn ≡ Data.Bool.true → (Y ⊗t E) ∈ Es → Insᴵ (X ∷ Es ∣ S) ((X ⊗t E) ∷ X ∷ Es ∣ S)
  -- ★ a CALL: a block, in a frame of its own, on the caller's environment
  call    : ∀ {σ Es S} → Key σ → Insᴵ (top σ ⊳ Es ∣ dom σ ∷ S) (top σ ⊳ Es ∣ cod σ ∷ S)
  -- ★ THROUGH A CELL'S CODE WORD (D436): a call of the trampoline the cell
  -- names — apply a one-shot closure, a lent many-use one, observe a ν; copy
  -- a viewed closure or ν; free one
  icall   : ∀ {Es g A B S} → Insᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) (Es ∣ B ∷ S)
  icallω  : ∀ {Es g A B S} → Insᴵ (Fn many g A B ∷ Es ∣ A ∷ S) (Fn many g A B ∷ Es ∣ B ∷ S)
  -- ★ D480: a many-use closure made the one-shot closure of its owned body (word 4 into word 1),
  -- for its owned call (`levω`: `oncify ⨾ icall`)
  oncify  : ∀ {Es g A B S} → Insᴵ (Es ∣ (Fn many g A B ⊗t A) ∷ S) (Es ∣ (Fn once g A B ⊗t A) ∷ S)
  -- ★ D505: a node's contents EXCHANGED in place — the cell kept (its id, no event), its old
  -- layer handed back, the new one in its place: a fold's pointer reversal. The run owns the
  -- node (the fold consumes it), so no other value sees it rewired.
  -- (the layer a variable `L`, its equation carried: a computed type in the index trips coverage)
  xchg    : ∀ {Es F L S} → LF∙ F (μt F) ≡ L → Insᴵ (Es ∣ μt F ∷ L ∷ S) (Es ∣ μt F ∷ L ∷ S)
  iobs    : ∀ {Γ} (ds : Defs Γ) {Es F S} → Insᴵ (Es ∣ Nu F ∷ S) (Es ∣ LF∙ F (Nu F) ∷ S)
  ccopy   : ∀ {Es k g A B S} → Insᴵ (Fn k g A B ∷ Es ∣ One ∷ S) (Fn k g A B ∷ Es ∣ Fn k g A B ∷ S)
  ncopy   : ∀ {Es F S} → Insᴵ (Nu F ∷ Es ∣ One ∷ S) (Nu F ∷ Es ∣ Nu F ∷ S)
  -- ★ D513: the viewed LIST copied in one step (a layer of `LoopL`); its flat code the
  -- pointer-reversal loop (`CopyLoop`): between image steps the lent list is as it was
  lcopy   : ∀ {Es F S} → LoopL F → Insᴵ (μt F ∷ Es ∣ One ∷ S) (μt F ∷ Es ∣ μt F ∷ S)
  cfree   : ∀ {Es k g A B S} → Insᴵ (Es ∣ Fn k g A B ∷ S) (Es ∣ One ∷ S)
  nfree   : ∀ {Es F S} → Insᴵ (Es ∣ Nu F ∷ S) (Es ∣ One ∷ S)
  -- ★ a trampoline's cell part (D436): a one-shot closure's environment out
  -- (the cell freed), a many-use one's viewed, a ν's coalgebra and seed out
  -- (freed); a cell's contents viewed (a copy's), a fresh cell with the
  -- viewed cell's code words (a copy's), a cell's contents out (freed)
  open1   : ∀ {Es g X A B S} → Insᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) (Es ∣ (X ⊗t A) ∷ S)
  openω   : ∀ {Es g X A B S} → Insᴵ (Fn many g A B ∷ Es ∣ S) (X ∷ Fn many g A B ∷ Es ∣ S)
  nopen   : ∀ {Es F S S′} → Insᴵ (Es ∣ Nu F ∷ S′) (Es ∣ (Coalg F S ⊗t S) ∷ S′)
  copen   : ∀ {X C Es S} → Insᴵ (C ∷ Es ∣ S) (X ∷ C ∷ Es ∣ S)
  reclose : ∀ {X C Es S} → Insᴵ (C ∷ Es ∣ X ∷ S) (C ∷ Es ∣ C ∷ S)
  fopen   : ∀ {X C Es S} → Insᴵ (Es ∣ C ∷ S) (Es ∣ X ∷ S)
  -- ★ the loop (D317): a finite round, run again while it says so. (D657) `cnt`: its rounds spend the
  -- budget (the core's `iter`), or not (a fold's, a drop's)
  loop    : ∀ {E Es A B S} {cnt : Data.Bool.Bool} → Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S) → Insᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ B ∷ S)
  stuck   : ∀ {sh sh′} → Insᴵ sh sh′

infixr 5 _⨾_

-- (D657) the two loops: the core's `iter`, whose rounds the budget counts; a fold's or a drop's, which spend none
iloop floop : ∀ {E Es A B S} → Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S) → Insᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ B ∷ S)
iloop b = loop {cnt = Data.Bool.true} b
floop b = loop {cnt = Data.Bool.false} b

data Codeᴵ where
  end    : ∀ {sh} → Codeᴵ sh sh
  _⨾_    : ∀ {sh sh′ T} → Insᴵ sh sh′ → Codeᴵ sh′ T → Codeᴵ sh T
  case   : ∀ {Es A B S T} → Codeᴵ (Es ∣ A ∷ S) T → Codeᴵ (Es ∣ B ∷ S) T → Codeᴵ (Es ∣ (A ⊕t B) ∷ S) T
  ecase  : ∀ {E₁ E₂ Es S T} → Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T → Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T
         → Codeᴵ ((E₁ ⊕t E₂) ∷ Es ∣ S) T
  halted : ∀ {sh T} → Codeᴵ sh T

-- ★ a block: its signature's code, at a CLOSED shape (D434): a call runs it
-- in a configuration of its own, the caller's top view and the argument
Block : BSig → Set
Block σ = Codeᴵ (top σ ⊳ [] ∣ dom σ ∷ []) (top σ ⊳ [] ∣ cod σ ∷ [])

-- what a called block sees of the caller's environment: its top view
topv : ∀ t {Es} → Slots (t ⊳ Es) → Slots (t ⊳ [])
topv nothing  es = []ᵉ
topv (just E) es = vw (see es) []ᵉ

------------------------------------------------------------------------
-- 3. THE COMPILER: A16's `comp`, calling blocks.
------------------------------------------------------------------------

-- a label's body, as the key of its block
key1 : ∀ {Γ l g X A B} (ds : Defs Γ) → Γ ∋[ l ] sg once g X A B → Key (bsig nothing (X ⊗t A) B)
key1 (ds ▸ _)      (there p) = key1 ds p
key1 (ds ▸ b1 b γ) here      = kbody1 ds b γ

keyω : ∀ {Γ l g X A B} (ds : Defs Γ) → Γ ∋[ l ] sg many g X A B → Key (bsig (just X) A B)
keyω (ds ▸ _)      (there p) = keyω ds p
keyω (ds ▸ bω b γ) here      = kbodyω ds b γ

-- ★ D484: a term is the identity (its right factor's code then needs no swaps)
data IsLid {Γ E A} : ∀ {B} → Tm Γ E A B → Set where
  is-lid : IsLid lid

isLid? : ∀ {Γ E A B} (g : Tm Γ E A B) → Maybe (IsLid g)
isLid? lid = just is-lid
{-# CATCHALL #-}
isLid? _   = nothing

mutual
 compᴵ : ∀ {Γ} (ds : Defs Γ) {E A B} → Tm Γ E A B → ∀ {Es S T} → Codeᴵ (E ∷ Es ∣ B ∷ S) T → Codeᴵ (E ∷ Es ∣ A ∷ S) T
 compᴵ ds lid k            = k
 compᴵ ds (f ∘l g) k       = compᴵ ds g (compᴵ ds f k)
 compᴵ ds (f ⊗l g) k       = unpair ⨾ compᴵ ds f (rightᴵ ds g (isLid? g) (pair ⨾ k))
 compᴵ ds (lcase f g) k    = caseᴵ ds f g k (swapV f g)
 compᴵ ds (lcata F {at = a} owns alg) k  = call (kfold {at = a} ds F alg) ⨾ k
 compᴵ ds (lcata F {at = a} (borrows p) alg) k = call (kbfold {at = a} ds F p alg) ⨾ k
 compᴵ ds (liter f φ) k    = iloop (compᴵ ds f end) ⨾ k
 compᴵ ds (lapp p) k       = untag ⨾ call (key1 ds p) ⨾ k
 compᴵ ds (lend b) k       = elend ⨾ compᴵ ds b (eunlend ⨾ k)
 compᴵ ds (blift f) k      = elift ⨾ compᴵ ds f (epop ⨾ k)
 compᴵ ds (bfst f) k       = efst ⨾ compᴵ ds f (epop ⨾ k)
 compᴵ ds (bsnd f) k       = esnd ⨾ compᴵ ds f (epop ⨾ k)
 compᴵ ds (bcaseE f g) k   = ecase (compᴵ ds f (epop ⨾ k)) (compᴵ ds g (epop ⨾ k))
 compᴵ ds (bout f) k       = eout ⨾ compᴵ ds f (epop ⨾ k)
 compᴵ ds (bcopy {E = E}) k = call (kcopy E) ⨾ k
 compᴵ ds (bapp p) k       = eapp ⨾ call (keyω ds p) ⨾ epop ⨾ k
 compᴵ ds ρl k             = prim ds ρl ⨾ k
 compᴵ ds ρl⁻ k            = prim ds ρl⁻ ⨾ k
 compᴵ ds lul k            = prim ds lul ⨾ k
 compᴵ ds lul⁻ k           = prim ds lul⁻ ⨾ k
 compᴵ ds lassoc k         = prim ds lassoc ⨾ k
 compᴵ ds lassoc⁻ k        = prim ds lassoc⁻ ⨾ k
 compᴵ ds lswap k          = prim ds lswap ⨾ k
 compᴵ ds (dup {A = A}) k  = unit ⨾ swap ⨾ pair ⨾ elend ⨾ esnd ⨾ call (kcopy A) ⨾ epop ⨾ eunlend ⨾ k
 compᴵ ds (drop {A = A}) k = call (kfree A) ⨾ k
 compᴵ ds linl k           = prim ds linl ⨾ k
 compᴵ ds ldist k          = prim ds ldist ⨾ k
 compᴵ ds linr k           = prim ds linr ⨾ k
 compᴵ ds lIn k            = prim ds lIn ⨾ k
 compᴵ ds lOutμ k          = prim ds lOutμ ⨾ k
 compᴵ ds (lclo F p) k     = prim ds (lclo F p) ⨾ k
 compᴵ ds (lconst v) k     = prim ds (lconst v) ⨾ k
 compᴵ ds (lop s) k        = prim ds (lop s) ⨾ k
 compᴵ ds lzero k          = stuck ⨾ k
 compᴵ ds (llam b γ) k     = prim ds (llam b γ) ⨾ k
 compᴵ ds (llamω b γ) k    = prim ds (llamω b γ) ⨾ k
 compᴵ ds lev k            = icall ⨾ k
 compᴵ ds bev k            = icallω ⨾ k
 compᴵ ds (llamωᶜ b₀ γ) k  = prim ds (llamωᶜ b₀ γ) ⨾ k
 compᴵ ds levω k           = oncify ⨾ icall ⨾ k
 compᴵ ds lunf k           = prim ds lunf ⨾ k
 compᴵ ds lout k           = iobs ds ⨾ k

 -- (plan 0.159 bool L1 PROTOTYPE) a case: the braiding of `Bool` one step (`Core.BoolSwap`), else its
 -- continuation in each arm
 caseᴵ : ∀ {Γ} (ds : Defs Γ) {E A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) → ∀ {Es S T}
       → Codeᴵ (E ∷ Es ∣ C ∷ S) T → SwapV f g → Codeᴵ (E ∷ Es ∣ (A ⊕t B) ∷ S) T
 caseᴵ ds _ _ k (sw _ _) = prim ds bswap ⨾ k
 caseᴵ ds f g k nsw = case (compᴵ ds f k) (compᴵ ds g k)

 -- the right factor of a `⊗l`, on the second element: under two swaps, or (the identity) nothing
 rightᴵ : ∀ {Γ} (ds : Defs Γ) {E B B′} (g : Tm Γ E B B′) → Maybe (IsLid g) → ∀ {Es A S T}
        → Codeᴵ (E ∷ Es ∣ A ∷ B′ ∷ S) T → Codeᴵ (E ∷ Es ∣ A ∷ B ∷ S) T
 rightᴵ ds g (just is-lid) k = k
 rightᴵ ds g nothing       k = swap ⨾ compᴵ ds g (swap ⨾ k)

-- a fold's node: its children folded in order (calls), the layer rebuilt
travᴵ : ∀ {Γ} (ds : Defs Γ) F (at : SrcPath) {E A} (alg : Tm Γ E (LF∙ F A) A) G → ∀ {Es S T}
      → Codeᴵ (E ∷ Es ∣ LF∙ G A ∷ S) T → Codeᴵ (E ∷ Es ∣ LF∙ G (μt F) ∷ S) T
travᴵ ds F pa alg Idf      k = call (kfold {at = pa} ds F alg) ⨾ k
travᴵ ds F pa alg Kone     k = k
travᴵ ds F pa alg Kzero    k = k
travᴵ ds F pa alg (Kb _)   k = k
travᴵ ds F pa alg (Kμ _)   k = k
travᴵ ds F pa alg (G ⊕f H) k = case (travᴵ ds F pa alg G (prim ε linl ⨾ k)) (travᴵ ds F pa alg H (prim ε linr ⨾ k))
travᴵ ds F pa alg (G ⊗f H) k = unpair ⨾ travᴵ ds F pa alg G (swap ⨾ travᴵ ds F pa alg H (swap ⨾ pair ⨾ k))

-- ★ D520: a lent fold's layer, walked by views: each child folded lent beside `E` (the
-- entry `q` names), each payload a unit; the results at the layer's shape
travBᴵ : ∀ {Γ} (ds : Defs Γ) F (at : SrcPath) {E A} (p : lentOn ≡ Data.Bool.true) (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) G
       → ∀ {Es S T} → (μt F ⊗t E) ∈ Es
       → Codeᴵ (LF∙ G (μt F) ∷ Es ∣ LF∙ (shapeF G) A ∷ S) T → Codeᴵ (LF∙ G (μt F) ∷ Es ∣ S) T
travBᴵ ds F pa p alg Idf      q k = epair p q ⨾ unit ⨾ call (kbfold {at = pa} ds F p alg) ⨾ epop ⨾ k
travBᴵ ds F pa p alg Kone     q k = unit ⨾ k
travBᴵ ds F pa p alg Kzero    q k = stuck ⨾ k
travBᴵ ds F pa p alg (Kb _)   q k = unit ⨾ eword ⨾ k
travBᴵ ds F pa p alg (Kμ _)   q k = unit ⨾ k
travBᴵ ds F pa p alg (G ⊕f H) q k =
  ecase (travBᴵ ds F pa p alg G (Any.there q) (prim ε linl ⨾ epop ⨾ k)) (travBᴵ ds F pa p alg H (Any.there q) (prim ε linr ⨾ epop ⨾ k))
travBᴵ ds F pa p alg (G ⊗f H) q k =
  efst ⨾ travBᴵ ds F pa p alg G (Any.there q) (epop ⨾ esnd ⨾ travBᴵ ds F pa p alg H (Any.there q) (epop ⨾ swap ⨾ pair ⨾ k))

-- ★ D520: the lent fold's block: the node viewed, its layer walked, the algebra on `E`
-- and the layer (paired views), the views popped; the unit input kept under the result
bfoldᴵ : ∀ {Γ} (ds : Defs Γ) F (at : SrcPath) {E A} (p : lentOn ≡ Data.Bool.true) (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
       → Block (bsig (just (μt F ⊗t E)) One A)
bfoldᴵ ds F pa p alg =
  efst ⨾ eoutq ⨾ travBᴵ ds F pa p alg F (Any.there (Any.here refl))
    (epair p (Any.there (Any.here refl)) ⨾ compᴵ ds alg (epop ⨾ epop ⨾ epop ⨾ pair ⨾ prim ε ρl ⨾ end))

-- a COPY of the viewed value, by its type: what a cell holds first, then
-- the cell (`Events.Semantics.copy`, post-order)
-- ★ D513: a μ's copy: a list's one step where the switch picks it (`Core.Syntax.copyPick`), else
-- the node's layer copied (a call) and a fresh node built
-- (prototype, plan 0.159 tree T1) the copy of the top view, then `k`: its layers inlined, structural
-- on the type; a call only where the copy recurses (a μ) or goes through a cell (a closure, a ν, a tag)
cpyK : ∀ A {Es S T} → Codeᴵ (A ∷ Es ∣ A ∷ S) T → Codeᴵ (A ∷ Es ∣ One ∷ S) T
cpyK One          k = k
cpyK Zero         k = stuck {sh′ = Zero ∷ _ ∣ Zero ∷ _} ⨾ k
cpyK (A ⊗t B)     k = efst ⨾ cpyK A (epop ⨾ unit ⨾ esnd ⨾ cpyK B (epop ⨾ swap ⨾ pair ⨾ k))
cpyK (A ⊕t B)     k = ecase (cpyK A (epop ⨾ prim ε linl ⨾ k)) (cpyK B (epop ⨾ prim ε linr ⨾ k))
cpyK (Bt b)       k = eword ⨾ k
cpyK (μt F)       k = call (kcopy (μt F)) ⨾ k
cpyK (Ct l X)     k = call (kcopy (Ct l X)) ⨾ k
cpyK (Fn k′ g A B) k = call (kcopy (Fn k′ g A B)) ⨾ k
cpyK (Nu F)       k = call (kcopy (Nu F)) ⨾ k

copyμ : ∀ F → Maybe (LoopL F) → Block (bsig (just (μt F)) One (μt F))
copyμ F (just l) = lcopy l ⨾ end
copyμ F nothing  = eoutq ⨾ cpyK (LF∙ F (μt F)) (epop ⨾ prim ε lIn ⨾ end)

copyᴵ : ∀ A → Block (bsig (just A) One A)
copyᴵ One          = end
copyᴵ Zero         = stuck ⨾ end
copyᴵ (A ⊗t B)     = efst ⨾ call (kcopy A) ⨾ epop ⨾ unit ⨾ esnd ⨾ call (kcopy B) ⨾ epop ⨾ swap ⨾ pair ⨾ end
copyᴵ (A ⊕t B)     = ecase (call (kcopy A) ⨾ epop ⨾ prim ε linl ⨾ end) (call (kcopy B) ⨾ epop ⨾ prim ε linr ⨾ end)
copyᴵ (Bt b)       = eword ⨾ end
copyᴵ (μt F)       = copyμ F (copyPick F)
copyᴵ (Ct l X)     = eapp ⨾ call (kcopy X) ⨾ epop ⨾ tag₁ ⨾ end
copyᴵ (Fn k g A B) = ccopy ⨾ end
copyᴵ (Nu F)       = ncopy ⨾ end

-- ★ D503: a layer whose one recursive position comes LAST in each branch (a
-- list's `K A * Id`, a counter's `K Unit + Id`): its free is a loop, constant
-- stack — each round frees the cell and what precedes the position, then goes
-- on with the child (the order `Events.Semantics.freeAll` frees in)
data Tail : LF → Set where
  t-id   : Tail Idf
  t-one  : Tail Kone
  t-zero : Tail Kzero
  t-b    : ∀ {b} → Tail (Kb b)
  t-μ    : ∀ {G} → Tail (Kμ G)
  t-pair : ∀ {G H} → Data.Bool.T (Data.Bool.not (hasId G)) → Tail H → Tail (G ⊗f H)
  t-sum  : ∀ {G H} → Tail G → Tail H → Tail (G ⊕f H)

private
  noId? : (G : LF) → Maybe (Data.Bool.T (Data.Bool.not (hasId G)))
  noId? G = dec (hasId G)
    where
      dec : (b : Data.Bool.Bool) → Maybe (Data.Bool.T (Data.Bool.not b))
      dec Data.Bool.false = just Data.Unit.tt
      dec Data.Bool.true  = nothing

  both₂ : ∀ {X Y Z : Set} → (X → Y → Z) → Maybe X → Maybe Y → Maybe Z
  both₂ h (just x) (just y) = just (h x y)
  both₂ h (just x) nothing  = nothing
  both₂ h nothing  _        = nothing

tail? : (G : LF) → Maybe (Tail G)
tail? Idf      = just t-id
tail? Kone     = just t-one
tail? Kzero    = just t-zero
tail? (Kb b)   = just t-b
tail? (Kμ G)   = just t-μ
tail? (G ⊗f H) = both₂ t-pair (noId? G) (tail? H)
tail? (G ⊕f H) = both₂ t-sum (tail? G) (tail? H)

-- a round's layer: what precedes the recursive position freed, then done (`inl`) or its child (`inr`)
peel : ∀ {F} G → Tail G → ∀ {Es S U} → Codeᴵ (Es ∣ (One ⊕t μt F) ∷ S) U → Codeᴵ (Es ∣ LF∙ G (μt F) ∷ S) U
peel Idf      t-id         k = prim ε linr ⨾ k
peel Kone     t-one        k = prim ε linl ⨾ k
peel Kzero    t-zero       k = stuck ⨾ k
peel {F} (Kb b) t-b        k = call (kfree (Bt b)) ⨾ prim ε linl ⨾ k
peel {F} (Kμ G) t-μ        k = call (kfree (μt G)) ⨾ prim ε linl ⨾ k
peel {F} (G ⊗f H) (t-pair n t) k =
  unpair ⨾ call (kfree (LF∙ G (μt F))) ⨾ pair ⨾ prim ε lul ⨾ peel H t k
peel (G ⊕f H) (t-sum a b) k = case (peel G a k) (peel H b k)

-- (prototype, plan 0.159 tree T2) the free of the top operand, then `k`: its layers inlined, structural
-- on the type, in `freeᴵ`'s order; a call only where the free recurses (a μ) or goes through a tag
frK : ∀ A {Es S T} → Codeᴵ (Es ∣ One ∷ S) T → Codeᴵ (Es ∣ A ∷ S) T
frK One          k = k
frK Zero         k = stuck ⨾ k
frK (A ⊗t B)     k = unpair ⨾ frK A (swap ⨾ frK B (pair ⨾ prim ε lul ⨾ k))
frK (A ⊕t B)     k = case (frK A k) (frK B k)
frK (Bt b)       k = prim ε drop ⨾ k
frK (μt F)       k = call (kfree (μt F)) ⨾ k
frK (Ct l X)     k = call (kfree (Ct l X)) ⨾ k
frK (Fn k′ g A B) k = cfree ⨾ k
frK (Nu F)       k = nfree ⨾ k

-- a μ's free: a loop over its layers where they are `Tail`, else a call per cell
freeμ : ∀ F → Maybe (Tail F) → Block (bsig nothing (μt F) One)
freeμ F (just t) = elift ⨾ floop (prim ε lOutμ ⨾ peel F t end) ⨾ epop ⨾ end
freeμ F nothing  = prim ε lOutμ ⨾ frK (LF∙ F (μt F)) end

-- a FREE of every cell of the operand, by its type: a cell, then what it
-- held (`Events.Semantics.freeAll`)
freeᴵ : ∀ A → Block (bsig nothing A One)
freeᴵ One          = end
freeᴵ Zero         = stuck ⨾ end
freeᴵ (A ⊗t B)     = unpair ⨾ call (kfree A) ⨾ swap ⨾ call (kfree B) ⨾ pair ⨾ prim ε lul ⨾ end
freeᴵ (A ⊕t B)     = case (call (kfree A) ⨾ end) (call (kfree B) ⨾ end)
freeᴵ (Bt b)       = prim ε drop ⨾ end
freeᴵ (μt F)       = freeμ F (tail? F)
freeᴵ (Ct l X)     = untag₁ ⨾ call (kfree X) ⨾ end
freeᴵ (Fn k g A B) = cfree ⨾ end
freeᴵ (Nu F)       = nfree ⨾ end

-- ★ D507: the fold over a LIST as a loop by pointer reversal, constant stack.
-- DOWN, on (node , carried layer): the node takes the carried layer (`xchg`: its
-- link now points back), its old layer gives the next node and the next carried
-- layer `inr (c , node)`; at the base node the loop ends. BACK, on (accumulator ,
-- carried layer): `inr (c , node)` is the algebra on `inr (c , acc)`, then the node
-- opened (freed, after its algebra step: `r-cata late`), its layer carried on; the
-- first node's carried layer `inl unit` ends the loop.
-- D511: one loop for every layer `1 + G` that `LoopL` names; a layer's own part is
-- only the `inr` branches (`downInrᴵ`, `backInrᴵ`): for a list `inr (c , next)`, for
-- a counter `inr next` (the carried layer `inr node`).
module _ {G : LF} where
  private
    Fl = Kone ⊕f G
    Ll = LF∙ Fl (μt Fl)

  -- a back round after its algebra step: the node opened (freed), its layer carried on
  backKᴵ : ∀ {Γ} (ds : Defs Γ) {E A} → Codeᴵ (E ∷ [] ∣ A ∷ μt Fl ∷ []) (E ∷ [] ∣ (A ⊕t (A ⊗t Ll)) ∷ [])
  backKᴵ ds = swap ⨾ prim ds lOutμ ⨾ swap ⨾ pair ⨾ prim ε linr ⨾ end

  -- DOWN at a node whose old layer is `inr p` (the rewired node under it): the next state
  downInrᴵ : ∀ {E} → LoopL Fl → Codeᴵ (E ∷ [] ∣ LF∙ G (μt Fl) ∷ μt Fl ∷ []) (E ∷ [] ∣ (μt Fl ⊕t (μt Fl ⊗t Ll)) ∷ [])
  downInrᴵ l-list = unpair ⨾ swap ⨾ pair ⨾ pair ⨾ prim ε lassoc ⨾ unpair ⨾ swap ⨾ prim ε linr ⨾ swap ⨾ pair ⨾ prim ε linr ⨾ end
  downInrᴵ l-nat  = swap ⨾ prim ε linr ⨾ swap ⨾ pair ⨾ prim ε linr ⨾ end

  -- BACK at a carried layer `inr p` (the accumulator under it): the algebra on `inr` of
  -- the accumulator in the node's place, the node under it
  backInrᴵ : ∀ {Γ} → LoopL Fl → (ds : Defs Γ) → ∀ {E A} → Tm Γ E (LF∙ Fl A) A
           → Codeᴵ (E ∷ [] ∣ LF∙ G (μt Fl) ∷ A ∷ []) (E ∷ [] ∣ (A ⊕t (A ⊗t Ll)) ∷ [])
  backInrᴵ l-list ds alg = unpair ⨾ swap ⨾ pair ⨾ pair ⨾ prim ε lassoc ⨾ unpair ⨾ swap ⨾ prim ε linr ⨾ compᴵ ds alg (backKᴵ ds)
  backInrᴵ l-nat  ds alg = swap ⨾ prim ε linr ⨾ compᴵ ds alg (backKᴵ ds)

  downᴵ : ∀ {E} → LoopL Fl → Codeᴵ (E ∷ [] ∣ (μt Fl ⊗t Ll) ∷ []) (E ∷ [] ∣ (μt Fl ⊕t (μt Fl ⊗t Ll)) ∷ [])
  downᴵ l = unpair ⨾ xchg refl ⨾ swap ⨾ case (pair ⨾ prim ε lul ⨾ prim ε linl ⨾ end) (downInrᴵ l)

  backᴵ : ∀ {Γ} → LoopL Fl → (ds : Defs Γ) → ∀ {E A} → Tm Γ E (LF∙ Fl A) A → Codeᴵ (E ∷ [] ∣ (A ⊗t Ll) ∷ []) (E ∷ [] ∣ (A ⊕t (A ⊗t Ll)) ∷ [])
  backᴵ l ds alg = unpair ⨾ swap ⨾ case (pair ⨾ prim ε lul ⨾ prim ε linl ⨾ end) (backInrᴵ l ds alg)

  -- after the base's algebra step: the base node opened (freed), the back loop
  baseKᴵ : ∀ {Γ} → LoopL Fl → (ds : Defs Γ) → ∀ {E A} → Tm Γ E (LF∙ Fl A) A → Codeᴵ (E ∷ [] ∣ A ∷ μt Fl ∷ []) (E ∷ [] ∣ A ∷ [])
  baseKᴵ l ds alg = swap ⨾ prim ds lOutμ ⨾ swap ⨾ pair ⨾ floop (backᴵ l ds alg) ⨾ end

  -- after the down loop: the base's algebra step, then on
  baseᴵ : ∀ {Γ} → LoopL Fl → (ds : Defs Γ) → ∀ {E A} → Tm Γ E (LF∙ Fl A) A → Codeᴵ (E ∷ [] ∣ μt Fl ∷ []) (E ∷ [] ∣ A ∷ [])
  baseᴵ l ds alg = unit ⨾ prim ε linl ⨾ compᴵ ds alg (baseKᴵ l ds alg)

  loopᴵ : ∀ {Γ} → LoopL Fl → (ds : Defs Γ) → ∀ {E A} → Tm Γ E (LF∙ Fl A) A → Block (bsig (just E) (μt Fl) A)
  loopᴵ l ds alg = unit ⨾ prim ε linl ⨾ swap ⨾ pair ⨾ floop (downᴵ l) ⨾ baseᴵ l ds alg

-- a fold's block: the loop where its layer is a list's, else a call per child
foldᴵ : ∀ {Γ} (ds : Defs Γ) F (at : SrcPath) {E A} (alg : Tm Γ E (LF∙ F A) A) → Maybe (LoopL F) → Block (bsig (just E) (μt F) A)
foldᴵ ds F pa alg nothing        = prim ds lOutμ ⨾ travᴵ ds F pa alg F (compᴵ ds alg end)
foldᴵ ds _ _ alg (just l@l-list) = loopᴵ l ds alg
foldᴵ ds _ _ alg (just l@l-nat)  = loopᴵ l ds alg

-- the loop's block, for any loop layer
fold-loop : ∀ {Γ} (ds : Defs Γ) {G E A} {at : SrcPath} (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A) (l : LoopL (Kone ⊕f G))
          → foldᴵ ds (Kone ⊕f G) at alg (just l) ≡ loopᴵ l ds alg
fold-loop ds alg l-list = refl
fold-loop ds alg l-nat  = refl

-- ★ THE BLOCKS: each key's code
blockᴵ : ∀ {σ} → Key σ → Block σ
blockᴵ (kbody1 ds b γ)  = elift ⨾ compᴵ ds b (epop ⨾ end)
blockᴵ (kbodyω ds b γ)  = compᴵ ds b end
blockᴵ (kfold {at = pa} ds F alg) = foldᴵ ds F pa alg (foldPick F)
blockᴵ (kbfold {at = pa} ds F p alg) = bfoldᴵ ds F pa p alg
blockᴵ (kobs ds F S)    = elift ⨾ compᴵ ds (obsT F S) (epop ⨾ end)
blockᴵ (kcopy A)        = copyᴵ A
blockᴵ (kfree A)        = freeᴵ A
-- ★ the trampolines (D436): the cell's part, the block, what is left
blockᴵ (ktr1 {X = X} ds b γ) = open1 {X = X} ⨾ call (kbody1 ds b γ) ⨾ end
blockᴵ (ktrω {X = X} ds b γ) = openω {X = X} ⨾ call (kbodyω ds b γ) ⨾ epop ⨾ end
blockᴵ (ktro ds F S)         = nopen {S = S} ⨾ call (kobs ds F S) ⨾ end
blockᴵ (ktrc X C)            = copen {X = X} ⨾ call (kcopy X) ⨾ epop ⨾ reclose ⨾ end
blockᴵ (ktrf X C)            = fopen {X = X} ⨾ call (kfree X) ⨾ end
