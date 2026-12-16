-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Lower (was `VLower`, T4b) — plan 0.159 R2 (D524): ★ THE IMAGE TO CODE OVER
-- NAMED WORDS (`VCode ℕ`). PLUMBING IS RENAMING.
--
-- The lowering carries, at compile time, a NAME for every word of every
-- value the image's shape holds (`Nms`: per environment entry and per
-- operand, its words' names). An instruction that only rearranges values —
-- a pair made or taken apart, a swap, a view of an entry's part, a tag put
-- on or off, a unit, the monoidal coherences — changes the names and emits
-- nothing. Only what computes, moves memory or transfers control emits code.
--
-- Names are fresh numbers (`St.fresh`); blocks are reserved, then filled
-- (`St.blks`), so a loop's body can jump to its own head. A case's arms
-- already carry the code after them (the image's `compᴵ` gives each arm the
-- continuation), so an arm is a block of its own and nothing joins; a loop's
-- head takes its operand's names as parameters, its exit the result's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _⊔_; _≡ᵇ_; _<ᵇ_)
open import Data.Nat.Show using (charsInBase)
open import Once.Spec.Name using (CanonicalName; canonical)
open import Data.Maybe using (Maybe; just; nothing; _<∣>_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Membership.Propositional using (_∈_; mapWith∈)
open import Data.List using (List; []; _∷_; _++_; length; replicate)
import Data.List
import Data.Maybe
import Data.String
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Relation.Binary.PropositionalEquality
open import Data.Unit using (tt)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Compile.Lower
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Core.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; tl; idx; lentW; cmpOf; opSig; inMem)
import Once.Arith.SigOp.Compare
open import Once.LinCore.VCode.Syntax fmt
import Once.LinCore.VCode.Compile.FreeFunctions
open import Once.LinCore.CoreOpt.Rewrite fmt using (wordsOnly)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-head; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?; monoidWhy; lent-no-arm)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; sv-lit; sv-unit; sv-pair; sv-op)
open import Once.LinCore.CoreOpt.Recognise.Store fmt using (StoreMap; smap; sfilter; sexpand; srfold; srscan; srfoldW)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; tsum; thgt; tnode; treeFold?; layIn)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Recursion; recursion; recursion?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (ListWrite; lwrite; listWrite?)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (Verdict; forward-monoid; general; store-map; foldVerdict; monoidVerdict)
open import Once.SourcePath using (SrcPath)
import Data.Bool
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (int)
open import Data.Integer using (ℤ; +_)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Once.CCC.Machine.SMCore using (free-link)

------------------------------------------------------------------------
-- 1. NAMES AND THE BUILDER
------------------------------------------------------------------------

-- a value's words' names
Nm : Set
Nm = List ℕ

-- ★ the names of a shape's values: each environment entry's, each operand's
record Nms (sh : Sh) : Set where
  constructor _∥ₙ_
  field
    envN : All (λ _ → Nm) (Sh.env sh)
    opdN : All (λ _ → Nm) (Sh.ops sh)

-- the builder's state: the next fresh name, the blocks so far (reserved ones filled later)
record St : Set where
  constructor st
  field
    fresh : ℕ
    blks  : List (VBlock ℕ)

-- what a lowering continues with: the names at the shape reached, the state, to the code after
Kont : Sh → Set
Kont sh = Nms sh → St → VCode ℕ × St

-- `n` fresh names from the counter `c` (D611: by its type, no block changes)
freshV : ℕ → ℕ → Nm × ℕ
freshV zero    c = [] , c
freshV (suc n) c = let r = freshV n (suc c) in c ∷ proj₁ r , proj₂ r

freshN : ℕ → St → Nm × St
freshN n σ = let r = freshV n (St.fresh σ) in proj₁ r , record σ { fresh = proj₂ r }

-- a block reserved: its index, the state with a placeholder in its place
reserve : St → ℕ × St
reserve σ = length (St.blks σ) , record σ { blks = St.blks σ ++ (vblock [] leave ∷ []) }

-- a reserved block filled
setAt : ∀ {A : Set} → List A → ℕ → A → List A
setAt []       n       a = []
setAt (x ∷ xs) zero    a = a ∷ xs
setAt (x ∷ xs) (suc n) a = x ∷ setAt xs n a

-- `n` blocks reserved
reserveN : ℕ → St → List ℕ × St
reserveN zero    σ = [] , σ
reserveN (suc n) σ = rsv (reserve σ)
  where
    rsvR : ℕ → List ℕ × St → List ℕ × St
    rsvR l (ls , σ′) = l ∷ ls , σ′
    rsv : ℕ × St → List ℕ × St
    rsv (l , σ′) = rsvR l (reserveN n σ′)

fill : ℕ → VBlock ℕ → St → St
fill l b σ = record σ { blks = setAt (St.blks σ) l b }

------------------------------------------------------------------------
-- 2. ★ PLUMBING AS RENAMING: a generator that only rearranges words
------------------------------------------------------------------------

-- a sum's words from a tag's name and a payload's names: the payload padded to the larger
-- side's words with the tag's name (`Words.VW`: the padding is any words)
sumN : ℕ → Nm → ℕ → Nm
sumN t ns M = t ∷ ns ++ replicate (M ∸ length ns) t

-- ★ a prim that only renames, at its argument's names: its result's names (`nothing` when it
-- emits code: `lowP`, below)
data Ren : Set where
  ren  : Nm → Ren
  code : Ren

renP : ∀ {Γ} {A B} → LTm Γ A B → Nm → Ren
renP ρl      ns = ren ns
renP ρl⁻     ns = ren ns
renP lul     ns = ren ns
renP lul⁻    ns = ren ns
renP lassoc  ns = ren ns
renP lassoc⁻ ns = ren ns
renP drop    ns = ren []
renP (lclo F q) ns = ren ns
renP (lswap {A = A} {B = B}) ns = ren (Data.List.drop (wsz A) ns ++ Data.List.take (wsz A) ns)
-- (X's words, then the sum's: its tag first, then X's, then the payload)
renP (ldist {X = X}) ns = ren (Data.List.take 1 (Data.List.drop (wsz X) ns) ++ Data.List.take (wsz X) ns ++ Data.List.drop (suc (wsz X)) ns)
{-# CATCHALL #-}
renP g       ns = code

------------------------------------------------------------------------
-- 3. ★ THE LOWERING, inside the program's universe (as `Lower.Lowering`).
------------------------------------------------------------------------

-- code prefixed
pre : List (VIns ℕ) → VCode ℕ × St → VCode ℕ × St
pre []       r = r
pre (i ∷ is) r = consV i (pre is r)
  where
    -- (the rest's result an argument, computed once: B8)
    consV : VIns ℕ → VCode ℕ × St → VCode ℕ × St
    consV i (c , σ) = i ⨾ c , σ

-- a block's words loaded into names, from offset `o`; names stored into a block
ldN : ℕ → ℕ → Nm → List (VIns ℕ)
ldN p o []       = []
ldN p o (n ∷ ns) = vld n p o ∷ ldN p (suc o) ns

stN : ℕ → ℕ → Nm → List (VIns ℕ)
stN p o []       = []
stN p o (n ∷ ns) = vst p o n ∷ stN p (suc o) ns

-- a one-word value's name (a pointer); a list's last name
hd : Nm → ℕ
hd []      = 0
hd (n ∷ _) = n

lastN : Nm → ℕ
lastN []           = 0
lastN (n ∷ [])     = n
lastN (n ∷ m ∷ ns) = lastN (m ∷ ns)

initN : Nm → Nm
initN []           = []
initN (n ∷ [])     = []
initN (n ∷ m ∷ ns) = n ∷ initN (m ∷ ns)

-- ★ D633: a null-nil cell's words: its payload's LAST word first (a list's link), then the rest. The
-- allocator's free lists link at `free-link` (word 0), so a consumed list is already a chain the
-- allocator splices whole (`vfreec`)
cellOrd : Nm → Nm
cellOrd []       = []
cellOrd (n ∷ ns) = lastN (n ∷ ns) ∷ initN (n ∷ ns)

-- a null-nil cell's link word (its payload's last, first: `cellOrd`)
cellLink : ℕ
cellLink = free-link

-- (T3b S6a) a `Unit + Unit` tag's word: `false` is `inl`, 0; `true` is `inr`, 1
tagN : Bool → ℕ
tagN false = 0
tagN true  = 1

open Univ using (nus; cts)

------------------------------------------------------------------------
-- ★ D621: A μ TYPE'S CELL LAYOUT. A layer `1 + G` (the payload-free constructor first: a list, a
-- counter, a tree): that constructor is the NULL node — the word of the tag 0, no cell (`c-branch-reg`
-- tests it as `brt` tests a tag); the other a cell of G's words alone, no tag word. Any other layer: a
-- cell of the layer's words, its tag first. (`G + 1` keeps the tagged cell for now.)
------------------------------------------------------------------------

data MuLay : Set where
  lay-cell lay-null : MuLay

nullL : MuLay → Data.Bool.Bool
nullL lay-null = Data.Bool.true
nullL lay-cell = Data.Bool.false

muLay : LF → MuLay
muLay (Kone ⊕f G) = lay-null
{-# CATCHALL #-}
muLay F           = lay-cell

-- a cell's words, for a layer of `w` words (its tag first): all of them, or the payload's alone
cellW : MuLay → ℕ → ℕ
cellW lay-cell w = 1 ⊔ w
cellW lay-null w = 1 ⊔ (w ∸ 1)

-- the null node's word: the tag 0
nullTag : ℕ
nullTag = 0

-- a layer's tag at its non-nil side (`1 + G`: `inr`)
consTag : ℕ
consTag = 1

------------------------------------------------------------------------
-- ★ G1 (plan 0.159 T4d, bench/audit): A FLAT COPY OR FREE IS RENAMING. A type of words only (no cell
-- anywhere in a value of it: `CoreOpt.Rewrite.wordsOnly`) is copied by its words and freed by nothing,
-- so `call (kcopy A)` is the view's names as the result and `call (kfree A)` no names: no call, no code.
-- The copy and free blocks of such a type stay in the table (a trampoline's `vcall` never names them:
-- its call is lowered the same way); only the calls go.
------------------------------------------------------------------------

data FlatK : ∀ {σ} → Key σ → Set where
  fcopy : ∀ {A} → Data.Bool.T (wordsOnly A) → FlatK (kcopy A)
  ffree : ∀ {A} → Data.Bool.T (wordsOnly A) → FlatK (kfree A)

flatIf : ∀ {σ} {κ : Key σ} (b : Bool) → (Data.Bool.T b → FlatK κ) → Maybe (FlatK κ)
flatIf true  g = just (g tt)
flatIf false g = nothing

-- a key's flatness, decided
flatK? : ∀ {σ} (κ : Key σ) → Maybe (FlatK κ)
flatK? (kcopy A) = flatIf (wordsOnly A) fcopy
flatK? (kfree A) = flatIf (wordsOnly A) ffree
{-# CATCHALL #-}
flatK? κ         = nothing

-- (D736/D737) an op's buffer: its argument's and answer's words, at least one slot (an argument of no
-- words is still addressed: the buffer's address), and an answer in memory addressed past the argument
-- (`lea-slot a`, even of no words)
needOp : Sig → ℕ → ℕ → ℕ
needOp s a r = (1 ⊔ (a + r)) ⊔ (if inMem (SigOpInfo.conB (Sig.info s)) then suc a else 0)

-- (D736) the frame a function's code needs: the largest sigop buffer
needC : VCode ℕ → ℕ
needC (vop s as rs ⨾ c) = needOp s (length as) (length rs) ⊔ needC c
{-# CATCHALL #-}
needC (i ⨾ c)           = needC c
needC (jmp l as)        = 0
needC (brt t l₀ a₀ l₁ a₁) = 0
needC (ret xs)          = 0
needC leave             = 0

needB : List (VBlock ℕ) → ℕ
needB []       = 0
needB (b ∷ bs) = needC (VBlock.body b) ⊔ needB bs

-- ★ plan 0.159 T3b S2 (D768): a key's verdict (`nothing`: not a fold's key), by the one choice
-- (`CoreOpt.Recognise.Verdict.foldVerdict`): `Lowering.blockFun` cases on it, `Compile.Report`
-- prints it, so the two are one function
verdictOf : ∀ {σ} → Key σ → Maybe Verdict
verdictOf (kfold ds F alg)    = just (foldVerdict ds F owns alg)
verdictOf (kbfold ds F p alg) = just (foldVerdict ds F (borrows p) alg)
{-# CATCHALL #-}
verdictOf κ                   = nothing

-- ★ plan 0.159 SHAPE 1: a tree's recursive fields (`Lowering.treeFreeOr`)
-- the recursive fields' payload words, from word `o` on (`nothing`: a field of neither words nor the type itself)
recWords : LTy → LF → ℕ → Maybe (List ℕ)
recCat : Maybe (List ℕ) → Maybe (List ℕ) → Maybe (List ℕ)
recCat (just xs) (just ys) = just (xs ++ ys)
recCat (just xs) nothing   = nothing
recCat nothing   m         = nothing
recWords X Idf      o = just (o ∷ [])
recWords X Kone     o = just []
recWords X (Kb b)   o = just []
recWords X (G ⊗f H) o = recCat (recWords X G o) (recWords X H (o + wsz (LF∙ G X)))
{-# CATCHALL #-}
recWords X G        o = nothing

-- the child walked first and those that wait (the later pushed first, so they are met in order)
treeKids : Maybe (List ℕ) → Maybe (ℕ × List ℕ)
treeKids (just (p ∷ q ∷ qs)) = just (p , Data.List.reverse (q ∷ qs))
{-# CATCHALL #-}
treeKids m                   = nothing

treeOf : LF → Maybe (ℕ × List ℕ)
treeOf (Kone ⊕f G) = treeKids (recWords (μt (Kone ⊕f G)) G 0)
{-# CATCHALL #-}
treeOf F           = nothing

module Lowering (U : Univ)
                (ncty : ∀ {F S} → (F , S) ∈ nus U → cty (F , S) ∈ cts U) where
  open In U
  open Univ using (lct; nus; cts)

  -- ★ a cell's header (`Lower.header`): word 0 the cell itself, words 1–4 code addresses
  header : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Nm → ℕ → List (VIns ℕ) × ℕ
  header c w jb jc jf jo xs σ =
    let r = freshV 4 σ ; ns = proj₁ r
        n₁ = hd ns ; n₂ = hd (Data.List.drop 1 ns) ; n₃ = hd (Data.List.drop 2 ns) ; n₄ = hd (Data.List.drop 3 ns)
    in (valloc c (hdr + w) ∷ vst c 0 c
        ∷ vcode n₁ (tl jb) ∷ vst c 1 n₁ ∷ vcode n₂ (tl jc) ∷ vst c 2 n₂
        ∷ vcode n₃ (tl jf) ∷ vst c 3 n₃ ∷ vcode n₄ (tl jo) ∷ vst c 4 n₄ ∷ stN c hdr xs)
       , proj₂ r

  -- a sigop's code: plain, or a comparison as its block's sigop then the flag (D711: at top level,
  -- so a proof names it)
  opCode : (s : Sig) → Nm → ℕ → Maybe (Once.Arith.SigOp.Compare.CmpAt (Sig.sA s)) → List (VIns ℕ) × Nm × ℕ
  opCode s ns σ nothing  = let r = freshV (wsz ⌜ scod s ⌝) σ in vop s ns (proj₁ r) ∷ [] , proj₁ r , proj₂ r
  opCode s ns σ (just o) = let r = freshV 2 σ ; a = hd (proj₁ r) ; t = hd (Data.List.drop 1 (proj₁ r))
                           in vop (opSig s (just o)) ns (a ∷ []) ∷ vnz t a ∷ [] , t ∷ [] , proj₂ r

  -- (plan 0.159 bool L1 PROTOTYPE) the braiding of `Bool`: its tag flipped (`Core.BoolSwap`)
  swapL : ∀ {Γ A B C} (f : LTm Γ A C) (g : LTm Γ B C) → Nm → ℕ → SwapV f g → List (VIns ℕ) × Nm × ℕ
  swapL _ _ ns σ (sw _ _) = let r = freshV 1 σ ; t = hd (proj₁ r) in vz t (hd ns) ∷ [] , t ∷ [] , proj₂ r
  swapL f g ns σ nsw = [] , ns , σ

  -- ★ a prim that emits code, at its argument's names: its instructions, its result's names
  -- (D611: over the name counter alone, so by its type it changes no block)
  lowP : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) → PrimIn ds g → Nm → ℕ → List (VIns ℕ) × Nm × ℕ
  lowP ds (linl {A = A} {B = B}) p ns σ =
    let r = freshV 1 σ ; t = hd (proj₁ r) in vtag t 0 ∷ [] , sumN t ns (wsz A ⊔ wsz B) , proj₂ r
  lowP ds (linr {A = A} {B = B}) p ns σ =
    let r = freshV 1 σ ; t = hd (proj₁ r) in vtag t 1 ∷ [] , sumN t ns (wsz A ⊔ wsz B) , proj₂ r
  lowP ds (lIn {F = F}) p ns σ =
    let r = freshV 1 σ ; c = hd (proj₁ r)
    in valloc c (1 ⊔ wsz (LF∙ F (μt F))) ∷ stN c 0 ns , c ∷ [] , proj₂ r
  lowP ds (lOutμ {F = F}) p ns σ =
    let wL = wsz (LF∙ F (μt F)) ; r = freshV wL σ ; c = hd ns
    in ldN c 0 (proj₁ r) ++ vfree c (1 ⊔ wL) ∷ [] , proj₁ r , proj₂ r
  lowP ds (lconst v) p ns σ =
    let r = freshV 1 σ ; d = hd (proj₁ r) in vlit d v ∷ [] , d ∷ [] , proj₂ r
  lowP ds (lop s) p ns σ = opCode s ns σ (cmpOf s)
  lowP ds (lcase f g) p ns σ = swapL f g ns σ (swapV f g)
  lowP ds (llam {X = X} b γ) (kb , x) ns σ =
    let r = freshV 1 σ ; c = hd (proj₁ r)
        h = header c (wsz X) (idx kb) (idx (inCc x)) (idx (inFc x)) (idx kb) ns (proj₂ r)
    in proj₁ h , c ∷ [] , proj₂ h
  lowP ds (llamω {g = g} {X = X} {A} {B} b γ) (kb , x , ko) ns σ =
    let r = freshV 1 σ ; c = hd (proj₁ r)
        h = header c (wsz X) (lentW (lct U (Fn many g A B)) kb (idx ko)) (idx (inCc x)) (idx (inFc x)) (idx ko) ns (proj₂ r)
    in proj₁ h , c ∷ [] , proj₂ h
  lowP ds (llamωᶜ {g = g} {X = X} {A} {B} b₀ γ) (kb , x , ko) ns σ =
    let r = freshV 1 σ ; c = hd (proj₁ r)
        h = header c (wsz X) (lentW (lct U (Fn many g A B)) kb (idx ko)) (idx (inCc x)) (idx (inFc x)) (idx ko) ns (proj₂ r)
    in proj₁ h , c ∷ [] , proj₂ h
  lowP ds (lunf {F = F} {S = S₀}) (n , o) ns σ =
    let r = freshV 1 σ ; c = hd (proj₁ r)
        h = header c (wsz (cty (F , S₀))) (idx (inO o n)) (idx (inCc (ncty n))) (idx (inFc (ncty n))) (idx (inO o n)) ns (proj₂ r)
    in proj₁ h , c ∷ [] , proj₂ h
  {-# CATCHALL #-}
  lowP ds g p ns σ = [] , ns , σ

  ----------------------------------------------------------------------
  -- names over a whole shape: all of them in order; fresh ones of the same lengths
  ----------------------------------------------------------------------

  catA : ∀ {xs : List LTy} → All (λ _ → Nm) xs → Nm
  catA []       = []
  catA (n ∷ ns) = n ++ catA ns

  flatN : ∀ {sh} → Nms sh → Nm
  flatN (es ∥ₙ os) = catA es ++ catA os

  freshA : ∀ {xs : List LTy} → All (λ _ → Nm) xs → St → All (λ _ → Nm) xs × St
  freshA []       σ = [] , σ
  freshA (n ∷ ns) σ =
    let r = freshN (length n) σ ; q = freshA ns (proj₂ r)
    in proj₁ r ∷ proj₁ q , proj₂ q

  freshS : ∀ {sh} → Nms sh → St → Nms sh × St
  freshS (es ∥ₙ os) σ =
    let r = freshA es σ ; q = freshA os (proj₂ r)
    in (proj₁ r ∥ₙ proj₁ q) , proj₂ q

  -- one side of a sum's names: its payload, past the tag
  payload : LTy → Nm → Nm
  payload A ns = Data.List.take (wsz A) (Data.List.drop 1 ns)

  -- a name in a list (a default past its end)
  nth : Nm → ℕ → ℕ
  nth []       k       = 0
  nth (n ∷ ns) zero    = n
  nth (n ∷ ns) (suc k) = nth ns k

  -- instructions before a code
  seqI : List (VIns ℕ) → VCode ℕ → VCode ℕ
  seqI []       c = c
  seqI (i ∷ is) c = i ⨾ seqI is c

  -- a call's result: fresh names, the call, the continuation on them
  -- (the join block filled with what follows; the code's state an argument: computed once)
  joinK : ℕ → Nm → VCode ℕ → VCode ℕ × St → VCode ℕ × St
  joinK K ys c (a , σ) = c , fill K (vblock ys a) σ

  callK : (Nm → VIns ℕ) → ℕ → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  callK i w k σ = let r = freshN w σ in pre (i (proj₁ r) ∷ []) (k (proj₁ r) (proj₂ r))

  -- ★ (D741, amends D712) a copy's reclose: a fresh cell `c′` of the old cell `c`'s shape, its self
  -- pointer, the code words 1..4 copied through `t₁ … t₄`, the copied contents `xs` stored
  recloseIs : ℕ → ℕ → Nm → Nm → List (VIns ℕ)
  recloseIs c w xs ns =
    let c′ = nth ns 0 ; t₁ = nth ns 1 ; t₂ = nth ns 2 ; t₃ = nth ns 3 ; t₄ = nth ns 4
    in valloc c′ (hdr + w) ∷ vst c′ 0 c′
       ∷ vld t₁ c 1 ∷ vst c′ 1 t₁ ∷ vld t₂ c 2 ∷ vst c′ 2 t₂
       ∷ vld t₃ c 3 ∷ vst c′ 3 t₃ ∷ vld t₄ c 4 ∷ vst c′ 4 t₄ ∷ stN c′ hdr xs

  ----------------------------------------------------------------------
  -- ★ D513: a list's copy, the pointer-reversal loop (`CopyLoop`) over names: the buffer's
  -- words, the temporary, the chain, the cursor, the copy so far, a tag's name
  ----------------------------------------------------------------------

  copyV : ℕ → ℕ → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  copyV e wL k σ₀ =
    let r  = freshN (wL + 5) σ₀ ; ns = proj₁ r
        bs = Data.List.take wL ns ; t = nth ns wL ; p = nth ns (wL + 1) ; c = nth ns (wL + 2)
        a  = nth ns (wL + 3) ; g = nth ns (wL + 4) ; q = lastN bs ; b₀ = hd bs
        rd = λ x → ldN x 0 bs ; wr = λ x → stN x 0 bs
        new = valloc a (1 ⊔ wL) ∷ stN a 0 bs
        r₁ = reserve (proj₂ r) ; Lr = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; L0 = proj₁ r₂
        r₃ = reserve (proj₂ r₂) ; L0b = proj₁ r₃ ; r₄ = reserve (proj₂ r₃) ; L1 = proj₁ r₄
        r₅ = reserve (proj₂ r₄) ; L2 = proj₁ r₅ ; r₆ = reserve (proj₂ r₅) ; L2b = proj₁ r₆
        r₇ = reserve (proj₂ r₆) ; L3 = proj₁ r₇ ; r₈ = reserve (proj₂ r₇) ; L4 = proj₁ r₈
        r₉ = reserve (proj₂ r₈) ; L5 = proj₁ r₉
        kk = k (a ∷ []) (proj₂ r₉)
        σ₁ = fill Lr  (vblock [] (seqI (rd c ++ vmov p c ∷ vmov c q ∷ vtag b₀ 0 ∷ wr p) (jmp L0 []))) (proj₂ kk)
        σ₂ = fill L0  (vblock [] (vld g c 0 ⨾ brt g L1 [] L0b [])) σ₁
        σ₃ = fill L0b (vblock [] (seqI (rd c ++ vmov t q ∷ vmov q p ∷ vmov p c ∷ vmov c t ∷ wr p) (jmp L0 []))) σ₂
        σ₄ = fill L1  (vblock [] (seqI (rd c ++ new) (jmp L2 []))) σ₃
        σ₅ = fill L2  (vblock [] (vld g p 0 ⨾ brt g L3 [] L2b [])) σ₄
        σ₆ = fill L2b (vblock [] (seqI (rd p ++ vmov t q ∷ vmov q c ∷ vmov c p ∷ vmov p t ∷ wr c ++ vmov q a ∷ new) (jmp L2 []))) σ₅
        σ₇ = fill L3  (vblock [] (seqI (rd p ++ vtag b₀ 1 ∷ vmov q c ∷ wr p ++ vmov q a ∷ new) (jmp L5 []))) σ₆
        σ₈ = fill L4  (vblock [] (seqI (rd c ++ new) (jmp L5 []))) σ₇
        σ₉ = fill L5  (vblock [] (proj₁ kk)) σ₈
    in vmov c e ⨾ vld g c 0 ⨾ brt g L4 [] Lr [] , σ₉

  ----------------------------------------------------------------------
  -- ★ D621: a node built, its layer read, exchanged, a list copied, at its layout
  ----------------------------------------------------------------------

  freeIf : Bool → ℕ → ℕ → List (VIns ℕ)
  freeIf true  p n = vfree p n ∷ []
  freeIf false p n = []

  -- a branch on `t`'s word (the tag 0 or null: `z`'s code, else `nz`'s), each side given the join
  -- block's label and ending in a jump to it; the join block over `w` fresh names, `k` on them
  -- (each step's result a function's argument, computed once: B8)
  branchJ : ℕ → ℕ → (ℕ → St → VCode ℕ × St) → (ℕ → St → VCode ℕ × St) → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  branchJ t w z nz k σ = bj₁ (reserve σ)
    where
      bj₅ : ℕ → ℕ → ℕ → Nm → VCode ℕ × St → VCode ℕ × St
      bj₅ L0 L1 J js (c , σ₅) = brt t L0 [] L1 [] , fill J (vblock js c) σ₅
      bj₄ : ℕ → ℕ → ℕ → Nm → VCode ℕ × St → VCode ℕ × St
      bj₄ L0 L1 J js (c , σ₄) = bj₅ L0 L1 J js (k js (fill L1 (vblock [] c) σ₄))
      bj₃ : ℕ → ℕ → ℕ → Nm → VCode ℕ × St → VCode ℕ × St
      bj₃ L0 L1 J js (c , σ₃) = bj₄ L0 L1 J js (nz J (fill L0 (vblock [] c) σ₃))
      bj₂ : ℕ → ℕ → ℕ → Nm × St → VCode ℕ × St
      bj₂ L0 L1 J (js , σ₂) = bj₃ L0 L1 J js (z J σ₂)
      bjJ : ℕ → ℕ → ℕ × St → VCode ℕ × St
      bjJ L0 L1 (J , σ₁) = bj₂ L0 L1 J (freshN w σ₁)
      bjL1 : ℕ → ℕ × St → VCode ℕ × St
      bjL1 L0 (L1 , σ₁) = bjJ L0 L1 (reserve σ₁)
      bj₁ : ℕ × St → VCode ℕ × St
      bj₁ (L0 , σ₁) = bjL1 L0 (reserve σ₁)

  -- a node from its layer's names `ns` (a layer of `w` words, its tag first)
  muIn : MuLay → ℕ → Nm → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  muIn lay-cell w ns k σ = cellIn (freshN 1 σ)
    where
      cellIn : Nm × St → VCode ℕ × St
      cellIn (r , σ′) = pre (valloc (hd r) (cellW lay-cell w) ∷ stN (hd r) 0 ns) (k r σ′)
  -- (null-nil: the tag 0 the null node, else a cell of the payload)
  muIn lay-null w ns k σ = branchJ (hd ns) 1 (λ J σ₁ → nilNode J (freshN 1 σ₁)) (λ J σ₁ → consNode J (freshN 1 σ₁)) k σ
    where
      nilNode : ℕ → Nm × St → VCode ℕ × St
      nilNode J (r , σ′) = vtag (hd r) nullTag ⨾ jmp J r , σ′
      consNode : ℕ → Nm × St → VCode ℕ × St
      consNode J (r , σ′) =
        seqI (valloc (hd r) (cellW lay-null w) ∷ stN (hd r) 0 (cellOrd (Data.List.take (w ∸ 1) (Data.List.drop 1 ns)))) (jmp J r) , σ′

  -- a node `p`'s layer read (`fr`: its cell freed)
  muOut : MuLay → ℕ → Bool → ℕ → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  muOut lay-cell w fr p k σ = cellOut (freshN w σ)
    where
      cellOut : Nm × St → VCode ℕ × St
      cellOut (r , σ′) = pre (ldN p 0 r ++ freeIf fr p (cellW lay-cell w)) (k r σ′)
  -- (null-nil: null the nil layer, its tag and every payload word the tag 0; else the cons tag and the
  -- cell's words)
  muOut lay-null w fr p k σ = branchJ p w (λ J σ₁ → nilOut J (freshN w σ₁)) (λ J σ₁ → consOut J (freshN w σ₁)) k σ
    where
      nilOut : ℕ → Nm × St → VCode ℕ × St
      nilOut J (r , σ′) = seqI (Data.List.map (λ n → vtag n nullTag) r) (jmp J r) , σ′
      consOut : ℕ → Nm × St → VCode ℕ × St
      consOut J (r , σ′) =
        seqI (vtag (hd r) consTag ∷ ldN p 0 (cellOrd (Data.List.drop 1 r)) ++ freeIf fr p (cellW lay-null w)) (jmp J r) , σ′

  -- a branch on `t`'s word to two blocks of their own (the tag 0 or null: `f₀`'s code, else `f₁`'s), reserved in
  -- order and filled in order (each step's result a function's argument, B8)
  arms₄ : ℕ → ℕ → ℕ → VCode ℕ × St → VCode ℕ × St
  arms₄ t l₀ l₁ (c₁ , σ₄) = brt t l₀ [] l₁ [] , fill l₁ (vblock [] c₁) σ₄

  arms₃ : ℕ → ℕ → ℕ → (St → VCode ℕ × St) → VCode ℕ × St → VCode ℕ × St
  arms₃ t l₀ l₁ f₁ (c₀ , σ₃) = arms₄ t l₀ l₁ (f₁ (fill l₀ (vblock [] c₀) σ₃))

  arms₂ : ℕ → ℕ → (St → VCode ℕ × St) → (St → VCode ℕ × St) → ℕ × St → VCode ℕ × St
  arms₂ t l₀ f₀ f₁ (l₁ , σ₂) = arms₃ t l₀ l₁ f₁ (f₀ σ₂)

  arms₁ : ℕ → (St → VCode ℕ × St) → (St → VCode ℕ × St) → ℕ × St → VCode ℕ × St
  arms₁ t f₀ f₁ (l₀ , σ₁) = arms₂ t l₀ f₀ f₁ (reserve σ₁)

  arms : ℕ → (St → VCode ℕ × St) → (St → VCode ℕ × St) → St → VCode ℕ × St
  arms t f₀ f₁ σ = arms₁ t f₀ f₁ (reserve σ)

  -- D803's null-nil exchange, its arms: the old node null (`xnNil`: the old layer the tag 0, the new
  -- node built), or a cell (`xnCons`: its layer loaded, then on the new tag `hd l`: the tag 0 the cell
  -- freed and the null node (`xnFree`), else the new payload written over the old (`xnKeep`))
  xnNil : ℕ → Nm → ℕ → Nm × St → VCode ℕ × St
  xnNil w l J (o , σ₂) = pre (Data.List.map (λ n → vtag n nullTag) o) (muIn lay-null w l (λ r σ₃ → jmp J (r Data.List.++ o) , σ₃) σ₂)

  xnFree : ℕ → ℕ → ℕ → Nm → Nm × St → VCode ℕ × St
  xnFree w p J o (r , σ′) = seqI (vfree p (cellW lay-null w) ∷ vtag (hd r) nullTag ∷ []) (jmp J (r Data.List.++ o)) , σ′

  xnKeep : ℕ → ℕ → Nm → ℕ → Nm → St → VCode ℕ × St
  xnKeep w p l J o σ = seqI (stN p 0 (cellOrd (Data.List.take (w ∸ 1) (Data.List.drop 1 l)))) (jmp J (p ∷ o)) , σ

  xnCons : ℕ → ℕ → Nm → ℕ → Nm × St → VCode ℕ × St
  xnCons w p l J (o , σ₂) =
    pre (vtag (hd o) consTag ∷ ldN p 0 (cellOrd (Data.List.drop 1 o))) (arms (hd l) (λ σ₃ → xnFree w p J o (freshN 1 σ₃)) (xnKeep w p l J o) σ₂)

  -- ★ D505's exchange: the node `p`'s old layer out, the new layer `l` in (a cell in place; null-nil:
  -- the old cell freed, the new node built)
  xchgL : MuLay → ℕ → Nm → Nm → (Nm → Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  xchgL lay-cell w p l k σ = cellX (freshN w σ)
    where
      cellX : Nm × St → VCode ℕ × St
      cellX (r , σ′) = pre (ldN (hd p) 0 r ++ stN (hd p) 0 l) (k p r σ′)
  -- (null-nil, D803: on the old node's tag. The null node: its layer the tag 0, the new node built as
  -- `muIn` builds it. A cell: its layer loaded, then on the new tag — the tag 0 frees the cell (the
  -- null node); any other writes the new payload over the old IN PLACE, the node the same cell. The
  -- join over the node and the old layer; each step's result a function's argument, B8)
  xchgL lay-null w p l k σ =
    branchJ (hd p) (suc w) (λ J σ₁ → xnNil w l J (freshN w σ₁)) (λ J σ₁ → xnCons w (hd p) l J (freshN w σ₁))
            (λ js σ′ → k (Data.List.take 1 js) (Data.List.drop 1 js) σ′) σ

  -- a list's copy (`lcopy`: a list's or a counter's layer, its link the payload's last word)
  copyL : MuLay → ℕ → ℕ → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  copyL lay-cell e w k σ = copyV e w k σ
  -- (null-nil: forward, each new cell linked from the one before; null copies to null)
  copyL lay-null e w k σ = copyN (freshN (fixedN + (wG + wG)) σ)
    where
      wG = w ∸ 1
      -- the loop's own names (r₀ c f pv s f′ pv′ s′ c′ f″ x), then two payloads' (xs ys)
      fixedN : ℕ
      fixedN = 11
      -- the blocks: Lnull Lfirst L Lstep Lend X
      blocksN : ℕ
      blocksN = 6
      cw = cellW lay-null w

      copyK : ℕ → ℕ → ℕ → ℕ → VCode ℕ × St → VCode ℕ × St
      copyK Lnull Lfirst X x (c , σ₇) = brt e Lnull [] Lfirst [] , fill X (vblock (x ∷ []) c) σ₇

      copyB : Nm → List ℕ × St → VCode ℕ × St
      copyB ns (ls , σ₁) =
        let r₀ = nth ns 0 ; c = nth ns 1 ; f = nth ns 2 ; pv = nth ns 3 ; s = nth ns 4
            f′ = nth ns 5 ; pv′ = nth ns 6 ; s′ = nth ns 7 ; c′ = nth ns 8 ; f″ = nth ns 9 ; x = nth ns 10
            xs = Data.List.take wG (Data.List.drop fixedN ns) ; ys = Data.List.take wG (Data.List.drop (fixedN + wG) ns)
            Lnull = nth ls 0 ; Lfirst = nth ls 1 ; L = nth ls 2 ; Lstep = nth ls 3 ; Lend = nth ls 4 ; X = nth ls 5
            σ₂ = fill Lnull (vblock [] (vtag r₀ nullTag ⨾ jmp X (r₀ ∷ []))) σ₁
            σ₃ = fill Lfirst (vblock [] (seqI (ldN e 0 xs ++ valloc c cw ∷ stN c 0 xs) (jmp L (c ∷ c ∷ nth xs cellLink ∷ [])))) σ₂
            σ₄ = fill L (vblock (f ∷ pv ∷ s ∷ []) (brt s Lend (f ∷ []) Lstep (f ∷ pv ∷ s ∷ []))) σ₃
            σ₅ = fill Lstep (vblock (f′ ∷ pv′ ∷ s′ ∷ [])
                   (seqI (ldN s′ 0 ys ++ valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []) (jmp L (f′ ∷ c′ ∷ nth ys cellLink ∷ [])))) σ₄
            σ₆ = fill Lend (vblock (f″ ∷ []) (jmp X (f″ ∷ []))) σ₅
        in copyK Lnull Lfirst X x (k (x ∷ []) σ₆)

      copyN : Nm × St → VCode ℕ × St
      copyN (ns , σ₀) = copyB ns (reserveN blocksN σ₀)

  -- an `All`'s head and tail
  hdA : ∀ {x : LTy} {xs} → All (λ _ → Nm) (x ∷ xs) → Nm
  hdA (n ∷ _) = n

  tlA : ∀ {x : LTy} {xs} → All (λ _ → Nm) (x ∷ xs) → All (λ _ → Nm) xs
  tlA (_ ∷ ns) = ns

  -- the top operand's names; the top entry's; the top operand renamed
  topO : ∀ {Es A S} → Nms (Es ∣ A ∷ S) → Nm
  topO (es ∥ₙ (a ∷ os)) = a

  topE : ∀ {E Es S} → Nms (E ∷ Es ∣ S) → Nm
  topE ((e ∷ es) ∥ₙ os) = e

  withTop : ∀ {Es A B S} → Nms (Es ∣ A ∷ S) → Nm → Nms (Es ∣ B ∷ S)
  withTop (es ∥ₙ (a ∷ os)) b = es ∥ₙ (b ∷ os)

  -- ★ G1: a direct call of block `j` by its key's flatness (`flatK?`): a flat free is no names, a flat copy the
  -- view's names; else the call, by name (the top view's words, then the argument's). (Top level, so a proof
  -- names it.)
  -- (prototype, plan 0.159 tree T4) a null-nil μ's copy or free tested at its call: a null child's
  -- copy is itself (the null word), its free nothing; else the call; both arms join at a block
  nullK : ∀ {σ′} → Key σ′ → Bool
  nullK (kcopy (μt F)) = nullL (muLay F)
  nullK (kfree (μt F)) = nullL (muLay F)
  {-# CATCHALL #-}
  nullK κ = false

  -- (the null side jumps to the join with the null result; the other calls, then jumps with the call's
  -- results: `branchJ`'s shape, the join's names its fresh ones)
  nullZ : Nm → ℕ → St → VCode ℕ × St
  nullZ nullRes J σ = jmp J nullRes , σ

  nullNZ : (Nm → VIns ℕ) → ℕ → Nm × St → VCode ℕ × St
  nullNZ mk J (rs , σ) = mk rs ⨾ jmp J rs , σ

  nullC : ℕ → Nm → (Nm → VIns ℕ) → ℕ → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  nullC x nullRes mk w k σ = branchJ x w (nullZ nullRes) (λ J σ₁ → nullNZ mk J (freshN w σ₁)) k σ

  callN : ∀ {Es A B S} → Nms (Es ∣ A ∷ S) → (κ : Key (bsig nothing A B)) → ℕ → Kont (Es ∣ B ∷ S) → St
        → Maybe (FlatK κ) → VCode ℕ × St
  callN nm κ j k σ (just (ffree w)) = k (withTop nm []) σ
  callN {B = B} nm κ j k σ nothing  =
    if nullK κ then nullC (hd (topO nm)) [] (vcall (nameOf j) (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ
    else callK (vcall (nameOf j) (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ

  callJ : ∀ {E Es A B S} → Nms (E ∷ Es ∣ A ∷ S) → (κ : Key (bsig (just E) A B)) → ℕ → Kont (E ∷ Es ∣ B ∷ S) → St
        → Maybe (FlatK κ) → VCode ℕ × St
  callJ nm κ j k σ (just (fcopy w)) = k (withTop nm (topE nm)) σ
  callJ {B = B} nm κ j k σ nothing  =
    if nullK κ then nullC (hd (topE nm)) (topE nm) (vcall (nameOf j) (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ
    else callK (vcall (nameOf j) (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ

  -- ★ a prim at its argument's names `a`, `kk` what follows on its result's: a renaming, or its code
  -- (D611: top level, so a proof names it)
  -- (D621: a node's construction and its layer's read branch at a null-nil layout: `muIn`, `muOut`)
  primC : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) → PrimIn ds g → Nm → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
  primC ds (lIn {F = F}) ev a kk σ   = muIn (muLay F) (wsz (LF∙ F (μt F))) a kk σ
  primC ds (lOutμ {F = F}) ev a kk σ = muOut (muLay F) (wsz (LF∙ F (μt F))) true (hd a) kk σ
  {-# CATCHALL #-}
  primC ds g ev a kk σ = primL (lowP ds g ev a (St.fresh σ)) kk σ
    where
      primL : List (VIns ℕ) × Nm × ℕ → (Nm → St → VCode ℕ × St) → St → VCode ℕ × St
      primL (is , r , f) kk σ = pre is (kk r (record σ { fresh = f }))

  primK : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) → PrimIn ds g → Nm → (Nm → St → VCode ℕ × St) → St → Ren → VCode ℕ × St
  primK ds g ev a kk σ (ren r) = kk r σ
  primK ds g ev a kk σ code    = primC ds g ev a kk σ

  -- ★ a loop round's end: the dispatch on its sum (`inl`: the exit block `x`, `inr`: the head `h`), the
  -- payload's names its arguments (D611: top level, so a proof names it)
  dispK : ∀ {E Es A B S} → ℕ → ℕ → Kont (E ∷ Es ∣ (B ⊕t A) ∷ S)
  dispK {A = A} {B = B} h x nT σ′ =
    brt (hd (topO nT)) x (flatN (withTop {B = B} nT (payload B (topO nT)))) h (flatN (withTop {B = A} nT (payload A (topO nT)))) , σ′

  ----------------------------------------------------------------------
  -- ★ AN INSTRUCTION AND A CODE, at their shapes' names; `k` what follows
  ----------------------------------------------------------------------

  lowI : ∀ {sh sh′} → Nms sh → (i : Insᴵ sh sh′) → IIn i → Kont sh′ → St → VCode ℕ × St
  lowC : ∀ {sh T} → Nms sh → (c : Codeᴵ sh T) → CIn c → Kont T → St → VCode ℕ × St

  -- plumbing: names only
  lowI nm (unpair {A = A}) ev k σ =
    let v = Nms.envN nm ; o = Nms.opdN nm
    in k (v ∥ₙ (Data.List.take (wsz A) (hdA o) ∷ Data.List.drop (wsz A) (hdA o) ∷ tlA o)) σ
  lowI nm pair ev k σ = let v = Nms.envN nm ; o = Nms.opdN nm in k (v ∥ₙ ((hdA o ++ hdA (tlA o)) ∷ tlA (tlA o))) σ
  lowI nm swap ev k σ = let v = Nms.envN nm ; o = Nms.opdN nm in k (v ∥ₙ (hdA (tlA o) ∷ hdA o ∷ tlA (tlA o))) σ
  lowI nm unit ev k σ = k (Nms.envN nm ∥ₙ ([] ∷ Nms.opdN nm)) σ
  lowI nm untag ev k σ = k (withTop nm (topO nm)) σ
  lowI nm untag₁ ev k σ = k (withTop nm (topO nm)) σ
  lowI nm tag₁ ev k σ = k (withTop nm (topO nm)) σ
  lowI nm oncify ev k σ = k (withTop nm (topO nm)) σ
  lowI nm (elend {X = X}) ev k σ =
    let v = Nms.envN nm ; o = Nms.opdN nm
    in k (((hdA v ++ Data.List.take (wsz X) (hdA o)) ∷ v) ∥ₙ (Data.List.drop (wsz X) (hdA o) ∷ tlA o)) σ
  lowI nm (eunlend {E = E}) ev k σ =
    let v = Nms.envN nm ; o = Nms.opdN nm
    in k (tlA v ∥ₙ ((Data.List.drop (wsz E) (hdA v) ++ hdA o) ∷ tlA o)) σ
  lowI nm elift ev k σ = k (([] ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) σ
  lowI nm (efst {E₁ = E₁}) ev k σ = let v = Nms.envN nm in k ((Data.List.take (wsz E₁) (hdA v) ∷ v) ∥ₙ Nms.opdN nm) σ
  lowI nm (esnd {E₁ = E₁}) ev k σ = let v = Nms.envN nm in k ((Data.List.drop (wsz E₁) (hdA v) ∷ v) ∥ₙ Nms.opdN nm) σ
  lowI nm eapp ev k σ = let v = Nms.envN nm in k ((hdA v ∷ v) ∥ₙ Nms.opdN nm) σ
  lowI nm epop ev k σ = k (tlA (Nms.envN nm) ∥ₙ Nms.opdN nm) σ
  lowI nm eword ev k σ = let v = Nms.envN nm in k (v ∥ₙ (hdA v ∷ tlA (Nms.opdN nm))) σ
  lowI nm (epair {Y = Y} p q) ev k σ =
    let v = Nms.envN nm
    in k (((hdA v ++ Data.List.drop (wsz Y) (Data.List.Relation.Unary.All.lookup (tlA v) q)) ∷ v) ∥ₙ Nms.opdN nm) σ
  -- a prim: a renaming, or its code
  lowI nm (prim ds g) ev k σ = primK ds g ev (hdA (Nms.opdN nm)) (λ r → k (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm)))) σ (renP g (hdA (Nms.opdN nm)))
  -- a node's layer read: its words loaded
  lowI nm (eout {F = F}) ev k σ =
    muOut (muLay F) (wsz (LF∙ F (μt F))) false (hd (hdA (Nms.envN nm))) (λ r → k ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm)) σ
  lowI nm (eoutq {F = F}) ev k σ =
    muOut (muLay F) (wsz (LF∙ F (μt F))) false (hd (hdA (Nms.envN nm))) (λ r → k ((r ∷ Nms.envN nm) ∥ₙ Nms.opdN nm)) σ
  -- ★ D505: the exchange: the node's old words loaded, the new layer's stored; the old words the layer
  -- (D621: at a null-nil layout the old layer out, its cell freed, the new layer's node built)
  lowI nm (xchg {F = F} {L = L} e) ev k σ =
    xchgL (muLay F) (wsz L) (hdA (Nms.opdN nm)) (hdA (tlA (Nms.opdN nm)))
          (λ p′ old σ′ → k (Nms.envN nm ∥ₙ (p′ ∷ old ∷ tlA (tlA (Nms.opdN nm)))) σ′) σ
  -- calls: by name (the top view's words, then the argument's), through a cell's code word
  lowI nm (call {bsig nothing A B} κ) κ∈ k σ = callN nm κ (idx κ∈) k σ (flatK? κ)
  lowI nm (call {bsig (just E) A B} κ) κ∈ k σ = callJ nm κ (idx κ∈) k σ (flatK? κ)
  lowI nm (icall {B = B}) ev k σ = callK (vcallc (hd (topO nm)) 4 (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ
  lowI nm (icallω {B = B}) ev k σ = callK (vcallc (hd (topE nm)) 1 (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ
  lowI nm (iobs ds {F = F}) ev k σ = callK (vcallc (hd (topO nm)) 1 (topO nm)) (wsz (LF∙ F (Nu F))) (λ rs → k (withTop nm rs)) σ
  lowI nm ccopy ev k σ = callK (vcallc (hd (topE nm)) 2 (topE nm)) 1 (λ rs → k (withTop nm rs)) σ
  lowI nm ncopy ev k σ = callK (vcallc (hd (topE nm)) 2 (topE nm)) 1 (λ rs → k (withTop nm rs)) σ
  lowI nm cfree ev k σ = pre (vcallc (hd (topO nm)) 3 (topO nm) [] ∷ []) (k (withTop nm []) σ)
  lowI nm nfree ev k σ = pre (vcallc (hd (topO nm)) 3 (topO nm) [] ∷ []) (k (withTop nm []) σ)
  lowI nm (reclose {X = X}) ev k σ =
    let r = freshN 5 σ in pre (recloseIs (hd (topE nm)) (wsz X) (topO nm) (proj₁ r)) (k (withTop nm (hd (proj₁ r) ∷ [])) (proj₂ r))
  lowI nm (lcopy {F = F} l) ev k σ = copyL (muLay F) (hd (topE nm)) (wsz (LF∙ F (μt F))) (λ rs → k (withTop nm rs)) σ
  -- ★ the loop: a head block over the whole shape's fresh names, the round, the dispatch on its
  -- sum (`inl`: the exit block, over the shape after; `inr`: the head again)
  lowI nm (loop {E} {Es} {A} {B} {S} c) ev k σ =
    let r₁ = reserve σ ; h = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; x = proj₁ r₂
        r₃ = freshS nm (proj₂ r₂) ; hn = proj₁ r₃
        r₄ = lowC hn c ev (dispK {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))) (proj₂ r₃)
        σ₄ = fill h (vblock (flatN hn) (proj₁ r₄)) (proj₂ r₄)
        r₅ = freshS (afterN hn) σ₄ ; xn = proj₁ r₅
        r₆ = k xn (proj₂ r₅)
        σ₆ = fill x (vblock (flatN xn) (proj₁ r₆)) (proj₂ r₆)
    in jmp h (flatN nm) , σ₆
    where
      afterN : Nms (E ∷ Es ∣ A ∷ S) → Nms (E ∷ Es ∣ B ∷ S)
      afterN n = withTop n (Data.List.replicate (wsz B) 0)
  -- a trampoline's cell part is never in a block; `stuck` never runs
  {-# CATCHALL #-}
  lowI nm i ev k σ = leave , σ

  lowC nm end ev k σ = k nm σ
  lowC nm halted ev k σ = leave , σ
  lowC nm (i ⨾ c) (ei , ec) k σ = lowI nm i ei (λ nm′ σ′ → lowC nm′ c ec k σ′) σ
  -- ★ a case: each arm a block of its own, the payload's names past the tag
  lowC nm (case {A = A} {B} c₁ c₂) (e₁ , e₂) k σ =
    let ab = topO nm ; r₁ = reserve σ ; l₁ = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; l₂ = proj₁ r₂
        a₁ = lowC (withTop nm (payload A ab)) c₁ e₁ k (proj₂ r₂)
        σ₁ = fill l₁ (vblock [] (proj₁ a₁)) (proj₂ a₁)
        a₂ = lowC (withTop nm (payload B ab)) c₂ e₂ k σ₁
    in brt (hd ab) l₁ [] l₂ [] , fill l₂ (vblock [] (proj₁ a₂)) (proj₂ a₂)
  lowC nm (ecase {E₁} {E₂} c₁ c₂) (e₁ , e₂) k σ =
    let e = topE nm ; r₁ = reserve σ ; l₁ = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; l₂ = proj₁ r₂
        a₁ = lowC ((payload E₁ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c₁ e₁ k (proj₂ r₂)
        σ₁ = fill l₁ (vblock [] (proj₁ a₁)) (proj₂ a₁)
        a₂ = lowC ((payload E₂ e ∷ Nms.envN nm) ∥ₙ Nms.opdN nm) c₂ e₂ k σ₁
    in brt (hd e) l₁ [] l₂ [] , fill l₂ (vblock [] (proj₁ a₂)) (proj₂ a₂)

  ----------------------------------------------------------------------
  -- 4. ★ FUNCTIONS: a key's block, a cell's trampoline
  ----------------------------------------------------------------------

  -- a function from its entry code and the builder's blocks, entered `w` words below an aligned stack pointer…
  mkFunW : ℕ → EntryId → Nm → VCode ℕ × St → VFun ℕ
  mkFunW w x ps r = vfun x (1 ⊔ (needC (proj₁ r) ⊔ needB (St.blks (proj₂ r)))) ps (proj₁ r) (St.blks (proj₂ r)) w

  -- …by a call: its return word
  mkFun : EntryId → Nm → VCode ℕ × St → VFun ℕ
  mkFun = mkFunW 1

  st₀ : St
  st₀ = st 0 []

  -- ★ block `j`: its parameters the top view's words then the argument's, its end the result's return
  lowBlock : ∀ {σ} (j : ℕ) (κ : Key σ) → CIn (blockᴵ κ) → VFun ℕ
  lowBlock {bsig nothing A B} j κ ev =
    let r = freshN (wsz A) st₀
    in mkFun (e-fn (nameOf j)) (proj₁ r)
             (lowC ([] ∥ₙ (proj₁ r ∷ [])) (blockᴵ κ) ev (λ nT σ → ret (topO nT) , σ) (proj₂ r))
  lowBlock {bsig (just E) A B} j κ ev =
    let r = freshN (wsz E) st₀ ; q = freshN (wsz A) (proj₂ r)
    in mkFun (e-fn (nameOf j)) (proj₁ r ++ proj₁ q)
             (lowC ((proj₁ r ∷ []) ∥ₙ (proj₁ q ∷ [])) (blockᴵ κ) ev (λ nT σ → ret (topO nT) , σ) (proj₂ q))

  -- ★ plan 0.159 T1 c (D625), T3b S5 (D768): a list of words' owned fold whose algebra is the literal `c` on nil
  -- and, on cons, the op of the folded tail and of the head or a literal (`CoreOpt.Recognise.Monoid.monoidFold?`) as
  -- a FORWARD loop: the accumulator from the unit, each cell's head taken into it, the list freed; at nil the
  -- constant added. Its parameters the environment's words (unread), then the list.
  -- Block 0 the head (accumulator, cell), 1 the cons (accumulator, cell, first cell), 2 the end, 3 the nil.
  -- a list of words' cons cell (D621, null-nil; D633 the link first: `cellOrd`): its head's word
  consHead : ℕ
  consHead = 1

  -- the op's generated operand (`Recognise.Entry.Gen`), over the arm's first name `w`: the cell's head, loaded by
  -- each round (`h₁ = w + 7` from the cell `cl₁ = w + 5`); or a literal, made once before the loop and kept in its
  -- own name (`w + 17`), no load and no copy in a round
  genNm : ℕ → Gen → ℕ
  genNm w g-head    = w + 7
  genNm w (g-lit _) = w + 17

  genRound genEntry : ℕ → Gen → VCode ℕ → VCode ℕ
  genRound w g-head    k = vld (w + 7) (w + 5) consHead ⨾ k
  genRound w (g-lit _) k = k
  genEntry w g-head    k = k
  genEntry w (g-lit v) k = vlit {b = int} (w + 17) v ⨾ k

  -- ★ plan 0.159 T3b S6a (D768; bench/cata/hand/monoid-target.md §2b): a list of `Unit + Unit`'s owned fold whose
  -- algebra is the case form (`CoreOpt.Recognise.Monoid.caseFold?`: nil the tag `c`; the head the zero `z`, `z`;
  -- the other tag, the folded tail) as THE DRAIN LOOP: no accumulator (the cells walked hold only the unit), a
  -- branch on each cell's head tag; at the zero the rest only walked to its last cell (the list is freed whole
  -- anyway, D633), and the answer the zero; at the end without one, the nil's tag. Blocks: 0 the head, 1 the
  -- cons (the head's tag tested), 2 the unit's side (the link), 3 the end without a zero (to the nil), 4 the
  -- drain, 5 the end at a zero, 6 the nil. Its parameters the environment's words (unread), then the list.
  module CaseCode (wE wC : ℕ) (c z : Bool) where
    x cl₀ cl₁ f₁ h₁ cl₂ f₂ p₂ n₂ cl₃ f₃ p₃ n₃ f₄ l₄ f₅ l₅ r₅ r₆ : ℕ
    x = wE ; cl₀ = wE + 1
    cl₁ = wE + 2 ; f₁ = wE + 3 ; h₁ = wE + 4
    cl₂ = wE + 5 ; f₂ = wE + 6 ; p₂ = wE + 7 ; n₂ = wE + 8
    cl₃ = wE + 9 ; f₃ = wE + 10 ; p₃ = wE + 11 ; n₃ = wE + 12
    f₄ = wE + 13 ; l₄ = wE + 14
    f₅ = wE + 15 ; l₅ = wE + 16 ; r₅ = wE + 17
    r₆ = wE + 18

    headL consL contL drainL endUL endZL nilL : ℕ
    headL = 0 ; consL = 1 ; contL = 2 ; endUL = 3 ; drainL = 4 ; endZL = 5 ; nilL = 6

    -- where the cons block's branch goes at the tag 0, and at the other: the zero's side the drain
    l₀Of l₁Of : Bool → ℕ
    l₀Of z′ = if z′ then contL else drainL
    l₁Of z′ = if z′ then drainL else contL

    entryC headC consC contC drainC endUC endZC nilC : VCode ℕ
    entryC = jmp headL (x ∷ [])
    -- (D630) the head only tests the node; (D633) the first cell rides along, for the end's one free
    headC  = brt cl₀ nilL [] consL (cl₀ ∷ cl₀ ∷ [])
    consC  = vld h₁ cl₁ consHead ⨾ brt h₁ (l₀Of z) (cl₁ ∷ f₁ ∷ []) (l₁Of z) (cl₁ ∷ f₁ ∷ [])
    -- (the cell kept as the previous before its link is loaded, as the op form's loop)
    contC  = vmov p₂ cl₂ ⨾ vld n₂ cl₂ cellLink ⨾ brt n₂ endUL (f₂ ∷ p₂ ∷ []) consL (n₂ ∷ f₂ ∷ [])
    drainC = vmov p₃ cl₃ ⨾ vld n₃ cl₃ cellLink ⨾ brt n₃ endZL (f₃ ∷ p₃ ∷ []) drainL (n₃ ∷ f₃ ∷ [])
    endUC  = vfreec f₄ l₄ wC ⨾ jmp nilL []
    endZC  = vfreec f₅ l₅ wC ⨾ vtag r₅ (tagN z) ⨾ ret (r₅ ∷ [])
    nilC   = vtag r₆ (tagN c) ⨾ ret (r₆ ∷ [])

    blocks : List (VBlock ℕ)
    -- (each loop's exit laid out next: the rotated branch falls into it, its back edge the branch, as the
    -- hand's `jnz 1b`/`jnz 3b`; the cons block falls into the unit's side)
    blocks = vblock (cl₀ ∷ []) headC ∷ vblock (cl₁ ∷ f₁ ∷ []) consC ∷ vblock (cl₂ ∷ f₂ ∷ []) contC
           ∷ vblock (f₄ ∷ l₄ ∷ []) endUC ∷ vblock (cl₃ ∷ f₃ ∷ []) drainC ∷ vblock (f₅ ∷ l₅ ∷ []) endZC
           ∷ vblock [] nilC ∷ []

  caseFoldFun : ℕ → ℕ → ℕ → Bool → Bool → VFun ℕ
  caseFoldFun j wE wC c z = mkFun (e-fn (nameOf j)) (Data.List.upTo wE ++ wE ∷ []) (CaseCode.entryC wE wC c z , st (wE + 19) (CaseCode.blocks wE wC c z))

  monoidFoldFun : ℕ → ℕ → ℕ → MonoidFold → VFun ℕ
  monoidFoldFun j wE wC (mfold c g s hFirst) =
    -- D630: the head only tests the node (D621: null is nil, no tag word); the cons block reads its
    -- cell, adds, and tests the next node itself (the loop rotated: its back edge is the branch).
    -- D633: no free in the loop: the first cell rides along, and at the end the list, first to last,
    -- is freed whole (`vfreec`: the allocator's one splice, as the hand's `SPLICE2`)
    -- (the cell kept as the previous before its link is loaded: the link then takes the cell's own
    -- location, so the back edge moves nothing, as the hand's loop)
    let x = wE ; z = wE + 1
        a₀ = wE + 2 ; cl₀ = wE + 3
        a₁ = wE + 4 ; cl₁ = wE + 5 ; f₁ = wE + 6 ; h₁ = genNm wE g ; n₁ = wE + 8 ; r₁ = wE + 9 ; p₁ = wE + 16
        a₃ = wE + 10 ; f₃ = wE + 11 ; l₃ = wE + 12
        a₂ = wE + 13 ; k₂ = wE + 14 ; r₂ = wE + 15
        head = vblock (a₀ ∷ cl₀ ∷ []) (brt cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ cl₀ ∷ []))
        cons = vblock (a₁ ∷ cl₁ ∷ f₁ ∷ [])
                 (genRound wE g (vop s (args h₁ a₁) (r₁ ∷ []) ⨾ vmov p₁ cl₁ ⨾ vld n₁ cl₁ cellLink
                  ⨾ brt n₁ endL (r₁ ∷ f₁ ∷ p₁ ∷ []) consL (r₁ ∷ n₁ ∷ f₁ ∷ [])))
        end  = vblock (a₃ ∷ f₃ ∷ l₃ ∷ []) (vfreec f₃ l₃ wC ⨾ jmp nilL (a₃ ∷ []))
        nil  = vblock (a₂ ∷ []) (nilEnd c a₂ k₂ r₂)
    in mkFun (e-fn (nameOf j)) (Data.List.upTo wE ++ x ∷ [])
             -- (D627: the cons block next to the head, the loop's side falling through; the end falls
             -- into the nil)
             (vlit {b = int} z (+_ zero) ⨾ genEntry wE g (jmp headL (z ∷ x ∷ [])) , st (wE + 18) (head ∷ cons ∷ end ∷ nil ∷ []))
    where
      -- the blocks' labels, in their order
      headL consL endL nilL : ℕ
      headL = 0
      consL = 1
      endL  = 2
      nilL  = 3
      args : ℕ → ℕ → Nm
      args h a = if hFirst then h ∷ a ∷ [] else a ∷ h ∷ []
      -- the nil's constant added (none at 0)
      nilEnd : ℤ → ℕ → ℕ → ℕ → VCode ℕ
      nilEnd (+_ zero) a k r = ret (a ∷ [])
      {-# CATCHALL #-}
      nilEnd c a k r = vlit {b = int} k c ⨾ vop s (args k a) (r ∷ []) ⨾ ret (r ∷ [])
  -- (T3b S6a) the case form: the drain loop
  monoidFoldFun j wE wC (mcase c z) = caseFoldFun j wE wC c z

  -- ★ (prototype, plan 0.159 SA stage 1) a MAP's arm, in place: each cell's head rewritten (`h x`), its link
  -- kept, the list itself the answer. A normal form's code: the head's name `hd`, fresh names from `fr`
  svOpC : List (VIns ℕ) × Nm × ℕ → List (VIns ℕ) → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svOpC (js , rs , fr) is = just (is ++ js , rs , fr)
  -- (the head's name `hd`; the folded tail's `ac`, when there is one)
  -- (a normal form's code: each variable's name from `en`)
  svCE : SV → (ℕ → Maybe ℕ) → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svOp : Sig → Maybe (List (VIns ℕ) × List ℕ × ℕ) → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svC2 : Maybe (List (VIns ℕ) × List ℕ × ℕ) → SV → (ℕ → Maybe ℕ) → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  -- (an op's argument; a constant before the other operand of a sum or a product goes after it, where the machine's
  -- op takes it in line)
  svCL : Sig → SV → (ℕ → Maybe ℕ) → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svCat : List (VIns ℕ) → List ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svVar : Maybe ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svVar (just x) fr = just ([] , x ∷ [] , fr)
  svVar nothing  fr = nothing
  svCE (sv-var n) en fr = svVar (en n) fr
  svCE (sv-lit {b} v) en fr = just (vlit {b = b} fr v ∷ [] , fr ∷ [] , suc fr)
  svCE sv-unit en fr = just ([] , [] , fr)
  svCE (sv-pair a b) en fr = svC2 (svCE a en fr) b en
  svCE (sv-op s a) en fr = svOp s (svCL s a en fr)
  {-# CATCHALL #-}
  svCE v en fr = nothing
  svCL s (sv-pair (sv-lit l) b) en fr = if isAdd s Data.Bool.∨ isMul s then svC2 (svCE b en fr) (sv-lit l) en else svC2 (svCE (sv-lit l) en fr) b en
  {-# CATCHALL #-}
  svCL s a en fr = svCE a en fr
  svC2 (just (is , as , fr′)) b en = svCat is as (svCE b en fr′)
  svC2 nothing b en = nothing
  svCat is as (just (js , bs , fr″)) = just (is ++ js , as ++ bs , fr″)
  svCat is as nothing = nothing

  -- the head `v0` and the folded tail `v1` (if any)
  envHA : ℕ → Maybe ℕ → ℕ → Maybe ℕ
  envHA hd ac zero          = just hd
  envHA hd ac (suc zero)    = ac
  envHA hd ac (suc (suc n)) = nothing

  svCA : SV → ℕ → Maybe ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svCA v hd ac fr = svCE v (envHA hd ac) fr

  svC : SV → ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svC v hd fr = svCA v hd nothing fr
  svOp s (just (is , as , fr)) = svOpC (opCode s as fr (cmpOf s)) is
  svOp s nothing = nothing

  -- the loop: 0 the head (the node tested), 1 the cons (the head loaded, rewritten, stored; the link loaded and
  -- tested: rotated), 2 the end (the list). Its parameters the environment's words (unread), then the list
  storeMapFun : ℕ → ℕ → List (VIns ℕ) → ℕ → ℕ → VFun ℕ
  storeMapFun j wE is r fr =
    let x = wE ; c₀ = wE + 1 ; c₁ = wE + 2 ; hd = wE + 3 ; n = wE + 4
        head = vblock (c₀ ∷ []) (brt c₀ 2 [] 1 (c₀ ∷ []))
        cons = vblock (c₁ ∷ []) (vld hd c₁ consHead ⨾ seqI is (vst c₁ consHead r ⨾ vld n c₁ cellLink ⨾ brt n 2 [] 1 (n ∷ [])))
        end  = vblock [] (ret (x ∷ []))
    in mkFun (e-fn (nameOf j)) (Data.List.upTo wE ++ x ∷ []) (jmp 0 (x ∷ []) , st fr (head ∷ cons ∷ end ∷ []))

  -- the kept cell's new head stored (none when it is the head itself, the head's name `wE + 30`)
  newHead : Maybe (List (VIns ℕ) × ℕ) → ℕ → VCode ℕ → VCode ℕ
  newHead (just (is , r)) c k = seqI is (vst c consHead r ⨾ k)
  newHead nothing         c k = k

  -- ★ (prototype, SA stage 2) a FILTER's arm, in place: each cell tested (`ti`, its tag `tr`), a kept one linked
  -- from the last kept (or the first), its head rewritten (`hi`, `hr`; none when it is the head itself), a dropped one
  -- freed; at the end the last kept cell's link cleared, the first kept the answer. Its parameters the environment's
  -- words (unread), then the list. (`kInr`: the test's inr side keeps the cell)
  filtFun : ℕ → ℕ → ℕ → Bool → List (VIns ℕ) → ℕ → Maybe (List (VIns ℕ) × ℕ) → ℕ → VFun ℕ
  filtFun j wE wC kInr ti tr hm fr =
    -- (one set of variables, `c f l` and the next cell `n`, for every block: each jump passes the target's own
    -- parameters, so no edge moves anything)
    let x = wE ; z = wE + 1
        c = wE + 2 ; f = wE + 3 ; l = wE + 4 ; n = wE + 5
        headL = 0 ; consL = 1 ; keepL = 2 ; kfL = 3 ; klL = 4 ; dropL = 5 ; endL = 6 ; fixL = 7 ; rnL = 8
        inlL = if kInr then dropL else keepL
        inrL = if kInr then keepL else dropL
        cfl  = c ∷ f ∷ l ∷ []
        head = vblock cfl (brt c endL (f ∷ l ∷ []) consL cfl)
        cons = vblock cfl (vld (wE + 30) c consHead ⨾ seqI ti (brt tr inlL cfl inrL cfl))
        keep = vblock cfl (newHead hm c (vld n c cellLink ⨾ brt l kfL (c ∷ n ∷ []) klL (c ∷ n ∷ f ∷ l ∷ [])))
        kf   = vblock (c ∷ n ∷ []) (vmov f c ⨾ vmov l c ⨾ vmov c n ⨾ jmp headL cfl)
        kl   = vblock (c ∷ n ∷ f ∷ l ∷ []) (vst l cellLink c ⨾ vmov l c ⨾ vmov c n ⨾ jmp headL cfl)
        drop = vblock cfl (vld n c cellLink ⨾ vfree c wC ⨾ vmov c n ⨾ jmp headL cfl)
        end  = vblock (f ∷ l ∷ []) (brt l rnL (f ∷ []) fixL (f ∷ l ∷ []))
        fix  = vblock (f ∷ l ∷ []) (vlit {b = int} z (+_ zero) ⨾ vst l cellLink z ⨾ ret (f ∷ []))
        rn   = vblock (f ∷ []) (ret (f ∷ []))
    in mkFun (e-fn (nameOf j)) (Data.List.upTo wE ++ x ∷ [])
             (vlit {b = int} z (+_ zero) ⨾ jmp headL (x ∷ z ∷ z ∷ []) , st fr (head ∷ cons ∷ keep ∷ kf ∷ kl ∷ drop ∷ end ∷ fix ∷ rn ∷ []))

  -- the filter's code from its test's and new head's: the head itself, none; a one-word expression, its code
  isHd : SV → Bool
  isHd (sv-var zero) = true
  {-# CATCHALL #-}
  isHd v = false

  filtH2 : ℕ → ℕ → ℕ → Bool → List (VIns ℕ) → ℕ → Bool → Maybe (List (VIns ℕ) × List ℕ × ℕ) → ℕ → VFun ℕ → VFun ℕ
  filtH2 j wE wC k ti tr true  m                       fr dflt = filtFun j wE wC k ti tr nothing fr
  filtH2 j wE wC k ti tr false (just (hi , (hr ∷ []) , fr′)) fr dflt = filtFun j wE wC k ti tr (just (hi , hr)) fr′
  {-# CATCHALL #-}
  filtH2 j wE wC k ti tr false m fr dflt = dflt

  filtCode : ℕ → ℕ → ℕ → Bool → Maybe (List (VIns ℕ) × List ℕ × ℕ) → SV → VFun ℕ → VFun ℕ
  filtCode j wE wC k (just (ti , (tr ∷ []) , fr)) h dflt = filtH2 j wE wC k ti tr (isHd h) (svC h (wE + 30) fr) fr dflt
  {-# CATCHALL #-}
  filtCode j wE wC k m h dflt = dflt

  -- ★ (prototype, SA stage 3) an EXPAND's arm: each element's k heads (`svAll`, one word each), the first
  -- stored in its own cell, the others in fresh cells linked after it, before the next element's cell
  svAll : List SV → ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svAllK : Maybe (List (VIns ℕ) × List ℕ × ℕ) → List SV → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ)
  svAll []       hd fr = just ([] , [] , fr)
  svAll (h ∷ hs) hd fr = svAllK (svC h hd fr) hs hd
  svAllK (just (is , (r ∷ []) , fr)) hs hd = svCat is (r ∷ []) (svAll hs hd fr)
  {-# CATCHALL #-}
  svAllK m hs hd = nothing

  -- the extra cells: each allocated, its head stored, linked from the one before; the last linked to `n`
  linksX : ℕ → ℕ → ℕ → ℕ → List ℕ → VCode ℕ → VCode ℕ
  linksX wC n prev fr []       k = vst prev cellLink n ⨾ k
  linksX wC n prev fr (r ∷ rs) k = valloc fr wC ⨾ vst fr consHead r ⨾ vst prev cellLink fr ⨾ linksX wC n fr (suc fr) rs k

  expFun : ℕ → ℕ → ℕ → List (VIns ℕ) → List ℕ → ℕ → VFun ℕ
  expFun j wE wC is []        fr = expFun j wE wC is (wE + 3 ∷ []) fr
  expFun j wE wC is (r₁ ∷ rs) fr =
    let x = wE ; c₀ = wE + 1 ; c₁ = wE + 2 ; hd = wE + 3 ; n = wE + 4
        head = vblock (c₀ ∷ []) (brt c₀ 2 [] 1 (c₀ ∷ []))
        cons = vblock (c₁ ∷ []) (vld hd c₁ consHead ⨾ seqI is (vst c₁ consHead r₁ ⨾ vld n c₁ cellLink
                 ⨾ linksX wC n c₁ fr rs (brt n 2 [] 1 (n ∷ []))))
        end  = vblock [] (ret (x ∷ []))
    in mkFun (e-fn (nameOf j)) (Data.List.upTo wE ++ x ∷ []) (jmp 0 (x ∷ []) , st (fr + length rs) (head ∷ cons ∷ end ∷ []))

  expCode : ℕ → ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → VFun ℕ → VFun ℕ
  expCode j wE wC (just (is , rs , fr)) dflt = expFun j wE wC is rs fr
  expCode j wE wC nothing dflt = dflt

  -- ★ (prototype, the general consumer) a RIGHT FOLD into a word: the list reversed in place (each link pointed
  -- back), then walked from its last cell, the accumulator (nil's constant, `ni`/`na`) stepped by the cons's
  -- expression (`ci`/`cr`, the head `wE + 20`, the accumulator `wE + 21`), the chain freed whole at the end (D633)
  -- (a cell's head words, loaded into `hs`)
  loadsH : ℕ → ℕ → List ℕ → List (VIns ℕ)
  loadsH c i []       = []
  loadsH c i (h ∷ hs) = vld h c (consHead + i) ∷ loadsH c (suc i) hs

  rfFun : ℕ → ℕ → ℕ → List ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → ℕ → VFun ℕ
  rfFun j wE wC hs ni na ci cr fr =
    -- (names are variables, D: a loop block reassigns its own parameters and jumps back with them, so its back
    -- edge moves nothing and its test branches straight back; the pointer reloaded in place, `c := [c]`)
    let x = wE ; z = wE + 1
        c₁ = wE + 4 ; p₁ = wE + 5 ; n₁ = wE + 6
        p₂ = wE + 7
        c₃ = wE + 8 ; f₃ = wE + 9 ; l₃ = wE + 10
        r₄ = wE + 11 ; f₄ = wE + 12 ; l₄ = wE + 13
        a₅ = wE + 14
        a = wE + 21
        revcL = 0 ; up0L = 1 ; upL = 2 ; doneL = 3 ; nilL = 4
        revc = vblock (c₁ ∷ p₁ ∷ []) (vld n₁ c₁ cellLink ⨾ vst c₁ cellLink p₁ ⨾ vmov p₁ c₁ ⨾ vmov c₁ n₁
                 ⨾ brt c₁ up0L (p₁ ∷ []) revcL (c₁ ∷ p₁ ∷ []))
        up0  = vblock (p₂ ∷ []) (seqI ni (brt p₂ nilL (na ∷ []) upL (p₂ ∷ na ∷ p₂ ∷ [])))
        up   = vblock (c₃ ∷ a ∷ f₃ ∷ []) (seqI (loadsH c₃ 0 hs) (seqI ci (vmov a cr ⨾ vmov l₃ c₃ ⨾ vld c₃ c₃ cellLink
                 ⨾ brt c₃ doneL (a ∷ f₃ ∷ l₃ ∷ []) upL (c₃ ∷ a ∷ f₃ ∷ []))))
        done = vblock (r₄ ∷ f₄ ∷ l₄ ∷ []) (vfreec f₄ l₄ wC ⨾ ret (r₄ ∷ []))
        nil  = vblock (a₅ ∷ []) (ret (a₅ ∷ []))
    in mkFun (e-fn (nameOf j)) (Data.List.upTo wE ++ x ∷ [])
             (vlit {b = int} z (+_ zero) ⨾ brt x up0L (z ∷ []) revcL (x ∷ z ∷ []) , st fr (revc ∷ up0 ∷ up ∷ done ∷ nil ∷ []))

  -- ★ (prototype) a SCAN in place: as `rfFun`, but walking back each cell's head is written (`hi`/`hr`) and its
  -- link pointed forward again (to the cell walked before, `q`), so the list comes back in order, nothing freed
  -- (the head first, written at once, then the word: nothing is live across the second's SigOp, so no slot)
  scanFun : ℕ → ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → ℕ → VFun ℕ
  scanFun j wE ni na ci cr hi hr fr =
    -- (as `rfFun`: loop blocks reassign their parameters, so back edges move nothing)
    let x = wE ; z = wE + 1
        c₁ = wE + 4 ; p₁ = wE + 5 ; n₁ = wE + 6
        p₂ = wE + 7 ; q₂ = wE + 15
        c₃ = wE + 8 ; q₃ = wE + 9 ; n₃ = wE + 10
        r₄ = wE + 11 ; l₄ = wE + 12
        a₅ = wE + 14 ; e₅ = wE + 13
        h = wE + 20 ; a = wE + 21
        revcL = 0 ; up0L = 1 ; upL = 2 ; doneL = 3 ; nilL = 4
        revc = vblock (c₁ ∷ p₁ ∷ []) (vld n₁ c₁ cellLink ⨾ vst c₁ cellLink p₁ ⨾ vmov p₁ c₁ ⨾ vmov c₁ n₁
                 ⨾ brt c₁ up0L (p₁ ∷ []) revcL (c₁ ∷ p₁ ∷ []))
        up0  = vblock (p₂ ∷ []) (seqI ni (vlit {b = int} q₂ (+_ zero) ⨾ brt p₂ nilL (na ∷ p₂ ∷ []) upL (p₂ ∷ na ∷ q₂ ∷ [])))
        up   = vblock (c₃ ∷ a ∷ q₃ ∷ []) (vld h c₃ consHead ⨾ seqI hi (vst c₃ consHead hr ⨾ seqI ci (vld n₃ c₃ cellLink
                 ⨾ vst c₃ cellLink q₃ ⨾ vmov a cr ⨾ vmov q₃ c₃ ⨾ vmov c₃ n₃ ⨾ brt c₃ doneL (a ∷ q₃ ∷ []) upL (c₃ ∷ a ∷ q₃ ∷ []))))
        done = vblock (r₄ ∷ l₄ ∷ []) (ret (r₄ ∷ l₄ ∷ []))
        nil  = vblock (a₅ ∷ e₅ ∷ []) (ret (a₅ ∷ e₅ ∷ []))
    in mkFun (e-fn (nameOf j)) (Data.List.upTo wE ++ x ∷ [])
             (vlit {b = int} z (+_ zero) ⨾ brt x up0L (z ∷ []) revcL (x ∷ z ∷ []) , st fr (revc ∷ up0 ∷ up ∷ done ∷ nil ∷ []))

  scCode3 : ℕ → ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → VFun ℕ → VFun ℕ
  scCode3 j wE ni na ci cr (just (hi , (hr ∷ []) , fr)) dflt = scanFun j wE ni na ci cr hi hr fr
  {-# CATCHALL #-}
  scCode3 j wE ni na ci cr m dflt = dflt

  scCode2 : ℕ → ℕ → List (VIns ℕ) → ℕ → SV → Maybe (List (VIns ℕ) × List ℕ × ℕ) → VFun ℕ → VFun ℕ
  scCode2 j wE ni na h (just (ci , (cr ∷ []) , fr)) dflt = scCode3 j wE ni na ci cr (svCA h (wE + 20) (just (wE + 21)) fr) dflt
  {-# CATCHALL #-}
  scCode2 j wE ni na h m dflt = dflt

  scCode : ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → SV → SV → VFun ℕ → VFun ℕ
  scCode j wE (just (ni , (na ∷ []) , fr)) e h dflt = scCode2 j wE ni na h (svCA e (wE + 20) (just (wE + 21)) fr) dflt
  {-# CATCHALL #-}
  scCode j wE m e h dflt = dflt

  rfCode2 : ℕ → ℕ → ℕ → List (VIns ℕ) → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → VFun ℕ → VFun ℕ
  rfCode2 j wE wC ni na (just (ci , (cr ∷ []) , fr)) dflt = rfFun j wE wC ((wE + 20) ∷ []) ni na ci cr fr
  {-# CATCHALL #-}
  rfCode2 j wE wC ni na m dflt = dflt

  rfCode : ℕ → ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → SV → VFun ℕ → VFun ℕ
  rfCode j wE wC (just (ni , (na ∷ []) , fr)) c dflt = rfCode2 j wE wC ni na (svCA c (wE + 20) (just (wE + 21)) fr) dflt
  {-# CATCHALL #-}
  rfCode j wE wC m c dflt = dflt

  -- ★ (prototype) the right fold over k-word heads: the head's words `v2 …` named `wE + 22 …`, the tail `wE + 21`
  envW : ℕ → ℕ → Maybe ℕ
  envW wE zero          = nothing
  envW wE (suc zero)    = just (wE + 21)
  envW wE (suc (suc i)) = just (wE + 22 + i)

  rfCodeW2 : ℕ → ℕ → ℕ → ℕ → List (VIns ℕ) → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → VFun ℕ → VFun ℕ
  rfCodeW2 j wE wC k ni na (just (ci , (cr ∷ []) , fr)) dflt =
    rfFun j wE wC (Data.List.map (λ i → wE + 22 + i) (Data.List.upTo k)) ni na ci cr fr
  {-# CATCHALL #-}
  rfCodeW2 j wE wC k ni na m dflt = dflt

  rfCodeW : ℕ → ℕ → ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → SV → VFun ℕ → VFun ℕ
  rfCodeW j wE wC k (just (ni , (na ∷ []) , fr)) c dflt = rfCodeW2 j wE wC k ni na (svCE c (envW wE) fr) dflt
  {-# CATCHALL #-}
  rfCodeW j wE wC k m c dflt = dflt

  storeCode : ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → VFun ℕ → VFun ℕ
  storeCode j wE (just (is , (r ∷ []) , fr)) dflt = storeMapFun j wE is r fr
  {-# CATCHALL #-}
  storeCode j wE m dflt = dflt

  -- ★ plan 0.159 T3b S6b (D768; design §5, bench/cata/hand/monoid-target.md §2a): a BORROWED (lent) fold's
  -- arms. Nothing is freed: the list stays the lender's. The function's parameters are the lent value's words
  -- (`Image.Machine.kbfold`: the list, then the environment's words, unread), named `wE` and `0 … wE - 1`, so
  -- every other name is the owned arm's. (The owned arm's operand order and nil's constant are `where`-local
  -- to `monoidFoldFun`, which its proofs unfold: they are repeated here, not shared.)
  lentArgs : Bool → ℕ → ℕ → Nm
  lentArgs hFirst h a = if hFirst then h ∷ a ∷ [] else a ∷ h ∷ []

  lentNilEnd : Sig → Bool → ℤ → ℕ → ℕ → ℕ → VCode ℕ
  lentNilEnd s hFirst (+_ zero) a k r = ret (a ∷ [])
  {-# CATCHALL #-}
  lentNilEnd s hFirst c a k r = vlit {b = int} k c ⨾ vop s (lentArgs hFirst k a) (r ∷ []) ⨾ ret (r ∷ [])

  -- the op form, READ-ONLY: the forward loop with no first cell kept and no free. Blocks: 0 the head
  -- (accumulator, cell), 1 the cons (the operand taken in, the next node tested), 2 the nil.
  module LentOpCode (wE : ℕ) (c : ℤ) (g : Gen) (s : Sig) (hFirst : Bool) where
    x z a₀ cl₀ a₁ cl₁ h₁ n₁ r₁ a₂ k₂ r₂ : ℕ
    x = wE ; z = wE + 1
    a₀ = wE + 2 ; cl₀ = wE + 3
    a₁ = wE + 4 ; cl₁ = wE + 5 ; h₁ = genNm wE g ; n₁ = wE + 8 ; r₁ = wE + 9
    a₂ = wE + 13 ; k₂ = wE + 14 ; r₂ = wE + 15

    headL consL nilL : ℕ
    headL = 0 ; consL = 1 ; nilL = 2

    entryC headC consC nilC : VCode ℕ
    entryC = vlit {b = int} z (+_ zero) ⨾ genEntry wE g (jmp headL (z ∷ x ∷ []))
    headC  = brt cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ [])
    consC  = genRound wE g (vop s (lentArgs hFirst h₁ a₁) (r₁ ∷ []) ⨾ vld n₁ cl₁ cellLink
             ⨾ brt n₁ nilL (r₁ ∷ []) consL (r₁ ∷ n₁ ∷ []))
    nilC   = lentNilEnd s hFirst c a₂ k₂ r₂

    blocks : List (VBlock ℕ)
    blocks = vblock (a₀ ∷ cl₀ ∷ []) headC ∷ vblock (a₁ ∷ cl₁ ∷ []) consC ∷ vblock (a₂ ∷ []) nilC ∷ []

  -- the case form, OUT AT THE ZERO: a branch on each cell's head tag, the zero's side the answer `z`, the
  -- other's the next node; at nil the nil's tag. Blocks: 0 the head, 1 the cons (the tag tested), 2 the next
  -- node, 3 the nil, 4 the zero (each loop's exit laid out next, as the hand's `jnz 1b`).
  module LentCaseCode (wE : ℕ) (c z : Bool) where
    x cl₀ cl₁ h₁ cl₂ n₂ r₃ cl₄ r₄ : ℕ
    x = wE ; cl₀ = wE + 1
    cl₁ = wE + 2 ; h₁ = wE + 3
    cl₂ = wE + 4 ; n₂ = wE + 5
    r₃ = wE + 6
    cl₄ = wE + 7 ; r₄ = wE + 8

    headL consL nextL nilL zeroL : ℕ
    headL = 0 ; consL = 1 ; nextL = 2 ; nilL = 3 ; zeroL = 4

    -- where the cons block's branch goes at the tag 0, and at the other
    l₀Of l₁Of : Bool → ℕ
    l₀Of z′ = if z′ then nextL else zeroL
    l₁Of z′ = if z′ then zeroL else nextL

    entryC headC consC nextC nilC zeroC : VCode ℕ
    entryC = jmp headL (x ∷ [])
    headC  = brt cl₀ nilL [] consL (cl₀ ∷ [])
    consC  = vld h₁ cl₁ consHead ⨾ brt h₁ (l₀Of z) (cl₁ ∷ []) (l₁Of z) (cl₁ ∷ [])
    nextC  = vld n₂ cl₂ cellLink ⨾ brt n₂ nilL [] consL (n₂ ∷ [])
    nilC   = vtag r₃ (tagN c) ⨾ ret (r₃ ∷ [])
    zeroC  = vtag r₄ (tagN z) ⨾ ret (r₄ ∷ [])

    blocks : List (VBlock ℕ)
    blocks = vblock (cl₀ ∷ []) headC ∷ vblock (cl₁ ∷ []) consC ∷ vblock (cl₂ ∷ []) nextC
           ∷ vblock [] nilC ∷ vblock (cl₄ ∷ []) zeroC ∷ []

  lentFoldFun : ℕ → ℕ → MonoidFold → VFun ℕ
  lentFoldFun j wE (mfold c g s hFirst) =
    mkFun (e-fn (nameOf j)) (wE ∷ Data.List.upTo wE) (LentOpCode.entryC wE c g s hFirst , st (wE + 18) (LentOpCode.blocks wE c g s hFirst))
  lentFoldFun j wE (mcase c z) =
    mkFun (e-fn (nameOf j)) (wE ∷ Data.List.upTo wE) (LentCaseCode.entryC wE c z , st (wE + 9) (LentCaseCode.blocks wE c z))

  -- ★ plan 0.159 C10 (bench/cata/hand/list-general.s, borrowed; PROTOTYPE): a lent list's RIGHT FOLD into a word: as
  -- `rfFun`, the links reversed and the list walked from its last cell, but each link pointed forward again as its
  -- cell is left (to the cell walked before, `q`). The list is the lender's again, unchanged, when the fold returns;
  -- between, only this loop runs (its step is pure: no call, no allocation, no external SigOp).
  lentBackFun : ℕ → ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → ℕ → VFun ℕ
  lentBackFun j wE ni na ci cr fr =
    let x = wE ; z = wE + 1
        c₁ = wE + 4 ; p₁ = wE + 5 ; n₁ = wE + 6
        p₂ = wE + 7 ; q₂ = wE + 15
        c₃ = wE + 8 ; q₃ = wE + 9 ; n₃ = wE + 10
        r₄ = wE + 11
        h = wE + 20 ; a = wE + 21
        revcL = 0 ; up0L = 1 ; upL = 2 ; doneL = 3
        revc = vblock (c₁ ∷ p₁ ∷ []) (vld n₁ c₁ cellLink ⨾ vst c₁ cellLink p₁ ⨾ vmov p₁ c₁ ⨾ vmov c₁ n₁
                 ⨾ brt c₁ up0L (p₁ ∷ []) revcL (c₁ ∷ p₁ ∷ []))
        up0  = vblock (p₂ ∷ []) (seqI ni (vlit {b = int} q₂ (+_ zero) ⨾ brt p₂ doneL (na ∷ []) upL (p₂ ∷ na ∷ q₂ ∷ [])))
        up   = vblock (c₃ ∷ a ∷ q₃ ∷ []) (vld h c₃ consHead ⨾ seqI ci (vld n₃ c₃ cellLink ⨾ vst c₃ cellLink q₃
                 ⨾ vmov a cr ⨾ vmov q₃ c₃ ⨾ vmov c₃ n₃ ⨾ brt c₃ doneL (a ∷ []) upL (c₃ ∷ a ∷ q₃ ∷ [])))
        done = vblock (r₄ ∷ []) (ret (r₄ ∷ []))
    in mkFun (e-fn (nameOf j)) (wE ∷ Data.List.upTo wE)
             (vlit {b = int} z (+_ zero) ⨾ brt x up0L (z ∷ []) revcL (x ∷ z ∷ []) , st fr (revc ∷ up0 ∷ up ∷ done ∷ []))

  lentBack2 : ℕ → ℕ → List (VIns ℕ) → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → VFun ℕ → VFun ℕ
  lentBack2 j wE ni na (just (ci , (cr ∷ []) , fr)) dflt = lentBackFun j wE ni na ci cr fr
  {-# CATCHALL #-}
  lentBack2 j wE ni na m dflt = dflt

  lentBackCode : ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ × ℕ) → SV → VFun ℕ → VFun ℕ
  lentBackCode j wE (just (ni , (na ∷ []) , fr)) c dflt = lentBack2 j wE ni na (svCA c (wE + 20) (just (wE + 21)) fr) dflt
  {-# CATCHALL #-}
  lentBackCode j wE m c dflt = dflt

  lentStoreOr : ℕ → ℕ → StoreMap → VFun ℕ → VFun ℕ
  lentStoreOr j wE (srfold n c) dflt = lentBackCode j wE (svC n (wE + 20) (wE + 30)) c dflt
  {-# CATCHALL #-}
  lentStoreOr j wE m dflt = dflt

  -- ★ plan 0.159 T3b S2 (D768): a fold block's function, by its key's verdict (`verdictOf`): the arm
  -- where it is `forward-monoid`, else the image's code (D695: top level, so a proof names it)
  armOr : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ F A) A) → CIn (blockᴵ (kfold {at = pa} ds F alg))
        → Maybe Verdict → VFun ℕ
  armOr ds j F {E} alg ev (just (forward-monoid r)) = monoidFoldFun j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r
  armOr ds j F {pa = pa} alg ev (just (general _))  = lowBlock j (kfold {at = pa} ds F alg) ev
  armOr ds j F {E} {pa = pa} alg ev (just (store-map (smap h))) =
    storeCode j (wsz E) (svC h (wsz E + 3) (wsz E + 10)) (lowBlock j (kfold {at = pa} ds F alg) ev)
  armOr ds j F {E} {pa = pa} alg ev (just (store-map (srscan n e h))) =
    scCode j (wsz E) (svC n (wsz E + 20) (wsz E + 30)) e h (lowBlock j (kfold {at = pa} ds F alg) ev)
  armOr ds j F {E} {pa = pa} alg ev (just (store-map (srfoldW k n c))) =
    rfCodeW j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) k (svC n (wsz E + 20) (wsz E + 40)) c (lowBlock j (kfold {at = pa} ds F alg) ev)
  armOr ds j F {E} {pa = pa} alg ev (just (store-map (srfold n c))) =
    rfCode j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) (svC n (wsz E + 20) (wsz E + 30)) c (lowBlock j (kfold {at = pa} ds F alg) ev)
  armOr ds j F {E} {pa = pa} alg ev (just (store-map (sexpand hs))) =
    expCode j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) (svAll hs (wsz E + 3) (wsz E + 10)) (lowBlock j (kfold {at = pa} ds F alg) ev)
  armOr ds j F {E} {pa = pa} alg ev (just (store-map (sfilter c k h))) =
    filtCode j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) k (svC c (wsz E + 30) (wsz E + 40)) h (lowBlock j (kfold {at = pa} ds F alg) ev)
  armOr ds j F {pa = pa} alg ev nothing             = lowBlock j (kfold {at = pa} ds F alg) ev

  -- the same, by what `CoreOpt.Recognise.Monoid.monoidFold?` read (the verdict it gives, `Recognise.Verdict.foldVerdict`):
  -- the arm proofs case on `monoidFold?`, and `blockFun` of a fold unfolds to this at `monoidFold? F alg`
  monoidFoldOr : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ F A) A) → CIn (blockᴵ (kfold {at = pa} ds F alg))
            → Maybe MonoidFold → VFun ℕ
  monoidFoldOr ds j F alg ev m = armOr ds j F alg ev (just (monoidVerdict m (monoidWhy ds F alg)))

  -- ★ T3b S6b (D768): a lent fold block's function, by its key's verdict: the lent arm, else the image's code
  lentArmOr : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.true)
              (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → CIn (blockᴵ (kbfold {at = pa} ds F p alg))
            → Maybe Verdict → VFun ℕ
  lentArmOr ds j F {E} p alg ev (just (forward-monoid r)) = lentFoldFun j (wsz E) r
  lentArmOr ds j F {pa = pa} p alg ev (just (general _))  = lowBlock j (kbfold {at = pa} ds F p alg) ev
  lentArmOr ds j F {E} {pa = pa} p alg ev (just (store-map m)) = lentStoreOr j (wsz E) m (lowBlock j (kbfold {at = pa} ds F p alg) ev)
  lentArmOr ds j F {pa = pa} p alg ev nothing             = lowBlock j (kbfold {at = pa} ds F p alg) ev

  -- the same, by what `Recognise.Verdict.lentRead` read: the proofs case on `lentRead`, and `blockFun` of a lent
  -- fold unfolds to this at `lentRead ds F alg`
  lentFoldOr : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.true)
               (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → CIn (blockᴵ (kbfold {at = pa} ds F p alg))
             → Maybe MonoidFold → VFun ℕ
  lentFoldOr ds j F p alg ev m = lentArmOr ds j F p alg ev (just (monoidVerdict m lent-no-arm))

  -- ★ plan 0.159 SHAPE 1 (bench/cata/hand/tree-common.s, `freeT` at CHAIN): A TREE FREED, for any null-ended node of
  -- two or more recursive fields beside words alone. Each node is met once: its waiting children (every recursive
  -- field but the first) pushed where they are not null, the node linked to the one met before it at its link's
  -- word, then on to the first child (loaded into the node's own name), or where it is null to the last one pushed.
  -- A null pushed first ends the walk: a waiting child never is. The nodes met are then one chain, the root its end,
  -- freed whole (`vfreec`, as a consumed list: D633)
  -- payload word `i`'s offset in a cell of `w` words (`cellOrd`: the last first)
  cellOff : ℕ → ℕ → ℕ
  cellOff w i = if suc i ≡ᵇ w then cellLink else suc i

  module TreeFreeCode (wC p : ℕ) (qs : List ℕ) where
    -- (one set of variables for every block, each jump passing the target's own parameters: no edge moves anything.
    -- While anything is pushed two names live at most, the node and the one met before it: in registers on every
    -- target (x86-32 has two), so no slot is reached for past the words pushed. The root waits under the null)
    c l r : ℕ
    c = 0 ; l = 1 ; r = 2

    cl : Nm
    cl = c ∷ l ∷ []

    startL nodeL popL endL nullL′ : ℕ
    startL = 0 ; nodeL = 1 ; popL = 2 ; endL = 3 ; nullL′ = 4

    waits : List ℕ → VCode ℕ → VCode ℕ
    waits []       k = k
    waits (q ∷ qs) k = vpushz c (cellOff wC q) ⨾ waits qs k

    entryC startC nodeC popC endC : VCode ℕ
    entryC = brt c nullL′ [] startL (c ∷ [])
    startC = vpush c ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp nodeL cl
    nodeC  = waits qs (vst c cellLink l ⨾ vmov l c ⨾ vld c c (cellOff wC p) ⨾ brt c popL (l ∷ []) nodeL cl)
    popC   = vpop c ⨾ brt c endL (l ∷ []) nodeL cl
    endC   = vpop r ⨾ vfreec l r wC ⨾ ret []

    blocks : List (VBlock ℕ)
    blocks = vblock (c ∷ []) startC ∷ vblock cl nodeC ∷ vblock (l ∷ []) popC ∷ vblock (l ∷ []) endC ∷ vblock [] (ret []) ∷ []

  -- ★ plan 0.159 C5 (bench/cata/hand/tree-common.s `sumT`, `sumB`, tree-height.s, at CHAIN): A TREE WALKED, its fold's
  -- answer gathered on the way down (`CoreOpt.Recognise.Tree`). C2's walk; owned, the nodes linked as they are met
  -- and freed whole at the end (`own`), borrowed, only read.
  Code : Set
  Code = List (VIns ℕ) × List ℕ × ℕ

  code1 : Maybe Code → (List (VIns ℕ) → ℕ → ℕ → Maybe (VFun ℕ)) → Maybe (VFun ℕ)
  code1 (just (is , (r ∷ []) , fr)) k = k is r fr
  {-# CATCHALL #-}
  code1 m                           k = nothing

  -- two accumulators' names
  env2 : ℕ → ℕ → ℕ → Maybe ℕ
  env2 a b zero          = just a
  env2 a b (suc zero)    = just b
  env2 a b (suc (suc n)) = nothing

  -- field `i`'s name, the words loaded from `w` on
  envF : ℕ → ℕ → Maybe ℕ
  envF w i = just (w + i)

  -- the fields an expression reads, each once
  readsF : SV → List ℕ → List ℕ
  readsF (sv-var i)    r = if any (i ≡ᵇ_) r then r else r ++ i ∷ []
  readsF (sv-pair a b) r = readsF b (readsF a r)
  readsF (sv-op s a)   r = readsF a r
  {-# CATCHALL #-}
  readsF v             r = r

  -- the walk's names, from `x + 1` on (`x` the node): the one met before, the root, a word, the answer, the depth; the
  -- fields' words from `flds` on
  module TreeNames (x : ℕ) where
    l r t acc d flds : ℕ
    l = suc x ; r = 2 + x ; t = 3 + x ; acc = 4 + x ; d = 5 + x ; flds = 6 + x

  -- the owned walk's parts: the root pushed first, a node linked, the chain freed
  rootK linkK freeK : Bool → ℕ → ℕ → VCode ℕ → VCode ℕ
  rootK true  x wC k = vpush x ⨾ vtag (TreeNames.l x) nullTag ⨾ k
  rootK false x wC k = k
  linkK true  x wC k = vst x cellLink (TreeNames.l x) ⨾ vmov (TreeNames.l x) x ⨾ k
  linkK false x wC k = k
  freeK true  x wC k = vpop (TreeNames.r x) ⨾ vfreec (TreeNames.l x) (TreeNames.r x) wC ⨾ k
  freeK false x wC k = k

  module TreeSumCode (own : Bool) (x wC p : ℕ) (qs : List ℕ) (add : SV) where
    open TreeNames x

    startL nodeL popL endL nullL′ : ℕ
    startL = 0 ; nodeL = 1 ; popL = 2 ; endL = 3 ; nullL′ = 4

    waits : List ℕ → VCode ℕ → VCode ℕ
    waits []       k = k
    waits (q ∷ qs) k = vpushz x (cellOff wC q) ⨾ waits qs k

    loads : List ℕ → VCode ℕ → VCode ℕ
    loads []       k = k
    loads (i ∷ is) k = vld (flds + i) x (cellOff wC i) ⨾ loads is k

    -- a node's terms taken in, then `k`
    terms : List SV → ℕ → (ℕ → VCode ℕ) → Maybe (VCode ℕ × ℕ)
    terms []       fr k = just (k fr , fr)
    terms (e ∷ es) fr k = term (svCE e (envF flds) fr)
      where
        sum : List (VIns ℕ) → Maybe Code → Maybe (VCode ℕ × ℕ)
        sum is (just (js , (r ∷ []) , fr)) = Data.Maybe.map (λ q → loads (readsF e []) (seqI is (seqI js (vmov acc r ⨾ proj₁ q))) , proj₂ q) (terms es fr k)
        {-# CATCHALL #-}
        sum is m = nothing
        term : Maybe Code → Maybe (VCode ℕ × ℕ)
        term (just (is , (v ∷ []) , fr)) = sum is (svCE add (env2 acc v) fr)
        {-# CATCHALL #-}
        term m = nothing

    entryC startC popC endC nextC : VCode ℕ
    entryC = vlit {b = int} acc (+_ zero) ⨾ brt x nullL′ [] startL []
    startC = rootK own x wC (vtag t nullTag ⨾ vpush t ⨾ jmp nodeL [])
    nextC  = waits qs (linkK own x wC (vld x x (cellOff wC p) ⨾ brt x popL [] nodeL []))
    popC   = vpop x ⨾ brt x endL [] nodeL []
    endC   = freeK own x wC (ret (acc ∷ []))

    -- the function, its parameters given
    fn : ℕ → Nm → ℕ → List SV → Maybe (VFun ℕ)
    fn j ps n es = Data.Maybe.map mk (terms es (flds + n) (λ _ → nextC))
      where
        mk : VCode ℕ × ℕ → VFun ℕ
        mk (nodeC , fr) =
          mkFun (e-fn (nameOf j)) ps (entryC , st fr (Data.List.map (vblock []) (startC ∷ nodeC ∷ popC ∷ endC ∷ ret (acc ∷ []) ∷ [])))

  module TreeHeightCode (own : Bool) (x wC p q : ℕ) (c : ℤ) where
    open TreeNames x

    startL nodeL pushL nextL leafL moreL popL takeL endL nullL′ : ℕ
    startL = 0 ; nodeL = 1 ; pushL = 2 ; nextL = 3 ; leafL = 4 ; moreL = 5 ; popL = 6 ; takeL = 7 ; endL = 8 ; nullL′ = 9

    -- the depth a level down: `is`, its answer `dr`; whether it is the greatest: `gs`, its tag `g`
    fn : ℕ → Nm → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → ℕ → Maybe (VFun ℕ)
    fn j ps is dr gs g fr = just (mkFun (e-fn (nameOf j)) ps
      (vlit {b = int} acc c ⨾ brt x nullL′ [] startL []
      , st fr (Data.List.map (vblock [])
          ( rootK own x wC (vlit {b = int} d c ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp nodeL [])
          ∷ seqI is (vmov d dr ⨾ vld t x (cellOff wC q) ⨾ brt t nextL [] pushL [])
          ∷ (vpush d ⨾ vpush t ⨾ jmp nextL [])
          ∷ linkK own x wC (vld x x (cellOff wC p) ⨾ brt x leafL [] nodeL [])
          ∷ seqI gs (brt g popL [] moreL [])
          ∷ (vmov acc d ⨾ jmp popL [])
          ∷ (vpop x ⨾ brt x endL [] takeL [])
          ∷ (vpop d ⨾ jmp nodeL [])
          ∷ freeK own x wC (ret (acc ∷ []))
          ∷ ret (acc ∷ []) ∷ []))))

  -- ★ plan 0.159 C4, C6: A TREE WRITTEN NODE BY NODE (`CoreOpt.Recognise.Tree`'s `tnode`), on the way down. `fs` says what each
  -- field of the written node holds: at a recursive field the child put there (`sv-var k`: the node's field `k`),
  -- elsewhere an expression of the node's words; `keep`, the test under which the node is kept (and whether at its
  -- inr), a cut node being nil with all below it. With no field changed and no test, the borrowed one is a tree's copy.
  fieldAt : List SV → ℕ → SV
  fieldAt []       i       = sv-unit
  fieldAt (v ∷ vs) zero    = v
  fieldAt (v ∷ vs) (suc i) = fieldAt vs i

  isField : ℕ → SV → Bool
  isField i (sv-var k) = i ≡ᵇ k
  {-# CATCHALL #-}
  isField i v          = false

  module TreeWrite (x wC p : ℕ) (qs : List ℕ) (fs : List SV) where
    -- the node; the one met before and the root, of a cut tree; a word; the answer, or the node's copy; the link (or
    -- the copy's hole) the node goes into; the fields' words
    open TreeNames x using (l; r; t; flds)
    m h : ℕ
    m = TreeNames.acc x ; h = TreeNames.d x

    off : ℕ → ℕ
    off = cellOff wC

    kid : ℕ → Bool
    kid i = any (i ≡ᵇ_) (p ∷ qs)

    -- the child put at recursive field `i`
    src : ℕ → ℕ
    src i = at (fieldAt fs i)
      where
        at : SV → ℕ
        at (sv-var k) = k
        {-# CATCHALL #-}
        at v          = i

    -- the fields among `have` already in their names
    missing : List ℕ → List ℕ → List ℕ
    missing have = Data.List.filterᵇ (λ i → Data.Bool.not (any (i ≡ᵇ_) have))

    loads : List ℕ → List (VIns ℕ)
    loads = Data.List.map (λ i → vld (flds + i) x (off i))

    -- the fields that are words, each with its number
    words : List (ℕ × SV)
    words = Data.List.map (λ i → i , fieldAt fs i) (Data.List.filterᵇ (λ i → Data.Bool.not (kid i)) (Data.List.upTo (Data.List.length fs)))

    Gen′ : Set
    Gen′ = Maybe (List (VIns ℕ) × ℕ)

    -- an expression's answer written at field `i` of cell `c`, then the rest
    put : ℕ → ℕ → Maybe Code → (ℕ → Gen′) → Gen′
    put c i (just (is , (v ∷ []) , fr)) k = Data.Maybe.map (λ q → is ++ vst c (off i) v ∷ proj₁ q , proj₂ q) (k fr)
    {-# CATCHALL #-}
    put c i m k = nothing

    -- in place: every word read before any is written
    inPlace : List ℕ → ℕ → Gen′
    inPlace have fr = Data.Maybe.map (λ q → loads (missing have (reads changed)) ++ loads moved ++ proj₁ q , proj₂ q) (go changed fr)
      where
        changed : List (ℕ × SV)
        changed = Data.List.filterᵇ (λ w → Data.Bool.not (isField (proj₁ w) (proj₂ w))) words
        moved : List ℕ
        moved = Data.List.map src (Data.List.filterᵇ (λ i → Data.Bool.not (src i ≡ᵇ i)) (p ∷ qs))
        reads : List (ℕ × SV) → List ℕ
        reads = Data.List.foldl (λ rs w → readsF (proj₂ w) rs) []
        go : List (ℕ × SV) → ℕ → Gen′
        go []             fr = just (Data.List.map (λ i → vst x (off i) (flds + src i)) (Data.List.filterᵇ (λ i → Data.Bool.not (src i ≡ᵇ i)) (p ∷ qs)) , fr)
        go ((i , e) ∷ ws) fr = put x i (svCE e (envF flds) fr) (go ws)

    -- into the copy `m`: each word as it is come to
    intoCopy : List ℕ → List (ℕ × SV) → ℕ → Gen′
    intoCopy have []             fr = just ([] , fr)
    intoCopy have ((i , e) ∷ ws) fr =
      Data.Maybe.map (λ q → loads (missing have (readsF e [])) ++ proj₁ q , proj₂ q)
                     (put m i (svCE e (envF flds) fr) (intoCopy (have ++ readsF e []) ws))

    -- WAITING children `qs`: each block ends at the next's push or past it, at `nextL` after the last; their labels
    -- from `w₀` on, two each
    module Waits (w₀ nextL : ℕ) (wait : ℕ → VCode ℕ → VCode ℕ) (push : ℕ → VCode ℕ → VCode ℕ) where
      pushL : ℕ → ℕ
      pushL zero    = w₀
      pushL (suc i) = suc (suc (pushL i))

      waits : ℕ → List ℕ → VCode ℕ
      waits i []       = jmp nextL []
      waits i (q ∷ qs) = wait q (brt t (suc (pushL i)) [] (pushL i) [])

      blocks : ℕ → List ℕ → List (VBlock ℕ)
      blocks i []       = []
      blocks i (q ∷ qs) = vblock [] (push q (jmp (suc (pushL i)) [])) ∷ vblock [] (waits (suc i) qs) ∷ blocks (suc i) qs

    -- the address of the word of cell `c` for field `q`, pushed
    pushAddr : ℕ → ℕ → VCode ℕ → VCode ℕ
    pushAddr c q k = at (off q)
      where
        at : ℕ → VCode ℕ
        at zero    = vpush c ⨾ k
        at (suc o) = vaddr t c (suc o) ⨾ vpush t ⨾ k

    -- a test `g`'s two ways, kept or cut
    way : Bool → ℕ → ℕ → ℕ → VCode ℕ
    way true  g keepL cutL = brt g cutL [] keepL []
    way false g keepL cutL = brt g keepL [] cutL []

    bs : List (VCode ℕ) → List (VBlock ℕ)
    bs = Data.List.map (vblock [])

    fun : ℕ → Nm → VCode ℕ → ℕ → List (VBlock ℕ) → VFun ℕ
    fun j ps e fr blocks = mkFun (e-fn (nameOf j)) ps (e , st fr blocks)

    -- ★ OWNED, every node kept (bench/cata/hand/tree-map.s, tree-mirror.s, at CHAIN): the waiting children pushed
    mapOwned : ℕ → Nm → Maybe (VFun ℕ)
    mapOwned j ps = Data.Maybe.map mk (inPlace [] (flds + wC))
      where
        startL nodeL nextL popL endL nullL′ : ℕ
        startL = 0 ; nodeL = 1 ; nextL = 2 ; popL = 3 ; endL = 4 ; nullL′ = 5
        wait : ℕ → VCode ℕ → VCode ℕ
        wait q k = if src q ≡ᵇ q then vld t x (off q) ⨾ k else vmov t (flds + src q) ⨾ k
        open module W = Waits 6 nextL wait (λ q k → vpush t ⨾ k)
        first : VCode ℕ → VCode ℕ
        first k = if src p ≡ᵇ p then vld x x (off p) ⨾ k else vmov x (flds + src p) ⨾ k
        mk : List (VIns ℕ) × ℕ → VFun ℕ
        mk (is , fr) = fun j ps (brt x nullL′ [] startL []) fr
          (bs ( (vmov m x ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp nodeL [])
              ∷ seqI is (W.waits 0 qs)
              ∷ first (brt x popL [] nodeL [])
              ∷ (vpop x ⨾ brt x endL [] nodeL [])
              ∷ ret (m ∷ [])
              ∷ ret (x ∷ []) ∷ []) ++ W.blocks 0 qs)

    -- ★ OWNED, under a test (tree-prune.s at CHAIN): a waiting child is pushed as its link's address, so that a cut one
    -- is nulled there. A cut tree is freed by C2's walk in line, over a null of its own. The root has no link: it is
    -- tested before the loop.
    pruneOwned : ℕ → Nm → SV → Bool → Maybe (VFun ℕ)
    pruneOwned j ps c inr =
      code1 (svCE c (envF flds) (flds + wC)) λ rs rg fr →
      code1 (svCE c (envF flds) fr) λ ts g fr′ →
      Data.Maybe.map (mk rs rg ts g) (inPlace (readsF c []) fr′)
      where
        startL rcutL testL nodeL nextL popL takeL cutL freeL fnodeL fpopL fendL endL nullL′ : ℕ
        startL = 0 ; rcutL = 1 ; testL = 2 ; nodeL = 3 ; nextL = 4 ; popL = 5 ; takeL = 6 ; cutL = 7
        freeL = 8 ; fnodeL = 9 ; fpopL = 10 ; fendL = 11 ; endL = 12 ; nullL′ = 13
        wait : ℕ → VCode ℕ → VCode ℕ
        wait q k = if src q ≡ᵇ q then vld t x (off q) ⨾ k else vmov t (flds + src q) ⨾ k
        open module W = Waits 14 nextL wait (pushAddr x)
        first : VCode ℕ → VCode ℕ
        first k = vaddr h x (off p) ⨾ (if src p ≡ᵇ p then vld x x (off p) ⨾ k else vmov x (flds + src p) ⨾ k)
        fwaits : List ℕ → VCode ℕ → VCode ℕ
        fwaits []       k = k
        fwaits (q ∷ qs) k = vpushz x (off q) ⨾ fwaits qs k
        -- (the root's test `rs`, the loop's again under names of its own: an op takes a literal in line where the
        -- literal's name is used once)
        mk : List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) × ℕ → VFun ℕ
        mk rs rg ts g (is , fr) = fun j ps (brt x nullL′ [] startL []) fr
          (bs ( (vmov m x ⨾ vtag t nullTag ⨾ vpush t ⨾ seqI (tests rs) (way inr rg nodeL rcutL))
              ∷ (vtag m nullTag ⨾ jmp freeL [])
              ∷ seqI (tests ts) (way inr g nodeL cutL)
              ∷ seqI is (W.waits 0 qs)
              ∷ first (brt x popL [] testL [])
              ∷ (vpop h ⨾ brt h endL [] takeL [])
              ∷ (vld x h 0 ⨾ jmp testL [])
              ∷ (vtag t nullTag ⨾ vst h 0 t ⨾ jmp freeL [])
              ∷ (vmov r x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp fnodeL [])
              ∷ fwaits qs (vst x cellLink l ⨾ vmov l x ⨾ vld x x (off p) ⨾ brt x fpopL [] fnodeL [])
              ∷ (vpop x ⨾ brt x fendL [] fnodeL [])
              ∷ (vfreec l r wC ⨾ jmp popL [])
              ∷ ret (m ∷ [])
              ∷ ret (x ∷ []) ∷ []) ++ W.blocks 0 qs)
          where
            tests : List (VIns ℕ) → List (VIns ℕ)
            tests ts = loads (readsF c []) ++ ts

    -- ★ BORROWED (tree-common.s `copyT` at COPYLOOP; tree-map.s, tree-mirror.s, tree-prune.s at CHAIN): a node's copy is
    -- written into the hole `h` its parent left. A child that waits does so in the copy's own word for it, whose address
    -- is pushed where the child is not null. Then on to the first child, its hole the copy's word for it, or where it is
    -- null to the last hole pushed, whose word is the child. The root's copy waits under the null that ends the walk.
    -- A test comes before a node's copy; a cut node's hole is nulled.
    copied : ℕ → Nm → Maybe (SV × Bool) → Maybe (VFun ℕ)
    copied j ps keep = by keep
      where
        startL nodeL bodyL nextL popL takeL endL nullL′ w₀ : ℕ
        startL = 0 ; nodeL = 1 ; bodyL = 2 ; nextL = 3 ; popL = 4 ; takeL = 5 ; endL = 6 ; nullL′ = 7 ; w₀ = 8
        wait : ℕ → VCode ℕ → VCode ℕ
        wait q k = vld t x (off (src q)) ⨾ vst m (off q) t ⨾ k
        open module W = Waits w₀ nextL wait (pushAddr m)
        rtestL testL cutL rcutL : ℕ
        rtestL = W.pushL (Data.List.length qs) ; testL = suc rtestL ; cutL = 2 + rtestL ; rcutL = 3 + rtestL
        mk : ℕ → ℕ → List (VBlock ℕ) → List (VIns ℕ) × ℕ → VFun ℕ
        mk rootL headL more (is , fr) = fun j ps (brt x nullL′ [] rootL []) fr
          (bs ( (valloc m wC ⨾ vpush m ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp bodyL [])
              ∷ (valloc m wC ⨾ vst h 0 m ⨾ jmp bodyL [])
              ∷ seqI is (W.waits 0 qs)
              ∷ (vaddr h m (off p) ⨾ vld x x (off (src p)) ⨾ brt x popL [] headL [])
              ∷ (vst h 0 x ⨾ vpop h ⨾ brt h endL [] takeL [])
              ∷ (vld x h 0 ⨾ jmp headL [])
              ∷ (vpop m ⨾ ret (m ∷ []))
              ∷ ret (x ∷ []) ∷ []) ++ W.blocks 0 qs ++ more)
        tested : SV → Bool → Maybe (VFun ℕ)
        tested c inr =
          code1 (svCE c (envF flds) (flds + wC)) λ rs rg fr →
          code1 (svCE c (envF flds) fr) λ ts g fr′ →
          Data.Maybe.map (mk rtestL testL (more rs rg ts g)) (intoCopy (readsF c []) words fr′)
          where
            more : List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → List (VBlock ℕ)
            more rs rg ts g =
              bs ( seqI (loads (readsF c []) ++ rs) (way inr rg startL rcutL)
                 ∷ seqI (loads (readsF c []) ++ ts) (way inr g nodeL cutL)
                 ∷ (vtag x nullTag ⨾ jmp popL [])
                 ∷ (vtag x nullTag ⨾ ret (x ∷ [])) ∷ [])
        by : Maybe (SV × Bool) → Maybe (VFun ℕ)
        by nothing          = Data.Maybe.map (mk startL nodeL []) (intoCopy [] words (flds + wC))
        by (just (c , inr)) = tested c inr

    written : Bool → ℕ → Nm → Maybe (SV × Bool) → Maybe (VFun ℕ)
    written true  j ps nothing          = mapOwned j ps
    written true  j ps (just (c , inr)) = pruneOwned j ps c inr
    written false j ps keep             = copied j ps keep

  treeCopy? : ℕ → LF → Maybe (ℕ × List ℕ) → Maybe (VFun ℕ)
  treeCopy? j F (just (p , qs)) =
    let wC = cellW (muLay F) (wsz (LF∙ F (μt F)))
    in TreeWrite.written 0 wC p qs (Data.List.map sv-var (Data.List.upTo wC)) Data.Bool.false j (0 ∷ []) nothing
  treeCopy? j F nothing         = nothing

  treeWalk : Bool → ℕ → ℕ → Nm → ℕ → Maybe (ℕ × List ℕ) → Maybe TreeFold → Maybe (VFun ℕ)
  treeWalk own j x ps wC (just (p , qs)) (just (tsum add es)) = TreeSumCode.fn own x wC p qs add j ps wC es
  treeWalk own j x ps wC (just (p , (q ∷ []))) (just (thgt c down up)) =
    code1 (svCE down (env2 (TreeNames.d x) (TreeNames.acc x)) (TreeNames.flds x)) λ is dr fr →
    code1 (svCE up (env2 (TreeNames.acc x) (TreeNames.d x)) fr) λ gs g fr′ →
    TreeHeightCode.fn own x wC p q c j ps is dr gs g fr′
  treeWalk own j x ps wC (just (p , qs)) (just (tnode keep fs)) = TreeWrite.written x wC p qs fs own j ps keep
  {-# CATCHALL #-}
  treeWalk own j x ps wC k m = nothing

  -- (every field one word: the recogniser's field `i` is then the cell's payload word `i`)
  wordsEach : LF → Maybe TreeFold → Maybe TreeFold
  wordsEach (Kone ⊕f G) m = if proj₂ (layIn G 0) ≡ᵇ cellW (muLay (Kone ⊕f G)) (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) then m else nothing
  {-# CATCHALL #-}
  wordsEach F m = nothing

  treeFoldLoop : Bool → ℕ → ℕ → Nm → LF → Maybe TreeFold → Maybe (VFun ℕ)
  treeFoldLoop own j x ps F m = treeWalk own j x ps (cellW (muLay F) (wsz (LF∙ F (μt F)))) (treeOf F) (wordsEach F m)

  -- ★ plan 0.159 C8 (bench/cata/hand/list-mapw.s, list-expand.s, list-filter.s): A LIST WRITTEN ELEMENT BY ELEMENT
  -- (`CoreOpt.Recognise.ListWrite`), in one forward pass. `x` the element, `wI` its cell's words, `wO` a written cell's.
  -- Owned and of one size, an element's first cell is its own (`inpl`); owned and of two, the elements are freed whole
  -- at the end, their links untouched (`chain`); borrowed, only read. The cell written last is `m`, and the next is
  -- linked from it. The first is the answer: under a test it is looked for by a loop of its own, so that the loop after
  -- it asks nothing twice.
  module ListWriteCode (own : Bool) (x wI wO : ℕ) where
    r m t x₀ z flds : ℕ
    r = suc x ; m = 2 + x ; t = 3 + x ; x₀ = 4 + x ; z = 5 + x ; flds = 6 + x

    inpl chain : Bool
    inpl  = if own then wI ≡ᵇ wO else false
    chain = if own then Data.Bool.not (wI ≡ᵇ wO) else false

    startL test1L drop1L firstL bodyL test2L linkL drop2L endL nilL nullL′ : ℕ
    startL = 0 ; test1L = 1 ; drop1L = 2 ; firstL = 3 ; bodyL = 4 ; test2L = 5 ; linkL = 6 ; drop2L = 7
    endL = 8 ; nilL = 9 ; nullL′ = 10

    loads : List ℕ → List ℕ → List (VIns ℕ)
    loads have is = Data.List.map (λ i → vld (flds + i) x (suc i)) (Data.List.filterᵇ (λ i → Data.Bool.not (any (i ≡ᵇ_) have)) is)

    Put : Set
    Put = Maybe (List (VIns ℕ) × List ℕ × ℕ)

    -- cell `c`'s words from field `i` on, each as it is come to (`have`: the element's words loaded; `kp`: those that
    -- are the element's own where they stand are left)
    putF : Bool → ℕ → List ℕ → ℕ → List SV → ℕ → Put
    putF kp c have i []       fr = just ([] , have , fr)
    putF kp c have i (e ∷ es) fr = if (if kp then isField i e else false) then putF kp c have (suc i) es fr else oneW (svCE e (envF flds) fr)
      where
        oneW : Maybe Code → Put
        oneW (just (is , (v ∷ []) , fr′)) =
          Data.Maybe.map (λ q → loads have (readsF e []) ++ is ++ vst c (suc i) v ∷ proj₁ q , proj₂ q)
                         (putF kp c (have ++ readsF e []) (suc i) es fr′)
        {-# CATCHALL #-}
        oneW k = nothing

    -- the element's other cells, each linked from the one before (`prev`), then `k` of the last
    more : List ℕ → ℕ → List (List SV) → ℕ → (ℕ → List (VIns ℕ)) → Maybe (List (VIns ℕ) × ℕ)
    more have prev []         fr k = just (k prev , fr)
    more have prev (fs ∷ css) fr k = putF false fr have 0 fs (suc fr) Data.Maybe.>>= λ q →
      Data.Maybe.map (λ p → valloc fr wO ∷ vst prev cellLink fr ∷ proj₁ q ++ proj₁ p , proj₂ p)
                     (more (proj₁ (proj₂ q)) fr css (proj₂ (proj₂ q)) k)

    -- the element's words that its cells read (its own cell's unchanged ones not)
    readsC : Bool → ℕ → List SV → List ℕ → List ℕ
    readsC kp i []       rs = rs
    readsC kp i (e ∷ es) rs = readsC kp (suc i) es (if (if kp then isField i e else false) then rs else readsF e rs)

    readsAll : List (List SV) → List ℕ
    readsAll []         = []
    readsAll (fs ∷ css) = Data.List.foldl (λ rs gs → readsC false 0 gs rs) (readsC true 0 fs []) css

    -- an element written, then on to the next; `have` its words the test loaded, `lk` whether `m` is wanted after
    body : Bool → List ℕ → List (List SV) → ℕ → Maybe (List (VIns ℕ) × ℕ)
    body lk have []         fr = nothing
    body lk have (fs ∷ css) fr = if inpl then own′ css else fresh
      where
        all′ : List ℕ
        all′ = have ++ readsAll (fs ∷ css)
        last′ : ℕ → List (VIns ℕ)
        last′ l = if lk then vmov m l ∷ [] else []
        own′ : List (List SV) → Maybe (List (VIns ℕ) × ℕ)
        own′ []  = Data.Maybe.map (λ q → loads have (readsAll (fs ∷ [])) ++ proj₁ q ++ last′ x ++ vld x x cellLink ∷ [] , proj₂ (proj₂ q))
                                  (putF true x all′ 0 fs fr)
        own′ (ds ∷ dss) = putF true x all′ 0 fs fr Data.Maybe.>>= λ q →
                   Data.Maybe.map (λ p → loads have (readsAll (fs ∷ ds ∷ dss)) ++ proj₁ q ++ vld t x cellLink ∷ proj₁ p ++ vmov x t ∷ [] , proj₂ p)
                                  (more all′ x (ds ∷ dss) (proj₂ (proj₂ q)) (λ l → if lk then last′ l else (vst l cellLink t ∷ [])))
        fresh : Maybe (List (VIns ℕ) × ℕ)
        fresh = putF false m have 0 fs fr Data.Maybe.>>= λ q →
                Data.Maybe.map (λ p → proj₁ q ++ proj₁ p ++ vld x x cellLink ∷ [] , proj₂ p)
                               (more (proj₁ (proj₂ q)) m css (proj₂ (proj₂ q)) (λ l → if l ≡ᵇ m then [] else vmov m l ∷ []))

    when : Bool → List (VIns ℕ) → VCode ℕ → VCode ℕ
    when true  is k = seqI is k
    when false is k = k

    -- the cell of an element that is the first, and of a later one, linked
    firstC linkC dropC : VCode ℕ → VCode ℕ
    firstC k = if inpl then vmov r x ⨾ k else valloc m wO ⨾ vmov r m ⨾ k
    linkC  k = if inpl then vst m cellLink x ⨾ k else valloc t wO ⨾ vst m cellLink t ⨾ vmov m t ⨾ k
    dropC  k = if inpl then vld t x cellLink ⨾ vfree x wI ⨾ vmov x t ⨾ k else vld x x cellLink ⨾ k

    freeC : VCode ℕ → VCode ℕ
    freeC = when chain (vfreec x₀ z wI ∷ [])

    way : Bool → ℕ → ℕ → ℕ → VCode ℕ
    way true  g keepL cutL = brt g cutL [] keepL []
    way false g keepL cutL = brt g keepL [] cutL []

    fun : ℕ → Nm → ℕ → List (VCode ℕ) → VFun ℕ
    fun j ps fr bs = mkFun (e-fn (nameOf j)) ps (brt x nullL′ [] startL [] , st fr (Data.List.map (vblock []) bs))

    ends : Bool → List (VCode ℕ)
    ends lk = when lk (vtag t nullTag ∷ vst m cellLink t ∷ []) (freeC (ret (r ∷ [])))
            ∷ freeC (vtag r nullTag ⨾ ret (r ∷ []))
            ∷ ret (x ∷ []) ∷ []

    plain : ℕ → Nm → List (List SV) → Maybe (VFun ℕ)
    plain j ps cs = Data.Maybe.map mk (body false [] cs (flds + wI))
      where
        lk : ℕ
        lk = if inpl then bodyL else linkL
        mk : List (VIns ℕ) × ℕ → VFun ℕ
        mk (is , fr) = fun j ps fr
          ( when chain (vmov x₀ x ∷ []) (jmp firstL [])
          ∷ ret [] ∷ ret []
          ∷ firstC (jmp bodyL [])
          ∷ when chain (vmov z x ∷ []) (seqI is (brt x endL [] lk []))
          ∷ ret []
          ∷ linkC (jmp bodyL [])
          ∷ ret []
          ∷ ends (Data.Bool.not inpl))

    -- (the test of the first loop `rs`, the second's under names of its own: see `TreeWrite.pruneOwned`)
    tested : ℕ → Nm → SV → Bool → List (List SV) → Maybe (VFun ℕ)
    tested j ps c inr cs =
      code1 (svCE c (envF flds) (flds + wI)) λ rs rg fr →
      code1 (svCE c (envF flds) fr) λ ts g fr′ →
      Data.Maybe.map (mk rs rg ts g) (body true (readsF c []) cs fr′)
      where
        test : List (VIns ℕ) → ℕ → ℕ → ℕ → VCode ℕ
        test is g keepL cutL = when chain (vmov z x ∷ []) (seqI (loads [] (readsF c []) ++ is) (way inr g keepL cutL))
        mk : List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) × ℕ → VFun ℕ
        mk rs rg ts g (is , fr) = fun j ps fr
          ( when chain (vmov x₀ x ∷ []) (jmp test1L [])
          ∷ test rs rg firstL drop1L
          ∷ dropC (brt x nilL [] test1L [])
          ∷ firstC (jmp bodyL [])
          ∷ seqI is (brt x endL [] test2L [])
          ∷ test ts g linkL drop2L
          ∷ linkC (jmp bodyL [])
          ∷ dropC (brt x endL [] test2L [])
          ∷ ends true)

  listLoop : Bool → ℕ → ℕ → Nm → LF → LTy → Maybe ListWrite → Maybe (VFun ℕ)
  listLoop own j x ps F (μt F′) (just (lwrite keep (fs ∷ css))) =
    if (cellW (muLay F) (wsz (LF∙ F (μt F))) ≡ᵇ suc (words F)) Data.Bool.∧ (wO ≡ᵇ suc (length fs)) then go keep else nothing
    where
      wO : ℕ
      wO = cellW (muLay F′) (wsz (LF∙ F′ (μt F′)))
      words : LF → ℕ
      words (Kone ⊕f (G ⊗f Idf)) = proj₂ (layIn G 0)
      {-# CATCHALL #-}
      words G                    = 0
      open module L = ListWriteCode own x (suc (words F)) wO
      go : Maybe (SV × Bool) → Maybe (VFun ℕ)
      go nothing          = L.plain j ps (fs ∷ css)
      go (just (c , inr)) = L.tested j ps c inr (fs ∷ css)
  {-# CATCHALL #-}
  listLoop own j x ps F A m = nothing

  -- ★ plan 0.159 C9 (bench/cata/hand/tree-general.s at CHAIN): A TREE'S FOLD TO WORDS BY A STRAIGHT EXPRESSION
  -- (`CoreOpt.Recognise.Recursion`), by recursion. The function `g` is of a node, never null: the room for its words is
  -- asked once, where it is entered, and it has no frame. Around a child's fold only what is still wanted is pushed: the
  -- node and the answers before it; around the last child's, the node read and freed, what the expression needs of
  -- them, computed as far as it goes without that child's answer (`held`), or their words where those are fewer.
  module TreeRecCode (own : Bool) (x wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV) where
    -- the free list's head, the symbols' names: the fields' words (a child's its pointer), the answers' (`Recursion`'s
    -- numbers)
    h sym : ℕ
    h = suc x ; sym = 2 + x

    -- the answers' first number, the last child's, the held words'
    a₀ aₗ b₀ : ℕ
    a₀ = wC ; aₗ = wC + (length ks ∸ 1) * w ; b₀ = wC + length ks * w

    ans : ℕ → List ℕ
    ans k = Data.List.map (λ j → sym + (a₀ + k * w + j)) (Data.List.upTo w)

    heldAt : List ℕ → ℕ → Maybe ℕ
    heldAt []       i       = nothing
    heldAt (n ∷ ns) zero    = just n
    heldAt (n ∷ ns) (suc i) = heldAt ns i

    env : List ℕ → ℕ → Maybe ℕ
    env hs v = if v <ᵇ b₀ then just (sym + v) else heldAt hs (v ∸ b₀)

    Words : Set
    Words = Maybe (List (VIns ℕ) × List ℕ × ℕ)

    -- each expression's word in a name, the node's words loaded as they are come to (`have`: those loaded)
    words : List ℕ → List ℕ → List SV → ℕ → Words
    words hs have []       fr = just ([] , [] , fr)
    words hs have (e ∷ es) fr = oneW (svCE e (env hs) fr)
      where
        new : List ℕ
        new = Data.List.filterᵇ (λ i → (i <ᵇ a₀) Data.Bool.∧ Data.Bool.not (any (i ≡ᵇ_) have)) (readsF e [])
        oneW : Maybe Code → Words
        oneW (just (is , (v ∷ []) , fr′)) =
          Data.Maybe.map (λ q → Data.List.map (λ i → vld (sym + i) x (cellOff wC i)) new ++ is ++ proj₁ q , v ∷ proj₁ (proj₂ q) , proj₂ (proj₂ q))
                         (words hs (have ++ new) es fr′)
        {-# CATCHALL #-}
        oneW m = nothing

    -- known before the last child is folded; with no symbol at all
    early const : SV → Bool
    early (sv-var i)    = i <ᵇ aₗ
    early (sv-pair a b) = early a Data.Bool.∧ early b
    early (sv-op s a)   = early a
    {-# CATCHALL #-}
    early v             = Data.Bool.true
    const (sv-var i)    = Data.Bool.false
    const (sv-pair a b) = const a Data.Bool.∧ const b
    const (sv-op s a)   = const a
    {-# CATCHALL #-}
    const v             = Data.Bool.true

    -- an expression over the held words, and those (`ops`: an operation held whole, else only symbols)
    Cut : Set
    Cut = SV × List SV

    hold : SV → List SV → Cut
    hold v hs = at (heldIx 0 hs)
      where
        same : SV → SV → Bool
        same (sv-var i) u = isField i u
        {-# CATCHALL #-}
        same v          u = Data.Bool.false
        heldIx : ℕ → List SV → Maybe ℕ
        heldIx k []       = nothing
        heldIx k (u ∷ hs) = if same v u then just k else heldIx (suc k) hs
        at : Maybe ℕ → Cut
        at (just k) = sv-var (b₀ + k) , hs
        at nothing  = sv-var (b₀ + length hs) , hs ++ v ∷ []

    cut : Bool → SV → List SV → Cut
    cut ops (sv-var i) hs = if i <ᵇ aₗ then hold (sv-var i) hs else (sv-var i , hs)
    cut ops (sv-pair a b) hs = both (cut ops a hs)
      where
        both : Cut → Cut
        both (a′ , hs′) = sv-pair a′ (proj₁ (cut ops b hs′)) , proj₂ (cut ops b hs′)
    cut ops (sv-op s a) hs =
      if const a then (sv-op s a , hs)
      else (if ops Data.Bool.∧ early a then hold (sv-op s a) hs else (sv-op s (proj₁ (cut ops a hs)) , proj₂ (cut ops a hs)))
    {-# CATCHALL #-}
    cut ops v hs = v , hs

    cuts : Bool → List SV → List SV → List SV × List SV
    cuts ops []       hs = [] , hs
    cuts ops (e ∷ es) hs = both (cut ops e hs)
      where
        both : Cut → List SV × List SV
        both (e′ , hs′) = e′ ∷ proj₁ (cuts ops es hs′) , proj₂ (cuts ops es hs′)

    split : List SV × List SV
    split = fewer (cuts Data.Bool.true nodes []) (cuts Data.Bool.false nodes [])
      where
        fewer : List SV × List SV → List SV × List SV → List SV × List SV
        fewer p q = if length (proj₂ q) <ᵇ length (proj₂ p) then q else p

    keeps pops : List ℕ → VCode ℕ → VCode ℕ
    keeps ns k = Data.List.foldr (λ n k → vkeep n ⨾ k) k ns
    pops  ns k = Data.List.foldr (λ n k → vpop n ⨾ k) k (Data.List.reverse ns)

    freeN : VCode ℕ → VCode ℕ
    freeN k = if own then vtake h wC ⨾ vst x cellLink h ⨾ vgive x wC ⨾ k else k

    -- child `k`'s blocks: its fold called, or nil's answer; then on
    callL nilL nextL : ℕ → ℕ
    callL k = 3 * k ; nilL k = suc (3 * k) ; nextL k = 2 + 3 * k

    test : ℕ → ℕ → VCode ℕ
    test k i = brt (sym + i) (nilL k) [] (callL k) []

    moves : List ℕ → List ℕ → List (VIns ℕ)
    moves ds ss = Data.List.zipWith vmov ds ss

    -- the code from child `k` on, and the blocks; `ps`, `hs` the held words' code and names, `endC` the last block
    fromKid : List (VIns ℕ) → List ℕ → VCode ℕ → ℕ → List ℕ → List ℕ → ℕ → Maybe (VCode ℕ × List (VCode ℕ) × ℕ)
    fromKid is hs endC k []           before fr = nothing
    fromKid is hs endC k (i ∷ [])     before fr =
      Data.Maybe.map (λ z → seqI is (vld (sym + i) x (cellOff wC i) ⨾ freeN (test k i))
                          , keeps hs (vcallt g (sym + i ∷ []) (ans k) ⨾ pops hs (jmp (nextL k) []))
                            ∷ seqI (proj₁ z ++ moves (ans k) (proj₁ (proj₂ z))) (jmp (nextL k) []) ∷ endC ∷ []
                          , proj₂ (proj₂ z))
                     (words [] [] nils fr)
    fromKid is hs endC k (i ∷ j ∷ js) before fr =
      words [] [] nils fr Data.Maybe.>>= λ z →
      Data.Maybe.map (λ r → (vld (sym + i) x (cellOff wC i) ⨾ test k i)
                          , keeps (x ∷ before) (vcallt g (sym + i ∷ []) (ans k) ⨾ pops (x ∷ before) (jmp (nextL k) []))
                            ∷ seqI (proj₁ z ++ moves (ans k) (proj₁ (proj₂ z))) (jmp (nextL k) []) ∷ proj₁ r ∷ proj₁ (proj₂ r)
                          , proj₂ (proj₂ r))
                     (fromKid is hs endC (suc k) (j ∷ js) (before ++ ans k) (proj₂ (proj₂ z)))

    -- the words pushed at most, and the call's own
    room : List ℕ → ℕ
    room hs = suc (suc ((length ks ∸ 2) * w) ⊔ length hs)

    nodeFun : Maybe (VFun ℕ)
    nodeFun =
      words [] [] (proj₂ split) (sym + b₀) Data.Maybe.>>= λ p →
      words (proj₁ (proj₂ p)) [] (proj₁ split) (proj₂ (proj₂ p)) Data.Maybe.>>= λ q →
      Data.Maybe.map (λ r → mkFun (e-fn g) (x ∷ []) (vroom (room (proj₁ (proj₂ p))) ⨾ proj₁ r , st (proj₂ (proj₂ r)) (Data.List.map (vblock []) (proj₁ (proj₂ r)))))
                     (fromKid (proj₁ p) (proj₁ (proj₂ p)) (seqI (proj₁ q) (ret (proj₁ (proj₂ q)))) 0 ks [] (proj₂ (proj₂ q)))

    -- the fold's own function: nil's answer, or `g`'s
    foldFun : ℕ → Nm → Maybe (VFun ℕ)
    foldFun j ps = Data.Maybe.map (λ z → mkFun (e-fn (nameOf j)) ps
        (brt x 1 [] 0 [] , st (proj₂ (proj₂ z)) (vblock [] (vcall g (x ∷ []) (ans 0) ⨾ ret (ans 0)) ∷ vblock [] (seqI (proj₁ z) (ret (proj₁ (proj₂ z)))) ∷ [])))
      (words [] [] nils (sym + b₀))

    fns : ℕ → Nm → Maybe (List (VFun ℕ))
    fns j ps = foldFun j ps Data.Maybe.>>= λ o → Data.Maybe.map (λ i → o ∷ i ∷ []) nodeFun

  -- (a loop form's second function: a name no block has)
  opaque
    nameR : ℕ → CanonicalName
    nameR j = canonical ("once-lincore" ∷ Data.String.fromList ('r' ∷ charsInBase 10 j) ∷ [])

  treeRecursion : Bool → ℕ → ℕ → Nm → LF → Maybe Recursion → Maybe (List (VFun ℕ))
  treeRecursion own j x ps F (just (recursion w zs cs)) = at (cellW (muLay F) (wsz (LF∙ F (μt F)))) (treeOf F)
    where
      fieldsN : LF → ℕ
      fieldsN (Kone ⊕f G) = proj₂ (layIn G 0)
      {-# CATCHALL #-}
      fieldsN G           = 0
      at : ℕ → Maybe (ℕ × List ℕ) → Maybe (List (VFun ℕ))
      at wC (just (p , qs)) = if fieldsN F ≡ᵇ wC then TreeRecCode.fns own x wC w (p ∷ Data.List.reverse qs) (nameR j) zs cs j ps else nothing
      at wC nothing         = nothing
  treeRecursion own j x ps F nothing = nothing

  one? : Maybe (VFun ℕ) → Maybe (List (VFun ℕ))
  one? = Data.Maybe.map (_∷ [])

  formOf : Maybe (List (VFun ℕ)) → List (VFun ℕ)
  formOf = Data.Maybe.fromMaybe []

  foldForm : Bool → ℕ → ℕ → Nm → ∀ {Γ E X A₀} → Defs Γ → LF → LTy → Tm Γ E X A₀ → List (VFun ℕ)
  foldForm own j x ps ds F A alg =
    formOf (one? (treeFoldLoop own j x ps F (treeFold? ds F alg))
            <∣> one? (listLoop own j x ps F A (listWrite? ds F alg))
            <∣> treeRecursion own j x ps F (recursion? ds F alg))

  -- block `j`'s loop form, where its shape has one: the function in its place, and those it calls
  loopFun : ∀ {σ} (j : ℕ) (κ : Key σ) → List (VFun ℕ)
  loopFun j (kcopy (μt F)) = formOf (one? (treeCopy? j F (treeOf F)))
  loopFun j (kfold ds F {E} {A} alg) = foldForm Data.Bool.true j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) ds F A alg
  loopFun j (kbfold ds F {E} {A} p alg) = foldForm Data.Bool.false j (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) ds F A alg
  {-# CATCHALL #-}
  loopFun j κ              = []

  treeFreeOr : ℕ → LF → Maybe (ℕ × List ℕ) → VFun ℕ → VFun ℕ
  treeFreeOr j F (just (p , qs)) dflt =
    let wC = cellW (muLay F) (wsz (LF∙ F (μt F)))
    in mkFun (e-fn (nameOf j)) (0 ∷ []) (TreeFreeCode.entryC wC p qs , st 3 (TreeFreeCode.blocks wC p qs))
  treeFreeOr j F nothing         dflt = dflt

  -- ★ block `j`'s function: a schema where its fold's verdict is an arm (T1 c), else the image's code.
  -- It cases on `verdictOf κ`, the value `Compile.Report` prints: the report is this choice
  blockFun : ∀ {σ} (j : ℕ) (κ : Key σ) → CIn (blockᴵ κ) → VFun ℕ
  blockFun j κ@(kfold ds F alg) ev = armOr ds j F alg ev (verdictOf κ)
  blockFun j κ@(kbfold ds F p alg) ev = lentArmOr ds j F p alg ev (verdictOf κ)
  blockFun j κ@(kfree (μt F)) ev = treeFreeOr j F (treeOf F) (lowBlock j κ ev)
  {-# CATCHALL #-}
  blockFun j κ ev = lowBlock j κ ev

  -- ★ the verdict picks the arm (a substitution into `blockFun`'s clause, not `refl` on the code)
  pick-arm : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ F A) A) (ev : CIn (blockᴵ (kfold {at = pa} ds F alg))) {r}
           → verdictOf (kfold {at = pa} ds F alg) ≡ just (forward-monoid r)
           → blockFun j (kfold {at = pa} ds F alg) ev ≡ monoidFoldFun j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r
  pick-arm ds j F alg ev q = Relation.Binary.PropositionalEquality.cong (armOr ds j F alg ev) q

  -- a trampoline's code from its fresh names: the cell `c`, a list of others
  tfun : ℕ → ℕ → (ℕ → Nm → Nm → VCode ℕ) → ℕ → VFun ℕ
  tfun j nArgs body nOther =
    let r = freshN (suc nArgs) st₀ ; q = freshN nOther (proj₂ r)
        c = hd (proj₁ r) ; code = body c (Data.List.drop 1 (proj₁ r)) (proj₁ q)
    in mkFun (e-thunk (tl j)) (proj₁ r) (code , proj₂ q)

  -- ★ D486: the LIVE trampoline indices (`Lower.liveT`): a cell type's copy and free keys
  liveIdx : List ℕ
  liveIdx = mapWith∈ (cts U) (λ m → idx (inCc m)) ++ mapWith∈ (cts U) (λ m → idx (inFc m))

  liveT : ℕ → Bool
  liveT j = any (j ≡ᵇ_) liveIdx

  -- ★ D486: a cell type's trampolines, from the lowering of their point (data once: the image's `ktrc`/`ktrf`
  -- block's rest; `Sim.Trampoline`): the cell `0` their parameter, the contents' names from 1, the prologue,
  -- then the point's code, the function's blocks the lowering's (a null-nil list's copy and free test the
  -- word first, `callJ`/`callN`); (G1) a flat contents' copy or free calls nothing
  trampRet : ∀ {Es B S} → Nms (Es ∣ B ∷ S) → St → VCode ℕ × St
  trampRet nT σ = ret (topO nT) , σ

  -- the copy: `call (kcopy T₀) ⨾ epop ⨾ reclose ⨾ end` at `(xs ∷ [0] ∷ []) ∥ ([] ∷ [])` (the reclose's lowering
  -- reads no cell type: a ν's cell, one word, stands for every cell `C`), the cell kept
  copyTail : ℕ → (T₀ : LTy) → Maybe (FlatK (kcopy T₀)) → VCode ℕ × St
  copyTail j T₀ m =
    let r = freshV (wsz T₀) 1
    in callJ {Es = Nu Kone ∷ []} ((proj₁ r ∷ (0 ∷ []) ∷ []) ∥ₙ ([] ∷ [])) (kcopy T₀) j
             (λ nm′ σ′ → lowC nm′ (epop ⨾ reclose {X = T₀} {C = Nu Kone} ⨾ end) (tt , tt , tt) trampRet σ′) (st (proj₂ r) []) m

  trampCm : ℕ → (T₀ : LTy) → Maybe (FlatK (kcopy T₀)) → VFun ℕ
  trampCm j T₀ m =
    let q = copyTail j T₀ m
    in mkFun (e-thunk (tl j)) (0 ∷ []) (seqI (ldN 0 hdr (proj₁ (freshV (wsz T₀) 1))) (proj₁ q) , proj₂ q)

  -- the free: `call (kfree T₀) ⨾ end` at `[] ∥ (xs ∷ [])`, after the cell freed
  freeTail : ℕ → (T₀ : LTy) → Maybe (FlatK (kfree T₀)) → VCode ℕ × St
  freeTail j T₀ m =
    let r = freshV (wsz T₀) 1
    in callN ([] ∥ₙ (proj₁ r ∷ [])) (kfree T₀) j trampRet (st (proj₂ r) []) m

  trampFm : ℕ → (T₀ : LTy) → Maybe (FlatK (kfree T₀)) → VFun ℕ
  trampFm j T₀ m =
    let xs = proj₁ (freshV (wsz T₀) 1) ; q = freeTail j T₀ m
    in mkFun (e-thunk (tl j)) (0 ∷ []) (seqI (ldN 0 hdr xs ++ vfree 0 (hdr + wsz T₀) ∷ []) (proj₁ q) , proj₂ q)

  -- ★ block `j`'s trampoline (`Lower.tramp`): the cell's part, then the block
  tramp : ∀ {σ} (j : ℕ) → Key σ → List (VFun ℕ)
  -- one-shot body: the environment out of the cell, the cell freed, the block on it and the argument
  tramp j (kbody1 {X = X} {A = A} {B = B} ds b γ) =
    let wX = wsz X ; wA = wsz A ; wB = wsz B
    in tfun j wA (λ c as ns → let xs = Data.List.take wX ns ; rs = Data.List.drop wX ns
                              in seqI (ldN c hdr xs ++ vfree c (hdr + wX) ∷ []) (vcall (nameOf j) (xs ++ as) rs ⨾ ret rs))
            (wX + wB) ∷ []
  -- many-use body: the view the cell's contents, the cell kept
  tramp j (kbodyω {X = X} {A = A} {B = B} ds b γ) =
    let wX = wsz X
    in tfun j (wsz A) (λ c as ns → let xs = Data.List.take wX ns ; rs = Data.List.drop wX ns
                                   in seqI (ldN c hdr xs) (vcall (nameOf j) (xs ++ as) rs ⨾ ret rs))
            (wX + wsz B) ∷ []
  -- observation: the coalgebra and seed out of the cell, the cell freed
  tramp j (kobs ds F S) =
    let wP = wsz (cty (F , S))
    in tfun j 0 (λ c as ns → let ps = Data.List.take wP ns ; rs = Data.List.drop wP ns
                             in seqI (ldN c hdr ps ++ vfree c (hdr + wP) ∷ []) (vcall (nameOf j) ps rs ⨾ ret rs))
            (wP + wsz (LF∙ F (Nu F))) ∷ []
  -- ★ D486: a cell type's copy and free trampolines, only at a LIVE index (`Lower.liveT`)
  -- a copy: the contents copied by the block, a fresh cell with the same code words
  tramp j (kcopy T₀) = if liveT j then trampCm j T₀ (flatK? (kcopy T₀)) ∷ [] else []
  -- a free: the contents out, the cell freed, then their free
  tramp j (kfree T₀) = if liveT j then trampFm j T₀ (flatK? (kfree T₀)) ∷ [] else []
  -- a fold is never called through a cell; the image's trampoline keys are not in the universe
  tramp j (kfold ds F alg) = []
  tramp j (kbfold ds F p alg) = []
  tramp j (ktr1 ds b γ) = []
  tramp j (ktrω ds b γ) = []
  tramp j (ktro ds F S) = []
  tramp j (ktrc X C)    = []
  tramp j (ktrf X C)    = []

------------------------------------------------------------------------
-- 5. ★ THE PROGRAM: every key's function and trampoline, and main (its
-- start's code, ending in the leave), over the universe computed once.
------------------------------------------------------------------------

module ProgramV {Γ} (ds : Defs Γ) (f : LTm Γ One One) (V : Univ) (eV : univ ds f ≡ V) where
  open ProgramW ds f V eV using (U; blocks-all; start-in; ncty)
  open Lowering U ncty
  open In U using (BIn)

  -- (over the evidence LIST, walked beside the keys: `blocks-all` computed once per program, not a
  -- lookup per block, which MAlonzo recomputes from the module's parameters each time)
  funsOf : (ks : List AKey) → All BIn ks → ℕ → List (VFun ℕ)
  funsOf []             []       j = []
  funsOf ((σ , κ) ∷ ks) (e ∷ es) j = blockFun j κ e ∷ tramp j κ ++ funsOf ks es (suc j)

  -- ★ plan 0.159 C4: the functions' loop forms, in `vprog`'s order
  loopsOf : List AKey → ℕ → List (List (VFun ℕ))
  loopsOf []             j = []
  loopsOf ((σ , κ) ∷ ks) j = loopFun j κ ∷ Data.List.map (λ _ → []) (tramp j κ) ++ loopsOf ks (suc j)

  vloops : List (List (VFun ℕ))
  vloops = loopsOf (allK U) 0

  -- main, under a name no block has
  mainV : VFun ℕ
  -- (the Host starts it: no return word)
  mainV = mkFunW 0 (e-fn (nameOf (length (allK U)))) []
                (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt) (λ _ σ → leave , σ) st₀)

  vprog : List (VFun ℕ)
  vprog = funsOf (allK U) blocks-all 0

  -- ★ plan 0.111: the program's free functions, whose frames are not rounded (`VCode.Compile.FreeFunctions`).
  -- (opaque: a proof compares it by name, never by evaluating the search over the program, D700)
  opaque
    freeFns : EntryId → Bool
    freeFns = Once.LinCore.VCode.Compile.FreeFunctions.freeSet fmt mainV vprog

  -- …valid over the program: no free function reaches an external call, main is not free
  opaque
    unfolding freeFns

    freeFns-valid : Once.LinCore.VCode.Compile.FreeFunctions.valid fmt freeFns mainV vprog ≡ true
    freeFns-valid = Once.LinCore.VCode.Compile.FreeFunctions.valid-freeSet fmt mainV vprog
