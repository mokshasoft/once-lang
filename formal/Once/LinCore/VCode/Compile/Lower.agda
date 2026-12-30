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
open import Once.LinCore.Lower fmt bw using (nameOf; nameR; nameA; tl; idx; lentW; cmpOf; opSig; inMem)
import Once.Arith.SigOp.Compare
open import Once.LinCore.VCode.Syntax fmt
import Once.LinCore.VCode.Compile.InPlace
import Once.LinCore.VCode.Compile.ListBack
import Once.LinCore.VCode.Compile.Simplify
import Once.LinCore.VCode.Compile.While
import Once.LinCore.VCode.Compile.Sink
open import Once.LinCore.CoreOpt.Silent fmt using (silent)
open import Once.LinCore.CoreOpt.Rewrite fmt using (wordsOnly)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-head; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?; monoidWhy; lent-no-arm)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; sv-lit; sv-unit; sv-pair; sv-op)
open import Once.LinCore.CoreOpt.Recognise.Store fmt using (StoreMap; walk-back)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; tsum; tnode; treeFold?; layIn; kidsOf; flatL)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Recursion; recursion; recursion?; Answer; rets; pick)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (ListWrite; lwrite; lwork; Work; write; branch; listWrite?; headOf; headT)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (Step; word; build; Accum; accum?)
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

-- ★ (plan 0.159 arm 2 B) a fold's algebra the tree recursion takes (`Lowering.recForm`), decided on the recognisers'
-- answers alone (no block's number: `Sim.Base.WhichCall.arm?` decides it): neither a tree fold's nor a written list's,
-- and a recursion's. (Where the recogniser of a tree fold or a written list read one, its loop form is `foldForm`'s.)
recGate : ∀ {Γ E X A₀} → Defs Γ → LF → Tm Γ E X A₀ → Bool
recGate ds F alg =
  Data.Maybe.is-nothing (treeFold? ds F alg) Data.Bool.∧ Data.Maybe.is-nothing (listWrite? ds F alg) Data.Bool.∧ Data.Maybe.is-just (recursion? ds F alg)

-- …on a key: a fold of the `general` verdict whose algebra the recursion takes
genOf : Maybe Verdict → Bool
genOf (just (general _)) = Data.Bool.true
{-# CATCHALL #-}
genOf _                  = Data.Bool.false

recOn : ∀ {σ} → Key σ → Bool
recOn κ@(kfold ds F alg)    = genOf (verdictOf κ) Data.Bool.∧ recGate ds F alg
recOn κ@(kbfold ds F p alg) = genOf (verdictOf κ) Data.Bool.∧ recGate ds F alg
{-# CATCHALL #-}
recOn κ = Data.Bool.false

-- ★ (plan 0.159 arm 5 B0) a fold's algebra the list write takes (`Lowering.listArm?`), on the recognisers' answers alone:
-- no tree fold's, a written list's (the recursion's gate is then shut: `recGate`)
listGate : ∀ {Γ E X A₀} → Defs Γ → LF → Tm Γ E X A₀ → Bool
listGate ds F alg = Data.Maybe.is-nothing (treeFold? ds F alg) Data.Bool.∧ Data.Maybe.is-just (listWrite? ds F alg)

-- …on a key: an owned fold of the `general` verdict whose algebra writes a list
listOn : ∀ {σ} → Key σ → Bool
listOn κ@(kfold ds F alg) = genOf (verdictOf κ) Data.Bool.∧ listGate ds F alg
-- (plan 0.159 arm 6 B0) …and a lent fold's (`Lowering.lentListArm?`)
listOn κ@(kbfold ds F p alg) = genOf (verdictOf κ) Data.Bool.∧ listGate ds F alg
{-# CATCHALL #-}
listOn κ = Data.Bool.false

-- ★ (plan 0.159, the other tree walks B0) a fold's algebra a tree walk takes (`Lowering.walkArm?`): a walk's
-- (`Recognise.Tree.treeFold?`; the list write's and the recursion's gates are then shut: `listGate`, `recGate`)
walkGate : ∀ {Γ E X A₀} → Defs Γ → LF → Tm Γ E X A₀ → Bool
walkGate ds F alg = Data.Maybe.is-just (treeFold? ds F alg)

-- …on a key: a fold of the `general` verdict, owned or lent, whose algebra is a walk's
walkOn : ∀ {σ} → Key σ → Bool
walkOn κ@(kfold ds F alg)    = genOf (verdictOf κ) Data.Bool.∧ walkGate ds F alg
walkOn κ@(kbfold ds F p alg) = genOf (verdictOf κ) Data.Bool.∧ walkGate ds F alg
{-# CATCHALL #-}
walkOn κ = Data.Bool.false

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

-- ★ (plan 0.159, the drop of an owned list) a LIST: a null-nil layer `1 + G` of words (`flatL`) whose one child is its
-- payload's last word (so its cell's word 0, `cellOrd`: the allocator's link), the layer's words the cell's
-- (`listAt`): exactly the facts the list free's run reads (`Arm.TreeWalk.FnListFree.LFF.covL`)
lastK : List ℕ → ℕ → Bool
lastK (p ∷ []) w = suc p ≡ᵇ w
{-# CATCHALL #-}
lastK ks       w = Data.Bool.false

listAt : LF → ℕ → Bool
listAt G w = flatL G Data.Bool.∧ (lastK (kidsOf G 0) w Data.Bool.∧ (proj₂ (layIn G 0) ≡ᵇ w))

listOf : LF → Bool
listOf (Kone ⊕f G) = listAt G (cellW (muLay (Kone ⊕f G)) (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
{-# CATCHALL #-}
listOf F           = Data.Bool.false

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
  -- which side an injection is
  data InjS : ∀ {Es A B S} {s : Bool} → Insᴵ (Es ∣ (if s then B else A) ∷ S) (Es ∣ (A ⊕t B) ∷ S) → Bool → Set where
    is-l : ∀ {Γ} {ds : Defs Γ} {Es A B S} → InjS {Es} {A} {B} {S} {false} (prim ds linl) false
    is-r : ∀ {Γ} {ds : Defs Γ} {Es A B S} → InjS {Es} {A} {B} {S} {true} (prim ds linr) true

  -- a roll (`lIn`), else anything
  data RollV : ∀ {Γ X Y} → LTm Γ X Y → Set where
    rv-in : ∀ {Γ F} → RollV {Γ} (lIn {F = F})
    rv-o  : ∀ {Γ X Y} {t : LTm Γ X Y} → RollV t

  rollV : ∀ {Γ X Y} (t : LTm Γ X Y) → RollV t
  rollV lIn = rv-in
  {-# CATCHALL #-}
  rollV t = rv-o

  -- ★ (plan 0.159, ana Part B, G1) A ROLL OF A KNOWN SIDE: a null-nil layer's node at a side the lowering itself
  -- just injected, without the branch on its tag: the nil side the null node, the cons side a cell of the payload
  -- `ns` (when it fills the layer's payload words); a cell layer, or anything but a roll, `gen`
  rollPick : MuLay → ℕ → Bool → Nm → (Nm → St → VCode ℕ × St) → (St → VCode ℕ × St) → St → VCode ℕ × St
  rollPick lay-null w false ns kr gen σ = nilP (freshN 1 σ)
    where
      nilP : Nm × St → VCode ℕ × St
      nilP (r , σ′) = pre (vtag (hd r) nullTag ∷ []) (kr r σ′)
  rollPick lay-null w true ns kr gen σ =
    if length ns ≡ᵇ (w ∸ 1) then consP (freshN 1 σ) else gen σ
    where
      consP : Nm × St → VCode ℕ × St
      consP (r , σ′) = pre (valloc (hd r) (cellW lay-null w) ∷ stN (hd r) 0 (cellOrd ns)) (kr r σ′)
  rollPick lay-cell w s ns kr gen σ = gen σ

  rollAt : ∀ {Γ X Y} (t : LTm Γ X Y) → RollV t → Bool → Nm → (Nm → St → VCode ℕ × St) → (St → VCode ℕ × St) → St → VCode ℕ × St
  rollAt _ (rv-in {F = F}) s ns kr gen σ = rollPick (muLay F) (wsz (LF∙ F (μt F))) s ns kr gen σ
  rollAt _ rv-o s ns kr gen σ = gen σ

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
  -- ★ (plan 0.159, ana Part B, G2) a while's test's end: the branch on its sum to the arms' blocks, each over the
  -- shape with its side's payload on top
  whileK : ∀ {Es X Y S} → ℕ → ℕ → Kont (Es ∣ (X ⊕t Y) ∷ S)
  whileK {X = X} {Y = Y} l₁ l₂ nT σ′ =
    brt (hd (topO nT)) l₁ (flatN (withTop {B = X} nT (payload X (topO nT)))) l₂ (flatN (withTop {B = Y} nT (payload Y (topO nT)))) , σ′

  -- an arm's last injection, else any instruction
  data FinS : ∀ {sh sh′} → Insᴵ sh sh′ → Set where
    fin-l : ∀ {Γ} {ds : Defs Γ} {Es L R S} → FinS (prim ds {Es = Es} {S = S} (linl {A = L} {B = R}))
    fin-r : ∀ {Γ} {ds : Defs Γ} {Es L R S} → FinS (prim ds {Es = Es} {S = S} (linr {A = L} {B = R}))
    fin-o : ∀ {sh sh′} {i : Insᴵ sh sh′} → FinS i

  finS : ∀ {sh sh′} (i : Insᴵ sh sh′) → FinS i
  finS (prim ds linl) = fin-l
  finS (prim ds linr) = fin-r
  {-# CATCHALL #-}
  finS i = fin-o

  isPops : ∀ {Es O T} → Codeᴵ (Es ∣ O) T → Bool
  isPops c = isPV (Once.LinCore.VCode.Compile.While.popsV fmt bw c)
    where
      isPV : ∀ {Es O T} {c : Codeᴵ (Es ∣ O) T} → Once.LinCore.VCode.Compile.While.PopsV fmt bw c → Bool
      isPV (Once.LinCore.VCode.Compile.While.pv _) = true
      isPV Once.LinCore.VCode.Compile.While.pvn    = false

  -- a round lowered as a while: a test prefix, then a case whose arms each end in an injection (then pops)
  canWhile : ∀ {sh T} → Codeᴵ sh T → Bool
  canWhile c = rOK (Once.LinCore.VCode.Compile.While.roundV fmt bw c)
    where
      aOK : ∀ {sh T} {c : Codeᴵ sh T} → Once.LinCore.VCode.Compile.While.ArmV fmt bw c → Bool
      aOK (Once.LinCore.VCode.Compile.While.aout _ _)   = true
      aOK (Once.LinCore.VCode.Compile.While.around _ _) = true
      aOK Once.LinCore.VCode.Compile.While.ano          = false
      rOK : ∀ {sh T} {c : Codeᴵ sh T} → Once.LinCore.VCode.Compile.While.RoundV fmt bw c → Bool
      rOK (Once.LinCore.VCode.Compile.While.rnd _ c₁ c₂) =
        aOK (Once.LinCore.VCode.Compile.While.armV fmt bw c₁) Data.Bool.∧ aOK (Once.LinCore.VCode.Compile.While.armV fmt bw c₂)
      rOK Once.LinCore.VCode.Compile.While.rno = false

  -- ★ (G4) the two loops' plan: the arm round again (`just true`: the case's first) allocating one cell and freeing
  -- nothing (Once.LinCore.VCode.Compile.While.oneRoll), the other arm out of the loop; else none
  twoPlan : ∀ {sh T} → Codeᴵ sh T → Maybe Bool
  twoPlan c = tp (Once.LinCore.VCode.Compile.While.roundV fmt bw c)
    where
      pickT : ∀ {sh₁ sh₂ T} (c₁ : Codeᴵ sh₁ T) (c₂ : Codeᴵ sh₂ T) → Once.LinCore.VCode.Compile.While.ArmV fmt bw c₁ → Once.LinCore.VCode.Compile.While.ArmV fmt bw c₂ → Maybe Bool
      pickT c₁ c₂ (Once.LinCore.VCode.Compile.While.around _ _) (Once.LinCore.VCode.Compile.While.aout _ _) = if Once.LinCore.VCode.Compile.While.oneRoll fmt bw c₁ then just true else nothing
      pickT c₁ c₂ (Once.LinCore.VCode.Compile.While.aout _ _) (Once.LinCore.VCode.Compile.While.around _ _) = if Once.LinCore.VCode.Compile.While.oneRoll fmt bw c₂ then just false else nothing
      {-# CATCHALL #-}
      pickT c₁ c₂ a₁ a₂ = nothing
      tp : ∀ {sh T} {c : Codeᴵ sh T} → Once.LinCore.VCode.Compile.While.RoundV fmt bw c → Maybe Bool
      tp (Once.LinCore.VCode.Compile.While.rnd _ c₁ c₂) = pickT c₁ c₂ (Once.LinCore.VCode.Compile.While.armV fmt bw c₁) (Once.LinCore.VCode.Compile.While.armV fmt bw c₂)
      tp Once.LinCore.VCode.Compile.While.rno = nothing

  -- the arm round again's blocks, as two loops where its code allocates one cell and frees nothing: its block `l` the
  -- free list's head taken and tested (null: the bumping round `lb`), the popping round `lp` (the cell the head, the
  -- head its link), the bumping round (`Once.LinCore.VCode.Compile.While.bumpK`: the cell bumped, its back edge to itself); else one block
  -- (`h` the head taken, `nx` its link; the popping round the arm's code over its cell `d` a parameter, the bumping
  -- round the arm lowered again by `re`, its names its own)
  twoAt : ℕ → ℕ → ℕ → Nm → VCode ℕ → (St → VCode ℕ × St) → St → ℕ → ℕ → St
  twoAt l lp lb ps a re σ d k =
    let rh = freshN 1 σ ; h = hd (proj₁ rh) ; rn = freshN 1 (proj₂ rh) ; nx = hd (proj₁ rn)
        σ₁ = fill l (vblock ps (vtake h k ⨾ brt h lb ps lp (ps ++ h ∷ []))) (proj₂ rn)
        σ₂ = fill lp (vblock (ps ++ d ∷ []) (vld nx d 0 ⨾ vgive nx k ⨾ Once.LinCore.VCode.Compile.While.popK fmt bw a)) σ₁
        rb = re σ₂
    in fill lb (vblock ps (Once.LinCore.VCode.Compile.While.bumpK fmt bw l lb (proj₁ rb))) (proj₂ rb)

  twoGo : ℕ → ℕ → ℕ → Nm → VCode ℕ → (St → VCode ℕ × St) → St → List (ℕ × ℕ) → Bool → St
  twoGo l lp lb ps a re σ ((d , k) ∷ []) false =
    if Once.LinCore.VCode.Compile.While.uniqN fmt bw (ps ++ d ∷ []) then twoAt l lp lb ps a re σ d k else fill l (vblock ps a) σ
  {-# CATCHALL #-}
  twoGo l lp lb ps a re σ _ _ = fill l (vblock ps a) σ

  twoFill : ℕ → ℕ → ℕ → Nm → VCode ℕ → (St → VCode ℕ × St) → St → St
  twoFill l lp lb ps a re σ = twoGo l lp lb ps a re σ (Once.LinCore.VCode.Compile.While.allocsK fmt bw a) (Once.LinCore.VCode.Compile.While.freesK fmt bw a)

  -- the arms out of a while's loop: one goes on into its `k` itself; else each to the exit block, `k` there
  outsC : ∀ {sh T} → Codeᴵ sh T → ℕ
  outsC c′ = ro (Once.LinCore.VCode.Compile.While.roundV fmt bw c′)
    where
      ao : ∀ {sh T} {c″ : Codeᴵ sh T} → Once.LinCore.VCode.Compile.While.ArmV fmt bw c″ → ℕ
      ao (Once.LinCore.VCode.Compile.While.aout _ _) = 1
      {-# CATCHALL #-}
      ao _ = 0
      ro : ∀ {sh T} {c″ : Codeᴵ sh T} → Once.LinCore.VCode.Compile.While.RoundV fmt bw c″ → ℕ
      ro (Once.LinCore.VCode.Compile.While.rnd _ c₁ c₂) = ao (Once.LinCore.VCode.Compile.While.armV fmt bw c₁) + ao (Once.LinCore.VCode.Compile.While.armV fmt bw c₂)
      ro Once.LinCore.VCode.Compile.While.rno = 0

  -- (G3) an arm's pure words each made where it is first read, if that lengthens no live range (`Compile.Sink`): the
  -- next state past the cell's stores, in place
  sinkA : VCode ℕ → VCode ℕ
  sinkA c = Once.LinCore.VCode.Compile.Sink.sinkC fmt (Once.LinCore.VCode.Compile.Sink.constK fmt c) c

  -- a lowering, its code sunk
  sinkR : (St → VCode ℕ × St) → St → VCode ℕ × St
  sinkR f σ′ = sinkA (proj₁ (f σ′)) , proj₂ (f σ′)

  -- an arm round again over the test's own payload names (the back edge then passes them as they are); an arm out
  -- of the loop over fresh names (its code's names apart from the loop's: what it keeps across a call is not kept
  -- so in the loop)
  armNamesV : ∀ {sh T} {c : Codeᴵ sh T} → Once.LinCore.VCode.Compile.While.ArmV fmt bw c → Nms sh → St → Nms sh × St
  armNamesV (Once.LinCore.VCode.Compile.While.around _ _) nP σ′ =
    if Once.LinCore.VCode.Compile.While.uniqN fmt bw (flatN nP) then (nP , σ′) else freshS nP σ′
  armNamesV (Once.LinCore.VCode.Compile.While.aout _ _)   nP σ′ = freshS nP σ′
  armNamesV Once.LinCore.VCode.Compile.While.ano          nP σ′ = freshS nP σ′

  armNames : ∀ {sh T} → Codeᴵ sh T → Nms sh → St → Nms sh × St
  armNames c = armNamesV (Once.LinCore.VCode.Compile.While.armV fmt bw c)

  -- (G4) an arm's block, as two loops where planned (the planned side)
  fillA : Maybe (ℕ × ℕ × Bool) → Bool → ℕ → Nm → VCode ℕ → (St → VCode ℕ × St) → St → St
  fillA (just (lp , lb , cf)) side l ps a re σ′ =
    if cf Data.Bool.∧ side Data.Bool.∨ Data.Bool.not cf Data.Bool.∧ Data.Bool.not side
    then twoFill l lp lb ps a re σ′ else fill l (vblock ps a) σ′
  fillA nothing side l ps a re σ′ = fill l (vblock ps a) σ′

  -- the next state moved to the loop's own names `nC`, then the test `t` there (its branch then passes the arms'
  -- blocks their own names: no moves on the back edge); a move that would overwrite a name still to be read: the
  -- test at the next state's names
  movesT : ∀ {sh} → Nms sh → (Nms sh → St → VCode ℕ × St) → Nm → Nms sh → St → VCode ℕ × St
  movesT nC t as nA σ′ =
    let cs = flatN nC ; mv = Data.List.filterᵇ (λ p → Data.Bool.not (proj₁ p ≡ᵇ proj₂ p)) (Data.List.zip cs as)
        clash = any (λ p → any (λ q → proj₁ q ≡ᵇ proj₂ p) mv) mv
    in if clash then t nA σ′
       else pre (Data.List.map (λ p → vmov (proj₁ p) (proj₂ p)) mv) (t nC σ′)

  -- a while's arm blocks, reserved at its test's case (`L0` the first): two, else (G4, `just cf`) four — the popping
  -- round's test, the popping round, the other arm, the bumping round (`cf`: the round the first arm)
  rsvW : Maybe Bool → St → St
  rsvW nothing  σ = proj₂ (reserve (proj₂ (reserve σ)))
  rsvW (just _) σ = proj₂ (reserve (proj₂ (reserve (proj₂ (reserve (proj₂ (reserve σ)))))))

  armLs : Maybe Bool → ℕ → ℕ × ℕ
  armLs nothing   L0 = L0 , suc L0
  armLs (just cf) L0 = (if cf then L0 else 2 + L0) , (if cf then 2 + L0 else L0)

  planA : Maybe Bool → ℕ → Maybe (ℕ × ℕ × Bool)
  planA nothing   L0 = nothing
  planA (just cf) L0 = just (1 + L0 , 3 + L0 , cf)

  dispK : ∀ {E Es A B S} → ℕ → ℕ → Kont (E ∷ Es ∣ (B ⊕t A) ∷ S)
  dispK {A = A} {B = B} h x nT σ′ =
    brt (hd (topO nT)) x (flatN (withTop {B = B} nT (payload B (topO nT)))) h (flatN (withTop {B = A} nT (payload A (topO nT)))) , σ′

  ----------------------------------------------------------------------
  -- (plan 0.159 arm 3, foldl) the accumulator site's views, each at general indices: the lowering reads the site by
  -- them, and so a proof follows it stage by stage (a catch-all clause leaves its instruction neutral)
  ----------------------------------------------------------------------

  data UpV : ∀ {sh sh′} → Insᴵ sh sh′ → Set where
    up-u : ∀ {Es A B S} → UpV (unpair {Es = Es} {A = A} {B = B} {S = S})
    up-o : ∀ {sh sh′} {i : Insᴵ sh sh′} → UpV i

  upV : ∀ {sh sh′} (i : Insᴵ sh sh′) → UpV i
  upV unpair = up-u
  {-# CATCHALL #-}
  upV i      = up-o

  -- ★ (plan 0.159, ana Part B, G1) AN INJECTION THEN A CASE IS THE ARM IT PICKS: the arm lowered in line at the
  -- injection's own names (its payload is them), no tag written, no branch (compᴵ's CPS puts a case after every
  -- injection whose sum a case reads next: a loop's round's dispatch, copied into each arm)
  data InjV : ∀ {sh sh′ T} → Insᴵ sh sh′ → Codeᴵ sh′ T → Set where
    iv-l : ∀ {Γ} {ds : Defs Γ} {Es A B S T} {c₁ : Codeᴵ (Es ∣ A ∷ S) T} {c₂ : Codeᴵ (Es ∣ B ∷ S) T}
         → InjV (prim ds (linl {A = A} {B = B})) (case c₁ c₂)
    iv-r : ∀ {Γ} {ds : Defs Γ} {Es A B S T} {c₁ : Codeᴵ (Es ∣ A ∷ S) T} {c₂ : Codeᴵ (Es ∣ B ∷ S) T}
         → InjV (prim ds (linr {A = A} {B = B})) (case c₁ c₂)
    -- an injection then a roll: the node it picks (`rollPick`)
    iv-in : ∀ {Γ′} {ds′ : Defs Γ′} {Es A B C S T} {s : Bool} {i : Insᴵ (Es ∣ (if s then B else A) ∷ S) (Es ∣ (A ⊕t B) ∷ S)}
            {t : LTm Γ′ (A ⊕t B) C} {c : Codeᴵ (Es ∣ C ∷ S) T} → InjS i s → InjV i (prim ds′ t ⨾ c)
    iv-o : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} → InjV i c

  injV : ∀ {sh sh′ T} (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) → InjV i c
  injV (prim ds linl) (case c₁ c₂) = iv-l
  injV (prim ds linr) (case c₁ c₂) = iv-r
  injV (prim ds linl) (prim ds′ t ⨾ c) = iv-in {s = false} is-l
  injV (prim ds linr) (prim ds′ t ⨾ c) = iv-in {s = true} is-r
  {-# CATCHALL #-}
  injV i c = iv-o

  data CaV : ∀ {sh T} → Codeᴵ sh T → Set where
    ca-k : ∀ {σ Es S T} (κ : Key σ) (c : Codeᴵ (BSig.top σ ⊳ Es ∣ BSig.cod σ ∷ S) T) → CaV (call κ ⨾ c)
    ca-o : ∀ {sh T} {c : Codeᴵ sh T} → CaV c

  caV : ∀ {sh T} (c : Codeᴵ sh T) → CaV c
  caV (call κ ⨾ c) = ca-k κ c
  {-# CATCHALL #-}
  caV c            = ca-o

  data SgV : BSig → Set where
    sg-j : ∀ E X C → SgV (bsig (just E) X C)
    sg-o : ∀ {s} → SgV s

  sgV : (s : BSig) → SgV s
  sgV (bsig (just E) X C) = sg-j E X C
  {-# CATCHALL #-}
  sgV s                   = sg-o

  data PoV : ∀ {sh T} → Codeᴵ sh T → Set where
    po-k : ∀ {Es g A R S T} (c : Codeᴵ (Es ∣ R ∷ S) T) → PoV (pair ⨾ oncify {Es = Es} {g = g} {A = A} {B = R} {S = S} ⨾ icall ⨾ c)
    po-o : ∀ {sh T} {c : Codeᴵ sh T} → PoV c

  poV : ∀ {sh T} (c : Codeᴵ sh T) → PoV c
  poV (pair ⨾ oncify ⨾ icall ⨾ c) = po-k c
  {-# CATCHALL #-}
  poV c                           = po-o

  -- a key as its entry reads it: a fold, owned or lent, or another
  data AccV : ∀ {σ} → Key σ → Set where
    av-f : ∀ {Γ} {at : SrcPath} (ds : Defs Γ) F {E A} (alg : Tm Γ E (LF∙ F A) A) → AccV (kfold {at = at} ds F alg)
    av-b : ∀ {Γ} {at : SrcPath} (ds : Defs Γ) F {E A} (p : lentOn ≡ true) (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
         → AccV (kbfold {at = at} ds F p alg)
    av-o : ∀ {σ} {κ : Key σ} → AccV κ

  accV : ∀ {σ} (κ : Key σ) → AccV κ
  accV (kfold ds F alg)    = av-f ds F alg
  accV (kbfold ds F p alg) = av-b ds F p alg
  {-# CATCHALL #-}
  accV κ                   = av-o

  ----------------------------------------------------------------------
  -- ★ AN INSTRUCTION AND A CODE, at their shapes' names; `k` what follows
  ----------------------------------------------------------------------

  -- (key `j`'s accumulator entry, `Lowering.AccWalkCode`: defined with the shapes' code, below)
  accFn : ∀ {σ} → ℕ → Key σ → Maybe (VFun ℕ)
  -- (the same of no name: whether a key has an entry is its own, not its index's)
  accFn₀ : ∀ {σ} → Key σ → Maybe (VFun ℕ)
  accFnV : ∀ {σ} (κ : Key σ) → AccV κ → Maybe (VFun ℕ)

  lowI : ∀ {sh sh′} → Nms sh → (i : Insᴵ sh sh′) → IIn i → Kont sh′ → St → VCode ℕ × St
  lowC : ∀ {sh T} → Nms sh → (c : Codeᴵ sh T) → CIn c → Kont T → St → VCode ℕ × St
  lowS : ∀ {sh sh′ T} → Nms sh → (i : Insᴵ sh sh′) → (c : Codeᴵ sh′ T) → IIn i → CIn c → Kont T → St → VCode ℕ × St
  siteA : ∀ {Es A B S T} → Nms (Es ∣ (A ⊗t B) ∷ S) → (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) → CIn c → Kont T → St → VCode ℕ × St
        → VCode ℕ × St
  siteB : ∀ {Es B S T σ} → Nms (BSig.top σ ⊳ Es ∣ _ ∷ S) → (κ : Key σ) → (σ , κ) ∈ allK U
        → (c : Codeᴵ (BSig.top σ ⊳ Es ∣ BSig.cod σ ∷ B ∷ S) T) → CIn c → Kont T → St → VCode ℕ × St → VCode ℕ × St
  siteC : ∀ {Es X C B S T σ} → Nms (Es ∣ (X ⊗t B) ∷ S) → Nm → Key σ → ℕ
        → (c : Codeᴵ (Es ∣ C ∷ B ∷ S) T) → CIn c → Kont T → St → VCode ℕ × St → VCode ℕ × St
  lowSV : ∀ {sh sh′ T} → Nms sh → (i : Insᴵ sh sh′) → (c : Codeᴵ sh′ T) → IIn i → CIn c → Kont T → St → UpV i → VCode ℕ × St
  lowSI : ∀ {sh sh′ T} → Nms sh → (i : Insᴵ sh sh′) → (c : Codeᴵ sh′ T) → IIn i → CIn c → Kont T → St → InjV i c → VCode ℕ × St
  plainL : ∀ {E Es A B S} → Nms (E ∷ Es ∣ A ∷ S) → (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn c
         → Kont (E ∷ Es ∣ B ∷ S) → St → VCode ℕ × St
  whileL : ∀ {E Es A B S} → Nms (E ∷ Es ∣ A ∷ S) → (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn c
         → Kont (E ∷ Es ∣ B ∷ S) → St → VCode ℕ × St
  whileW : ∀ {E Es A B S} → Nms (E ∷ Es ∣ A ∷ S) → (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn c
         → Kont (E ∷ Es ∣ B ∷ S) → St → Maybe Bool → Bool → VCode ℕ × St
  lowT₁ : ∀ {E Es A B S sh} → Maybe Bool → Kont (E ∷ Es ∣ B ∷ S) → (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn cR
        → Nms (E ∷ Es ∣ A ∷ S) → Nms sh → (c : Codeᴵ sh (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn c → St → VCode ℕ × St
  lowT₂ : ∀ {sh T} → ℕ → ℕ → Nms sh → (c : Codeᴵ sh T) → CIn c → St → VCode ℕ × St
  lowArm : ∀ {E Es A B S sh} → ℕ → ℕ → Kont (E ∷ Es ∣ B ∷ S) → (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn cR
         → Nms (E ∷ Es ∣ A ∷ S) → Nms sh → (c : Codeᴵ sh (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn c → St → VCode ℕ × St
  lowArmI : ∀ {E Es A B S sh sh′} → ℕ → ℕ → Kont (E ∷ Es ∣ B ∷ S) → (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn cR
          → Nms (E ∷ Es ∣ A ∷ S) → Nms sh → (i : Insᴵ sh sh′) → (c : Codeᴵ sh′ (E ∷ Es ∣ (B ⊕t A) ∷ S)) → IIn i → CIn c → FinS i → St → VCode ℕ × St
  lowArmJ : ∀ {E Es A B S sh sh′} → ℕ → ℕ → Kont (E ∷ Es ∣ B ∷ S) → (cR : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) → CIn cR
          → Nms (E ∷ Es ∣ A ∷ S) → Nms sh → (i : Insᴵ sh sh′) → (c : Codeᴵ sh′ (E ∷ Es ∣ (B ⊕t A) ∷ S)) → IIn i → CIn c → InjV i c → St → VCode ℕ × St
  siteAV : ∀ {Es A B S T} → Nms (Es ∣ (A ⊗t B) ∷ S) → (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) → CIn c → Kont T → St → VCode ℕ × St
         → CaV c → VCode ℕ × St
  siteBV : ∀ {Es B S T σ} → Nms (BSig.top σ ⊳ Es ∣ _ ∷ S) → (κ : Key σ) → (σ , κ) ∈ allK U
         → (c : Codeᴵ (BSig.top σ ⊳ Es ∣ BSig.cod σ ∷ B ∷ S) T) → CIn c → Kont T → St → VCode ℕ × St → SgV σ → VCode ℕ × St
  siteCV : ∀ {Es X C B S T σ} → Nms (Es ∣ (X ⊗t B) ∷ S) → Nm → Key σ → ℕ
         → (c : Codeᴵ (Es ∣ C ∷ B ∷ S) T) → CIn c → Kont T → St → VCode ℕ × St → PoV c → VCode ℕ × St
  siteK : ∀ {Es X B S R T} → Nms (Es ∣ (X ⊗t B) ∷ S) → Nm → ℕ
        → (c : Codeᴵ (Es ∣ R ∷ S) T) → CIn c → Kont T → St → Maybe (VFun ℕ) → VCode ℕ × St → VCode ℕ × St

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
  -- ★ the loop: a while where its round reads as one (`whileL`), else the plain loop (`plainL`)
  lowI nm (loop {cnt = cnt} c) ev k σ = if cnt Data.Bool.∧ canWhile c then whileL nm c ev k σ else plainL nm c ev k σ
  -- a trampoline's cell part is never in a block; `stuck` never runs
  {-# CATCHALL #-}
  lowI nm i ev k σ = leave , σ

  lowC nm end ev k σ = k nm σ
  lowC nm halted ev k σ = leave , σ
  lowC nm (i ⨾ c) (ei , ec) k σ = lowS nm i c ei ec k σ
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

  -- ★ (plan 0.159 arm 3, foldl) THE ACCUMULATOR SITE: a fold called and its answer called with the accumulator
  -- (`CoreOpt.AccLoop`'s `callT`: `unpair ⨾ call κ ⨾ pair ⨾ oncify ⨾ icall`), where the fold has an accumulator entry,
  -- is one call of the entry `a<j>` (the fold's top view and argument, then the accumulator); else an instruction, then
  -- the rest (`dflt`). Read in stages, each at shapes whose indices are names (`siteA`: the call, `siteB`: its key's
  -- signature, `siteC`: the answer's call)
  lowS nm i c ei ec k σ = lowSV nm i c ei ec k σ (upV i)

  lowSV nm _ c e₀ ec k σ up-u = siteA nm c ec k σ (lowI nm unpair e₀ (λ nm′ σ′ → lowC nm′ c ec k σ′) σ)
  lowSV nm i c ei ec k σ up-o = lowSI nm i c ei ec k σ (injV i c)

  lowSI nm _ _ ei (e₁ , e₂) k σ (iv-l {c₁ = c₁}) = lowC nm c₁ e₁ k σ
  lowSI nm _ _ ei (e₁ , e₂) k σ (iv-r {c₂ = c₂}) = lowC nm c₂ e₂ k σ
  lowSI nm i _ ei (et , ec) k σ (iv-in {s = s} {t = t} {c = c} _) =
    rollAt t (rollV t) s (hdA (Nms.opdN nm)) (λ r σ′ → lowC (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec k σ′)
      (lowI nm i ei (λ nm′ σ′ → lowC nm′ (prim _ t ⨾ c) (et , ec) k σ′)) σ
  lowSI nm i c ei ec k σ iv-o = lowI nm i ei (λ nm′ σ′ → lowC nm′ c ec k σ′) σ

  -- ★ the loop: a head block over the whole shape's fresh names, the round, the dispatch on its
  -- sum (`inl`: the exit block, over the shape after; `inr`: the head again)
  plainL {E} {Es} {A} {B} {S} nm c ev k σ =
    let r₁ = reserve σ ; h = proj₁ r₁ ; r₂ = reserve (proj₂ r₁) ; x = proj₁ r₂
        r₃ = freshS nm (proj₂ r₂) ; hn = proj₁ r₃
        r₄ = lowC hn c ev (dispK {A = A} {B = B} (length (St.blks σ)) (suc (length (St.blks σ)))) (proj₂ r₃)
        σ₄ = fill h (vblock (flatN hn) (proj₁ r₄)) (proj₂ r₄)
        r₅ = freshS (withTop {B = B} hn (Data.List.replicate (wsz B) 0)) σ₄ ; xn = proj₁ r₅
        r₆ = k xn (proj₂ r₅)
        σ₆ = fill x (vblock (flatN xn) (proj₁ r₆)) (proj₂ r₆)
    in jmp h (flatN nm) , σ₆

  -- ★ (plan 0.159, ana Part B, G2) THE WHILE (`canWhile`): the test at the entry's names, the branch to the arms'
  -- blocks (`lowT₁`); an arm out of the loop its code, then the exit block; an arm round again its code, then the
  -- test again at the next state's names, the branch to the arms' blocks (`lowT₂`: the loop rotated). Each arm
  -- without its injection (`lowArmI`). The exit block over the shape after, `k` on it
  whileL nm c ev k σ = whileW nm c ev k σ (twoPlan c) (outsC c ≡ᵇ 1)

  -- one arm out: it goes on into `k` itself
  whileW nm c ev k σ nothing true = lowT₁ nothing k c ev nm nm c ev σ
  -- else each to the exit block, over the shape after; `k` there
  whileW {B = B} nm c ev k σ nothing false =
    let r₃ = reserve σ ; x = proj₁ r₃
        r₄ = lowT₁ nothing (λ nB σ′ → jmp x (flatN nB) , σ′) c ev nm nm c ev (proj₂ r₃)
        r₅ = freshS (withTop {B = B} nm (Data.List.replicate (wsz B) 0)) (proj₂ r₄) ; xn = proj₁ r₅
        r₆ = k xn (proj₂ r₅)
    in proj₁ r₄ , fill x (vblock (flatN xn) (proj₁ r₆)) (proj₂ r₆)
  -- (G4) two loops
  whileW nm c ev k σ (just cf) _ = lowT₁ (just cf) k c ev nm nm c ev σ

  lowT₁ tw x cR evR nC nm (i ⨾ c) (ei , ec) σ = lowI nm i ei (λ nm′ σ′ → lowT₁ tw x cR evR nC nm′ c ec σ′) σ
  -- the test's case: its arms' blocks reserved here (as `lowC`'s case), each arm lowered, its block filled
  lowT₁ {E} {Es} {A} {B} {S} tw x cR evR nC nm (case {A = X} {B = Y} c₁ c₂) (e₁ , e₂) σ =
    let L0 = length (St.blks σ) ; l₁ = proj₁ (armLs tw L0) ; l₂ = proj₂ (armLs tw L0)
        r₁ = armNames c₁ (withTop {B = X} nm (payload X (topO nm))) (rsvW tw σ) ; n₁ = proj₁ r₁
        b₁ = lowArm l₁ l₂ x cR evR nC n₁ c₁ e₁ (proj₂ r₁)
        σ₁ = fillA (planA tw L0) true l₁ (flatN n₁) (sinkA (proj₁ b₁)) (sinkR (lowArm l₁ l₂ x cR evR nC n₁ c₁ e₁)) (proj₂ b₁)
        r₂ = armNames c₂ (withTop {B = Y} nm (payload Y (topO nm))) σ₁ ; n₂ = proj₁ r₂
        b₂ = lowArm l₁ l₂ x cR evR nC n₂ c₂ e₂ (proj₂ r₂)
        σ₂ = fillA (planA tw L0) false l₂ (flatN n₂) (sinkA (proj₁ b₂)) (sinkR (lowArm l₁ l₂ x cR evR nC n₂ c₂ e₂)) (proj₂ b₂)
    in whileK {X = X} {Y = Y} l₁ l₂ nm σ₂
  {-# CATCHALL #-}
  lowT₁ tw x cR evR nC nm c ec σ = leave , σ

  lowT₂ l₁ l₂ nm (i ⨾ c) (ei , ec) σ = lowI nm i ei (λ nm′ σ′ → lowT₂ l₁ l₂ nm′ c ec σ′) σ
  lowT₂ l₁ l₂ nm (case c₁ c₂) ec σ = whileK l₁ l₂ nm σ
  {-# CATCHALL #-}
  lowT₂ l₁ l₂ nm c ec σ = leave , σ

  lowArm l₁ l₂ x cR evR nC n (i ⨾ c) (ei , ec) σ = lowArmI l₁ l₂ x cR evR nC n i c ei ec (finS i) σ
  {-# CATCHALL #-}
  lowArm l₁ l₂ x cR evR nC n c ec σ = leave , σ

  -- the injection, then only pops: the payload's names stay where the sum's would be
  lowArmI {B = B} l₁ l₂ x cR evR nC n i c ei ec fin-l σ =
    if isPops c
    then lowC (withTop n (topO n)) c ec (λ nE σ′ → x (withTop {B = B} nE (topO nE)) σ′) σ
    else lowArmJ l₁ l₂ x cR evR nC n i c ei ec (injV i c) σ
  lowArmI {E} {Es} {A} {B} {S} l₁ l₂ x cR evR nC n i c ei ec fin-r σ =
    if isPops c
    then lowC (withTop n (topO n)) c ec
           (λ nA σ′ → movesT nC (λ n′ σ″ → lowT₂ l₁ l₂ n′ cR evR σ″) (flatN (withTop {B = A} nA (topO nA))) (withTop {B = A} nA (topO nA)) σ′) σ
    else lowArmJ l₁ l₂ x cR evR nC n i c ei ec (injV i c) σ
  lowArmI l₁ l₂ x cR evR nC n i c ei ec fin-o σ = lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ

  -- an injection inside the arm: a roll of it the node it picks (`rollAt`), as `lowSI`'s
  lowArmJ l₁ l₂ x cR evR nC n i _ ei (et , ec′) (iv-in {s = s} {t = t} {c = c′} _) σ =
    rollAt t (rollV t) s (hdA (Nms.opdN n)) (λ r σ′ → lowArm l₁ l₂ x cR evR nC (Nms.envN n ∥ₙ (r ∷ tlA (Nms.opdN n))) c′ ec′ σ′)
      (lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ (prim _ t ⨾ c′) (et , ec′) σ′)) σ
  lowArmJ l₁ l₂ x cR evR nC n i c ei ec iv-l σ = lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ
  lowArmJ l₁ l₂ x cR evR nC n i c ei ec iv-r σ = lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ
  lowArmJ l₁ l₂ x cR evR nC n i c ei ec iv-o σ = lowI n i ei (λ n′ σ′ → lowArm l₁ l₂ x cR evR nC n′ c ec σ′) σ

  siteA nm c ec k σ dflt = siteAV nm c ec k σ dflt (caV c)

  siteAV nm _ ec k σ dflt (ca-k κ c) = siteB nm κ (proj₁ ec) c (proj₂ ec) k σ dflt
  siteAV nm c ec k σ dflt ca-o     = dflt

  siteB {σ = s} nm κ κ∈ c ec k σ dflt = siteBV nm κ κ∈ c ec k σ dflt (sgV s)

  siteBV nm κ κ∈ c ec k σ dflt (sg-j E X C) = siteC nm (topE nm) κ (idx κ∈) c ec k σ dflt
  siteBV nm κ κ∈ c ec k σ dflt sg-o       = dflt

  siteC nm ew κ j c ec k σ dflt = siteCV nm ew κ j c ec k σ dflt (poV c)

  siteCV nm ew κ j _ ec k σ dflt (po-k c) = siteK nm ew j c (proj₂ (proj₂ (proj₂ ec))) k σ (accFn j κ) dflt
  siteCV nm ew κ j c ec k σ dflt po-o   = dflt

  -- (the key's entry, when it has one: one call of it, the answer's continuation then)
  siteK {R = R} nm ew j c ec k σ (just _) dflt = callK (vcall (nameA j) (ew ++ topO nm)) (wsz R) (λ rs → lowC (withTop nm rs) c ec k) σ
  siteK nm ew j c ec k σ nothing dflt         = dflt

  -- ★ (plan 0.159 arm 3, foldl) whether the site after an `unpair` is lowered as the entry's call (the views' path,
  -- then the key's entry): the simulation's split at an `unpair` (`VCode.Sim.Base.Assembly`)
  siteOnA : ∀ {Es A B S T} (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) → CIn c → CaV c → Bool
  siteOnB : ∀ {Es B S T σ} (κ : Key σ) → (σ , κ) ∈ allK U → (c : Codeᴵ (BSig.top σ ⊳ Es ∣ BSig.cod σ ∷ B ∷ S) T) → SgV σ → Bool
  siteOnC : ∀ {σ sh T} → ℕ → Key σ → (c : Codeᴵ sh T) → PoV c → Bool

  siteOnA _ ec (ca-k {σ = s} κ c) = siteOnB κ (proj₁ ec) c (sgV s)
  siteOnA c ec ca-o               = false

  siteOnB κ κ∈ c (sg-j E X C) = siteOnC (idx κ∈) κ c (poV c)
  siteOnB κ κ∈ c sg-o         = false

  siteOnC j κ _ (po-k c) = Data.Maybe.is-just (accFn₀ κ)
  siteOnC j κ c po-o     = false

  siteOn? : ∀ {Es A B S T} (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) → CIn c → Bool
  siteOn? c ec = siteOnA c ec (caV c)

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

  -- a normal form's code: the head's name `hd`, fresh names from `fr`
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

  svOp s (just (is , as , fr)) = svOpC (opCode s as fr (cmpOf s)) is
  svOp s nothing = nothing

  -- ★★ plan 0.159: THE WALK BACK over a list, once, for every fold read so (`CoreOpt.Recognise.Store.walk-back`;
  -- bench/cata/hand/list-general.s, list-scan.s). Down: each link pointed back, to the cell before. Back, from the last
  -- cell: its head loaded, the accumulator (nil's answer first) stepped, its new head written where there is one.
  -- What becomes of the cells on the way back is all that the uses differ in:
  data After : Set where
    freed    : ℕ → After      -- consumed: freed whole at the end (D633), their words given
    restored : Bool → After   -- each link pointed forward again, so the list is as it was, or its heads rewritten in
                              -- place; returned beside the answer (a scan), or the lender's still (C10: between, only
                              -- this loop runs: no call, no allocation, no external SigOp)

  -- (a cell's head words, loaded into `hs`)
  loadsH : ℕ → ℕ → List ℕ → List (VIns ℕ)
  loadsH c i []       = []
  loadsH c i (h ∷ hs) = vld h c (consHead + i) ∷ loadsH c (suc i) hs

  -- (names are variables, D: a loop block reassigns its own parameters and jumps back with them, so its back edge
  -- moves nothing and its test branches straight back)
  module WalkBack (wE : ℕ) where
    x z c₁ p₁ n₁ p₂ q₂ c₃ f₃ t₃ r₄ f₄ l₄ a₅ e₅ a : ℕ
    x = wE ; z = wE + 1
    c₁ = wE + 4 ; p₁ = wE + 5 ; n₁ = wE + 6
    p₂ = wE + 7 ; q₂ = wE + 15
    c₃ = wE + 8 ; f₃ = wE + 9 ; t₃ = wE + 10
    r₄ = wE + 11 ; f₄ = wE + 12 ; l₄ = wE + 13
    a₅ = wE + 14 ; e₅ = wE + 16
    a = wE + 21

    revcL up0L upL doneL nilL : ℕ
    revcL = 0 ; up0L = 1 ; upL = 2 ; doneL = 3 ; nilL = 4

    -- the head's words `v2 …` named from here on, the accumulator `v1`; the first name free after `k` of them
    env : ℕ → Maybe ℕ
    env zero          = nothing
    env (suc zero)    = just a
    env (suc (suc i)) = just (wE + 22 + i)

    heads : ℕ → List ℕ
    heads k = Data.List.map (λ i → wE + 22 + i) (Data.List.upTo k)

    fresh : ℕ → ℕ
    fresh k = wE + 22 + k

    entryC revcC : VCode ℕ
    entryC = vlit {b = int} z (+_ zero) ⨾ brt x up0L (z ∷ []) revcL (x ∷ z ∷ [])
    revcC  = vld n₁ c₁ cellLink ⨾ vst c₁ cellLink p₁ ⨾ vmov p₁ c₁ ⨾ vmov c₁ n₁ ⨾ brt c₁ up0L (p₁ ∷ []) revcL (c₁ ∷ p₁ ∷ [])

    -- from the last cell on, nil's answer `ni`/`na`; a cell `c₃`, its code `is`, the answer in `cr`
    up0C upC : After → List (VIns ℕ) → ℕ → VCode ℕ
    up0C (freed wC)       ni na = seqI ni (brt p₂ nilL (na ∷ []) upL (p₂ ∷ na ∷ p₂ ∷ []))
    up0C (restored true)  ni na = seqI ni (vlit {b = int} q₂ (+_ zero) ⨾ brt p₂ nilL (na ∷ p₂ ∷ []) upL (p₂ ∷ na ∷ q₂ ∷ []))
    up0C (restored false) ni na = seqI ni (vlit {b = int} q₂ (+_ zero) ⨾ brt p₂ doneL (na ∷ []) upL (p₂ ∷ na ∷ q₂ ∷ []))

    nextR : List ℕ → ℕ → VCode ℕ
    nextR as cr = vld t₃ c₃ cellLink ⨾ vst c₃ cellLink f₃ ⨾ vmov a cr ⨾ vmov f₃ c₃ ⨾ vmov c₃ t₃ ⨾ brt c₃ doneL as upL (c₃ ∷ a ∷ f₃ ∷ [])

    upC (freed wC)       is cr = seqI is (vmov a cr ⨾ vmov t₃ c₃ ⨾ vld c₃ c₃ cellLink ⨾ brt c₃ doneL (a ∷ f₃ ∷ t₃ ∷ []) upL (c₃ ∷ a ∷ f₃ ∷ []))
    upC (restored true)  is cr = seqI is (nextR (a ∷ f₃ ∷ []) cr)
    upC (restored false) is cr = seqI is (nextR (a ∷ []) cr)

    ends : After → List (VBlock ℕ)
    ends (freed wC)       = vblock (r₄ ∷ f₄ ∷ l₄ ∷ []) (vfreec f₄ l₄ wC ⨾ ret (r₄ ∷ [])) ∷ vblock (a₅ ∷ []) (ret (a₅ ∷ [])) ∷ []
    ends (restored true)  = vblock (r₄ ∷ l₄ ∷ []) (ret (r₄ ∷ l₄ ∷ [])) ∷ vblock (a₅ ∷ e₅ ∷ []) (ret (a₅ ∷ e₅ ∷ [])) ∷ []
    ends (restored false) = vblock (r₄ ∷ []) (ret (r₄ ∷ [])) ∷ []

    blocks : After → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → List (VBlock ℕ)
    blocks aft ni na is cr =
      vblock (c₁ ∷ p₁ ∷ []) revcC ∷ vblock (p₂ ∷ []) (up0C aft ni na) ∷ vblock (c₃ ∷ a ∷ f₃ ∷ []) (upC aft is cr) ∷ ends aft

  backFun : ℕ → ℕ → Nm → After → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → ℕ → VFun ℕ
  backFun j wE ps aft ni na is cr fr = mkFun (e-fn (nameOf j)) ps (WalkBack.entryC wE , st fr (WalkBack.blocks wE aft ni na is cr))

  -- an expression's code of one word, given on; else `d`
  oneWord : Maybe (List (VIns ℕ) × List ℕ × ℕ) → (List (VIns ℕ) → ℕ → ℕ → VFun ℕ) → VFun ℕ → VFun ℕ
  oneWord (just (is , (r ∷ []) , fr)) k d = k is r fr
  {-# CATCHALL #-}
  oneWord m k d = d

  -- (a new head first, written at once, then the answer: nothing is live across the second's SigOp, so no slot)
  backStep : ℕ → ℕ → Nm → After → ℕ → SV → Maybe SV → VFun ℕ → List (VIns ℕ) → ℕ → ℕ → VFun ℕ
  backStep j wE ps aft k c nothing  d ni na fr =
    oneWord (svCE c (WalkBack.env wE) fr) (λ ci cr → backFun j wE ps aft ni na (loadsH (WalkBack.c₃ wE) 0 (WalkBack.heads wE k) ++ ci) cr) d
  backStep j wE ps aft k c (just h) d ni na fr =
    oneWord (svCE c (WalkBack.env wE) fr) (λ ci cr fr′ → oneWord (svCE h (WalkBack.env wE) fr′)
      (λ hi hr → backFun j wE ps aft ni na (loadsH (WalkBack.c₃ wE) 0 (WalkBack.heads wE k) ++ hi ++ vst (WalkBack.c₃ wE) consHead hr ∷ ci) cr) d) d

  backCode : ℕ → ℕ → Nm → After → StoreMap → VFun ℕ → VFun ℕ
  backCode j wE ps aft (walk-back k n c h) d = oneWord (svCE n (WalkBack.env wE) (WalkBack.fresh wE k)) (backStep j wE ps aft k c h d) d

  -- an owned fold's cells: freed, or given back beside the answer; a lent one's: restored, no head changed
  ownedAfter : ℕ → StoreMap → After
  ownedAfter wC (walk-back k n c nothing)  = freed wC
  ownedAfter wC (walk-back k n c (just h)) = restored true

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

  lentBackOr : ℕ → ℕ → StoreMap → VFun ℕ → VFun ℕ
  lentBackOr j wE m@(walk-back k n c nothing)  d = backCode j wE (wE ∷ Data.List.upTo wE) (restored false) m d
  lentBackOr j wE   (walk-back k n c (just h)) d = d

  -- (the tree recursion's arm, below: `recForm`, `recWrap`)
  recForm : Bool → ℕ → ℕ → Nm → ∀ {Γ E X A₀} → Defs Γ → LF → LTy → Tm Γ E X A₀ → Maybe (List (VFun ℕ))
  recWrap : ℕ → Maybe (List (VFun ℕ)) → VFun ℕ → VFun ℕ
  -- (plan 0.159 arm 5 B0: the list write's arm, below: `listArm?`, `listOr`; its function rebuilt under block `j`'s name,
  -- as `recWrap` rebuilds, `named`)
  named : ℕ → VFun ℕ → VFun ℕ
  named j w = vfun (e-fn (nameOf j)) (1 ⊔ (needC (VFun.entry w) ⊔ needB (VFun.blocks w))) (VFun.params w) (VFun.entry w) (VFun.blocks w) 1

  listArm? : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ E (LF∙ F A) A) → Maybe (VFun ℕ)
  listOr : ℕ → Maybe (VFun ℕ) → VFun ℕ → VFun ℕ
  lentListArm? : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → Maybe (VFun ℕ)
  -- (the other tree walks B0: a tree walk's arm, below: `walkArm?`, `lentWalkArm?`)
  walkArm? : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ E (LF∙ F A) A) → Maybe (VFun ℕ)
  lentWalkArm? : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → Maybe (VFun ℕ)

  -- ★ plan 0.159 T3b S2 (D768): a fold block's function, by its key's verdict (`verdictOf`): the arm
  -- where it is `forward-monoid`, else the image's code (D695: top level, so a proof names it)
  armOr : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} {pa : SrcPath} (alg : Tm Γ E (LF∙ F A) A) → CIn (blockᴵ (kfold {at = pa} ds F alg))
        → Maybe Verdict → VFun ℕ
  armOr ds j F {E} alg ev (just (forward-monoid r)) = monoidFoldFun j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r
  armOr ds j F {E} {A} {pa = pa} alg ev (just (general _))  =
    recWrap j (recForm Data.Bool.true j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) ds F A alg)
      (listOr j (walkArm? ds j F alg) (listOr j (listArm? ds j F alg) (lowBlock j (kfold {at = pa} ds F alg) ev)))
  armOr ds j F {E} {pa = pa} alg ev (just (store-map m)) =
    backCode j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) (ownedAfter (cellW (muLay F) (wsz (LF∙ F (μt F)))) m) m (lowBlock j (kfold {at = pa} ds F alg) ev)
  armOr ds j F {pa = pa} alg ev nothing             = lowBlock j (kfold {at = pa} ds F alg) ev

  -- ★ T3b S6b (D768): a lent fold block's function, by its key's verdict: the lent arm, else the image's code
  lentArmOr : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.true)
              (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → CIn (blockᴵ (kbfold {at = pa} ds F p alg))
            → Maybe Verdict → VFun ℕ
  lentArmOr ds j F {E} p alg ev (just (forward-monoid r)) = lentFoldFun j (wsz E) r
  lentArmOr ds j F {E} {A} {pa = pa} p alg ev (just (general _))  =
    recWrap j (recForm Data.Bool.false j (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) ds F A alg)
      (listOr j (lentWalkArm? ds j F alg) (listOr j (lentListArm? ds j F alg) (lowBlock j (kbfold {at = pa} ds F p alg) ev)))
  lentArmOr ds j F {E} {pa = pa} p alg ev (just (store-map m)) = lentBackOr j (wsz E) m (lowBlock j (kbfold {at = pa} ds F p alg) ev)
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

  -- how a node's other children wait: pushed in line where not null, or by blocks of their own (`load`: the child into
  -- `u`, the name it is tested in; `push`: what waits for it, the child, words beside it, or the address it is at)
  data Waiting : Set where
    inLine : (wC : ℕ) → Waiting
    apart  : (u : ℕ) (load push : ℕ → VCode ℕ → VCode ℕ) → Waiting

  -- ★★ THE WALK DOWN a tree, once (C2's): a node's work, its other children `qs` left waiting on the stack, on to the
  -- first (`step`), and where that is null to the one that waits last (popped into `w`; `take`: from `w` to the child,
  -- where it is not the child itself), until the null pushed at the start. The caller's: the start, which ends at the
  -- node's work; `hs` blocks before a node's work (a test, its copy's cell), not run for the root; the work, ending in
  -- `nextC`; `leaf`, the blocks where a left branch ends, and `fill`, done there and at a cut node; the end. The labels
  -- are from `b` on, `afterL` the first free
  module TreeDown (x b hs : ℕ) (wt : Waiting) (step fill : VCode ℕ → VCode ℕ) (w : ℕ) (take : Maybe (VCode ℕ → VCode ℕ))
                  (qs : List ℕ) (leaf : ℕ → ℕ → List (VBlock ℕ)) where
    open TreeNames x using (t)

    waitsN : Waiting → ℕ
    waitsN (inLine wC)       = 0
    waitsN (apart u load push) = 2 * Data.List.length qs

    leavesN takeN : ℕ
    leavesN = Data.List.length (leaf 0 0)
    takeN   = Data.Maybe.maybe′ (λ _ → 1) 0 take

    headL nodeL waitL leafL popL takeL endL afterL : ℕ
    headL = suc b ; nodeL = headL + hs ; waitL = suc nodeL ; leafL = waitL + waitsN wt ; popL = leafL + leavesN
    takeL = suc popL ; endL = takeL + takeN ; afterL = suc endL

    stepC popC : VCode ℕ
    stepC = step (brt x (if leavesN ≡ᵇ 0 then popL else leafL) [] headL [])
    popC  = fill (vpop w ⨾ brt w endL [] (if takeN ≡ᵇ 0 then headL else takeL) [])

    inLines : ℕ → List ℕ → VCode ℕ
    inLines wC []       = stepC
    inLines wC (q ∷ qs) = vpushz x (cellOff wC q) ⨾ inLines wC qs

    module Apart (u : ℕ) (load push : ℕ → VCode ℕ → VCode ℕ) where
      waits : ℕ → List ℕ → VCode ℕ
      waits n []       = stepC
      waits n (q ∷ qs) = load q (brt u (suc n) [] n [])
      blocks : ℕ → List ℕ → List (VCode ℕ)
      blocks n []       = []
      blocks n (q ∷ qs) = push q (jmp (suc n) []) ∷ waits (2 + n) qs ∷ blocks (2 + n) qs

    waitC : Waiting → VCode ℕ
    waitC (inLine wC)       = inLines wC qs
    waitC (apart u load push) = Apart.waits u load push waitL qs

    waitBs : Waiting → List (VCode ℕ)
    waitBs (inLine wC)       = []
    waitBs (apart u load push) = Apart.blocks u load push waitL qs

    nextC : VCode ℕ
    nextC = waitC wt

    blocks : (ℕ → VCode ℕ) → List (VCode ℕ) → VCode ℕ → VCode ℕ → List (VBlock ℕ)
    blocks start heads nodeC endC =
      Data.List.map (vblock []) (start nodeL ∷ heads ++ nodeC ∷ waitBs wt)
      ++ leaf leafL popL
      ++ Data.List.map (vblock []) (popC ∷ Data.Maybe.maybe′ (λ f → f (jmp headL []) ∷ []) [] take ++ endC ∷ [])

  noLeaf : ℕ → ℕ → List (VBlock ℕ)
  noLeaf _ _ = []

  asIs : VCode ℕ → VCode ℕ
  asIs k = k

  -- the walk over a tree only read, or freed on the way (`own`: each node linked, the chain freed at the end). `cs`: the
  -- words carried beside each waiting child (pushed under it, popped after it); `rs`: the answer's names
  module TreeRead (own : Bool) (x wC p : ℕ) (qs cs : List ℕ) (leaf : ℕ → ℕ → List (VBlock ℕ)) (rs : List ℕ) where
    open TreeNames x using (l; t)

    pushes pops : List ℕ → VCode ℕ → VCode ℕ
    pushes []       k = k
    pushes (c ∷ cs) k = vpush c ⨾ pushes cs k
    pops   []       k = k
    pops   (c ∷ cs) k = pops cs (vpop c ⨾ k)

    waiting : List ℕ → Waiting
    waiting []       = inLine wC
    waiting (c ∷ cs) = apart t (λ q k → vld t x (cellOff wC q) ⨾ k) (λ q k → pushes (c ∷ cs) (vpush t ⨾ k))

    taken : List ℕ → Maybe (VCode ℕ → VCode ℕ)
    taken []       = nothing
    taken (c ∷ cs) = just (pops (c ∷ cs))

    -- (at a base label `b`: the prune's in-line free, `TreeWrite.Prune.F`, at its `freeL`)
    module D′ (b : ℕ) = TreeDown x b 0 (waiting cs) (λ k → linkK own x wC (vld x x (cellOff wC p) ⨾ k)) asIs x (taken cs) qs leaf
    module D = D′ 0

    -- (the null that ends the walk: owned, the link of the first node met, a null too)
    stopK : Bool → VCode ℕ → VCode ℕ
    stopK true  k = vpush l ⨾ k
    stopK false k = vtag t nullTag ⨾ vpush t ⨾ k

    entryC nextC : VCode ℕ
    entryC = brt x D.afterL [] 0 []
    nextC  = D.nextC

    -- `first`: what is computed before the first node
    blocks : (VCode ℕ → VCode ℕ) → VCode ℕ → List (VBlock ℕ)
    blocks first nodeC =
      D.blocks (λ n → rootK own x wC (first (stopK own (jmp n [])))) [] nodeC (freeK own x wC (ret rs)) ++ vblock [] (ret rs) ∷ []

  module TreeSumCode (own : Bool) (x wC p : ℕ) (qs : List ℕ) (add : Sig) where
    open TreeNames x
    open module D = TreeRead own x wC p qs [] noLeaf (acc ∷ []) using (nextC)

    loads : List ℕ → VCode ℕ → VCode ℕ
    loads []       k = k
    loads (i ∷ is) k = vld (flds + i) x (cellOff wC i) ⨾ loads is k

    -- a node's terms taken in, then `k`: each term added into the sum in place (`acc := add (v , acc)`, the hand's
    -- `addq V(%rdi), %rax`: the emitter takes a word loaded once as the add's operand)
    -- (`termAt`: one term's code, `e`'s, then the rest's; named, so that a proof inverts it)
    terms : List SV → ℕ → (ℕ → VCode ℕ) → Maybe (VCode ℕ × ℕ)
    termAt : SV → List SV → (ℕ → VCode ℕ) → Maybe Code → Maybe (VCode ℕ × ℕ)
    terms []       fr k = just (k fr , fr)
    terms (e ∷ es) fr k = termAt e es k (svCE e (envF flds) fr)
    termAt e es k (just (is , (v ∷ []) , fr)) =
      Data.Maybe.map (λ q → loads (readsF e []) (seqI is (vop add (v ∷ acc ∷ []) (acc ∷ []) ⨾ proj₁ q)) , proj₂ q) (terms es fr k)
    {-# CATCHALL #-}
    termAt e es k m = nothing

    -- the function, its parameters given
    fn : ℕ → Nm → ℕ → List SV → Maybe (VFun ℕ)
    fn j ps n es = Data.Maybe.map (λ q → mkFun (e-fn (nameOf j)) ps (vlit {b = int} acc (+_ zero) ⨾ D.entryC , st (proj₂ q) (D.blocks asIs (proj₁ q))))
                                  (terms es (flds + n) (λ _ → nextC))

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
    -- (the in-place write's parts, named for the map's proofs: the own words changed, the children moved, the fields
    -- read, each changed word's code and store then the moves)
    changed : List (ℕ × SV)
    changed = Data.List.filterᵇ (λ w → Data.Bool.not (isField (proj₁ w) (proj₂ w))) words

    moved : List ℕ
    moved = Data.List.map src (Data.List.filterᵇ (λ i → Data.Bool.not (src i ≡ᵇ i)) (p ∷ qs))

    reads : List (ℕ × SV) → List ℕ
    reads = Data.List.foldl (λ rs w → readsF (proj₂ w) rs) []

    goW : List (ℕ × SV) → ℕ → Gen′
    goW []             fr = just (Data.List.map (λ i → vst x (off i) (flds + src i)) (Data.List.filterᵇ (λ i → Data.Bool.not (src i ≡ᵇ i)) (p ∷ qs)) , fr)
    goW ((i , e) ∷ ws) fr = put x i (svCE e (envF flds) fr) (goW ws)

    inPlace : List ℕ → ℕ → Gen′
    inPlace have fr = Data.Maybe.map (λ q → loads (missing have (reads changed)) ++ loads moved ++ proj₁ q , proj₂ q) (goW changed fr)

    -- into the copy `m`: each word as it is come to
    intoCopy : List ℕ → List (ℕ × SV) → ℕ → Gen′
    intoCopy have []             fr = just ([] , fr)
    intoCopy have ((i , e) ∷ ws) fr =
      Data.Maybe.map (λ q → loads (missing have (readsF e [])) ++ proj₁ q , proj₂ q)
                     (put m i (svCE e (envF flds) fr) (intoCopy (have ++ readsF e []) ws))

    -- the address of the word of cell `c` for field `q`, pushed (at offset `o`: named for the lent copy's proof)
    pushAt : ℕ → ℕ → VCode ℕ → VCode ℕ
    pushAt c zero    k = vpush c ⨾ k
    pushAt c (suc o) k = vaddr t c (suc o) ⨾ vpush t ⨾ k

    pushAddr : ℕ → ℕ → VCode ℕ → VCode ℕ
    pushAddr c q k = pushAt c (off q) k

    -- a test `g`'s two ways, kept or cut
    way : Bool → ℕ → ℕ → ℕ → VCode ℕ
    way true  g keepL cutL = brt g cutL [] keepL []
    way false g keepL cutL = brt g keepL [] cutL []

    bs : List (VCode ℕ) → List (VBlock ℕ)
    bs = Data.List.map (vblock [])

    fun : ℕ → Nm → VCode ℕ → ℕ → List (VBlock ℕ) → VFun ℕ
    fun j ps e fr blocks = mkFun (e-fn (nameOf j)) ps (e , st fr blocks)

    -- an owned node's children, where the node's words are written already: child `q` into `y`
    childK : ℕ → ℕ → VCode ℕ → VCode ℕ
    childK y q k = if src q ≡ᵇ q then vld y x (off q) ⨾ k else vmov y (flds + src q) ⨾ k

    -- ★ OWNED, every node kept (bench/cata/hand/tree-map.s, tree-mirror.s, at CHAIN): the waiting children pushed
    -- (the owned map's walk and its function at the fields' code, named, so that a proof inverts it: the other tree
    -- walks, map B)
    module MapD = TreeDown x 0 0 (apart t (childK t) (λ q k → vpush t ⨾ k)) (childK x p) asIs x nothing qs noLeaf

    mapStart : ℕ → VCode ℕ
    mapStart n = vmov m x ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp n []

    mapBlocks : List (VIns ℕ) → List (VBlock ℕ)
    mapBlocks is = MapD.blocks mapStart [] (seqI is MapD.nextC) (ret (m ∷ [])) ++ bs (ret (x ∷ []) ∷ [])

    mapFun : ℕ → Nm → List (VIns ℕ) × ℕ → VFun ℕ
    mapFun j ps (is , fr) = fun j ps (brt x MapD.afterL [] 0 []) fr (mapBlocks is)

    mapOwned : ℕ → Nm → Maybe (VFun ℕ)
    mapOwned j ps = Data.Maybe.map (mapFun j ps) (inPlace [] (flds + wC))

    -- ★ OWNED, under a test (tree-prune.s at CHAIN): a waiting child is pushed as its link's address, so that a cut one
    -- is nulled there. A cut tree is freed by the walk again (`F`), in line, over a null of its own. The root has no link:
    -- it is tested before the loop. The waiting child is tested in a name of its own (the function's first free), used
    -- there alone: the emitter tests the word where it lies (the hand's `cmpq $0, R(%rdi)`)
    -- (its blocks, named, so that a proof inverts them: the other tree walks, prune B)
    module Prune (c : SV) (inr : Bool) where
      module D (u : ℕ) = TreeDown x 0 1 (apart u (childK u) (pushAddr x)) (λ k → vaddr h x (off p) ⨾ childK x p k) asIs
                                  h (just (λ k → vld x h 0 ⨾ k)) qs noLeaf
      nullL′ rcutL cutL freeL : ℕ
      nullL′ = D.afterL 0 ; rcutL = suc nullL′ ; cutL = suc rcutL ; freeL = suc cutL
      module F = TreeRead.D′ true x wC p qs [] noLeaf [] freeL

      -- the tests' loads, then the test's code
      tests : List (VIns ℕ) → List (VIns ℕ)
      tests ts = loads (readsF c []) ++ ts

      -- (the root's test `rs`, the loop's again under names of its own: an op takes a literal in line where the
      -- literal's name is used once)
      pruneFun : ℕ → Nm → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) × ℕ → VFun ℕ
      pruneFun j ps rs rg ts g (is , fr) = fun j ps (brt x nullL′ [] 0 []) (suc fr)
        (Du.blocks (λ n → vmov m x ⨾ vtag t nullTag ⨾ vpush t ⨾ seqI (tests rs) (way inr rg n rcutL))
                  (seqI (tests ts) (way inr g Du.nodeL cutL) ∷ [])
                  (seqI is Du.nextC) (ret (m ∷ []))
         ++ bs ( ret (x ∷ [])
               ∷ (vtag m nullTag ⨾ jmp freeL [])
               ∷ (vtag t nullTag ⨾ vst h 0 t ⨾ jmp freeL []) ∷ [])
         ++ F.blocks (λ n → vmov r x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp n []) [] F.nextC (vfreec l r wC ⨾ jmp Du.popL []))
        where
          module Du = D fr

    pruneOwned : ℕ → Nm → SV → Bool → Maybe (VFun ℕ)
    pruneOwned j ps c inr =
      code1 (svCE c (envF flds) (flds + wC)) λ rs rg fr →
      code1 (svCE c (envF flds) fr) λ ts g fr′ →
      Data.Maybe.map (Prune.pruneFun c inr j ps rs rg ts g) (inPlace (readsF c []) fr′)

    -- ★ BORROWED (tree-common.s `copyT` at COPYLOOP; tree-map.s, tree-mirror.s, tree-prune.s at CHAIN): a node's copy is
    -- written into the hole `h` its parent left. A child that waits does so in the copy's own word for it, whose address
    -- is pushed where the child is not null. Then on to the first child, its hole the copy's word for it, or where it is
    -- null to the last hole pushed, whose word is the child. The root's copy waits under the null that ends the walk.
    -- A test comes before a node's copy; a cut node's hole is nulled.
    -- (D833 option a: words pushed, so a copy's block is asked of the stack pointer (`vbumpt`: popped from its list, else
    -- bumped below the stack pointer, the hand's `ALLOC3`), and the frontier of the limit once, where the walk ends (`vfits`))
    -- (the lent copy's walk, its first block, its function at the tests, the root's label and the blocks after, named,
    -- so that a proof inverts them: the other tree walks, map B, lent)
    module CopyD (hs : ℕ) = TreeDown x 0 hs (apart t (λ q k → vld t x (off (src q)) ⨾ vst m (off q) t ⨾ k) (pushAddr m))
                                     (λ k → vaddr h m (off p) ⨾ vld x x (off (src p)) ⨾ k) (λ k → vst h 0 x ⨾ k)
                                     h (just (λ k → vld x h 0 ⨾ k)) qs noLeaf

    copyStart : ℕ → VCode ℕ
    copyStart n = vbumpt m wC ⨾ vpush m ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp n []

    -- `tests`: the blocks before a node's copy, `root`: the first label, `more`: the blocks after
    copyMk : ℕ → Nm → (tests : List (VCode ℕ)) → (root : ℕ) → List (VCode ℕ) → List (VIns ℕ) × ℕ → VFun ℕ
    copyMk j ps tests rootL more (is , fr) = fun j ps (brt x W.afterL [] rootL []) fr
      (W.blocks copyStart
                (tests ++ (vbumpt m wC ⨾ vst h 0 m ⨾ jmp W.nodeL []) ∷ [])
                (seqI is W.nextC) (vpop m ⨾ vfits ⨾ ret (m ∷ []))
       ++ bs (ret (x ∷ []) ∷ more))
      where module W = CopyD (suc (Data.List.length tests))

    -- (every node kept: the lent map's, and the lent mirror's)
    copyFun : ℕ → Nm → List (VIns ℕ) × ℕ → VFun ℕ
    copyFun j ps = copyMk j ps [] 0 []

    -- ★ BORROWED, under a test (tree-prune.s at CHAIN, borrowed): the test before a node's copy (block 1, its kept side
    -- the copy's head block), a cut node's hole nulled (`cutL`: the null to the pop block, which stores it); the root's
    -- test before its copy (`rtestL`, its kept side the start block), a cut root the null returned (`rcutL`)
    -- (its blocks, named, so that a proof inverts them: the other tree walks, lent prune B)
    module PruneB (c : SV) (inr : Bool) where
      module W = CopyD 2
      rtestL cutL rcutL : ℕ
      rtestL = suc W.afterL ; cutL = suc rtestL ; rcutL = suc cutL
      test : List (VIns ℕ) → ℕ → ℕ → ℕ → VCode ℕ
      test ts g keepL cL = seqI (loads (readsF c []) ++ ts) (way inr g keepL cL)
      more : List (VIns ℕ) → ℕ → List (VCode ℕ)
      more rs rg = test rs rg 0 rcutL ∷ (vtag x nullTag ⨾ jmp W.popL []) ∷ (vtag x nullTag ⨾ ret (x ∷ [])) ∷ []
      pruneBFun : ℕ → Nm → List (VIns ℕ) → ℕ → List (VIns ℕ) → ℕ → List (VIns ℕ) × ℕ → VFun ℕ
      pruneBFun j ps rs rg ts g = copyMk j ps (test ts g 2 cutL ∷ []) rtestL (more rs rg)

    prunedCopy : ℕ → Nm → SV → Bool → Maybe (VFun ℕ)
    prunedCopy j ps c inr =
      code1 (svCE c (envF flds) (flds + wC)) λ rs rg fr →
      code1 (svCE c (envF flds) fr) λ ts g fr′ →
      Data.Maybe.map (PruneB.pruneBFun c inr j ps rs rg ts g) (intoCopy (readsF c []) words fr′)

    copied : ℕ → Nm → Maybe (SV × Bool) → Maybe (VFun ℕ)
    copied j ps nothing          = Data.Maybe.map (copyFun j ps) (intoCopy [] words (flds + wC))
    copied j ps (just (c , inr)) = prunedCopy j ps c inr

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
    -- are the element's own where they stand are left); one word's code stored, then the rest (`putW`: named, so that
    -- a proof states its step, plan 0.159 arm 5 B2)
    putF : Bool → ℕ → List ℕ → ℕ → List SV → ℕ → Put
    putW : Bool → ℕ → List ℕ → ℕ → SV → List SV → Maybe Code → Put
    putF kp c have i []       fr = just ([] , have , fr)
    putF kp c have i (e ∷ es) fr = if (if kp then isField i e else false) then putF kp c have (suc i) es fr else putW kp c have i e es (svCE e (envF flds) fr)
    putW kp c have i e es (just (is , (v ∷ []) , fr′)) =
      Data.Maybe.map (λ q → loads have (readsF e []) ++ is ++ vst c (suc i) v ∷ proj₁ q , proj₂ q)
                     (putF kp c (have ++ readsF e []) (suc i) es fr′)
    {-# CATCHALL #-}
    putW kp c have i e es k = nothing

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
        mk (is , fr) = if inpl then inPlaceF is fr else if own then fun j ps fr
          ( when chain (vmov x₀ x ∷ []) (jmp firstL [])
          ∷ ret [] ∷ ret []
          ∷ firstC (jmp bodyL [])
          ∷ when chain (vmov z x ∷ []) (seqI is (brt x endL [] lk []))
          ∷ ret []
          ∷ linkC (jmp bodyL [])
          ∷ ret []
          ∷ ends (Data.Bool.not inpl))
          else freshF is fr
          where
            -- ★ in place (bench/cata/hand/list-map.s): 0 the first cell kept, falling into 1 the round, whose test is one
            -- branch back, falling into 2 the end; 3 nil. Every way out returns the one word.
            inPlaceF : List (VIns ℕ) → ℕ → VFun ℕ
            inPlaceF is fr = mkFun (e-fn (nameOf j)) ps
              (brt x 3 [] 0 [] , st fr (Data.List.map (vblock [])
                 ( (vmov r x ⨾ jmp 1 [])
                 ∷ seqI is (brt x 2 [] 1 [])
                 ∷ ret (r ∷ [])
                 ∷ ret (x ∷ []) ∷ [])))
            -- ★ (plan 0.159 arm 6) lent, destination passing (bench/cata/hand/list-map.s's borrowed loop): 0 the first
            -- cell, the answer, on to 2; 1 a later cell, linked from the one before, falling into 2 the round, whose test
            -- is one branch back to 1, falling into 3 the end: the last cell's link nil; 4 nil.
            freshF : List (VIns ℕ) → ℕ → VFun ℕ
            freshF is fr = mkFun (e-fn (nameOf j)) ps
              (brt x 4 [] 0 [] , st fr (Data.List.map (vblock [])
                 ( (valloc m wO ⨾ vmov r m ⨾ jmp 2 [])
                 ∷ (valloc t wO ⨾ vst m cellLink t ⨾ vmov m t ⨾ jmp 2 [])
                 ∷ seqI is (brt x 3 [] 1 [])
                 ∷ (vtag t nullTag ⨾ vst m cellLink t ⨾ ret (r ∷ []))
                 ∷ ret (x ∷ []) ∷ [])))

    -- ★ C12 (bench/cata/hand/list-mapb.s): an element's work that asks tests. Each side ends in the step itself, so a
    -- round takes one jump back and no join; the sides' blocks stand after the others, from `lab` on. In place, a side
    -- has an end of its own to fall into, and its one written word goes by the name its element was read into (`w`)
    work : Work → List ℕ → ℕ → ℕ → Maybe (VCode ℕ × List (VCode ℕ) × ℕ)
    work (write cs) have fr lab = Data.Maybe.map (λ q → side inpl (by (readsAll cs) (proj₁ q)) (proj₂ q)) (body false have cs fr)
      where
        into : ℕ → List (VIns ℕ) → List (VIns ℕ)
        into w []                = []
        into w (vst c k v ∷ is)  = if w ≡ᵇ v then vst c k v ∷ is else vmov w v ∷ vst c k w ∷ is
        {-# CATCHALL #-}
        into w (i ∷ is)          = i ∷ into w is
        stores : List (VIns ℕ) → ℕ
        stores []               = 0
        stores (vst c k v ∷ is) = suc (stores is)
        {-# CATCHALL #-}
        stores (i ∷ is)         = stores is
        by : List ℕ → List (VIns ℕ) → List (VIns ℕ)
        by (i ∷ []) is = if (if inpl then stores is ≡ᵇ 1 else false) then into (flds + i) is else is
        {-# CATCHALL #-}
        by rs is       = is
        side : Bool → List (VIns ℕ) → ℕ → VCode ℕ × List (VCode ℕ) × ℕ
        side true  is fr = seqI is (brt x lab [] bodyL []) , ret (r ∷ []) ∷ [] , fr
        side false is fr = seqI is (brt x endL [] linkL []) , [] , fr
    work (branch c a b) have fr lab = tests (svCE c (envF flds) fr)
      where
        reads : List ℕ
        reads = readsF c []
        tests : Maybe Code → Maybe (VCode ℕ × List (VCode ℕ) × ℕ)
        tests (just (is , (g ∷ []) , fr′)) =
          work a (have ++ reads) fr′ (2 + lab) Data.Maybe.>>= λ p →
          Data.Maybe.map (λ q → seqI (loads have reads ++ is) (brt g lab [] (suc lab) [])
                              , proj₁ p ∷ proj₁ q ∷ proj₁ (proj₂ p) ++ proj₁ (proj₂ q) , proj₂ (proj₂ q))
                         (work b (have ++ reads) (proj₂ (proj₂ p)) (2 + lab + length (proj₁ (proj₂ p))))
        {-# CATCHALL #-}
        tests m = nothing

    branching : ℕ → Nm → Work → Maybe (VFun ℕ)
    branching j ps w = Data.Maybe.map mk (work w [] (flds + wI) (suc nullL′))
      where
        mk : VCode ℕ × List (VCode ℕ) × ℕ → VFun ℕ
        mk (c , more , fr) = fun j ps fr
          (( when chain (vmov x₀ x ∷ []) (jmp firstL [])
           ∷ ret [] ∷ ret []
           ∷ firstC (jmp bodyL [])
           ∷ when chain (vmov z x ∷ []) c
           ∷ ret []
           ∷ linkC (jmp bodyL [])
           ∷ ret []
           ∷ ends (Data.Bool.not inpl)) ++ more)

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
  listLoop own j x ps F (μt F′) (just (lwork w)) =
    if (cellW (muLay F) (wsz (LF∙ F (μt F))) ≡ᵇ suc (wordsL F)) Data.Bool.∧ (wO ≡ᵇ suc (firstW w))
    then ListWriteCode.branching own x (suc (wordsL F)) wO j ps w else nothing
    where
      wO : ℕ
      wO = cellW (muLay F′) (wsz (LF∙ F′ (μt F′)))
      wordsL : LF → ℕ
      wordsL (Kone ⊕f (G ⊗f Idf)) = proj₂ (layIn G 0)
      {-# CATCHALL #-}
      wordsL G                    = 0
      firstW : Work → ℕ
      firstW (write (fs ∷ css)) = length fs
      firstW (write [])         = 0
      firstW (branch c a b)     = firstW a
  {-# CATCHALL #-}
  listLoop own j x ps F A m = nothing

  -- (D822) a cell word's load sunk to just before the first instruction that reads it, so that a word read once is
  -- loaded where the op that reads it can take it from memory (`Emit`'s load-and-op fusion); the code between is an
  -- expression's (`svCE`: literals and pure ops), which writes no memory. Every loop's (the tree recursion's node, the
  -- walk's step: plan 0.159 arm 3)
  readsS : VIns ℕ → List ℕ
  readsS (vop s as rs) = as
  readsS (vmov d s)    = s ∷ []
  {-# CATCHALL #-}
  readsS i             = []

  ldToS : VIns ℕ → ℕ
  ldToS (vld d p k) = d
  {-# CATCHALL #-}
  ldToS i           = 0

  wantS? : VIns ℕ → VIns ℕ → Bool
  wantS? i l = any (ldToS l ≡ᵇ_) (readsS i)

  sinkS : List (VIns ℕ) → List (VIns ℕ) → List (VIns ℕ)
  sinkS ls []       = ls
  sinkS ls (i ∷ is) = Data.List.filterᵇ (wantS? i) ls ++ i ∷ sinkS (Data.List.filterᵇ (λ l → Data.Bool.not (wantS? i l)) ls) is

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

    -- (the node's words loaded into names from `fb`: `sym`, or on a null child's path fresh ones, so that a word read
    -- once on each path is read once in its name)
    env : ℕ → List ℕ → ℕ → Maybe ℕ
    env fb hs v = if v <ᵇ a₀ then just (fb + v) else (if v <ᵇ b₀ then just (sym + v) else heldAt hs (v ∸ b₀))

    Words : Set
    Words = Maybe (List (VIns ℕ) × List ℕ × ℕ)

    -- (D822) a node word's load sunk (`sinkS`)
    wanted? : VIns ℕ → VIns ℕ → Bool
    wanted? = wantS?

    sinkL : List (VIns ℕ) → List (VIns ℕ) → List (VIns ℕ)
    sinkL = sinkS

    -- each expression's word in a name, the node's words loaded as they are come to (`have`: those loaded)
    -- (the node's words an expression reads first: not yet loaded)
    newOf : List ℕ → SV → List ℕ
    newOf have e = Data.List.filterᵇ (λ i → (i <ᵇ a₀) Data.Bool.∧ Data.Bool.not (any (i ≡ᵇ_) have)) (readsF e [])

    words : ℕ → List ℕ → List ℕ → List SV → ℕ → Words
    oneW : ℕ → List ℕ → List ℕ → SV → List SV → Maybe Code → Words
    words fb hs have []       fr = just ([] , [] , fr)
    words fb hs have (e ∷ es) fr = oneW fb hs have e es (svCE e (env fb hs) fr)
    oneW fb hs have e es (just (is , (v ∷ []) , fr′)) =
      Data.Maybe.map (λ q → sinkL (Data.List.map (λ i → vld (fb + i) x (cellOff wC i)) (newOf have e)) is ++ proj₁ q , v ∷ proj₁ (proj₂ q) , proj₂ (proj₂ q))
                     (words fb hs (have ++ newOf have e) es fr′)
    {-# CATCHALL #-}
    oneW fb hs have e es m = nothing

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

    -- (a symbol held already is read from its held word)
    sameH : SV → SV → Bool
    sameH (sv-var i) u = isField i u
    {-# CATCHALL #-}
    sameH v          u = Data.Bool.false

    heldIx : SV → ℕ → List SV → Maybe ℕ
    heldIx v k []       = nothing
    heldIx v k (u ∷ hs) = if sameH v u then just k else heldIx v (suc k) hs

    holdAt : SV → List SV → Maybe ℕ → Cut
    holdAt v hs (just k) = sv-var (b₀ + k) , hs
    holdAt v hs nothing  = sv-var (b₀ + length hs) , hs ++ v ∷ []

    hold : SV → List SV → Cut
    hold v hs = holdAt v hs (heldIx v 0 hs)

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

    -- child `k`'s blocks: its fold called, or nil's answer; then on
    callL nilL nextL : ℕ → ℕ
    callL k = 3 * k ; nilL k = suc (3 * k) ; nextL k = 2 + 3 * k

    test : ℕ → ℕ → VCode ℕ
    test k i = brt (sym + i) (nilL k) [] (callL k) []

    -- (D822) child `k` (field `i`) tested where it lies: its word loaded into `t` for the branch alone (where the arch
    -- reads memory, `cmpq $0` on the word), loaded again into the call's argument on the call's path (`ldK`)
    testM : ℕ → ℕ → ℕ → VCode ℕ
    testM k i t = vld t x (cellOff wC i) ⨾ brt t (nilL k) [] (callL k) []

    ldK : ℕ → VCode ℕ → VCode ℕ
    ldK i c = vld (sym + i) x (cellOff wC i) ⨾ c

    moves : List ℕ → List ℕ → List (VIns ℕ)
    moves ds ss = Data.List.zipWith vmov ds ss

    -- ★ D822: A NULL CHILD'S ANSWER FOLDED. On child `k`'s nil path its answer is nil's words (`subK`), and an
    -- expression over it folds by the laws of the integer add and multiply at 0 (x + 0 = x, x * 0 = 0: two's
    -- complement keeps them). Every greatest subterm that reads child `k` and folds so to one word (a symbol or a
    -- literal) is a CUT: the code past the child's join reads the cuts' names, which the call's path computes and the
    -- nil path moves its folded words to. (A child's answer word that is in no such subterm is its own cut: then the
    -- nil path moves nil's answer, the code before D822.)
    nilW : ℕ → SV
    nilW j = Data.Maybe.fromMaybe (sv-lit {int} (+ 0)) (Data.List.head (Data.List.drop j nils))

    ofK : ℕ → ℕ → Bool
    ofK k v = Data.Bool.not (v <ᵇ a₀ + k * w) Data.Bool.∧ (v <ᵇ a₀ + suc k * w)

    subK : ℕ → SV → SV
    subK k (sv-var v)    = if ofK k v then nilW (v ∸ (a₀ + k * w)) else sv-var v
    subK k (sv-pair a b) = sv-pair (subK k a) (subK k b)
    subK k (sv-op s a)   = sv-op s (subK k a)
    {-# CATCHALL #-}
    subK k v             = v

    readsK : ℕ → SV → Bool
    readsK k (sv-var v)    = ofK k v
    readsK k (sv-pair a b) = readsK k a Data.Bool.∨ readsK k b
    readsK k (sv-op s a)   = readsK k a
    {-# CATCHALL #-}
    readsK k v             = Data.Bool.false

    zero? wordV : SV → Bool
    zero? (sv-lit {int} (+ 0)) = Data.Bool.true
    {-# CATCHALL #-}
    zero? v                    = Data.Bool.false
    wordV (sv-var v) = Data.Bool.true
    wordV (sv-lit l) = Data.Bool.true
    {-# CATCHALL #-}
    wordV v          = Data.Bool.false

    foldOp : Sig → SV → SV
    foldOp s (sv-pair a b) =
      if isAdd s Data.Bool.∧ zero? a then b
      else (if isAdd s Data.Bool.∧ zero? b then a
      else (if isMul s Data.Bool.∧ (zero? a Data.Bool.∨ zero? b) then sv-lit {int} (+ 0) else sv-op s (sv-pair a b)))
    {-# CATCHALL #-}
    foldOp s a = sv-op s a

    fold0 : SV → SV
    fold0 (sv-op s a)   = foldOp s (fold0 a)
    fold0 (sv-pair a b) = sv-pair (fold0 a) (fold0 b)
    {-# CATCHALL #-}
    fold0 v             = v

    nilOf : ℕ → SV → SV
    nilOf k e = fold0 (subK k e)

    -- (an integer add or multiply's node word, read where it lies, second: a two-address op's answer cannot share its
    -- second operand's register, so the answer takes the first's and the word's load folds into the op)
    fieldV : SV → Bool
    fieldV (sv-var v) = v <ᵇ a₀
    {-# CATCHALL #-}
    fieldV e          = Data.Bool.false

    swapF : Sig → SV → SV → SV
    swapF s a b = if (isAdd s Data.Bool.∨ isMul s) Data.Bool.∧ fieldV a Data.Bool.∧ Data.Bool.not (fieldV b)
                  then sv-op s (sv-pair b a) else sv-op s (sv-pair a b)

    fieldsLast : SV → SV
    fieldsLast (sv-op s (sv-pair a b)) = swapF s (fieldsLast a) (fieldsLast b)
    {-# CATCHALL #-}
    fieldsLast (sv-op s a)             = sv-op s (fieldsLast a)
    fieldsLast (sv-pair a b)           = sv-pair (fieldsLast a) (fieldsLast b)
    {-# CATCHALL #-}
    fieldsLast e                       = e

    -- an expression with its cuts for child `k` replaced by symbols from `bs`, and the cuts
    -- (`hb`: at the last child's join, where the held words are popped into fresh names on the call's path, a held word
    -- read past the join is a cut too: its own word on either path)
    readsH : SV → Bool
    readsH (sv-var v)    = Data.Bool.not (v <ᵇ b₀)
    readsH (sv-pair a b) = readsH a Data.Bool.∨ readsH b
    readsH (sv-op s a)   = readsH a
    {-# CATCHALL #-}
    readsH v             = Data.Bool.false

    cutsAt : Bool → ℕ → SV → Bool
    cutsAt hb k e = readsK k e Data.Bool.∨ (hb Data.Bool.∧ readsH e)

    cutK cutIn : Bool → ℕ → ℕ → SV → List SV → SV × List SV
    cutK hb k bs e cs = if Data.Bool.not (cutsAt hb k e) then (e , cs)
                     else (if wordV (nilOf k e) then (sv-var (bs + length cs) , cs ++ e ∷ []) else cutIn hb k bs e cs)
    pairR : SV → SV × List SV → SV × List SV
    pairR a′ (b′ , cs) = sv-pair a′ b′ , cs
    opR : Sig → SV × List SV → SV × List SV
    opR s (a′ , cs) = sv-op s a′ , cs
    cutP : Bool → ℕ → ℕ → SV → SV × List SV → SV × List SV
    cutP hb k bs b (a′ , cs) = pairR a′ (cutK hb k bs b cs)
    cutIn hb k bs (sv-pair a b) cs = cutP hb k bs b (cutK hb k bs a cs)
    cutIn hb k bs (sv-op s a)   cs = opR s (cutK hb k bs a cs)
    {-# CATCHALL #-}
    cutIn hb k bs e             cs = sv-var (bs + length cs) , cs ++ e ∷ []

    consR : SV → List SV × List SV → List SV × List SV
    consR e (es , cs) = e ∷ es , cs
    cutsK : Bool → ℕ → ℕ → List SV → List SV → List SV × List SV
    cutsKs : Bool → ℕ → ℕ → List SV → SV × List SV → List SV × List SV
    cutsK hb k bs []       cs = [] , cs
    cutsK hb k bs (e ∷ es) cs = cutsKs hb k bs es (cutK hb k bs e cs)
    cutsKs hb k bs es (e′ , cs) = consR e′ (cutsK hb k bs es cs)

    -- (`pick`: a side is computed past the join on its own path only, so only what the join must carry is cut (the
    -- child's answer, a held word), never an expression over it; a word cut twice is one name)
    idxV : ℕ → ℕ → List SV → Maybe ℕ
    idxV v j []              = nothing
    idxV v j (sv-var u ∷ cs) = if u ≡ᵇ v then just j else idxV v (suc j) cs
    {-# CATCHALL #-}
    idxV v j (e ∷ cs)        = idxV v (suc j) cs

    cutLeaf : ℕ → SV → List SV → SV × List SV
    cutLeaf bs (sv-var v) cs = Data.Maybe.maybe′ (λ j → sv-var (bs + j) , cs) (sv-var (bs + length cs) , cs ++ sv-var v ∷ []) (idxV v 0 cs)
    {-# CATCHALL #-}
    cutLeaf bs e          cs = sv-var (bs + length cs) , cs ++ e ∷ []

    cutX cutXIn : ℕ → ℕ → SV → List SV → SV × List SV
    cutX k bs e cs = if Data.Bool.not (cutsAt Data.Bool.true k e) then (e , cs) else cutXIn k bs e cs
    cutXP : ℕ → ℕ → SV → SV × List SV → SV × List SV
    cutXP k bs b (a′ , cs) = pairR a′ (cutX k bs b cs)
    cutXIn k bs (sv-pair a b) cs = cutXP k bs b (cutX k bs a cs)
    cutXIn k bs (sv-op s a)   cs = opR s (cutX k bs a cs)
    {-# CATCHALL #-}
    cutXIn k bs e             cs = cutLeaf bs e cs

    cutsX : ℕ → ℕ → List SV → List SV → List SV × List SV
    cutsXs : ℕ → ℕ → List SV → SV × List SV → List SV × List SV
    cutsX k bs []       cs = [] , cs
    cutsX k bs (e ∷ es) cs = cutsXs k bs es (cutX k bs e cs)
    cutsXs k bs es (e′ , cs) = consR e′ (cutsX k bs es cs)

    -- child `k`'s join over the expressions `es` (held names `hs₀` before it): the call path's code (the cuts into
    -- their names), the nil path's (its folded words, moved to them), the code past the join and its names
    Join : Set
    Join = Maybe (List (VIns ℕ) × List (VIns ℕ) × List (VIns ℕ) × List ℕ × ℕ)

    -- (the join's names: a cut whose nil word is a held word's name is joined in that name, so the nil path moves
    -- nothing (the held word is dead on the call's path, popped into a fresh name there); else the call path's; a move
    -- of a name to itself is none)
    joinN : List ℕ → List ℕ → List ℕ → List ℕ
    joinN hsN cN nN = Data.List.zipWith (λ c n → if any (n ≡ᵇ_) hsN then n else c) cN nN

    moves′ : List ℕ → List ℕ → List (VIns ℕ)
    moves′ ds ss = moves (Data.List.map proj₁ (Data.List.filterᵇ (λ p → Data.Bool.not (proj₁ p ≡ᵇ proj₂ p)) (Data.List.zip ds ss)))
                         (Data.List.map proj₂ (Data.List.filterᵇ (λ p → Data.Bool.not (proj₁ p ≡ᵇ proj₂ p)) (Data.List.zip ds ss)))

    joinT : List (VIns ℕ) × List ℕ × ℕ → List (VIns ℕ) × List ℕ × ℕ → List ℕ → List (VIns ℕ) × List (VIns ℕ) × List ℕ
    joinT c n t = proj₁ c ++ moves′ t (proj₁ (proj₂ c)) , proj₁ n ++ moves′ t (proj₁ (proj₂ n)) , t

    joinR : List (VIns ℕ) × List (VIns ℕ) × List ℕ → List (VIns ℕ) × List ℕ × ℕ → List (VIns ℕ) × List (VIns ℕ) × List (VIns ℕ) × List ℕ × ℕ
    joinR j r = proj₁ j , proj₁ (proj₂ j) , proj₁ r , proj₁ (proj₂ r) , proj₂ (proj₂ r)

    joinW : List ℕ → List SV → ℕ → List (VIns ℕ) × List (VIns ℕ) × List ℕ → Join
    joinW hsN rs fr j = Data.Maybe.map (joinR j) (words sym (hsN ++ proj₂ (proj₂ j)) [] rs fr)

    -- (the held words' names: `hsC` on the call's path, popped there; `hsN` on the nil path)
    joinC : ℕ → List ℕ → List ℕ → List SV × List SV → ℕ → Join
    joinC k hsC hsN (rs , cs) fr =
      words sym hsC [] (Data.List.map fieldsLast cs) fr Data.Maybe.>>= λ c →
      words (proj₂ (proj₂ c)) hsN [] (Data.List.map (nilOf k) cs) (proj₂ (proj₂ c) + wC) Data.Maybe.>>= λ n →
      joinW hsN rs (proj₂ (proj₂ n)) (joinT c n (joinN hsN (proj₁ (proj₂ c)) (proj₁ (proj₂ n))))

    joinK : Bool → ℕ → List ℕ → List ℕ → List SV → ℕ → Join
    joinK hb k hsC hsN es fr = joinC k hsC hsN (cutsK hb k (b₀ + length hsN) es []) fr

    -- (fresh names `fr …`; a pushed name popped into a fresh one, so it is dead across the call, and moved back where
    -- the code past the join reads the old name on both paths)
    freshL : ℕ → ℕ → List ℕ
    freshL fr n = Data.List.map (λ j → fr + j) (Data.List.upTo n)

    popsTo : List ℕ → List ℕ → VCode ℕ → VCode ℕ
    popsTo ns fs k = pops fs (seqI (moves ns fs) k)

    Kids : Set
    Kids = Maybe (VCode ℕ × List (VCode ℕ) × ℕ)

    -- the last child (field `i`), the held names `hs`: owned, the node read and freed (a chain of one block, D633)
    -- before the test; else tested where it lies
    lastT : ℕ → ℕ → ℕ → VCode ℕ
    lastT k i t = if own then vld (sym + i) x (cellOff wC i) ⨾ vfreec x x wC ⨾ test k i else testM k i t
    lastL : ℕ → VCode ℕ → VCode ℕ
    lastL i c = if own then c else ldK i c

    -- (a nil path with no code: the call's path joins through its block, so neither jumps where the blocks are laid out
    -- call, nil, on)
    joinL : ℕ → List (VIns ℕ) → ℕ
    joinL k []      = nilL k
    joinL k (i ∷ _) = nextL k

    lastJ : ℕ → ℕ → List ℕ → List ℕ → Join → Kids
    lastJ k i hs hs′ (just (cc , nc , rc , rn , fr)) =
      just (lastT k i fr
           , keeps hs (lastL i (vcallt g (sym + i ∷ []) (ans k) ⨾ pops hs′ (seqI cc (jmp (joinL k nc) []))))
             ∷ seqI nc (jmp (nextL k) []) ∷ seqI rc (ret rn) ∷ []
           , suc fr)
    lastJ k i hs hs′ nothing = nothing

    -- (`pick`: the join computes the test `c` only, branched on; its inl's side `a` and its inr's `b` each computed in a
    -- block of its own, after the last child's, and returned there)
    sideW : List ℕ → SV → ℕ → Maybe (VCode ℕ × ℕ)
    sideW ns e fr = Data.Maybe.map (λ w → seqI (proj₁ w) (ret (proj₁ (proj₂ w))) , proj₂ (proj₂ w)) (words sym ns [] (e ∷ []) fr)

    Sides : Set
    Sides = Maybe ((List (VIns ℕ) × List (VIns ℕ) × List (VIns ℕ) × List ℕ × ℕ) × VCode ℕ × VCode ℕ × ℕ)

    sidesOf : List ℕ → SV → SV → Join → Sides
    sidesOf ns a b (just J) =
      sideW ns a (suc (proj₂ (proj₂ (proj₂ (proj₂ J))))) Data.Maybe.>>= λ A →
      sideW ns b (proj₂ A) Data.Maybe.>>= λ B → just (J , proj₁ A , proj₁ B , proj₂ B)
    sidesOf ns a b nothing = nothing

    sidesP : List ℕ → SV → SV → SV → ℕ → List (VIns ℕ) × List (VIns ℕ) × List ℕ → Sides
    sidesP hsN a b c fr j = sidesOf (hsN ++ proj₂ (proj₂ j)) a b (joinW hsN (c ∷ []) fr j)

    joinP : ℕ → List ℕ → List ℕ → List SV × List SV → ℕ → Sides
    joinP k hsC hsN (a ∷ b ∷ c ∷ [] , cs) fr =
      words sym hsC [] (Data.List.map fieldsLast cs) fr Data.Maybe.>>= λ cw →
      words (proj₂ (proj₂ cw)) hsN [] (Data.List.map (nilOf k) cs) (proj₂ (proj₂ cw) + wC) Data.Maybe.>>= λ n →
      sidesP hsN a b c (proj₂ (proj₂ n)) (joinT cw n (joinN hsN (proj₁ (proj₂ cw)) (proj₁ (proj₂ n))))
    {-# CATCHALL #-}
    joinP k hsC hsN rc fr = nothing

    brtOn : ℕ → List ℕ → VCode ℕ
    brtOn k (c ∷ _) = brt c (3 + 3 * k) [] (4 + 3 * k) []
    brtOn k []      = ret []

    lastP : ℕ → ℕ → List ℕ → List ℕ → Sides → Kids
    lastP k i hs hs′ (just ((cc , nc , rc , rn , fr) , A , B , fr′)) =
      just (lastT k i fr
           , keeps hs (lastL i (vcallt g (sym + i ∷ []) (ans k) ⨾ pops hs′ (seqI cc (jmp (joinL k nc) []))))
             ∷ seqI nc (jmp (nextL k) []) ∷ seqI rc (brtOn k rn) ∷ A ∷ B ∷ []
           , fr′)
    lastP k i hs hs′ nothing = nothing

    lastBy : Answer → ℕ → ℕ → List ℕ → ℕ → Kids
    lastBy rets k i hs fr = lastJ k i hs (freshL fr (length hs)) (joinK Data.Bool.true k (freshL fr (length hs)) hs (proj₁ split) (fr + length hs))
    lastBy pick k i hs fr =
      lastP k i hs (freshL fr (length hs)) (joinP k (freshL fr (length hs)) hs (cutsX k (b₀ + length hs) (proj₁ split) []) (fr + length hs))

    -- the child before the last: its join is where the held words are computed
    preL : ℕ → ℕ → List ℕ → List (VIns ℕ) × List (VIns ℕ) × List (VIns ℕ) × List ℕ × ℕ → Kids → Kids
    preL k i before (cc , nc , rc , rn , fr) (just (lc , lbs , fr′)) =
      just (testM k i fr′
           , keeps (x ∷ before) (ldK i (vcallt g (sym + i ∷ []) (ans k) ⨾ popsTo (x ∷ before) (freshL (suc fr′) (suc (length before))) (seqI cc (jmp (joinL k nc) []))))
             ∷ seqI nc (jmp (nextL k) []) ∷ seqI rc lc ∷ lbs
           , suc fr′ + suc (length before))
    preL k i before j nothing = nothing

    -- an earlier child: its answer kept (pushed across the later children's calls)
    earlyK : ℕ → ℕ → List ℕ → List (VIns ℕ) × List ℕ × ℕ → Kids → Kids
    earlyK k i before z (just (rc , rbs , fr)) =
      just (testM k i fr
           , keeps (x ∷ before) (ldK i (vcallt g (sym + i ∷ []) (ans k) ⨾ popsTo (x ∷ before) (freshL (suc fr) (suc (length before))) (jmp (nextL k) [])))
             ∷ seqI (proj₁ z ++ moves (ans k) (proj₁ (proj₂ z))) (jmp (nextL k) []) ∷ rc ∷ rbs
           , suc fr + suc (length before))
    earlyK k i before z nothing = nothing

    -- the words pushed at most, and the call's own (`hn` the held words)
    room : ℕ → ℕ
    room hn = suc (suc ((length ks ∸ 2) * w) ⊔ hn)

    -- the fold's own function: nil's answer, or `g`'s
    foldFun : ℕ → Nm → Maybe (VFun ℕ)
    foldFun j ps = Data.Maybe.map (λ z → mkFun (e-fn (nameOf j)) ps
        (brt x 1 [] 0 [] , st (proj₂ (proj₂ z)) (vblock [] (vcall g (x ∷ []) (ans 0) ⨾ ret (ans 0)) ∷ vblock [] (seqI (proj₁ z) (ret (proj₁ (proj₂ z)))) ∷ [])))
      (words sym [] [] nils (sym + b₀))

  -- the node function at the answer's form `tl` (the form decides the last child's join alone: `lastBy`)
  module TreeRecFun (own : Bool) (x wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV) (tl : Answer) where
    open TreeRecCode own x wC w ks g nils nodes

    lastKid : ℕ → ℕ → List ℕ → ℕ → Kids
    lastKid k i hs fr = lastBy tl k i hs fr

    preJ : ℕ → ℕ → ℕ → List ℕ → Join → Kids
    preJ k i l before (just j) = preL k i before j (lastKid (suc k) l (proj₁ (proj₂ (proj₂ (proj₂ j)))) (proj₂ (proj₂ (proj₂ (proj₂ j)))))
    preJ k i l before nothing  = nothing

    -- the code from child `k` on, and the blocks
    fromKid : ℕ → List ℕ → List ℕ → ℕ → Kids
    fromKid k []               before fr = nothing
    fromKid k (i ∷ [])         before fr =
      words sym [] [] (proj₂ split) fr Data.Maybe.>>= λ p →
      Data.Maybe.map (λ l → seqI (proj₁ p) (proj₁ l) , proj₂ l) (lastKid k i (proj₁ (proj₂ p)) (proj₂ (proj₂ p)))
    fromKid k (i ∷ l ∷ [])     before fr = preJ k i l before (joinK Data.Bool.false k [] [] (proj₂ split) fr)
    fromKid k (i ∷ j ∷ l ∷ ls) before fr =
      words sym [] [] nils fr Data.Maybe.>>= λ z →
      earlyK k i before z (fromKid (suc k) (j ∷ l ∷ ls) (before ++ ans k) (proj₂ (proj₂ z)))

    nodeFun : Maybe (VFun ℕ)
    nodeFun =
      Data.Maybe.map (λ r → mkFun (e-fn g) (x ∷ []) (vroom (room (length (proj₂ split))) ⨾ proj₁ r , st (proj₂ (proj₂ r)) (Data.List.map (vblock []) (proj₁ (proj₂ r)))))
                     (fromKid 0 ks [] (sym + b₀))

    fns : ℕ → Nm → Maybe (List (VFun ℕ))
    fns j ps = foldFun j ps Data.Maybe.>>= λ o → Data.Maybe.map (λ i → o ∷ i ∷ []) nodeFun

  -- (a loop form's second function: a name no block has, `LinCore.Lower.nameR`)

  -- (the layer's fields' words; the code at a cell of `wC` words and the tree's children's fields `p`, `qs`)
  treeFields : LF → ℕ
  treeFields (Kone ⊕f G) = proj₂ (layIn G 0)
  {-# CATCHALL #-}
  treeFields G           = 0

  treeAt : Bool → ℕ → ℕ → Nm → LF → ℕ → List SV → List SV → Answer → ℕ → Maybe (ℕ × List ℕ) → Maybe (List (VFun ℕ))
  treeAt own j x ps F w zs cs tl wC (just (p , qs)) =
    if treeFields F ≡ᵇ wC then TreeRecFun.fns own x wC w (p ∷ Data.List.reverse qs) (nameR j) zs cs tl j ps else nothing
  treeAt own j x ps F w zs cs tl wC nothing         = nothing

  treeRecursion : Bool → ℕ → ℕ → Nm → LF → Maybe Recursion → Maybe (List (VFun ℕ))
  treeRecursion own j x ps F (just (recursion w zs cs tl)) = treeAt own j x ps F w zs cs tl (cellW (muLay F) (wsz (LF∙ F (μt F)))) (treeOf F)
  treeRecursion own j x ps F nothing = nothing

  -- ★ (plan 0.159 arm 3, foldl; C7) A FOLD INTO A FUNCTION, CALLED WITH ITS ACCUMULATOR: the walk. Its function is the
  -- fold's accumulator entry `a<j>` (`nameA j`: the fold's parameters, then the accumulator); a call of the fold followed
  -- by a call of its answer is one call of it (`lowC`'s site, `accSite`). `x` the node, `n` its fields; the step a word
  -- or a built cell, from the fields' words `flds` and the accumulator after them (the recogniser's `v n`)
  module AccWalkCode (own : Bool) (x wC n : ℕ) (A : LTy) (ac : Accum) where
    t m flds acc : ℕ
    t = suc x ; m = 2 + x ; flds = 3 + x ; acc = flds + n

    startL nodeL popL takeL endL : ℕ
    startL = 0 ; nodeL = 1 ; popL = 2 ; takeL = 3 ; endL = 4

    -- the expressions' symbols: the node's fields, then the accumulator (`n`), each in its name; no other
    envW : ℕ → Maybe ℕ
    envW i = if i <ᵇ suc n then just (flds + i) else nothing

    -- the accumulator's cell
    wA : ℕ
    wA = at A
      where
        at : LTy → ℕ
        at (μt F) = cellW (muLay F) (wsz (LF∙ F (μt F)))
        {-# CATCHALL #-}
        at B      = 0

    -- the node's words an expression reads, loaded (`have`: those already)
    has : List ℕ → ℕ → Bool
    has []       i = false
    has (h ∷ hs) i = if h ≡ᵇ i then true else has hs i

    -- (a field `i`'s load, into `flds + i`)
    ldA : ℕ → VIns ℕ
    ldA i = vld (flds + i) x (cellOff wC i)

    loads : List ℕ → List ℕ → List (VIns ℕ)
    loads have is = Data.List.map ldA (Data.List.filterᵇ (λ i → Data.Bool.not (has (n ∷ have) i)) is)

    Step′ : Set
    Step′ = Maybe (List (VIns ℕ) × ℕ)

    -- each field of the built cell, as it is come to
    fields : List ℕ → ℕ → List SV → ℕ → Step′
    fields have i []       fr = just (vmov acc m ∷ [] , fr)
    fields have i (e ∷ es) fr = svCE e envW fr Data.Maybe.>>= put
      where
        put : List (VIns ℕ) × List ℕ × ℕ → Step′
        put (is , (v ∷ []) , fr′) =
          fields (have ++ readsF e []) (suc i) es fr′ Data.Maybe.>>= λ q →
          just (loads have (readsF e []) ++ is ++ vst m (cellOff wA i) v ∷ proj₁ q , proj₂ q)
        {-# CATCHALL #-}
        put r = nothing

    -- (a built cell's block: in a walk that pushes, asked of the stack pointer — D833 option a, `vbumpt`: popped from
    -- its list, else bumped below the stack pointer, the hand's `ALLOC2`; else the allocator's)
    allocA : Bool → VIns ℕ
    allocA pushed = if pushed then vbumpt m wA else valloc m wA

    stepB : Bool → Step → ℕ → Step′
    stepB pushed (word e)   fr = svCE e envW fr Data.Maybe.>>= take
      where
        take : List (VIns ℕ) × List ℕ × ℕ → Step′
        take (is , (v ∷ []) , fr′) = just (sinkS (loads [] (readsF e [])) is ++ vmov acc v ∷ [] , fr′)
        {-# CATCHALL #-}
        take r = nothing
    stepB pushed (build es) fr = fields [] 0 es fr Data.Maybe.>>= λ q → just (allocA pushed ∷ proj₁ q , proj₂ q)

    step : Step → ℕ → Step′
    step = stepB false

    -- (a step that builds a cell bumps)
    builds : Step → Bool
    builds (build es) = true
    builds (word e)   = false

    -- (a tree's walk pushes)
    stepM : Maybe Step → ℕ → Step′
    stepM nothing  fr = just ([] , fr)
    stepM (just s) fr = stepB true s fr

    -- (owned, a tree: the node freed as a chain of one block, `vfreec x x`: its link the list's head, the head the node —
    -- the hand's `FREE3`, the node in its own register; `listLent`, never owned, frees nothing)
    freeN : VCode ℕ → VCode ℕ
    freeN k = if own then vfreec x x wC ⨾ k else k

    -- a list, owned: the first cell `f` and the last so far `l` kept, the list spliced onto the free list whole at the
    -- end (`vfreec`, the hand's `SPLICE2`, as `forward-monoid`'s loop); lent: the walk alone
    listOwn listLent : CanonicalName → List ℕ → List (VIns ℕ) × ℕ → VFun ℕ
    -- (the first and the last cell named before the step's names: the step keeps every name below its own)
    listOwn a ps q =
      let f = suc acc ; l = 2 + acc
      in mkFun (e-fn a) (ps ++ acc ∷ [])
           (brt x 3 [] 0 []
           , st (proj₂ q) (Data.List.map (vblock [])
               ( (vmov f x ⨾ jmp 1 [])
               ∷ seqI (proj₁ q) (vmov l x ⨾ vld x x (cellOff wC (Accum.second ac)) ⨾ brt x 2 [] 1 [])
               ∷ (vfreec f l wC ⨾ jmp 3 [])
               ∷ ret (acc ∷ []) ∷ [])))
    listLent a ps q =
      mkFun (e-fn a) (ps ++ acc ∷ [])
        (brt x 1 [] 0 []
        , st (proj₂ q) (Data.List.map (vblock [])
            ( seqI (proj₁ q) (vld t x (cellOff wC (Accum.second ac)) ⨾ freeN (vmov x t ⨾ brt x 1 [] 0 []))
            ∷ ret (acc ∷ []) ∷ [])))

    -- ★ (plan 0.159 arm 4, rev; bench/cata/hand/list-rev.s owned) a list, owned, whose step builds a cell of the list's
    -- own size: the cell walked is reused as the one built (D803: no observable; the walk frees every cell it walks).
    -- The next link read first; each field of the built cell written into the walked cell, but a field that is its own
    -- (`isField i`: the walked cell's field `i` into its word `i`) left as it is; the accumulator is the cell. No cell
    -- is freed, so no splice.
    reuse? : Step → Maybe (List SV)
    reuse? (build es) = if own Data.Bool.∧ (wA ≡ᵇ wC) then just es else nothing
    reuse? (word e)   = nothing

    -- the fields written into the walked cell, every word read loaded first (a store never under a read of the cell)
    fieldsR : ℕ → List SV → ℕ → Step′
    fieldsR i []       fr = just ([] , fr)
    fieldsR i (e ∷ es) fr = if isField i e then fieldsR (suc i) es fr else (svCE e envW fr Data.Maybe.>>= put)
      where
        put : List (VIns ℕ) × List ℕ × ℕ → Step′
        put (is , (v ∷ []) , fr′) =
          fieldsR (suc i) es fr′ Data.Maybe.>>= λ q → just (is ++ vst x (cellOff wA i) v ∷ proj₁ q , proj₂ q)
        {-# CATCHALL #-}
        put r = nothing

    -- the words the written fields read
    readsR : ℕ → List SV → List ℕ → List ℕ
    readsR i []       r = r
    readsR i (e ∷ es) r = readsR (suc i) es (if isField i e then r else readsF e r)

    stepR : List SV → ℕ → Step′
    stepR es fr = fieldsR 0 es fr Data.Maybe.>>= λ q → just (loads [] (readsR 0 es []) ++ proj₁ q , proj₂ q)

    listReuse : CanonicalName → List ℕ → List (VIns ℕ) × ℕ → VFun ℕ
    listReuse a ps q =
      mkFun (e-fn a) (ps ++ acc ∷ [])
        (brt x 1 [] 0 []
        , st (proj₂ q) (Data.List.map (vblock [])
            ( (vld t x (cellOff wC (Accum.second ac)) ⨾ seqI (proj₁ q) (vmov acc x ⨾ vmov x t ⨾ brt x 1 [] 0 []))
            ∷ ret (acc ∷ []) ∷ [])))

    fn : CanonicalName → List ℕ → Maybe (VFun ℕ)
    fn a ps = by (Accum.first ac)
     where
     plain : Maybe (VFun ℕ)
     plain = step (Accum.between ac) (3 + acc) Data.Maybe.>>= λ q → just (if own then listOwn a ps q else listLent a ps q)
     byR : Maybe (List SV) → Maybe (VFun ℕ)
     byR (just es) = stepR es (3 + acc) Data.Maybe.>>= λ q → just (listReuse a ps q)
     byR nothing   = plain
     -- a list: nothing waits (bench/cata/hand/list-foldl.s, list-rev.s)
     by : Maybe (ℕ × Maybe Step) → Maybe (VFun ℕ)
     by nothing = byR (reuse? (Accum.between ac))
     -- a tree: the nodes still to visit pushed (bench/cata/hand/tree-flatten.s at CHAIN); its cells asked of the stack
     -- pointer, the frontier against the limit once, where the walk ends, if a step bumps (`vfits`, the lent copy's)
     by (just (first , before)) =
      stepM before (suc acc) Data.Maybe.>>= λ b →
      stepB true (Accum.between ac) (proj₂ b) Data.Maybe.>>= λ q →
      just (mkFun (e-fn a) (ps ++ acc ∷ [])
        (brt x endL [] startL []
        , st (proj₂ q) (Data.List.map (vblock [])
            ( (vtag t 0 ⨾ vpush t ⨾ jmp nodeL [])
            ∷ seqI (proj₁ b) (vpush x ⨾ vld x x (cellOff wC first) ⨾ brt x popL [] nodeL [])
            ∷ (vpop x ⨾ brt x endL [] takeL [])
            ∷ seqI (proj₁ q) (vld t x (cellOff wC (Accum.second ac)) ⨾ freeN (vmov x t ⨾ brt x popL [] nodeL []))
            ∷ (if builds (Accum.between ac) Data.Bool.∨ Data.Maybe.maybe′ builds false before then vfits ⨾ ret (acc ∷ []) else ret (acc ∷ []))
            ∷ []))))

  -- (every field one word: the recogniser's field `i` is then the cell's payload word `i`)
  fieldsN : LF → ℕ
  fieldsN (Kone ⊕f G) = proj₂ (layIn G 0)
  {-# CATCHALL #-}
  fieldsN F           = 0

  accArg : LTy → LTy
  accArg (Fn k g A B) = A
  {-# CATCHALL #-}
  accArg A            = A

  accOf : CanonicalName → (own : Bool) → (x : ℕ) → List ℕ → LF → LTy → Maybe Accum → Maybe (VFun ℕ)
  accOf a own x ps F C (just ac) =
    let wC = cellW (muLay F) (wsz (LF∙ F (μt F))) ; n = fieldsN F
    in if n ≡ᵇ wC then AccWalkCode.fn own x wC n (accArg C) ac a ps else nothing
  accOf a own x ps F C nothing   = nothing

  -- ★ key `j`'s accumulator entry, where its fold has one: the walk, named `a<j>` (declared before `lowI`)
  -- (read through the view `AccV`, so a proof at a key not yet split reduces it by the view)
  accFnV _ (av-f ds F {E} {A} alg)   = accOf (nameA 0) true (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) F A (accum? ds F alg)
  accFnV _ (av-b ds F {E} {A} p alg) = accOf (nameA 0) false (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) F A (accum? ds F alg)
  accFnV κ av-o                      = nothing

  accFn₀ κ = accFnV κ (accV κ)

  -- (named `a<j>` by construction, as `recNamed`: the lookups pass over it by its name alone)
  accNamed : ℕ → VFun ℕ → VFun ℕ
  accNamed j g = vfun (e-fn (nameA j)) (VFun.frame g) (VFun.params g) (VFun.entry g) (VFun.blocks g) (VFun.retw g)

  accFn j κ = Data.Maybe.map (accNamed j) (accFn₀ κ)

  -- (the entry's function, after the block's in the program: `ProgramV.funsOf`)
  accMore : ∀ {σ} → ℕ → Key σ → List (VFun ℕ)
  accMore j κ = Data.Maybe.maybe′ (λ g → accNamed j g ∷ []) [] (accFn₀ κ)

  one? : Maybe (VFun ℕ) → Maybe (List (VFun ℕ))
  one? = Data.Maybe.map (_∷ [])

  formOf : Maybe (List (VFun ℕ)) → List (VFun ℕ)
  formOf = Data.Maybe.fromMaybe []

  foldForm : Bool → ℕ → ℕ → Nm → ∀ {Γ E X A₀} → Defs Γ → LF → LTy → Tm Γ E X A₀ → List (VFun ℕ)
  foldForm own j x ps ds F A alg =
    formOf (one? (treeFoldLoop own j x ps F (treeFold? ds F alg))
            <∣> one? (listLoop own j x ps F A (listWrite? ds F alg))
            <∣> treeRecursion own j x ps F (recursion? ds F alg))

  -- ★ (plan 0.159 arm 2 B) THE TREE RECURSION, AN ARM OF THE LOWERING: where a fold's verdict is `general` and its loop
  -- form would be the recursion (`foldForm`: no tree-fold loop, no list loop), block `j`'s function (`armOr`'s, `lentArmOr`'s
  -- `general` case) is the recursion's wrapper (`recWrap`) and its own function `r<j>` follows it (`recMore`, in
  -- `funsOf`); `loopFun` offers nothing there.
  -- The program emitted is the one the loop form gave (`pickLoop` put the two in the block's place).
  recForm own j x ps ds F A alg = if recGate ds F alg then treeRecursion own j x ps F (recursion? ds F alg) else nothing

  -- where the gate is shut, no recursion
  recForm-off : ∀ own j x ps {Γ E X A₀} (ds : Defs Γ) F A (alg : Tm Γ E X A₀) → recGate ds F alg ≡ Data.Bool.false
              → recForm own j x ps ds F A alg ≡ nothing
  recForm-off own j x ps ds F A alg e = Relation.Binary.PropositionalEquality.cong (λ b → if b then treeRecursion own j x ps F (recursion? ds F alg) else nothing) e

  recFns : ∀ {σ} → ℕ → Key σ → Maybe (List (VFun ℕ))
  recFns j κ@(kfold ds F {E} {A} alg) =
    if genOf (verdictOf κ) then recForm Data.Bool.true j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) ds F A alg else nothing
  recFns j κ@(kbfold ds F {E} {A} p alg) =
    if genOf (verdictOf κ) then recForm Data.Bool.false j (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) ds F A alg else nothing
  {-# CATCHALL #-}
  recFns j κ = nothing

  -- where `recOn` says no, no recursion
  recFns-off : ∀ {σ} j (κ : Key σ) → recOn κ ≡ Data.Bool.false → recFns j κ ≡ nothing
  recFns-off j κ@(kfold ds F alg)    e = off (genOf (verdictOf κ)) (recGate ds F alg) e
    where
      off : ∀ b c {t} → b Data.Bool.∧ c ≡ Data.Bool.false → (if b then (if c then t else nothing) else nothing) ≡ nothing
      off Data.Bool.false c q = refl
      off Data.Bool.true Data.Bool.false q = refl
  recFns-off j κ@(kbfold ds F p alg) e = off (genOf (verdictOf κ)) (recGate ds F alg) e
    where
      off : ∀ b c {t} → b Data.Bool.∧ c ≡ Data.Bool.false → (if b then (if c then t else nothing) else nothing) ≡ nothing
      off Data.Bool.false c q = refl
      off Data.Bool.true Data.Bool.false q = refl
  recFns-off j (kbody1 _ _ _) e = refl
  recFns-off j (kbodyω _ _ _) e = refl
  recFns-off j (kobs _ _ _)   e = refl
  recFns-off j (kcopy _)      e = refl
  recFns-off j (kfree _)      e = refl
  recFns-off j (ktr1 _ _ _)   e = refl
  recFns-off j (ktrω _ _ _)   e = refl
  recFns-off j (ktro _ _ _)   e = refl
  recFns-off j (ktrc _ _)     e = refl
  recFns-off j (ktrf _ _)     e = refl

  -- the wrapper, in the block's place (rebuilt as `mkFun (e-fn (nameOf j))` builds it: the same function)
  recWrap j (just (w ∷ _)) d =
    vfun (e-fn (nameOf j)) (1 ⊔ (needC (VFun.entry w) ⊔ needB (VFun.blocks w))) (VFun.params w) (VFun.entry w) (VFun.blocks w) 1
  {-# CATCHALL #-}
  recWrap j m d = d

  -- …and the functions after it, each named as the recursion names its own (`nameR j`: rebuilt so, the same functions)
  recNamed : ℕ → VFun ℕ → VFun ℕ
  recNamed j g = vfun (e-fn (nameR j)) (VFun.frame g) (VFun.params g) (VFun.entry g) (VFun.blocks g) (VFun.retw g)

  recMore : ℕ → Maybe (List (VFun ℕ)) → List (VFun ℕ)
  recMore j (just (_ ∷ gs)) = Data.List.map (recNamed j) gs
  {-# CATCHALL #-}
  recMore j m = []

  -- ★ plan 0.159 C12: AN OWNED LIST'S MAP, ANY ALGEBRA (`Compile.InPlace`): the algebra's step as the lowering gives it,
  -- at nil and at an element. The names: the lent words, the list `x`, the layer (its tag, its words, its tail)
  algAt : ∀ {Γ} (ds : Defs Γ) {E B A} (alg : Tm Γ E B A) → CIn (compᴵ ds alg {[]} {[]} end) → ℕ → Nm → Nm → Nm → ℕ → ℕ → VFun ℕ
  algAt ds alg ev j ps es ls t fr =
    Once.LinCore.VCode.Compile.Simplify.simpF fmt
      (mkFun (e-fn (nameOf j)) ps
        (pre (vtag (hd ls) t ∷ []) (lowC ((es ∷ []) ∥ₙ (ls ∷ [])) (compᴵ ds alg {[]} {[]} end) ev (λ nT σ → ret (topO nT) , σ) (st fr []))))

  anyMap : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ E (LF∙ F A) A) → CIn (compᴵ ds alg {[]} {[]} end) → Maybe (VFun ℕ)
  anyMap ds j F {E} {A} alg ev = headOf F Data.Maybe.>>= λ G → headT A Data.Maybe.>>= λ H → at (proj₂ (layIn G 0)) A
    where
      x c₀ : ℕ
      x = wsz E ; c₀ = 2 + x
      es prs : Nm
      es = Data.List.upTo x ; prs = es ++ x ∷ []
      at : ℕ → LTy → Maybe (VFun ℕ)
      at n (μt F′) =
        if (cellW (muLay F) (wsz (LF∙ F (μt F))) ≡ᵇ suc n) Data.Bool.∧ (cellW (muLay F′) (wsz (LF∙ F′ (μt F′))) ≡ᵇ suc n)
        then step (Once.LinCore.VCode.Compile.InPlace.straight fmt (algC 0)) (algC 1) else nothing
        where
          T : ℕ
          T = c₀ + n
          algC : ℕ → VFun ℕ
          algC t = algAt ds alg ev j prs es (suc x ∷ Data.List.map (λ i → c₀ + i) (Data.List.upTo n) ++ T ∷ []) t (suc T)
          step : Maybe (VCode ℕ) → VFun ℕ → Maybe (VFun ℕ)
          step nothing     cons = nothing
          step (just nils) cons =
            Data.Maybe.map (λ q → mkFun (e-fn (nameOf j)) prs (proj₁ q , st 0 (proj₂ q)))
              (Once.LinCore.VCode.Compile.InPlace.Loops.loop fmt x (suc n) T c₀ (suc (Once.LinCore.VCode.Compile.Simplify.maxF fmt cons))
                 nils cons (silent ds alg))
      {-# CATCHALL #-}
      at n B = nothing

  -- the words of a list's element: none for a counter (`1 + X`), whose cells are links alone
  elemW : LF → Maybe ℕ
  elemW (Kone ⊕f Idf) = just 0
  {-# CATCHALL #-}
  elemW F             = Data.Maybe.map (λ G → proj₂ (layIn G 0)) (headOf F)

  -- ★ plan 0.159 C13: AN OWNED LIST'S FOLD, ANY ALGEBRA, ANY ANSWER (`Compile.ListBack`), where no other loop has it
  anyList : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ E (LF∙ F A) A) → CIn (compᴵ ds alg {[]} {[]} end) → Maybe (VFun ℕ)
  anyList ds j F {E} {A} alg ev = elemW F Data.Maybe.>>= at
    where
      x c₀ : ℕ
      x = wsz E ; c₀ = 2 + x
      es prs : Nm
      es = Data.List.upTo x ; prs = es ++ x ∷ []
      at : ℕ → Maybe (VFun ℕ)
      at n = if cellW (muLay F) (wsz (LF∙ F (μt F))) ≡ᵇ suc n then just (fn (algC 0) (algC 1)) else nothing
        where
          Ts : Nm
          Ts = Data.List.map (λ i → c₀ + n + i) (Data.List.upTo (wsz A))
          algC : ℕ → VFun ℕ
          algC t = algAt ds alg ev j prs es (suc x ∷ Data.List.map (λ i → c₀ + i) (Data.List.upTo n) ++ Ts) t (c₀ + n + wsz A)
          fn : VFun ℕ → VFun ℕ → VFun ℕ
          fn nils cons = mkFun (e-fn (nameOf j)) prs (W.entry , st 0 W.blocks)
            where
              module W = Once.LinCore.VCode.Compile.ListBack.Walk fmt Once.LinCore.VCode.Compile.ListBack.consumed x n c₀ Ts
                           (suc (Once.LinCore.VCode.Compile.Simplify.maxF fmt cons Data.Nat.⊔ Once.LinCore.VCode.Compile.Simplify.maxF fmt nils)) nils cons

  -- a value of words alone: nothing in it points to a cell
  wordsT : LTy → Bool
  wordsT One      = Data.Bool.true
  wordsT (Bt b)   = Data.Bool.true
  wordsT (A ⊗t C) = wordsT A Data.Bool.∧ wordsT C
  wordsT (A ⊕t C) = wordsT A Data.Bool.∧ wordsT C
  {-# CATCHALL #-}
  wordsT A        = Data.Bool.false

  -- ★ the same for a LENT list: its links turned and put back. While they are turned the list is read from the cell in hand on
  -- only, so the environment is words alone; the layer's fields too (`shapeF` drops a pointer)
  anyLent : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → CIn (compᴵ ds alg {[]} {[]} end) → Maybe (VFun ℕ)
  anyLent ds j F {E} {A} alg ev = elemW F Data.Maybe.>>= at
    where
      x c₀ : ℕ
      x = wsz E ; c₀ = 2 + x
      at : ℕ → Maybe (VFun ℕ)
      at n = if wordsT E Data.Bool.∧ (cellW (muLay F) (wsz (LF∙ F (μt F))) ≡ᵇ suc n) Data.Bool.∧ (wsz (LF∙ (shapeF F) A) ≡ᵇ suc (n + wsz A))
             then just (fn (algC 0) (algC 1)) else nothing
        where
          Ts ws prs : Nm
          Ts  = Data.List.map (λ i → c₀ + n + i) (Data.List.upTo (wsz A))
          ws  = suc x ∷ Data.List.map (λ i → c₀ + i) (Data.List.upTo n)
          prs = x ∷ Data.List.upTo x
          p : ℕ
          p = c₀ + n + wsz A
          algC : ℕ → VFun ℕ
          algC t = algAt ds alg ev j prs ((ws ++ p ∷ []) ++ Data.List.upTo x) (ws ++ Ts) t (suc p)
          fn : VFun ℕ → VFun ℕ → VFun ℕ
          fn nils cons = mkFun (e-fn (nameOf j)) prs (W.entry , st 0 W.blocks)
            where
              module W = Once.LinCore.VCode.Compile.ListBack.Walk fmt (Once.LinCore.VCode.Compile.ListBack.putBack p) x n c₀ Ts
                           (suc (Once.LinCore.VCode.Compile.Simplify.maxF fmt cons Data.Nat.⊔ Once.LinCore.VCode.Compile.Simplify.maxF fmt nils)) nils cons

  -- ★ D623 (3), plan 0.159 C12: THE ALGEBRA IN THE LOOP, OR CALLED. `g` has the algebra's whole code in the loop, read
  -- from its normal form; `m` what the program's lowering gives, which calls a function used in several places (under
  -- `--inline` none is, so the two are as large). D809: the call is taken where the program shares it (`shorter`).
  -- no cell made and no closure called: what it calls it calls by name
  directK : VCode ℕ → Bool
  directK (valloc d k ⨾ c)      = Data.Bool.false
  directK (vcallc x w as rs ⨾ c) = Data.Bool.false
  {-# CATCHALL #-}
  directK (i ⨾ c)               = directK c
  {-# CATCHALL #-}
  directK c                     = Data.Bool.true

  bodiesF : VFun ℕ → List (VCode ℕ)
  bodiesF f = VFun.entry f ∷ Data.List.map VBlock.body (VFun.blocks f)

  -- (a definition called by name: one the program shares, which `CoreOpt` did not put in place; under `--inline` none)
  callsK : VCode ℕ → Bool
  callsK (vcall f as rs ⨾ c) = Data.Bool.true
  {-# CATCHALL #-}
  callsK (i ⨾ c)             = callsK c
  {-# CATCHALL #-}
  callsK c                   = Data.Bool.false

  -- ★ D809 (plan 0.159 THE CLEANUP step 3): THE ALGEBRA CALLED WHERE THE PROGRAM SHARES IT. `m` (the program's lowering
  -- of the algebra, in the map's loop) is taken where it calls a definition the program shares, as every other use of
  -- it does; else `g` (the shape's own loop, the algebra read from its normal form). No count decides it.
  shorter : VFun ℕ → Maybe (VFun ℕ) → List (VFun ℕ)
  shorter g nothing  = g ∷ []
  shorter g (just m) =
    if Data.Bool.ListAction.all directK (bodiesF m) Data.Bool.∧ Data.Bool.ListAction.any callsK (bodiesF m) then m ∷ [] else g ∷ []

  -- ★ (plan 0.159 arm 5 B0) THE LIST WRITE, AN ARM OF THE LOWERING: where a fold's verdict is `general` and its loop form
  -- would be the written list's (`foldForm`: the gate `listGate`, the loop `listLoop`), block `j`'s function (`armOr`'s
  -- `general` case) is that loop, rebuilt under the block's name as `recWrap` rebuilds; `loopFun` offers nothing there,
  -- but the program's lowering of the algebra where `shorter` takes that (D809). The program emitted is the one the
  -- loop form gave (`pickLoop` put it in the block's place).
  listArm? ds j F {E} {A} alg =
    if listGate ds F alg then Data.Maybe.map (named j) (listLoop Data.Bool.true j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) F A (listWrite? ds F alg))
    else nothing

  -- ★ (plan 0.159 arm 6 B0) THE LENT LIST WRITE, AN ARM OF THE LOWERING: as `listArm?`, at a lent fold's key
  -- (`lentArmOr`'s `general` case): the written list's loop over the lent list (`ListWriteCode own = false`, its
  -- `freshF`), the parameters `foldForm`'s at a lent fold (the list, then the environment's words)
  lentListArm? ds j F {E} {A} alg =
    if listGate ds F alg then Data.Maybe.map (named j) (listLoop Data.Bool.false j (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) F A (listWrite? ds F alg))
    else nothing

  listOr j (just w) d = w
  listOr j nothing  d = d

  -- ★ (plan 0.159, the other tree walks B0) A TREE WALK, AN ARM OF THE LOWERING: as `listArm?`, where the fold's loop
  -- form would be a walk's (`foldForm`: the gate `walkGate`, the loop `treeFoldLoop`), owned or lent, rebuilt under the
  -- block's name
  walkArm? ds j F {E} {A} alg =
    if walkGate ds F alg then Data.Maybe.map (named j) (treeFoldLoop Data.Bool.true j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) F (treeFold? ds F alg))
    else nothing
  lentWalkArm? ds j F {E} {A} alg =
    if walkGate ds F alg then Data.Maybe.map (named j) (treeFoldLoop Data.Bool.false j (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) F (treeFold? ds F alg))
    else nothing

  -- where the gate is shut, no walk's arm
  walkArm-off : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ E (LF∙ F A) A) → walkGate ds F alg ≡ Data.Bool.false
              → walkArm? ds j F alg ≡ nothing
  walkArm-off ds j F {E} {A} alg e =
    Relation.Binary.PropositionalEquality.cong
      (λ b → if b then Data.Maybe.map (named j) (treeFoldLoop Data.Bool.true j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) F (treeFold? ds F alg)) else nothing) e
  lentWalkArm-off : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → walkGate ds F alg ≡ Data.Bool.false
                  → lentWalkArm? ds j F alg ≡ nothing
  lentWalkArm-off ds j F {E} {A} alg e =
    Relation.Binary.PropositionalEquality.cong
      (λ b → if b then Data.Maybe.map (named j) (treeFoldLoop Data.Bool.false j (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) F (treeFold? ds F alg)) else nothing) e

  -- where the gate is shut, no list write's arm
  listArm-off : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ E (LF∙ F A) A) → listGate ds F alg ≡ Data.Bool.false
              → listArm? ds j F alg ≡ nothing
  listArm-off ds j F {E} {A} alg e =
    Relation.Binary.PropositionalEquality.cong
      (λ b → if b then Data.Maybe.map (named j) (listLoop Data.Bool.true j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) F A (listWrite? ds F alg)) else nothing) e

  -- …and at a lent fold's key
  lentListArm-off : ∀ {Γ} (ds : Defs Γ) (j : ℕ) F {E A} (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → listGate ds F alg ≡ Data.Bool.false
                  → lentListArm? ds j F alg ≡ nothing
  lentListArm-off ds j F {E} {A} alg e =
    Relation.Binary.PropositionalEquality.cong
      (λ b → if b then Data.Maybe.map (named j) (listLoop Data.Bool.false j (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) F A (listWrite? ds F alg)) else nothing) e

  -- a fold that an arm of `blockFun` has already (a forward loop, a store-map's walk back)
  armed : ∀ {σ} → Key σ → Bool
  armed κ = by (verdictOf κ)
    where
      by : Maybe Verdict → Bool
      by (just (forward-monoid r)) = Data.Bool.true
      by (just (store-map m))      = Data.Bool.true
      by (just (general w))        = Data.Bool.false
      by nothing                   = Data.Bool.false

  -- block `j`'s loop form, where its shape has one: the function in its place, and those it calls
  loopFun₀ : ∀ {σ} (j : ℕ) (κ : Key σ) → AIn (σ , κ) → List (VFun ℕ)
  loopFun₀ j κ@(kfold ds F {E} {A} alg) ev = taken (recFns j κ)
    where
      or : List (VFun ℕ) → List (VFun ℕ)
      taken : Maybe (List (VFun ℕ)) → List (VFun ℕ)
      listed : Maybe (VFun ℕ) → List (VFun ℕ)
      walked : Maybe (VFun ℕ) → List (VFun ℕ)
      taken (just _) = []
      taken nothing  = walked (if genOf (verdictOf κ) then walkArm? ds j F alg else nothing)
      -- (the other tree walks B0: where a walk is the block's arm, as a list write's)
      walked (just g) = listed (just g)
      walked nothing  = listed (if genOf (verdictOf κ) then listArm? ds j F alg else nothing)
      -- (plan 0.159 arm 5 B0: where the list write is the block's arm, `armOr`, none, but the program's lowering of the
      -- algebra where `shorter` takes it)
      listed (just g) = kept (anyMap ds j F alg ev)
        where
          kept : Maybe (VFun ℕ) → List (VFun ℕ)
          kept nothing  = []
          kept (just m) = if Data.Bool.ListAction.all directK (bodiesF m) Data.Bool.∧ Data.Bool.ListAction.any callsK (bodiesF m) then m ∷ [] else []
      listed nothing  = or (foldForm Data.Bool.true j (wsz E) (Data.List.upTo (wsz E) ++ wsz E ∷ []) ds F A alg)
      or []       = formOf (one? (anyMap ds j F alg ev <∣> (if armed κ then nothing else anyList ds j F alg ev)))
      or (g ∷ []) = shorter g (anyMap ds j F alg ev)
      or (g ∷ h ∷ gs) = g ∷ h ∷ gs
  loopFun₀ j κ@(kbfold ds F {E} {A} p alg) ev = taken (recFns j κ)
    where
      or : List (VFun ℕ) → List (VFun ℕ)
      taken : Maybe (List (VFun ℕ)) → List (VFun ℕ)
      lentListed : Maybe (VFun ℕ) → List (VFun ℕ)
      lentWalked : Maybe (VFun ℕ) → List (VFun ℕ)
      taken (just _) = []
      taken nothing  = lentWalked (if genOf (verdictOf κ) then lentWalkArm? ds j F alg else nothing)
      -- (the other tree walks B0: where a lent walk is the block's arm, none)
      lentWalked (just g) = []
      lentWalked nothing  = lentListed (if genOf (verdictOf κ) then lentListArm? ds j F alg else nothing)
      -- (plan 0.159 arm 6 B0: where the lent list write is the block's arm, `lentArmOr`, none)
      lentListed (just g) = []
      lentListed nothing  = or (foldForm Data.Bool.false j (wsz E) (wsz E ∷ Data.List.upTo (wsz E)) ds F A alg)
      or []       = formOf (one? (if armed κ then nothing else anyLent ds j F alg ev))
      or (g ∷ gs) = g ∷ gs
  {-# CATCHALL #-}
  loopFun₀ j κ ev           = []

  -- (plan 0.159 arm 3, foldl) none where the key has an accumulator entry: its sites call the entry (`lowS`)
  loopFun : ∀ {σ} (j : ℕ) (κ : Key σ) → AIn (σ , κ) → List (VFun ℕ)
  loopFun j κ ev = noAcc (accFn j κ) (loopFun₀ j κ ev)
    where
      noAcc : Maybe (VFun ℕ) → List (VFun ℕ) → List (VFun ℕ)
      noAcc (just _) fs = []
      noAcc nothing  fs = fs

  -- ★ (the other tree walks, drop D1) a tree's copy: the lent tree map's copy at the identity fields (`treeCopy?`), the
  -- block's own function (as a tree's free, `treeFreeOr`), no pass; under the block's name (`named j`: the same
  -- function, `copyFun` names it so already)
  treeCopyOr : ℕ → LF → Maybe (ℕ × List ℕ) → VFun ℕ → VFun ℕ
  treeCopyOr j F m dflt = listOr j (Data.Maybe.map (named j) (treeCopy? j F m)) dflt

  treeFreeOr : ℕ → LF → Maybe (ℕ × List ℕ) → VFun ℕ → VFun ℕ
  treeFreeOr j F (just (p , qs)) dflt =
    let wC = cellW (muLay F) (wsz (LF∙ F (μt F)))
        module D = TreeRead true 0 wC p qs [] noLeaf []
    in mkFun (e-fn (nameOf j)) (0 ∷ []) (D.entryC , st 3 (D.blocks asIs D.nextC))
  treeFreeOr j F nothing         dflt = dflt

  -- ★ (plan 0.159, the drop of an owned list) a list's free (`listOf`): its cells are already a free chain (D633), so
  -- it is the hand's `freeL` — walked to its last cell (the cell kept as the previous before its link is loaded, so
  -- the back edge moves nothing), then spliced whole (`vfreec`); the null list frees nothing
  listFree : ℕ → LF → VFun ℕ
  listFree j F =
    let wC = cellW (muLay F) (wsz (LF∙ F (μt F)))
        x = 0 ; c = 1 ; p = 2 ; n = 3 ; l = 4
    in mkFun (e-fn (nameOf j)) (x ∷ [])
         (brt x 2 [] 0 (x ∷ [])
         , st 5 (vblock (c ∷ []) (vmov p c ⨾ vld n c cellLink ⨾ brt n 1 (p ∷ []) 0 (n ∷ []))
                 ∷ vblock (l ∷ []) (vfreec x l wC ⨾ ret [])
                 ∷ vblock [] (ret [])
                 ∷ []))

  -- (a list is no tree: `treeOf` wants two recursive words, `listOf` one; so a tree's free is untouched, a list's is
  -- in its fallback)
  listFreeOr : ℕ → LF → VFun ℕ → VFun ℕ
  listFreeOr j F dflt = if listOf F then listFree j F else dflt

  -- ★ block `j`'s function: a schema where its fold's verdict is an arm (T1 c), else the image's code.
  -- It cases on `verdictOf κ`, the value `Compile.Report` prints: the report is this choice
  blockFun : ∀ {σ} (j : ℕ) (κ : Key σ) → CIn (blockᴵ κ) → VFun ℕ
  blockFun j κ@(kfold ds F alg) ev = armOr ds j F alg ev (verdictOf κ)
  blockFun j κ@(kbfold ds F p alg) ev = lentArmOr ds j F p alg ev (verdictOf κ)
  blockFun j κ@(kfree (μt F)) ev = treeFreeOr j F (treeOf F) (listFreeOr j F (lowBlock j κ ev))
  blockFun j κ@(kcopy (μt F)) ev = treeCopyOr j F (treeOf F) (lowBlock j κ ev)
  {-# CATCHALL #-}
  blockFun j κ ev = lowBlock j κ ev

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
  open ProgramW ds f V eV using (U; blocks-all; algs-all; start-in; ncty)
  open Lowering U ncty
  open In U using (BIn; BAIn)

  -- (over the evidence LIST, walked beside the keys: `blocks-all` computed once per program, not a
  -- lookup per block, which MAlonzo recomputes from the module's parameters each time)
  funsOf : (ks : List AKey) → All BIn ks → ℕ → List (VFun ℕ)
  funsOf []             []       j = []
  funsOf ((σ , κ) ∷ ks) (e ∷ es) j = blockFun j κ e ∷ accMore j κ ++ recMore j (recFns j κ) ++ tramp j κ ++ funsOf ks es (suc j)

  -- ★ plan 0.159 C4: the functions' loop forms, in `vprog`'s order
  loopsOf : (ks : List AKey) → All BAIn ks → ℕ → List (List (VFun ℕ))
  loopsOf []             []       j = []
  loopsOf ((σ , κ) ∷ ks) (e ∷ es) j =
    loopFun j κ (proj₂ e) ∷ Data.List.map (λ _ → []) (accMore j κ) ++ Data.List.map (λ _ → []) (recMore j (recFns j κ)) ++ Data.List.map (λ _ → []) (tramp j κ) ++ loopsOf ks es (suc j)

  -- which keys have a loop form (`Compile.Report`)
  loopedOf : (ks : List AKey) → All BAIn ks → ℕ → List Bool
  loopedOf []             []       j = []
  loopedOf ((σ , κ) ∷ ks) (e ∷ es) j = Data.Bool.not (Data.List.null (loopFun j κ (proj₂ e))) ∷ loopedOf ks es (suc j)

  looped : List Bool
  looped = loopedOf (allK U) algs-all 0

  vloops : List (List (VFun ℕ))
  vloops = loopsOf (allK U) algs-all 0

  -- main, under a name no block has
  mainV : VFun ℕ
  -- (the Host starts it: no return word)
  mainV = mkFunW 0 (e-fn (nameOf (length (allK U)))) []
                (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt) (λ _ σ → leave , σ) st₀)

  vprog : List (VFun ℕ)
  vprog = funsOf (allK U) blocks-all 0
