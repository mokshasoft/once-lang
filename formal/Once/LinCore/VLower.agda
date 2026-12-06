-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VLower — plan 0.159 R2 (D524): ★ THE IMAGE TO CODE OVER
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

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≡ᵇ_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (Bool; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Membership.Propositional using (_∈_; mapWith∈)
open import Data.List using (List; []; _∷_; _++_; length; replicate)
import Data.List
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Unit using (tt)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VLower
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Code fmt bw using (Sh; _∣_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; tl; idx; lentW; cmpOf; opSig)
open import Once.LinCore.VCode fmt
open import Once.LinCore.CoreOpt fmt using (sumFold?)
open import Once.LinCore.Flat using (int)
open import Data.Integer using (ℤ; +_)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)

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
pre (i ∷ is) r = let q = pre is r in i ⨾ proj₁ q , proj₂ q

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

open Univ using (nus; cts)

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
  lowP ds (lop s) p ns σ = opCode (cmpOf s)
    where
      opCode : _ → List (VIns ℕ) × Nm × ℕ
      opCode nothing  = let r = freshV (wsz ⌜ scod s ⌝) σ in vop s ns (proj₁ r) ∷ [] , proj₁ r , proj₂ r
      opCode (just o) = let r = freshV 2 σ ; a = hd (proj₁ r) ; t = hd (Data.List.drop 1 (proj₁ r))
                        in vop (opSig s (just o)) ns (a ∷ []) ∷ vnz t a ∷ [] , t ∷ [] , proj₂ r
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

  -- ★ a prim at its argument's names `a`, `kk` what follows on its result's: a renaming, or its code
  -- (D611: top level, so a proof names it)
  primK : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) → PrimIn ds g → Nm → (Nm → St → VCode ℕ × St) → St → Ren → VCode ℕ × St
  primK ds g ev a kk σ (ren r) = kk r σ
  primK ds g ev a kk σ code    =
    let r = lowP ds g ev a (St.fresh σ) in pre (proj₁ r) (kk (proj₁ (proj₂ r)) (record σ { fresh = proj₂ (proj₂ r) }))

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
    let v = Nms.envN nm ; r = freshN (wsz (LF∙ F (μt F))) σ
    in pre (ldN (hd (hdA v)) 0 (proj₁ r)) (k ((proj₁ r ∷ v) ∥ₙ Nms.opdN nm) (proj₂ r))
  lowI nm (eoutq {F = F}) ev k σ =
    let v = Nms.envN nm ; r = freshN (wsz (LF∙ F (μt F))) σ
    in pre (ldN (hd (hdA v)) 0 (proj₁ r)) (k ((proj₁ r ∷ v) ∥ₙ Nms.opdN nm) (proj₂ r))
  -- ★ D505: the exchange: the node's old words loaded, the new layer's stored; the old words the layer
  lowI nm (xchg {L = L} e) ev k σ =
    let o = Nms.opdN nm ; p = hdA o ; l = hdA (tlA o) ; r = freshN (wsz L) σ
    in pre (ldN (hd p) 0 (proj₁ r) ++ stN (hd p) 0 l) (k (Nms.envN nm ∥ₙ (p ∷ proj₁ r ∷ tlA (tlA o))) (proj₂ r))
  -- calls: by name (the top view's words, then the argument's), through a cell's code word
  lowI nm (call {bsig nothing A B} κ) κ∈ k σ =
    callK (vcall (nameOf (idx κ∈)) (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ
  lowI nm (call {bsig (just E) A B} κ) κ∈ k σ =
    callK (vcall (nameOf (idx κ∈)) (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ
  lowI nm (icall {B = B}) ev k σ = callK (vcallc (hd (topO nm)) 4 (topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ
  lowI nm (icallω {B = B}) ev k σ = callK (vcallc (hd (topE nm)) 1 (topE nm ++ topO nm)) (wsz B) (λ rs → k (withTop nm rs)) σ
  lowI nm (iobs ds {F = F}) ev k σ = callK (vcallc (hd (topO nm)) 1 (topO nm)) (wsz (LF∙ F (Nu F))) (λ rs → k (withTop nm rs)) σ
  lowI nm ccopy ev k σ = callK (vcallc (hd (topE nm)) 2 (topE nm)) 1 (λ rs → k (withTop nm rs)) σ
  lowI nm ncopy ev k σ = callK (vcallc (hd (topE nm)) 2 (topE nm)) 1 (λ rs → k (withTop nm rs)) σ
  lowI nm cfree ev k σ = pre (vcallc (hd (topO nm)) 3 (topO nm) [] ∷ []) (k (withTop nm []) σ)
  lowI nm nfree ev k σ = pre (vcallc (hd (topO nm)) 3 (topO nm) [] ∷ []) (k (withTop nm []) σ)
  lowI nm (lcopy {F = F} l) ev k σ = copyV (hd (topE nm)) (wsz (LF∙ F (μt F))) (λ rs → k (withTop nm rs)) σ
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

  -- the frame a function's code needs: the largest sigop buffer (argument and answer words), at
  -- least one slot (an argument of no words is still addressed)
  needC : VCode ℕ → ℕ
  needC (vop s as rs ⨾ c) = (length as + length rs) ⊔ needC c
  {-# CATCHALL #-}
  needC (i ⨾ c)           = needC c
  needC (jmp l as)        = 0
  needC (brt t l₀ a₀ l₁ a₁) = 0
  needC (ret xs)          = 0
  needC leave             = 0

  needB : List (VBlock ℕ) → ℕ
  needB []       = 0
  needB (b ∷ bs) = needC (VBlock.body b) ⊔ needB bs

  -- a function from its entry code and the builder's blocks
  mkFun : EntryId → Nm → VCode ℕ × St → VFun ℕ
  mkFun x ps r = vfun x (1 ⊔ (needC (proj₁ r) ⊔ needB (St.blks (proj₂ r)))) ps (proj₁ r) (St.blks (proj₂ r))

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

  -- ★ plan 0.159 T1 c (D625): an `Int` list's owned fold whose algebra is `c` on nil and `+` on cons
  -- (`CoreOpt.sumFold?`) as a FORWARD loop: the accumulator from 0, each cell read, freed, its head
  -- added; at nil the constant added. Its parameters the environment's words (unread), then the list.
  -- Block 0 the head (accumulator, cell), 1 the nil (accumulator), 2 the cons (accumulator, head, next).
  -- a sum's cell (D381): its tag word first, then the taken side's words (an `Int` list's cons side:
  -- the head, then the tail's pointer, `payAt 0`, `payAt 1`)
  tagAt : ℕ
  tagAt = 0

  payAt : ℕ → ℕ
  payAt i = suc i

  sumFoldFun : ℕ → ℕ → ℕ → ℤ × Sig × Bool → VFun ℕ
  sumFoldFun j wE wC (c , s , hFirst) =
    -- D630: the head only tests the cell's tag (fewer names live: the four fit x86-64's registers);
    -- the cons block reads and frees its cell, adds, and tests the next cell itself (the loop rotated:
    -- its back edge is the branch); the nil block frees its cell
    let x = wE ; z = wE + 1
        a₀ = wE + 2 ; cl₀ = wE + 3 ; t₀ = wE + 4
        a₁ = wE + 5 ; cl₁ = wE + 6 ; h₁ = wE + 7 ; n₁ = wE + 8 ; r₁ = wE + 9 ; t₁ = wE + 10
        a₂ = wE + 11 ; cl₂ = wE + 12 ; k₂ = wE + 13 ; r₂ = wE + 14
        head = vblock (a₀ ∷ cl₀ ∷ []) (vld t₀ cl₀ tagAt ⨾ brt t₀ nilL (a₀ ∷ cl₀ ∷ []) consL (a₀ ∷ cl₀ ∷ []))
        cons = vblock (a₁ ∷ cl₁ ∷ [])
                 (vld h₁ cl₁ (payAt 0) ⨾ vld n₁ cl₁ (payAt 1) ⨾ vfree cl₁ wC ⨾ vop s (args h₁ a₁) (r₁ ∷ [])
                  ⨾ vld t₁ n₁ tagAt ⨾ brt t₁ nilL (r₁ ∷ n₁ ∷ []) consL (r₁ ∷ n₁ ∷ []))
        nil  = vblock (a₂ ∷ cl₂ ∷ []) (vfree cl₂ wC ⨾ nilEnd c a₂ k₂ r₂)
    in mkFun (e-fn (nameOf j)) (Data.List.upTo wE ++ x ∷ [])
             -- (D627: the cons block next to the head, the loop's side falling through; the nil last)
             (vlit {b = int} z (+_ zero) ⨾ jmp headL (z ∷ x ∷ []) , st (wE + 15) (head ∷ cons ∷ nil ∷ []))
    where
      -- the blocks' labels, in their order
      headL consL nilL : ℕ
      headL = 0
      consL = 1
      nilL  = 2
      args : ℕ → ℕ → Nm
      args h a = if hFirst then h ∷ a ∷ [] else a ∷ h ∷ []
      -- the nil's constant added (none at 0)
      nilEnd : ℤ → ℕ → ℕ → ℕ → VCode ℕ
      nilEnd (+_ zero) a k r = ret (a ∷ [])
      {-# CATCHALL #-}
      nilEnd c a k r = vlit {b = int} k c ⨾ vop s (args k a) (r ∷ []) ⨾ ret (r ∷ [])

  -- ★ block `j`'s function: a schema where its fold's algebra is one (T1 c), else the image's code
  blockFun : ∀ {σ} (j : ℕ) (κ : Key σ) → CIn (blockᴵ κ) → VFun ℕ
  blockFun j (kfold ds F {E = E} alg) ev = foldOr (sumFold? F alg)
    where
      foldOr : Maybe (ℤ × Sig × Bool) → VFun ℕ
      foldOr (just r) = sumFoldFun j (wsz E) (1 ⊔ wsz (LF∙ F (μt F))) r
      foldOr nothing  = lowBlock j (kfold ds F alg) ev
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
  tramp j (kcopy T₀) = if liveT j then trampC else []
    where
      w = wsz T₀
      trampC : List (VFun ℕ)
      trampC = tfun j 0 (λ c as ns →
                 let xs = Data.List.take w ns ; rs = Data.List.take w (Data.List.drop w ns)
                     c′ = nth ns (w + w) ; t₁ = nth ns (suc (w + w)) ; t₂ = nth ns (2 + (w + w))
                     t₃ = nth ns (3 + (w + w)) ; t₄ = nth ns (4 + (w + w))
                 in seqI (ldN c hdr xs) (vcall (nameOf j) xs rs ⨾
                    seqI (valloc c′ (hdr + w) ∷ vst c′ 0 c′
                          ∷ vld t₁ c 1 ∷ vst c′ 1 t₁ ∷ vld t₂ c 2 ∷ vst c′ 2 t₂
                          ∷ vld t₃ c 3 ∷ vst c′ 3 t₃ ∷ vld t₄ c 4 ∷ vst c′ 4 t₄ ∷ stN c′ hdr rs)
                         (ret (c′ ∷ []))))
               (w + w + 5) ∷ []
  -- a free: the contents out, the cell freed, then their free
  tramp j (kfree T₀) = if liveT j then trampF else []
    where
      w = wsz T₀
      trampF : List (VFun ℕ)
      trampF = tfun j 0 (λ c as xs → seqI (ldN c hdr xs ++ vfree c (hdr + w) ∷ []) (vcall (nameOf j) xs [] ⨾ ret [])) w ∷ []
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

  -- main, under a name no block has (`Lower.Program′W.j₀`)
  mainV : VFun ℕ
  mainV = mkFun (e-fn (nameOf (length (allK U)))) []
                (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt) (λ _ σ → leave , σ) st₀)

  vprog : List (VFun ℕ)
  vprog = funsOf (allK U) blocks-all 0
