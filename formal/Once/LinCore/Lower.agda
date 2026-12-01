-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Lower — plan 0.146 B1.4b, part 2: the image to the flat
-- machine (`AbstractTrace`), D434/D435.
--
-- * Block `j` (the `j`-th key of the program's universe, `allK`) is an
--   `e-fn` entry named by `j`, in a frame of `EP + OP + 2` slots: its two
--   regions (`Layout`) and two save slots. A call passes, in `Input1`, the
--   caller's slot `bot − M` (`bot` the argument's end, `M` the larger of the
--   argument's and the result's words) and, in `Output`, the top view's
--   buffer; the block copies its argument and view in, and at its end its
--   result out (D147).
-- * A call through a cell's code word goes to block `j`'s TRAMPOLINE, an
--   `e-thunk` entry with a frame of its own: it does the cell's part (moves
--   what the cell holds out, frees it — no freed cell is read — or copies it
--   into a fresh cell) and calls block `j` by name.
-- * Every offset is a constant of the code's shape; moves are word by word
--   through `Output`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≡ᵇ_)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; concat; length)
open import Data.Bool.ListAction using (any)
import Data.Bool
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Data.List.Membership.Propositional using (_∈_; mapWith∈)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Flat using (Base)
import Once.Spec.Type as ST
import Once.SigOp.Info
open import Once.Spec.Name using (CanonicalName; canonical)
open import Data.Nat.Show using (charsInBase)
import Data.String
open import Once.CCC.Label using (LabelId; mkLabelId; e-fn; e-thunk)
open import Once.CCC.Machine.SMCore
  using ( AbstractInstr; AbstractTrace; instr-ctrl; c-label; c-jmp; c-branch-tag-zero; c-entry; c-ret
        ; c-call-fn; c-start; c-leave; load-from-slot; store-at-slot; lea-slot; restore-input; mov-to-input
        ; mov-to-output; load-at; store-at; addr-at; instr-alloc-heap; instr-free-heap; instr-load-tag-lit
        ; instr-load-code-addr; instr-save-closure-reg; instr-call-closure; instr-sigop; instr-reg-op; out-nz ; start-stack-words)
open import Once.Arith.SigOp.Compare using (CmpAt; cmp-of; cmp-block-info)

module Once.LinCore.Lower
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Flat using (FTy; Base; Lit)
open import Once.IR.Semantics.Trace using (call)
open Sig using (info; sA)
open import Once.LinCore.Code fmt bw using (Sh; _∣_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Keys fmt bw
open Univ using (tys; nus; cts; lct)
open import Once.LinCore.Layout fmt bw

-- ★ D447: the sigop an op's code runs: its own, or a compare's block
cmpOf : (s : Sig) → Maybe (CmpAt (sA s))
cmpOf s = cmp-of (Once.SigOp.Info.SigOpInfo.sem (info s))

opSig : (s : Sig) → Maybe (CmpAt (sA s)) → Sig
opSig s nothing  = s
opSig s (just o) = sig (cmp-block-info o)

-- ★ D451: an answer in memory: a product's, a sum's (the machine's `in-memory?`)
inMem : ∀ {B} → ST.Base ST.∅ₖ B → Bool
inMem (ST.b-* _ _) = true
inMem (ST.b-+ _ _) = true
{-# CATCHALL #-}
inMem _            = false

-- a SigOp's base type as a flat type (`flat`, under a name no machine module shares)
flatB : ∀ {A} → ST.Base ST.∅ₖ A → FTy Once.LinCore.Flat.Base
flatB = flat

------------------------------------------------------------------------
-- 1. MOVES, word by word through `Output`.
------------------------------------------------------------------------

open import Once.LinCore.MoveCode
open import Once.LinCore.CopyLoop using (copyLoop; copyLabels)

------------------------------------------------------------------------
-- 2. NAMES: a block by its index, its jump labels, its trampoline.
------------------------------------------------------------------------

-- opaque: a name is compared by its index, never by its digits (only `LabelsI.nameOf-inj`
-- and `ImageSyms` unfold it); transparent digits are normalised (well-founded digit recursion)
-- whenever a conversion meets two copies of a key's constructors above a name.
-- D466: `once-lincore.b<j>`: each part led by a letter, so the symbol reads its parts back
-- (`SymbolInjective.once-symbol-path-injective-peel`), and `once-lincore` is no source name
-- (an identifier holds no `-`, an operator no letter)
opaque
  nameOf : ℕ → CanonicalName
  nameOf j = canonical ("once-lincore" ∷ Data.String.fromList ('b' ∷ charsInBase 10 j) ∷ [])

jl : ℕ → ℕ → LabelId
jl j m = mkLabelId (nameOf j) [] (suc m)

tl : ℕ → LabelId
tl j = mkLabelId (nameOf j) [] 0

-- a member's index
idx : ∀ {A : Set} {x : A} {xs} → x ∈ xs → ℕ
idx (here _)  = 0
idx (there p) = suc (idx p)

-- ★ D498: a many-use closure's word 1: its lent entry's index where its type is lent-called
-- (else any index: never dispatched through)
lentW : ∀ {A : Set} {x : A} {xs} (b : Bool) → (b ≡ true → x ∈ xs) → ℕ → ℕ
lentW true  k d = idx (k refl)
lentW false k d = d

lentW-eq : ∀ {A : Set} {x : A} {xs} (b : Bool) (k : b ≡ true → x ∈ xs) d (e : b ≡ true) → lentW b k d ≡ idx (k e)
lentW-eq true k d refl = refl

-- a cell's header: `Values.hdr` (D471)

-- the address of a cell's contents (`Input1` the cell), as a view: past the
-- header, or, for no words (an address there would be outside the block),
-- the cell itself — a view of no words is never read
contentsAddr : ℕ → AbstractInstr
contentsAddr zero    = mov-to-output
contentsAddr (suc _) = addr-at hdr

------------------------------------------------------------------------
-- 3. ★ THE LOWERING of a program's code, inside its universe.
--
-- `ldConst` loads a base constant into `Output` (the target's encoding of a
-- word, a parameter until B1.7 wires the path); `ncty` is the universe's
-- fact that a ν's contents type is a cell type (`Keys.Program.ncty`, D486).
------------------------------------------------------------------------

module Lowering (U : Univ)
                (ncty : ∀ {F S} → (F , S) ∈ nus U → cty (F , S) ∈ cts U)
                (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open In U

  -- the frame's save slots, above both regions
  sv₁ sv₂ : Frame → ℕ
  sv₁ φ = budget φ
  sv₂ φ = suc (budget φ)

  fbudget : Frame → ℕ
  fbudget φ = suc (suc (budget φ))

  -- B1.7b (D458): the save slots are inside the frame's reservation
  sv₁<fb : ∀ (φ : Frame) → sv₁ φ Data.Nat.< fbudget φ
  sv₁<fb φ = Data.Nat.Properties.m<n⇒m<1+n (Data.Nat.Properties.n<1+n (budget φ))

  sv₂<fb : ∀ (φ : Frame) → sv₂ φ Data.Nat.< fbudget φ
  sv₂<fb φ = Data.Nat.Properties.n<1+n (suc (budget φ))

  -- an operand stack's first word
  Tp : Frame → List LTy → ℕ
  Tp φ S = opAt φ S

  -- a cell's code words, from its keys' indices
  -- (D480: word 4 the owned entry: a many-use closure's owned body, a one-shot's body again)
  header : ℕ → ℕ → ℕ → ℕ → ℕ → AbstractTrace
  header w jb jc jf jo =
    instr-alloc-heap (hdr + w) ∷ mov-to-input ∷ mov-to-output ∷ store-at 0
    ∷ instr-load-code-addr (tl jb) ∷ store-at 1 ∷ instr-load-code-addr (tl jc) ∷ store-at 2
    ∷ instr-load-code-addr (tl jf) ∷ store-at 3 ∷ instr-load-code-addr (tl jo) ∷ store-at 4 ∷ []

  -- ★ D451: a SigOp's answer, by its base, as its argument (D447): a scalar is
  -- the sigop's `Output` word, stored; any other is written by the sigop in
  -- place, at the address put in `Output` before it (`ansDst`); Unit has no words
  answer : ∀ {B} → ST.Base ST.∅ₖ B → ℕ → AbstractTrace
  answer ST.b-Int   bot = store-at-slot (bot ∸ 1) ∷ []
  answer ST.b-Float bot = store-at-slot (bot ∸ 1) ∷ []
  {-# CATCHALL #-}
  answer _          bot = []

  ansDst : ∀ {B} → ST.Base ST.∅ₖ B → ℕ → ℕ → AbstractTrace
  ansDst (ST.b-* _ _) bot w = lea-slot (bot ∸ w) ∷ []
  ansDst (ST.b-+ _ _) bot w = lea-slot (bot ∸ w) ∷ []
  {-# CATCHALL #-}
  ansDst _            bot w = []

  -- ★ D447: a SigOp's argument as the machine decodes it (D398): a scalar is its
  -- register (loaded from its slot), any other base value its address (read in
  -- place, D381)
  argIn : ∀ {A} → ST.Base ST.∅ₖ A → ℕ → ℕ → AbstractInstr
  argIn (ST.b-var {i = ()} _) bot w
  argIn ST.b-Unit    bot w = lea-slot (bot ∸ w)
  argIn ST.b-Void    bot w = lea-slot (bot ∸ w)
  argIn ST.b-Int     bot w = load-from-slot (bot ∸ 1)
  argIn ST.b-Float   bot w = load-from-slot (bot ∸ 1)
  argIn (ST.b-* _ _) bot w = lea-slot (bot ∸ w)
  argIn (ST.b-+ _ _) bot w = lea-slot (bot ∸ w)

  -- ★ D447/D451: an op's code: its argument, a structured answer's address, then the sigop the
  -- machine runs — the op's own, or a compare's block (master's `cmp-trace`) — then a scalar
  -- answer stored, or a compare's truth as its tag (`out-nz`)
  lowOp : (s : Sig) → Maybe (CmpAt (sA s)) → ℕ → AbstractTrace
  lowOp s nothing  bot = argIn (Once.SigOp.Info.SigOpInfo.baseA (info s)) bot (wsz ⌜ sdom s ⌝) ∷ mov-to-input
                         ∷ ansDst (Once.SigOp.Info.SigOpInfo.conB (info s)) bot (wsz ⌜ scod s ⌝)
                         ++ instr-sigop (info s) ∷ answer (Once.SigOp.Info.SigOpInfo.conB (info s)) bot
  lowOp s (just o) bot = argIn (Once.SigOp.Info.SigOpInfo.baseA (info s)) bot (wsz ⌜ sdom s ⌝) ∷ mov-to-input
                         ∷ instr-sigop (info (opSig s (just o))) ∷ instr-reg-op out-nz ∷ store-at-slot (bot ∸ 1) ∷ []

  -- a `prim`: a generator that touches at most one cell

  lowP : ∀ {Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) → Frame → (S : List LTy) → PrimIn ds g → AbstractTrace
  lowP ds ρl φ S p                = []
  lowP ds ρl⁻ φ S p               = []
  lowP ds lul φ S p               = []
  lowP ds lul⁻ φ S p              = []
  lowP ds lassoc φ S p            = []
  lowP ds lassoc⁻ φ S p           = []
  lowP ds (lclo F q) φ S p        = []
  lowP ds drop φ S p              = []
  -- (the pair's words are its components' in place: `swap`'s code, at their offsets)
  -- (D483: nothing when either component has no words)
  lowP ds (lswap {A = A} {B = B}) φ S p = swapMv (Tp φ (A ∷ B ∷ S)) (wsz A) (wsz B)
  -- ★ D492: distributivity, the sum's tag moved before `X` (a swap of `X` and the tag's word)
  lowP ds (ldist {X = X} {A = A} {B = B}) φ S p = swapMv (Tp φ ((X ⊗t (A ⊕t B)) ∷ S)) (wsz X) 1
  lowP ds (linl {A = A} {B = B}) φ S p =
    let bot = Tp φ S ; M = wsz A ⊔ wsz B
    in mvSS (bot ∸ wsz A) (bot ∸ M) (wsz A) ++ instr-load-tag-lit 0 ∷ store-at-slot (bot ∸ suc M)
       ∷ stores (bot ∸ (M ∸ wsz A)) (M ∸ wsz A)
  lowP ds (linr {A = A} {B = B}) φ S p =
    let bot = Tp φ S ; M = wsz A ⊔ wsz B
    in mvSS (bot ∸ wsz B) (bot ∸ M) (wsz B) ++ instr-load-tag-lit 1 ∷ store-at-slot (bot ∸ suc M)
       ∷ stores (bot ∸ (M ∸ wsz B)) (M ∸ wsz B)
  -- (a node's cell has one word at least, `1 ⊔`: a block a pointer can address,
  -- `AllocMinI`; a layer of no words — `μ (K One)` — keeps it unused)
  lowP ds (lIn {F = F}) φ S p =
    let bot = Tp φ S ; wL = wsz (LF∙ F (μt F))
    in instr-alloc-heap (1 ⊔ wL) ∷ mov-to-input ∷ mvSP (bot ∸ wL) 0 wL ++ mov-to-output ∷ store-at-slot (bot ∸ 1) ∷ []
  lowP ds (lOutμ {F = F}) φ S p =
    let bot = Tp φ S ; wL = wsz (LF∙ F (μt F))
    in restore-input (bot ∸ 1) ∷ mvPS 0 (bot ∸ wL) wL ++ instr-free-heap (1 ⊔ wL) ∷ []
  lowP ds (lconst v) φ S p = ldConst v ∷ store-at-slot (Tp φ S ∸ 1) ∷ []
  -- a SigOp: its argument's address in `Input1`, its answer in `Output`
  -- (one word, or none; a wider answer is not a SigOp's — the flat machine's
  -- answer is a register)
  lowP ds (lop s) φ S p = lowOp s (cmpOf s) (Tp φ S)
  lowP ds (llam {X = X} b γ) φ S (kb , x) =
    let bot = Tp φ S ; wX = wsz X
    in header wX (idx kb) (idx (inCc x)) (idx (inFc x)) (idx kb) ++ mvSP (bot ∸ wX) hdr wX
       ++ mov-to-output ∷ store-at-slot (bot ∸ 1) ∷ []
  -- (D498: word 1, the lent entry's index, only at a lent-called type; else the owned
  -- entry's, never dispatched through)
  lowP ds (llamω {g = g} {X = X} {A} {B} b γ) φ S (kb , x , ko) =
    let bot = Tp φ S ; wX = wsz X
    in header wX (lentW (lct U (Fn many g A B)) kb (idx ko)) (idx (inCc x)) (idx (inFc x)) (idx ko) ++ mvSP (bot ∸ wX) hdr wX
       ++ mov-to-output ∷ store-at-slot (bot ∸ 1) ∷ []
  lowP ds (llamωᶜ {g = g} {X = X} {A} {B} b₀ γ) φ S (kb , x , ko) =
    let bot = Tp φ S ; wX = wsz X
    in header wX (lentW (lct U (Fn many g A B)) kb (idx ko)) (idx (inCc x)) (idx (inFc x)) (idx ko) ++ mvSP (bot ∸ wX) hdr wX
       ++ mov-to-output ∷ store-at-slot (bot ∸ 1) ∷ []
  lowP ds (lunf {F = F} {S = S₀}) φ S (n , o) =
    let bot = Tp φ S ; wP = wsz (cty (F , S₀))
    in header wP (idx (inO o n)) (idx (inCc (ncty n))) (idx (inFc (ncty n))) (idx (inO o n)) ++ mvSP (bot ∸ wP) hdr wP
       ++ mov-to-output ∷ store-at-slot (bot ∸ 1) ∷ []
  {-# CATCHALL #-}
  lowP ds g φ S p = []

  -- ★ D520: an environment entry's offset (the entries below it, in words)
  eoff : ∀ {T Es} → T ∈ Es → ℕ
  eoff (here {xs = Es} _) = ws Es
  eoff (there q)          = eoff q

  -- ★ an instruction and a code, at their shapes, in block `j`'s frame;
  -- `m` the next jump label; `fin` what the code's `end` becomes
  lowI : ∀ {sh sh′} → Frame → ℕ → ℕ → (i : Insᴵ sh sh′) → IIn i → AbstractTrace × ℕ
  lowC : ∀ {sh T′} → Frame → ℕ → ℕ → AbstractTrace → (c : Codeᴵ sh T′) → CIn c → AbstractTrace × ℕ

  lowI φ j m unpair ev  = [] , m
  lowI φ j m pair ev    = [] , m
  lowI φ j m unit ev    = [] , m
  lowI φ j m untag ev   = [] , m
  lowI φ j m untag₁ ev  = [] , m
  lowI φ j m tag₁ ev    = [] , m
  lowI φ j m elift ev   = [] , m
  lowI φ j m epop ev    = [] , m
  lowI φ j m stuck ev   = [] , m
  lowI φ j m (swap {A = A} {B} {S}) ev = swapMv (Tp φ (A ∷ B ∷ S)) (wsz A) (wsz B) , m
  -- ★ D505: the exchange — the node's pointer to `Input1`, its old words to scratch below the
  -- stack, the new layer's words into the node, the old ones into the layer's slots
  lowI φ j m (xchg {F = F} {L} {S} e) ev =
    let bot = Tp φ S ; wL = wsz L ; p = (bot ∸ wL) ∸ 1 ; sc = p ∸ wL
    in restore-input p ∷ mvPS 0 sc wL ++ mvSP (bot ∸ wL) 0 wL ++ mvSS sc (bot ∸ wL) wL , m
  lowI φ j m (prim ds {S = S} g) ev = lowP ds g φ S ev , m
  lowI φ j m (elend {E} {Es} {X} {A} {S}) ev =
    let e = ws Es ; wE = wsz E
    in mvSS e (e + wE) wE ++ mvSS (Tp φ ((X ⊗t A) ∷ S)) (e + wE + wE) (wsz X) , m
  lowI φ j m (eunlend {E} {Es} {X} {B} {S}) ev =
    let e = ws Es ; wE = wsz E
    in mvSS (e + wE + wE) (Tp φ (B ∷ S) ∸ wsz X) (wsz X) , m
  -- ★ D520: a pair of views: `E`'s words from the entry `q` names, then the top view's, into a
  -- new entry above the top (words only: a μ's view is its pointer)
  lowI φ j m (epair {E} {Y} {X} {Es} p q) ev =
    let x = ws Es ; wX = wsz X
    in mvSS (eoff q) (x + wX) (wsz E) ++ mvSS x (x + wX + wsz E) wX , m
  lowI φ j m (efst {E₁} {E₂} {Es}) ev =
    let e = ws Es in mvSS e (e + wsz (E₁ ⊗t E₂)) (wsz E₁) , m
  lowI φ j m (esnd {E₁} {E₂} {Es}) ev =
    let e = ws Es in mvSS (e + wsz E₁) (e + wsz (E₁ ⊗t E₂)) (wsz E₂) , m
  lowI φ j m (eout {F} {Es}) ev =
    let e = ws Es in restore-input e ∷ mvPS 0 (suc e) (wsz (LF∙ F (μt F))) , m
  lowI φ j m (eoutq {F} {Es}) ev =
    let e = ws Es in restore-input e ∷ mvPS 0 (suc e) (wsz (LF∙ F (μt F))) , m
  lowI φ j m (eapp {l} {X} {Es}) ev =
    let e = ws Es in mvSS e (e + wsz X) (wsz X) , m
  lowI φ j m (eword {b} {Es} {S}) ev = mvSS (ws Es) (Tp φ S ∸ 1) 1 , m
  -- ★ a call by name: the argument's area in `Input1`, the top view's buffer in `Output`
  lowI φ j m (call {bsig nothing A B} {Es} {S} κ) κ∈ =
    let bot = Tp φ S ; M = wsz A ⊔ wsz B
    in lea-slot (bot ∸ M) ∷ mov-to-input ∷ instr-ctrl (c-call-fn (nameOf (idx κ∈))) ∷ [] , m
  lowI φ j m (call {bsig (just E) A B} {Es} {S} κ) κ∈ =
    let bot = Tp φ S ; M = wsz A ⊔ wsz B
    in lea-slot (bot ∸ M) ∷ mov-to-input ∷ lea-slot (ws Es) ∷ instr-ctrl (c-call-fn (nameOf (idx κ∈))) ∷ [] , m
  -- ★ through a cell's code word: the cell in `fclosure`, the caller's area in `Output`
  -- (D480: through word 4, the owned entry: `fclosure` the cell + 3, the cell in `Input1`)
  lowI φ j m (icall {Es} {g} {A} {B} {S}) ev =
    let bot = Tp φ S ; t = Tp φ ((Fn once g A B ⊗t A) ∷ S)
    in restore-input t ∷ addr-at 3 ∷ mov-to-input ∷ instr-save-closure-reg
       ∷ restore-input t ∷ lea-slot (bot ∸ (suc (wsz A) ⊔ wsz B)) ∷ instr-call-closure ∷ [] , m
  -- ★ D480: an owned call through word 4: `fclosure` the cell + 3, the cell in `Input1`, the
  -- caller's area in `Output` (as the one-shot call's, whose entry code it enters)
  -- ★ D480: a pure retyping (the cell's word 4 is its owned body's entry, which the one-shot
  -- call enters)
  lowI φ j m (oncify {Es} {g} {A} {B} {S}) ev = [] , m
  lowI φ j m (icallω {Es} {g} {A} {B} {S}) ev =
    let bot = Tp φ S
    in restore-input (ws Es) ∷ lea-slot (bot ∸ (wsz A ⊔ wsz B)) ∷ instr-save-closure-reg ∷ instr-call-closure ∷ [] , m
  lowI φ j m (iobs ds {Es} {F} {S}) ev =
    let bot = Tp φ S
    in restore-input (bot ∸ 1) ∷ lea-slot (bot ∸ (1 ⊔ wsz (LF∙ F (Nu F)))) ∷ instr-save-closure-reg ∷ instr-call-closure ∷ [] , m
  -- a copy through word 2: `fclosure` the cell + 1, `Input1` the destination, `Output` the cell
  lowI φ j m (ccopy {Es} {S = S}) ev =
    restore-input (ws Es) ∷ addr-at 1 ∷ mov-to-input ∷ instr-save-closure-reg
    ∷ lea-slot (Tp φ S ∸ 1) ∷ mov-to-input ∷ load-from-slot (ws Es) ∷ instr-call-closure ∷ [] , m
  -- ★ D513: a list's copy, the pointer-reversal loop (`CopyLoop`): the lent list's pointer in
  -- the view's slot, the scratch below the stack (`b`, `peakI`), the copy into the top slot
  lowI φ j m (lcopy {Es} {F} {S} l) ev =
    let wL = wsz (LF∙ F (μt F))
    in copyLoop (λ k → jl j (m + k)) (ws Es) (Tp φ S ∸ (4 + wL)) wL , m + copyLabels
  lowI φ j m (ncopy {Es} {S = S}) ev =
    restore-input (ws Es) ∷ addr-at 1 ∷ mov-to-input ∷ instr-save-closure-reg
    ∷ lea-slot (Tp φ S ∸ 1) ∷ mov-to-input ∷ load-from-slot (ws Es) ∷ instr-call-closure ∷ [] , m
  -- a free through word 3: `fclosure` the cell + 2, `Output` the cell
  lowI φ j m (cfree {Es} {S = S}) ev =
    let c = Tp φ S ∸ 1
    in restore-input c ∷ addr-at 2 ∷ mov-to-input ∷ instr-save-closure-reg
       ∷ restore-input c ∷ mov-to-output ∷ instr-call-closure ∷ [] , m
  lowI φ j m (nfree {Es} {S = S}) ev =
    let c = Tp φ S ∸ 1
    in restore-input c ∷ addr-at 2 ∷ mov-to-input ∷ instr-save-closure-reg
       ∷ restore-input c ∷ mov-to-output ∷ instr-call-closure ∷ [] , m
  -- a trampoline's cell part (D436): only in a trampoline's block, which is
  -- never lowered here — a trampoline's flat code is `tramp`, below
  lowI φ j m open1 ev   = [] , m
  lowI φ j m openω ev   = [] , m
  lowI φ j m nopen ev   = [] , m
  lowI φ j m copen ev   = [] , m
  lowI φ j m reclose ev = [] , m
  lowI φ j m fopen ev   = [] , m
  -- ★ the loop: the round, its end the dispatch; `inr` turns, `inl` falls through
  lowI φ j m (loop {E} {Es} {A} {B} {S} c) ev =
    let Lh = jl j m ; Ld = jl j (suc m) ; Li = jl j (suc (suc m))
        body = lowC φ j (suc (suc (suc m))) (instr-ctrl (c-jmp Ld) ∷ []) c ev
        t = Tp φ ((B ⊕t A) ∷ S) ; bot = Tp φ S
    in instr-ctrl (c-label Lh) ∷ proj₁ body
       ++ instr-ctrl (c-label Ld) ∷ lea-slot t ∷ mov-to-input ∷ instr-ctrl (c-branch-tag-zero Li)
       ∷ mvSSd (suc t) (bot ∸ wsz A) (wsz A) ++ instr-ctrl (c-jmp Lh)
       ∷ instr-ctrl (c-label Li) ∷ mvSSd (suc t) (bot ∸ wsz B) (wsz B)
       , proj₂ body

  lowC φ j m fin end ev = fin , m
  -- (D456: halted code ends where the program leaves — a halting op has
  -- stopped the run, so it is never reached, but nothing falls past it)
  lowC φ j m fin halted ev = instr-ctrl c-leave ∷ [] , m
  lowC φ j m fin (i ⨾ c) (ei , ec) =
    let li = lowI φ j m i ei ; lc = lowC φ j (proj₂ li) fin c ec
    in proj₁ li ++ proj₁ lc , proj₂ lc
  lowC φ j m fin (case {Es} {A} {B} {S} c₁ c₂) (e₁ , e₂) =
    let L₁ = jl j m ; t = Tp φ ((A ⊕t B) ∷ S) ; bot = Tp φ S
        l₂ = lowC φ j (suc m) fin c₂ e₂ ; l₁ = lowC φ j (proj₂ l₂) fin c₁ e₁
    in lea-slot t ∷ mov-to-input ∷ instr-ctrl (c-branch-tag-zero L₁)
       ∷ mvSSd (suc t) (bot ∸ wsz B) (wsz B) ++ proj₁ l₂
       ++ instr-ctrl (c-label L₁) ∷ mvSSd (suc t) (bot ∸ wsz A) (wsz A) ++ proj₁ l₁
       , proj₂ l₁
  lowC φ j m fin (ecase {E₁} {E₂} {Es} c₁ c₂) (e₁ , e₂) =
    let L₁ = jl j m ; e = ws Es ; nb = e + wsz (E₁ ⊕t E₂)
        l₂ = lowC φ j (suc m) fin c₂ e₂ ; l₁ = lowC φ j (proj₂ l₂) fin c₁ e₁
    in lea-slot e ∷ mov-to-input ∷ instr-ctrl (c-branch-tag-zero L₁)
       ∷ mvSS (suc e) nb (wsz E₂) ++ proj₁ l₂
       ++ instr-ctrl (c-label L₁) ∷ mvSS (suc e) nb (wsz E₁) ++ proj₁ l₁
       , proj₂ l₁

  ----------------------------------------------------------------------
  -- 4. BLOCKS AND TRAMPOLINES.
  ----------------------------------------------------------------------

  -- a block's prologue copy of the caller's top view's words
  view-in : Maybe LTy → Frame → AbstractTrace
  view-in nothing  φ = []
  view-in (just E) φ = restore-input (sv₂ φ) ∷ mvPS 0 0 (wsz E)

  -- ★ block `j`: save the argument's area and the view's buffer, copy them
  -- in, run, copy the result out, return
  lowBlock : ∀ {σ} (j : ℕ) (κ : Key σ) → CIn (blockᴵ κ) → AbstractTrace
  lowBlock {bsig t A B} j κ ev =
    let φ = frameOf (blockᴵ κ) ; M = wsz A ⊔ wsz B ; b = fbudget φ
        view = view-in t
        fin = restore-input (sv₁ φ) ∷ mvSP (Tp φ (B ∷ [])) (M ∸ wsz B) (wsz B) ++ instr-ctrl (c-ret b) ∷ []
    in instr-ctrl (c-entry (e-fn (nameOf j)) b)
       ∷ store-at-slot (sv₂ φ) ∷ mov-to-output ∷ store-at-slot (sv₁ φ)
       ∷ mvPS (M ∸ wsz A) (Tp φ (A ∷ [])) (wsz A) ++ view φ
       ++ proj₁ (lowC φ j 0 fin (blockᴵ κ) ev)

  -- ★ D486: the LIVE trampoline indices: a cell type's copy and free keys (a cell's words 2
  -- and 3 name them); every other type's copy and free blocks are called by name only
  liveIdx : List ℕ
  liveIdx = mapWith∈ (cts U) (λ m → idx (inCc m)) ++ mapWith∈ (cts U) (λ m → idx (inFc m))

  liveT : ℕ → Bool
  liveT j = any (j ≡ᵇ_) liveIdx

  -- a cell type's copy and free indices are live: their trampolines are the image's
  private
    mapWith∈-∈ : ∀ {A B : Set} (xs : List A) (f : ∀ {x} → x ∈ xs → B) {x} (m : x ∈ xs) → f m ∈ mapWith∈ xs f
    mapWith∈-∈ (x ∷ xs) f (here refl) = here refl
    mapWith∈-∈ (x ∷ xs) f (there m)   = there (mapWith∈-∈ xs (λ p → f (there p)) m)

    ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
    ≡ᵇ-refl zero    = refl
    ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

    ∨-l : ∀ {a} b → a ≡ true → (a Data.Bool.∨ b) ≡ true
    ∨-l b refl = refl

    ∨-r : ∀ a {b} → b ≡ true → (a Data.Bool.∨ b) ≡ true
    ∨-r true  e = refl
    ∨-r false e = e

    any-∈ : ∀ j (xs : List ℕ) → j ∈ xs → any (j ≡ᵇ_) xs ≡ true
    any-∈ j (x ∷ xs) (here refl) = ∨-l _ (≡ᵇ-refl j)
    any-∈ j (x ∷ xs) (there m)   = ∨-r (j ≡ᵇ x) (any-∈ j xs m)

  live-c : ∀ {T} (m : T ∈ cts U) → liveT (idx (inCc m)) ≡ true
  live-c m = any-∈ _ liveIdx (∈-++⁺ˡ (mapWith∈-∈ (cts U) (λ m → idx (inCc m)) m))

  live-f : ∀ {T} (m : T ∈ cts U) → liveT (idx (inFc m)) ≡ true
  live-f m = any-∈ _ liveIdx (∈-++⁺ʳ (mapWith∈ (cts U) (λ m → idx (inCc m))) (mapWith∈-∈ (cts U) (λ m → idx (inFc m)) m))


  -- a copy of a cell: its contents copied (the view the cell's), then a
  -- fresh cell with the same code words
  trampC : ℕ → LTy → AbstractTrace
  trampC j T₀ =
    let w = wsz T₀ ; s₁ = w ; s₂ = suc w ; s₃ = suc (suc w) ; b = suc s₃
    in instr-ctrl (c-entry (e-thunk (tl j)) b)
       ∷ store-at-slot s₂ ∷ mov-to-output ∷ store-at-slot s₁
       ∷ restore-input s₂ ∷ contentsAddr w ∷ store-at-slot s₃
       ∷ lea-slot 0 ∷ mov-to-input ∷ load-from-slot s₃ ∷ instr-ctrl (c-call-fn (nameOf j))
       ∷ instr-alloc-heap (hdr + w) ∷ store-at-slot s₃
       ∷ restore-input s₂ ∷ load-at 1 ∷ restore-input s₃ ∷ store-at 1
       ∷ restore-input s₂ ∷ load-at 2 ∷ restore-input s₃ ∷ store-at 2
       ∷ restore-input s₂ ∷ load-at 3 ∷ restore-input s₃ ∷ store-at 3
       ∷ restore-input s₂ ∷ load-at 4 ∷ restore-input s₃ ∷ store-at 4
       ∷ mov-to-output ∷ store-at 0 ∷ mvSP 0 hdr w
       ++ restore-input s₁ ∷ load-from-slot s₃ ∷ store-at 0 ∷ instr-ctrl (c-ret b) ∷ []
  -- a free of a cell: its contents out, the cell freed, then their free
  trampF : ℕ → LTy → AbstractTrace
  trampF j T₀ =
    let w = wsz T₀
    in instr-ctrl (c-entry (e-thunk (tl j)) (suc w))
       ∷ store-at-slot w ∷ restore-input w ∷ mvPS hdr 0 w ++ instr-free-heap (hdr + w)
       ∷ lea-slot 0 ∷ mov-to-input ∷ instr-ctrl (c-call-fn (nameOf j)) ∷ instr-ctrl (c-ret (suc w)) ∷ []

  -- ★ block `j`'s trampoline, by its key: the cell's part, then the block
  tramp : ∀ {σ} (j : ℕ) → Key σ → AbstractTrace
  -- one-shot body: the environment out of the cell, the argument from the
  -- caller, the cell freed, the block, the result back
  tramp j (kbody1 {X = X} {A = A} {B = B} ds b γ) =
    let wX = wsz X ; wA = wsz A ; wB = wsz B ; M = (wX + wA) ⊔ wB ; Mc = suc wA ⊔ wB ; a = M ∸ (wX + wA)
    in instr-ctrl (c-entry (e-thunk (tl j)) (suc (suc M)))
       ∷ store-at-slot (suc M) ∷ mov-to-output ∷ store-at-slot M
       ∷ mvPS hdr a wX ++ restore-input (suc M) ∷ mvPS (Mc ∸ wA) (a + wX) wA
       ++ restore-input M ∷ instr-free-heap (hdr + wX)
       ∷ lea-slot 0 ∷ mov-to-input ∷ instr-ctrl (c-call-fn (nameOf j))
       ∷ restore-input (suc M) ∷ mvSP (M ∸ wB) (Mc ∸ wB) wB ++ instr-ctrl (c-ret (suc (suc M))) ∷ []
  -- many-use body: the caller's area as is, the view the cell's contents
  tramp j (kbodyω {X = X} ds b γ) =
    instr-ctrl (c-entry (e-thunk (tl j)) 1)
    ∷ store-at-slot 0 ∷ contentsAddr (wsz X) ∷ restore-input 0 ∷ instr-ctrl (c-call-fn (nameOf j))
    ∷ instr-ctrl (c-ret 1) ∷ []
  -- observation: the coalgebra and seed out of the cell, the cell freed
  tramp j (kobs ds F S) =
    let wP = wsz (cty (F , S)) ; wL = wsz (LF∙ F (Nu F)) ; M = wP ⊔ wL ; Mc = 1 ⊔ wL
    in instr-ctrl (c-entry (e-thunk (tl j)) (suc (suc M)))
       ∷ store-at-slot (suc M) ∷ mov-to-output ∷ store-at-slot M
       ∷ mvPS hdr (M ∸ wP) wP ++ restore-input M ∷ instr-free-heap (hdr + wP)
       ∷ lea-slot 0 ∷ mov-to-input ∷ instr-ctrl (c-call-fn (nameOf j))
       ∷ restore-input (suc M) ∷ mvSP (M ∸ wL) (Mc ∸ wL) wL ++ instr-ctrl (c-ret (suc (suc M))) ∷ []
  -- ★ D486: a type's copy and free trampolines, only at a LIVE index (a cell type's: a cell's
  -- words 2 and 3 name them); every other type's copy and free blocks are called by name only
  tramp j (kcopy T₀) = if liveT j then trampC j T₀ else []
  tramp j (kfree T₀) = if liveT j then trampF j T₀ else []
  -- a fold is never called through a cell
  tramp j (kfold ds F alg) = []
  tramp j (kbfold ds F p alg) = []
  -- the image's trampoline keys (D436) are not in the universe: their
  -- blocks' flat code is the code above, at their block's key
  tramp j (ktr1 ds b γ) = []
  tramp j (ktrω ds b γ) = []
  tramp j (ktro ds F S) = []
  tramp j (ktrc X C)    = []
  tramp j (ktrf X C)    = []

  ----------------------------------------------------------------------
  -- 5. ★ THE IMAGE: the start, then every key's block and trampoline.
  ----------------------------------------------------------------------

  -- …so a cell type's trampolines are emitted
  tramp-c : ∀ {T} (m : T ∈ cts U) → tramp (idx (inCc m)) (kcopy T) ≡ trampC (idx (inCc m)) T
  tramp-c {T} m = cong (λ b → if b then trampC (idx (inCc m)) T else []) (live-c m)

  tramp-f : ∀ {T} (m : T ∈ cts U) → tramp (idx (inFc m)) (kfree T) ≡ trampF (idx (inFc m)) T
  tramp-f {T} m = cong (λ b → if b then trampF (idx (inFc m)) T else []) (live-f m)

  -- the keys with their indices and their blocks' evidence
  blocksOf : ∀ (ks : List AKey) → (∀ {κ} → κ ∈ ks → BIn κ) → ℕ → AbstractTrace
  blocksOf []             ev j = []
  blocksOf ((σ , κ) ∷ ks) ev j = lowBlock j κ (ev (here refl)) ++ tramp j κ ++ blocksOf ks (λ p → ev (there p)) (suc j)
    where open import Relation.Binary.PropositionalEquality using (refl)

-- ★ D487: over the universe computed once (`Keys.ProgramW`): every use reads the same lists
module Program′W {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr)
                 (V : Univ) (eV : univ ds f ≡ V) where
  open ProgramW ds f V eV using (U; blocks-in; start-in; ncty)
  open Lowering U ncty ldConst

  -- ★ the program's image: its start (the main term, ending in the Host's
  -- `leave`), then its blocks. The start's jump labels are named by an
  -- index no block has (`length (allK U)`), so no two labels coincide
  j₀ : ℕ
  j₀ = length (allK U)

  image : AbstractTrace
  image =
    let main = compᴵ ds f {[]} {[]} end ; φ = frameOf main ; b = fbudget φ
    in instr-ctrl (c-start b start-stack-words) ∷ proj₁ (lowC φ j₀ 0 (instr-ctrl c-leave ∷ []) main (start-in {[]} {[]} tt))
       ++ blocksOf (allK U) blocks-in 0

-- the program's: at its own universe (the driver's call computes it once)
module Program′ {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) =
  Program′W ds f ldConst (univ ds f) refl
