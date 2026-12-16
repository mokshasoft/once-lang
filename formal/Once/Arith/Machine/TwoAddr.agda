-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.TwoAddr — D636 (plan 0.159): a CHAIN (`Arith.Machine.Chain`) on a TWO-ADDRESS
-- machine, generic over the arch (`TwoAddrArch`: its registers, operands, `mov`/`add`/`sub`, its
-- spare register, its immediate bound). A register SigOp (`SMCore.r-sigop si as d`) whose body is a
-- chain: `mov first, T; add/sub/imul operand, T …` (`imul` by D762), `T` the answer's register `d`, or the spare when a later
-- operand reads `d` (then `mov spare, d`). A two-operand `+` or `*` whose second operand is in `d` is
-- swapped (`y + x`, `y * x`: one instruction). Each x86 instantiates it (`Target/X86-64/RegSigop`, `X86-32/RegSigop`).
-- OUTSIDE THE PROOF until T3.
------------------------------------------------------------------------

module Once.Arith.Machine.TwoAddr where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_; not)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.CmpOp using (CmpOp)
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; cmul; cdiv; crem; ccmp; Leaf; lword; limm; chainSem; chainSemL; safeDiv; divides)

record TwoAddrArch : Set₁ where
  field
    Reg Opnd Ins : Set
    eqR       : Reg → Reg → Bool
    regO      : Reg → Opnd
    immO      : ℕ → Opnd
    -- an operand's register, if it is one; does it read register `d` (a word in memory: its base)
    regOf     : Opnd → Maybe Reg
    -- an operand's literal, if it is one (prototype: a literal operand a literal leaf)
    immOf     : Opnd → Maybe ℕ
    readsO    : Opnd → Reg → Bool
    -- `ins dst src`
    movI addI subI : Opnd → Opnd → Ins
    -- D762: `imul dst, src`, the low word of the product; its destination is a register (x86's
    -- two-operand `imul r, r/m` and `imul r, r/m, imm`)
    mulI      : Reg → Opnd → Ins
    -- PROTOTYPE (plan 0.165 step 3): `t := t / n` (`false`) or `t % n` (`true`), `n ≥ 1` a literal: the arch's
    -- sequence (x86: its fixed dividend registers, saved where an allocated register is one)
    divI      : Reg → ℕ → Bool → List Ins
    -- PROTOTYPE (plan 0.165 step 1): `t := (t o src)` as a 0/1 word (x86: `cmp; setcc` into the spare's low
    -- byte, `movzx`)
    cmpI      : CmpOp → Reg → Opnd → List Ins
    -- no code: the emitter gives no other body (`inline?`)
    trapI     : Ins
    -- the register a chain is formed in when its answer's register is read by a later operand (no
    -- role's: none of the operands names it)
    spare     : Reg
    -- the literals one of its instructions holds as an operand
    imm-bound : ℕ

module TwoAddr (A : TwoAddrArch) where
  open TwoAddrArch A

  -- operand `i` (`spare` past them: no chain names one, `chainSem` reads the block's own leaves)
  nth : List Opnd → ℕ → Opnd
  nth []       i       = regO spare
  nth (o ∷ os) zero    = o
  nth (o ∷ os) (suc i) = nth os i

  opnd : List Opnd → Leaf → Opnd
  opnd rs (lword i) = nth rs i
  opnd rs (limm n)  = immO n

  readsL : List Opnd → Reg → Leaf → Bool
  readsL rs d (lword i) = readsO (nth rs i) d
  readsL rs d (limm n)  = false

  readsR : List Opnd → Reg → List (COp × Leaf) → Bool
  readsR rs d []             = false
  readsR rs d ((_ , l) ∷ os) = readsL rs d l ∨ readsR rs d os

  -- `x ∘ y` (`∘` commutative) with `y` in `d` (and `x` not): `y ∘ x`, so it is formed in place
  swap1 : List Opnd → Reg → COp → Leaf → Leaf → Chain
  swap1 rs d o f l = if readsL rs d l ∧ not (readsL rs d f) then chain l ((o , f) ∷ []) else chain f ((o , l) ∷ [])

  swap : List Opnd → Reg → Chain → Chain
  swap rs d (chain f ((cadd , l) ∷ [])) = swap1 rs d cadd f l
  swap rs d (chain f ((cmul , l) ∷ [])) = swap1 rs d cmul f l
  {-# CATCHALL #-}
  swap rs d c = c

  movReg : Reg → Maybe Reg → Opnd → List Ins
  movReg t (just r) o = if eqR r t then [] else movI (regO t) o ∷ []
  movReg t nothing  o = movI (regO t) o ∷ []

  movIn : Reg → Opnd → List Ins
  movIn t o = movReg t (regOf o) o

  opsCode : List Opnd → Reg → List (COp × Leaf) → List Ins
  opsCode rs t []                = []
  opsCode rs t ((cadd , l) ∷ os) = addI (regO t) (opnd rs l) ∷ opsCode rs t os
  opsCode rs t ((csub , l) ∷ os) = subI (regO t) (opnd rs l) ∷ opsCode rs t os
  opsCode rs t ((cmul , l) ∷ os) = mulI t (opnd rs l) ∷ opsCode rs t os
  opsCode rs t ((cdiv , limm n) ∷ os) = divI t n false ++ opsCode rs t os
  opsCode rs t ((crem , limm n) ∷ os) = divI t n true ++ opsCode rs t os
  opsCode rs t ((cdiv , lword i) ∷ os) = trapI ∷ opsCode rs t os
  opsCode rs t ((crem , lword i) ∷ os) = trapI ∷ opsCode rs t os
  opsCode rs t ((ccmp o , l) ∷ os) = cmpI o t (opnd rs l) ++ opsCode rs t os

  -- the chain into `t`, then `t` into `d`
  chainInto : List Opnd → Reg → Reg → Chain → List Ins
  chainInto rs d t (chain f os) = movIn t (opnd rs f) ++ opsCode rs t os ++ movIn d (regO t)

  -- whether `d` is read once it is written: past the first operation where the chain starts in `d` itself
  -- (`d ∘ d` reads both before it writes: `imulq %rcx, %rcx`), else by any
  past1 : List (COp × Leaf) → List (COp × Leaf)
  past1 []       = []
  past1 (_ ∷ os) = os

  readLate : List Opnd → Reg → Leaf → List (COp × Leaf) → Bool
  readLate rs d f os = readsR rs d (if readsL rs d f then past1 os else os)

  chainSwapped : List Opnd → Reg → Chain → List Ins
  chainSwapped rs d (chain f os) = chainInto rs d (if readLate rs d f os then spare else d) (chain f os)

  chainCode : List Opnd → Reg → Chain → List Ins
  chainCode rs d c = chainSwapped rs d (swap rs d c)

  -- ★ the SigOps the arch computes inline: a chain body
  isChain : Maybe Chain → Bool
  isChain (just _) = true
  isChain nothing  = false

  inline? : ∀ {A B} → SigOpInfo A B → Bool
  inline? si = safeDiv (chainSem imm-bound (SigOpInfo.sem si))

  -- (prototype) at the operands known to be literals
  inlineL : ∀ {A B} → SigOpInfo A B → (ℕ → Maybe ℕ) → Bool
  inlineL si ls = safeDiv (chainSemL imm-bound ls (SigOpInfo.sem si))

  -- (decision b) whether the lowering at the literals `ls` divides: its code then writes the divide's fixed
  -- registers, among them roles (`RegOps.rkill`)
  killsL : ∀ {A B} → SigOpInfo A B → (ℕ → Maybe ℕ) → Bool
  killsL si ls = divides (chainSemL imm-bound ls (SigOpInfo.sem si))

  litsOf : List Opnd → ℕ → Maybe ℕ
  litsOf []       i       = nothing
  litsOf (o ∷ os) zero    = immOf o
  litsOf (o ∷ os) (suc i) = litsOf os i

  codeOr : List Opnd → Reg → Maybe Chain → List Ins
  codeOr rs d (just c) = chainCode rs d c
  codeOr rs d nothing  = trapI ∷ []

  -- ★ the lowering
  rsigop : ∀ {A B} → SigOpInfo A B → List Opnd → Reg → List Ins
  rsigop si rs d = codeOr rs d (chainSemL imm-bound (litsOf rs) (SigOpInfo.sem si))

  -- ★ D636: every instruction of the lowering is a `mov`, an `add`, a `sub`, an `imul` or the trap, over its
  -- operands, its registers and its immediates (for a property of the arch's instructions, as "no
  -- label" or "no symbol": `FlatComposition.reg-op-no-label`, `FileSymbols`). `Q`: what the operands
  -- given satisfy (a register's and an immediate do)
  module Only (Q : Opnd → Set) (qr : ∀ r → Q (regO r)) (qi : ∀ n → Q (immO n))
              (P : Ins → Set) (pm : ∀ a b → Q a → Q b → P (movI a b)) (pa : ∀ a b → Q a → Q b → P (addI a b))
              (ps : ∀ a b → Q a → Q b → P (subI a b)) (pml : ∀ t b → Q b → P (mulI t b)) (pt : P trapI)
              (pdv : ∀ t n b → All P (divI t n b)) (pcm : ∀ o t b → Q b → All P (cmpI o t b)) where

    nthQ : ∀ {rs} → All Q rs → ∀ i → Q (nth rs i)
    nthQ []       i       = qr spare
    nthQ (q ∷ qs) zero    = q
    nthQ (q ∷ qs) (suc i) = nthQ qs i

    opndQ : ∀ {rs} → All Q rs → ∀ l → Q (opnd rs l)
    opndQ qs (lword i) = nthQ qs i
    opndQ qs (limm n)  = qi n

    ifAll : ∀ (b : Bool) (x : Ins) → P x → All P (if b then [] else x ∷ [])
    ifAll true  x p = []
    ifAll false x p = p ∷ []

    movReg-all : ∀ t (mr : Maybe Reg) o → Q o → All P (movReg t mr o)
    movReg-all t (just r) o q = ifAll (eqR r t) (movI (regO t) o) (pm _ _ (qr t) q)
    movReg-all t nothing  o q = pm _ _ (qr t) q ∷ []

    opsCode-all : ∀ {rs} → All Q rs → ∀ t os → All P (opsCode rs t os)
    opsCode-all qs t []                = []
    opsCode-all qs t ((cadd , l) ∷ os) = pa _ _ (qr t) (opndQ qs l) ∷ opsCode-all qs t os
    opsCode-all qs t ((csub , l) ∷ os) = ps _ _ (qr t) (opndQ qs l) ∷ opsCode-all qs t os
    opsCode-all qs t ((cmul , l) ∷ os) = pml _ _ (opndQ qs l) ∷ opsCode-all qs t os
    opsCode-all qs t ((cdiv , limm n) ∷ os) = ++⁺ (pdv t n false) (opsCode-all qs t os)
    opsCode-all qs t ((crem , limm n) ∷ os) = ++⁺ (pdv t n true) (opsCode-all qs t os)
    opsCode-all qs t ((cdiv , lword i) ∷ os) = pt ∷ opsCode-all qs t os
    opsCode-all qs t ((crem , lword i) ∷ os) = pt ∷ opsCode-all qs t os
    opsCode-all qs t ((ccmp o , l) ∷ os) = ++⁺ (pcm o t _ (opndQ qs l)) (opsCode-all qs t os)

    chainSwapped-all : ∀ {rs} → All Q rs → ∀ d c → All P (chainSwapped rs d c)
    chainSwapped-all {rs} qs d (chain f os) =
      ++⁺ (movReg-all t (regOf (opnd rs f)) (opnd rs f) (opndQ qs f))
          (++⁺ (opsCode-all qs t os) (movReg-all d (regOf (regO t)) (regO t) (qr t)))
      where t = if readLate rs d f os then spare else d

    codeOr-all : ∀ {rs} → All Q rs → ∀ d mc → All P (codeOr rs d mc)
    codeOr-all {rs} qs d (just c) = chainSwapped-all qs d (swap rs d c)
    codeOr-all qs d nothing  = pt ∷ []

    rsigop-all : ∀ {A B} (si : SigOpInfo A B) rs d → All Q rs → All P (rsigop si rs d)
    rsigop-all si rs d qs = codeOr-all qs d (chainSemL imm-bound (litsOf rs) (SigOpInfo.sem si))
