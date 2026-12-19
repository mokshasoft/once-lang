-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.TwoAddr — D636 (plan 0.159): a CHAIN (`Arith.Machine.Chain`) on a TWO-ADDRESS
-- machine, generic over the arch (`TwoAddrArch`: its registers, operands, `mov`/`add`/`sub`, its
-- spare register, its immediate bound). A register SigOp (`SMCore.r-sigop si as d`) whose body is a
-- chain: `mov first, T; add/sub/imul operand, T …` (`imul` by D762; plan 0.159 C11: where the first operand is in another register,
-- `mov` and the operation are one three-address `lea` or `imul`), `T` the answer's register `d`, or the spare when a later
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
    -- `t := a / n` (`false`) or `a % n` (`true`), `n ≥ 1` a literal: the arch's sequence (`Reciprocal`)
    divI      : Reg → Reg → ℕ → Bool → List Ins
    -- (plan 0.159 C11) the three-address forms, the answer in another register than its operand: `t := a + b`,
    -- `t := a + k`, `t := a · n`, and `t := a · n + k` where `n` is a factor an address takes (`scaled`)
    addR3     : Reg → Reg → Reg → Ins
    addN3 mulN3 : Reg → Reg → ℕ → Ins
    scaled    : ℕ → Bool
    scaleN3   : Reg → Reg → ℕ → ℕ → Ins
    -- (plan 0.159 P1) `t := a + b + k`: a sum and the literal added to it, one instruction (x86's `lea k(a,b)`)
    addRK3    : Reg → Reg → Reg → ℕ → Ins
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

  -- a product by a factor an address takes and the literal added to it are one operation; so are a sum and the
  -- literal added to it (operand `i`, the literal `k`)
  data Step : Set where
    op    : COp → Leaf → Step
    scale : ℕ → ℕ → Step
    sum   : ℕ → ℕ → Step

  stepOf : COp × Leaf → Step
  stepOf (cmul , limm n) = if scaled n then scale n 0 else op cmul (limm n)
  {-# CATCHALL #-}
  stepOf (o , l)         = op o l

  steps : List (COp × Leaf) → List Step
  steps ((cmul , limm n) ∷ (cadd , limm k) ∷ os) =
    if scaled n then scale n k ∷ steps os else op cmul (limm n) ∷ op cadd (limm k) ∷ steps os
  steps ((cadd , lword i) ∷ (cadd , limm k) ∷ os) = sum i k ∷ steps os
  {-# CATCHALL #-}
  steps (o ∷ os) = stepOf o ∷ steps os
  steps []       = []

  -- `t := a + o`, `t := a · o`: in place, or the three-address form
  addOn : List Opnd → Reg → Reg → Opnd → Maybe Reg → Maybe ℕ → List Ins
  addOn rs t a o mr mn = if eqR a t then addI (regO t) o ∷ [] else far mr mn
    where
      far : Maybe Reg → Maybe ℕ → List Ins
      far (just b) mn       = addR3 t a b ∷ []
      far nothing  (just k) = addN3 t a k ∷ []
      far nothing  nothing  = movI (regO t) (regO a) ∷ addI (regO t) o ∷ []

  mulOn : Reg → Reg → Opnd → Maybe ℕ → List Ins
  mulOn t a o mn = if eqR a t then mulI t o ∷ [] else far mn
    where
      far : Maybe ℕ → List Ins
      far (just n) = mulN3 t a n ∷ []
      far nothing  = movI (regO t) (regO a) ∷ mulI t o ∷ []

  -- `t := a ∘ l`
  opOn : List Opnd → Reg → Reg → COp → Leaf → List Ins
  opOn rs t a cadd l         = addOn rs t a (opnd rs l) (regOf (opnd rs l)) (immOf (opnd rs l))
  opOn rs t a csub l         = movIn t (regO a) ++ subI (regO t) (opnd rs l) ∷ []
  opOn rs t a cmul l         = mulOn t a (opnd rs l) (immOf (opnd rs l))
  opOn rs t a cdiv (limm n)  = divI t a n false
  opOn rs t a crem (limm n)  = divI t a n true
  opOn rs t a cdiv (lword i) = trapI ∷ []
  opOn rs t a crem (lword i) = trapI ∷ []
  opOn rs t a (ccmp o) l     = movIn t (regO a) ++ cmpI o t (opnd rs l)

  -- `t := a + o + k`: one instruction where `o` is a register and `a` is not `t`; else the sum, then the literal
  sumOn : List Opnd → Reg → Reg → Opnd → Maybe Reg → ℕ → List Ins
  sumOn rs t a o (just b) k = if eqR a t then addI (regO t) o ∷ addI (regO t) (immO k) ∷ [] else addRK3 t a b k ∷ []
  sumOn rs t a o nothing  k = addOn rs t a o nothing (immOf o) ++ addI (regO t) (immO k) ∷ []

  stepOn : List Opnd → Reg → Reg → Step → List Ins
  stepOn rs t a (op o l)    = opOn rs t a o l
  stepOn rs t a (scale n k) = scaleN3 t a n k ∷ []
  stepOn rs t a (sum i k)   = sumOn rs t a (nth rs i) (regOf (nth rs i)) k

  stepsOn : List Opnd → Reg → List Step → List Ins
  stepsOn rs t []       = []
  stepsOn rs t (o ∷ os) = stepOn rs t t o ++ stepsOn rs t os

  -- the steps into `t`, the first from the first operand's register where it is in one
  firstOn : List Opnd → Reg → Opnd → Maybe Reg → List Step → List Ins
  firstOn rs t o (just a) (s ∷ os) = stepOn rs t a s ++ stepsOn rs t os
  firstOn rs t o (just a) []       = movIn t o
  firstOn rs t o nothing  os       = movIn t o ++ stepsOn rs t os

  -- the chain into `t`, then `t` into `d`
  chainInto : List Opnd → Reg → Reg → Chain → List Ins
  chainInto rs d t (chain f os) = firstOn rs t (opnd rs f) (regOf (opnd rs f)) (steps os) ++ movIn d (regO t)

  -- whether `d` is read once it is written: past the first operation where the chain starts in `d` itself
  -- (`d ∘ d` reads both before it writes: `imulq %rcx, %rcx`), else by any (a first operand in memory based at `d`
  -- is loaded into `d` before the first operation reads)
  startsIn : Reg → Maybe Reg → Bool
  startsIn d (just r) = eqR r d
  startsIn d nothing  = false

  past1 : List (COp × Leaf) → List (COp × Leaf)
  past1 []       = []
  past1 (_ ∷ os) = os

  readLate : List Opnd → Reg → Leaf → List (COp × Leaf) → Bool
  readLate rs d f os = readsR rs d (if startsIn d (regOf (opnd rs f)) then past1 os else os)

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

  -- ★ D636: every instruction of the lowering is one of the arch record's, over its operands, its registers and
  -- its immediates (for a property of the arch's instructions, as "no label" or "no symbol":
  -- `FlatComposition.reg-op-no-label`, `FileSymbols`). `Q`: what the operands given satisfy (a register's and an
  -- immediate do)
  record Each (Q : Opnd → Set) (P : Ins → Set) : Set where
    field
      qr  : ∀ r → Q (regO r)
      qi  : ∀ n → Q (immO n)
      pm  : ∀ a b → Q a → Q b → P (movI a b)
      pa  : ∀ a b → Q a → Q b → P (addI a b)
      ps  : ∀ a b → Q a → Q b → P (subI a b)
      pml : ∀ t b → Q b → P (mulI t b)
      par : ∀ t a b → P (addR3 t a b)
      pan : ∀ t a k → P (addN3 t a k)
      pmn : ∀ t a n → P (mulN3 t a n)
      psc : ∀ t a n k → P (scaleN3 t a n k)
      prk : ∀ t a b k → P (addRK3 t a b k)
      pt  : P trapI
      pdv : ∀ t a n b → All P (divI t a n b)
      pcm : ∀ o t b → Q b → All P (cmpI o t b)

  module Only {Q : Opnd → Set} {P : Ins → Set} (E : Each Q P) where
    open Each E

    nthQ : ∀ {rs} → All Q rs → ∀ i → Q (nth rs i)
    nthQ []       i       = qr spare
    nthQ (q ∷ qs) zero    = q
    nthQ (q ∷ qs) (suc i) = nthQ qs i

    opndQ : ∀ {rs} → All Q rs → ∀ l → Q (opnd rs l)
    opndQ qs (lword i) = nthQ qs i
    opndQ qs (limm n)  = qi n

    either : ∀ (b : Bool) {xs ys} → All P xs → All P ys → All P (if b then xs else ys)
    either true  px py = px
    either false px py = py

    movIn-all : ∀ t o → Q o → All P (movIn t o)
    movIn-all t o q = movReg-all (regOf o)
      where
        movReg-all : ∀ mr → All P (movReg t mr o)
        movReg-all (just r) = either (eqR r t) [] (pm _ _ (qr t) q ∷ [])
        movReg-all nothing  = pm _ _ (qr t) q ∷ []

    addOn-all : ∀ rs t a o → Q o → ∀ mr mn → All P (addOn rs t a o mr mn)
    addOn-all rs t a o q (just b) mn       = either (eqR a t) (pa _ _ (qr t) q ∷ []) (par t a b ∷ [])
    addOn-all rs t a o q nothing  (just k) = either (eqR a t) (pa _ _ (qr t) q ∷ []) (pan t a k ∷ [])
    addOn-all rs t a o q nothing  nothing  =
      either (eqR a t) (pa _ _ (qr t) q ∷ []) (pm _ _ (qr t) (qr a) ∷ pa _ _ (qr t) q ∷ [])

    mulOn-all : ∀ t a o → Q o → ∀ mn → All P (mulOn t a o mn)
    mulOn-all t a o q (just n) = either (eqR a t) (pml t o q ∷ []) (pmn t a n ∷ [])
    mulOn-all t a o q nothing  = either (eqR a t) (pml t o q ∷ []) (pm _ _ (qr t) (qr a) ∷ pml t o q ∷ [])

    opOn-all : ∀ {rs} → All Q rs → ∀ t a o l → All P (opOn rs t a o l)
    opOn-all {rs} qs t a cadd l    = addOn-all rs t a _ (opndQ qs l) _ _
    opOn-all qs t a csub l         = ++⁺ (movIn-all t _ (qr a)) (ps _ _ (qr t) (opndQ qs l) ∷ [])
    opOn-all qs t a cmul l         = mulOn-all t a _ (opndQ qs l) _
    opOn-all qs t a cdiv (limm n)  = pdv t a n false
    opOn-all qs t a crem (limm n)  = pdv t a n true
    opOn-all qs t a cdiv (lword i) = pt ∷ []
    opOn-all qs t a crem (lword i) = pt ∷ []
    opOn-all qs t a (ccmp o) l     = ++⁺ (movIn-all t _ (qr a)) (pcm o t _ (opndQ qs l))

    sumOn-all : ∀ rs t a o → Q o → ∀ mr k → All P (sumOn rs t a o mr k)
    sumOn-all rs t a o q (just b) k = either (eqR a t) (pa _ _ (qr t) q ∷ pa _ _ (qr t) (qi k) ∷ []) (prk t a b k ∷ [])
    sumOn-all rs t a o q nothing  k = ++⁺ (addOn-all rs t a o q nothing (immOf o)) (pa _ _ (qr t) (qi k) ∷ [])

    stepOn-all : ∀ {rs} → All Q rs → ∀ t a s → All P (stepOn rs t a s)
    stepOn-all qs t a (op o l)    = opOn-all qs t a o l
    stepOn-all qs t a (scale n k) = psc t a n k ∷ []
    stepOn-all {rs} qs t a (sum i k) = sumOn-all rs t a (nth rs i) (nthQ qs i) (regOf (nth rs i)) k

    stepsOn-all : ∀ {rs} → All Q rs → ∀ t os → All P (stepsOn rs t os)
    stepsOn-all qs t []       = []
    stepsOn-all qs t (o ∷ os) = ++⁺ (stepOn-all qs t t o) (stepsOn-all qs t os)

    firstOn-all : ∀ {rs} → All Q rs → ∀ t o → Q o → ∀ mr os → All P (firstOn rs t o mr os)
    firstOn-all qs t o q (just a) (s ∷ os) = ++⁺ (stepOn-all qs t a s) (stepsOn-all qs t os)
    firstOn-all qs t o q (just a) []       = movIn-all t o q
    firstOn-all qs t o q nothing  os       = ++⁺ (movIn-all t o q) (stepsOn-all qs t os)

    chainSwapped-all : ∀ {rs} → All Q rs → ∀ d c → All P (chainSwapped rs d c)
    chainSwapped-all {rs} qs d (chain f os) =
      ++⁺ (firstOn-all qs t (opnd rs f) (opndQ qs f) (regOf (opnd rs f)) (steps os)) (movIn-all d (regO t) (qr t))
      where t = if readLate rs d f os then spare else d

    codeOr-all : ∀ {rs} → All Q rs → ∀ d mc → All P (codeOr rs d mc)
    codeOr-all {rs} qs d (just c) = chainSwapped-all qs d (swap rs d c)
    codeOr-all qs d nothing  = pt ∷ []

    rsigop-all : ∀ {A B} (si : SigOpInfo A B) rs d → All Q rs → All P (rsigop si rs d)
    rsigop-all si rs d qs = codeOr-all qs d (chainSemL imm-bound (litsOf rs) (SigOpInfo.sem si))
