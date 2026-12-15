-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ThreeAddr — D637 (plan 0.159 T4): a CHAIN (`Arith.Machine.Chain`) on a
-- THREE-ADDRESS load/store machine, generic over the arch (`ThreeAddrArch`: its registers, `add`/`sub`
-- of registers and of an immediate, `mul` of registers (D762), `li`, `mv`, its spare register, the
-- register a `*` literal is formed in, its immediate bound). The operands
-- are registers (no word in memory: `RegOps.mem-opnd` is false on such an arch). The chain is formed in
-- `T`: its first instruction combines the first two leaves (`add T, a, b`: a two-leaf chain is one
-- instruction), each further leaf one more (a `*` by a literal two: `li L, n; mul T, a, L`). `T` is the answer's register `d`, or the spare when an
-- instruction after the first reads `d` (then `mv d, spare`). riscv64 instantiates it
-- (`Target/RiscV64/RegSigop`). OUTSIDE THE PROOF until T3.
------------------------------------------------------------------------

module Once.Arith.Machine.ThreeAddr where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.CmpOp using (CmpOp)
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; cmul; cdiv; crem; ccmp; Leaf; lword; limm; chainSem)

record ThreeAddrArch : Set₁ where
  field
    Reg Ins   : Set
    eqR       : Reg → Reg → Bool
    -- `ins d a b`: `d := a ∘ b`; `ins d a n`: `d := a ∘ n` (`n` below `imm-bound`)
    addR subR : Reg → Reg → Reg → Ins
    addN subN : Reg → Reg → ℕ → Ins
    -- D762: `mul d a b`: `d := a * b`, the low word of the product (no immediate form)
    mulR      : Reg → Reg → Reg → Ins
    -- PROTOTYPE (plan 0.165 step 3): `div d a b`, `rem d a b` (riscv's: total, D055's results)
    divR remR : Reg → Reg → Reg → Ins
    liN       : Reg → ℕ → Ins
    -- PROTOTYPE (plan 0.165 step 1): `t := (a o b)` as a 0/1 word (riscv: `slt`, `sltiu`, `xori`, `sub`)
    cmpR      : CmpOp → Reg → Reg → Reg → List Ins
    mvR       : Reg → Reg → Ins
    -- no code: the emitter gives no other body (`inline?`)
    trapI     : Ins
    -- the register a chain is formed in when a later instruction reads the answer's register (no
    -- role's: none of the operands names it)
    spare     : Reg
    -- D762: the register a `*`'s literal is formed in (no operand's, not the spare)
    spareL    : Reg
    -- the literals one of its instructions holds as an operand
    imm-bound : ℕ

module ThreeAddr (A : ThreeAddrArch) where
  open ThreeAddrArch A

  -- operand `i` (`spare` past them: no chain names one, `chainSem` reads the block's own leaves)
  nth : List Reg → ℕ → Reg
  nth []       i       = spare
  nth (r ∷ rs) zero    = r
  nth (r ∷ rs) (suc i) = nth rs i

  readsL : List Reg → Reg → Leaf → Bool
  readsL rs d (lword i) = eqR (nth rs i) d
  readsL rs d (limm n)  = false

  readsR : List Reg → Reg → List (COp × Leaf) → Bool
  readsR rs d []             = false
  readsR rs d ((_ , l) ∷ os) = readsL rs d l ∨ readsR rs d os

  -- `t := a ∘ l`
  opOn : List Reg → Reg → Reg → COp × Leaf → List Ins
  opOn rs t a (cadd , lword i) = addR t a (nth rs i) ∷ []
  opOn rs t a (cadd , limm n)  = addN t a n ∷ []
  opOn rs t a (csub , lword i) = subR t a (nth rs i) ∷ []
  opOn rs t a (csub , limm n)  = subN t a n ∷ []
  opOn rs t a (cmul , lword i) = mulR t a (nth rs i) ∷ []
  opOn rs t a (cmul , limm n)  = liN spareL n ∷ mulR t a spareL ∷ []
  opOn rs t a (cdiv , limm n)  = liN spareL n ∷ divR t a spareL ∷ []
  opOn rs t a (crem , limm n)  = liN spareL n ∷ remR t a spareL ∷ []
  opOn rs t a (cdiv , lword i) = divR t a (nth rs i) ∷ []
  opOn rs t a (crem , lword i) = remR t a (nth rs i) ∷ []
  opOn rs t a (ccmp o , lword i) = cmpR o t a (nth rs i)
  opOn rs t a (ccmp o , limm n)  = liN spareL n ∷ cmpR o t a spareL

  opsOn : List Reg → Reg → List (COp × Leaf) → List Ins
  opsOn rs t []       = []
  opsOn rs t (o ∷ os) = opOn rs t t o ++ opsOn rs t os

  mvIn : Reg → Reg → List Ins
  mvIn t a = if eqR a t then [] else mvR t a ∷ []

  -- the chain into `t` (the first leaf a register: it and the next leaf in one instruction)
  firstC : List Reg → Reg → Leaf → List (COp × Leaf) → List Ins
  firstC rs t (lword i) []       = mvIn t (nth rs i)
  firstC rs t (lword i) (o ∷ os) = opOn rs t (nth rs i) o ++ opsOn rs t os
  firstC rs t (limm n)  os       = liN t n ∷ opsOn rs t os

  -- what the instructions after the first read
  laterR : List Reg → Reg → Leaf → List (COp × Leaf) → Bool
  laterR rs d (lword i) []       = false
  laterR rs d (lword i) (o ∷ os) = readsR rs d os
  laterR rs d (limm n)  os       = readsR rs d os

  chainInto : List Reg → Reg → Reg → Chain → List Ins
  chainInto rs d t (chain f os) = firstC rs t f os ++ mvIn d t

  chainCode : List Reg → Reg → Chain → List Ins
  chainCode rs d (chain f os) = chainInto rs d (if laterR rs d f os then spare else d) (chain f os)

  -- ★ the SigOps the arch computes inline: a chain body
  isChain : Maybe Chain → Bool
  isChain (just _) = true
  isChain nothing  = false

  inline? : ∀ {A B} → SigOpInfo A B → Bool
  inline? si = isChain (chainSem imm-bound (SigOpInfo.sem si))

  codeOr : List Reg → Reg → Maybe Chain → List Ins
  codeOr rs d (just c) = chainCode rs d c
  codeOr rs d nothing  = trapI ∷ []

  -- ★ the lowering
  rsigop : ∀ {A B} → SigOpInfo A B → List Reg → Reg → List Ins
  rsigop si rs d = codeOr rs d (chainSem imm-bound (SigOpInfo.sem si))

  -- ★ D637: every instruction of the lowering is one of the arch record's (for a property of the
  -- arch's instructions, as "no label": `FlatComposition.reg-op-no-label`)
  module Only (P : Ins → Set) (par : ∀ d a b → P (addR d a b)) (psr : ∀ d a b → P (subR d a b))
              (pan : ∀ d a n → P (addN d a n)) (psn : ∀ d a n → P (subN d a n)) (pmr : ∀ d a b → P (mulR d a b))
              (pli : ∀ d n → P (liN d n)) (pmv : ∀ d a → P (mvR d a)) (pt : P trapI)
              (pdr : ∀ d a b → P (divR d a b)) (prr : ∀ d a b → P (remR d a b)) (pcm : ∀ o d a b → All P (cmpR o d a b)) where

    mvIn-all : ∀ t a → All P (mvIn t a)
    mvIn-all t a = ifAll (eqR a t)
      where
        ifAll : ∀ (b : Bool) → All P (if b then [] else mvR t a ∷ [])
        ifAll true  = []
        ifAll false = pmv _ _ ∷ []

    opOn-all : ∀ rs t a o → All P (opOn rs t a o)
    opOn-all rs t a (cadd , lword i) = par _ _ _ ∷ []
    opOn-all rs t a (cadd , limm n)  = pan _ _ _ ∷ []
    opOn-all rs t a (csub , lword i) = psr _ _ _ ∷ []
    opOn-all rs t a (csub , limm n)  = psn _ _ _ ∷ []
    opOn-all rs t a (cmul , lword i) = pmr _ _ _ ∷ []
    opOn-all rs t a (cmul , limm n)  = pli _ _ ∷ pmr _ _ _ ∷ []
    opOn-all rs t a (cdiv , limm n)  = pli _ _ ∷ pdr _ _ _ ∷ []
    opOn-all rs t a (crem , limm n)  = pli _ _ ∷ prr _ _ _ ∷ []
    opOn-all rs t a (cdiv , lword i) = pdr _ _ _ ∷ []
    opOn-all rs t a (crem , lword i) = prr _ _ _ ∷ []
    opOn-all rs t a (ccmp o , lword i) = pcm _ _ _ _
    opOn-all rs t a (ccmp o , limm n)  = pli _ _ ∷ pcm _ _ _ _

    opsOn-all : ∀ rs t os → All P (opsOn rs t os)
    opsOn-all rs t []       = []
    opsOn-all rs t (o ∷ os) = ++⁺ (opOn-all rs t t o) (opsOn-all rs t os)

    firstC-all : ∀ rs t f os → All P (firstC rs t f os)
    firstC-all rs t (lword i) []       = mvIn-all t (nth rs i)
    firstC-all rs t (lword i) (o ∷ os) = ++⁺ (opOn-all rs t (nth rs i) o) (opsOn-all rs t os)
    firstC-all rs t (limm n)  os       = pli _ _ ∷ opsOn-all rs t os

    chainCode-all : ∀ rs d c → All P (chainCode rs d c)
    chainCode-all rs d (chain f os) = ++⁺ (firstC-all rs t f os) (mvIn-all d t)
      where t = if laterR rs d f os then spare else d

    codeOr-all : ∀ rs d mc → All P (codeOr rs d mc)
    codeOr-all rs d (just c) = chainCode-all rs d c
    codeOr-all rs d nothing  = pt ∷ []

    rsigop-all : ∀ {A B} (si : SigOpInfo A B) rs d → All P (rsigop si rs d)
    rsigop-all si rs d = codeOr-all rs d (chainSem imm-bound (SigOpInfo.sem si))
