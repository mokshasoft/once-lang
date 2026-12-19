-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ThreeAddr — D637 (plan 0.159 T4): a CHAIN (`Arith.Machine.Chain`) on a
-- THREE-ADDRESS load/store machine, generic over the arch (`ThreeAddrArch`: its registers, `add`/`sub`
-- of registers and of an immediate, `mul` of registers (D762), a shift by a literal, `li`, `mv`, its spare register, the
-- register a literal is formed in where an instruction takes none, its immediate bound). The operands
-- are registers and literals (no word in memory: `RegOps.mem-opnd` is false on such an arch). The chain is formed in
-- `T`: its first instruction combines the first two leaves (`add T, a, b`: a two-leaf chain is one
-- instruction), each further leaf one more (a `*` by a literal two: `slli L, a, k; add T, L, a` where `n = 2^k + 1`, else `li L, n; mul T, a, L`). `T` is the answer's register `d`, or the spare when an
-- instruction after the first reads `d` (then `mv d, spare`). riscv64 instantiates it
-- (`Target/RiscV64/RegSigop`). OUTSIDE THE PROOF until T3.
------------------------------------------------------------------------

module Once.Arith.Machine.ThreeAddr where

open import Data.Nat using (ℕ; zero; suc; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.CmpOp using (CmpOp)
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; cmul; cdiv; crem; ccmp; Leaf; lword; limm; chainSemL)

record ThreeAddrArch : Set₁ where
  field
    Reg Ins   : Set
    eqR       : Reg → Reg → Bool
    -- `ins d a b`: `d := a ∘ b`; `ins d a n`: `d := a ∘ n` (`n` below `imm-bound`)
    addR subR : Reg → Reg → Reg → Ins
    addN subN : Reg → Reg → ℕ → Ins
    -- D762: `mul d a b`: `d := a * b`, the low word of the product (no immediate form)
    mulR      : Reg → Reg → Reg → Ins
    -- (plan 0.159 C11) `d := a << k`
    shlN      : Reg → Reg → ℕ → Ins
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
    -- D762: the register a literal is formed in (no operand's, not the spare)
    spareL    : Reg
    -- the literals one of its instructions holds as an operand
    imm-bound : ℕ

-- a factor as a shift: `2^k`, or `2^k + 1` (the operand added once more)
data Factor : Set where
  pow pow+1 : ℕ → Factor
  other     : Factor

factor : ℕ → Factor
factor 2 = pow 1
factor 4 = pow 2
factor 8 = pow 3
factor 3 = pow+1 1
factor 5 = pow+1 2
factor 9 = pow+1 3
{-# CATCHALL #-}
factor n = other

module ThreeAddr (A : ThreeAddrArch) where
  open ThreeAddrArch A

  -- an operand: a register, or a literal (plan 0.159 C11)
  data Opnd : Set where
    rg : Reg → Opnd
    li : ℕ → Opnd

  -- operand `i` (`spare` past them: no chain names one, `chainSemL` reads the block's own leaves)
  nth : List Opnd → ℕ → Opnd
  nth []       i       = rg spare
  nth (r ∷ rs) zero    = r
  nth (r ∷ rs) (suc i) = nth rs i

  opnd : List Opnd → Leaf → Opnd
  opnd rs (lword i) = nth rs i
  opnd rs (limm n)  = li n

  readsO : Opnd → Reg → Bool
  readsO (rg r) d = eqR r d
  readsO (li n) d = false

  readsR : List Opnd → Reg → List (COp × Leaf) → Bool
  readsR rs d []             = false
  readsR rs d ((_ , l) ∷ os) = readsO (opnd rs l) d ∨ readsR rs d os

  -- `t := a ∘ b`
  opR : Reg → Reg → COp → Reg → List Ins
  opR t a cadd b     = addR t a b ∷ []
  opR t a csub b     = subR t a b ∷ []
  opR t a cmul b     = mulR t a b ∷ []
  opR t a cdiv b     = divR t a b ∷ []
  opR t a crem b     = remR t a b ∷ []
  opR t a (ccmp o) b = cmpR o t a b

  -- …`b` a literal formed first
  viaL : Reg → Reg → COp → ℕ → List Ins
  viaL t a o n = liN spareL n ∷ opR t a o spareL

  mulL : Reg → Reg → ℕ → Factor → List Ins
  mulL t a n (pow k)   = shlN t a k ∷ []
  mulL t a n (pow+1 k) = shlN spareL a k ∷ addR t spareL a ∷ []
  mulL t a n other     = viaL t a cmul n

  opN : Reg → Reg → COp → ℕ → List Ins
  opN t a cadd n     = if n <ᵇ imm-bound then addN t a n ∷ [] else viaL t a cadd n
  opN t a csub n     = if n <ᵇ imm-bound then subN t a n ∷ [] else viaL t a csub n
  opN t a cmul n     = mulL t a n (factor n)
  opN t a cdiv n     = viaL t a cdiv n
  opN t a crem n     = viaL t a crem n
  opN t a (ccmp o) n = viaL t a (ccmp o) n

  opOn : Reg → Reg → COp → Opnd → List Ins
  opOn t a o (rg b) = opR t a o b
  opOn t a o (li n) = opN t a o n

  opsOn : List Opnd → Reg → List (COp × Leaf) → List Ins
  opsOn rs t []             = []
  opsOn rs t ((o , l) ∷ os) = opOn t t o (opnd rs l) ++ opsOn rs t os

  mvIn : Reg → Reg → List Ins
  mvIn t a = if eqR a t then [] else mvR t a ∷ []

  -- the chain into `t` (the first leaf a register: it and the next leaf in one instruction)
  firstC : List Opnd → Reg → Opnd → List (COp × Leaf) → List Ins
  firstC rs t (rg a) []             = mvIn t a
  firstC rs t (rg a) ((o , l) ∷ os) = opOn t a o (opnd rs l) ++ opsOn rs t os
  firstC rs t (li n) os             = liN t n ∷ opsOn rs t os

  -- what the instructions after the first read
  laterR : List Opnd → Reg → Opnd → List (COp × Leaf) → Bool
  laterR rs d (rg a) []       = false
  laterR rs d (rg a) (o ∷ os) = readsR rs d os
  laterR rs d (li n) os       = readsR rs d os

  chainInto : List Opnd → Reg → Reg → Chain → List Ins
  chainInto rs d t (chain f os) = firstC rs t (opnd rs f) os ++ mvIn d t

  chainCode : List Opnd → Reg → Chain → List Ins
  chainCode rs d (chain f os) = chainInto rs d (if laterR rs d (opnd rs f) os then spare else d) (chain f os)

  -- ★ the SigOps the arch computes inline: a chain body
  isChain : Maybe Chain → Bool
  isChain (just _) = true
  isChain nothing  = false

  -- (at the operands known to be literals)
  inlineL : ∀ {A B} → SigOpInfo A B → (ℕ → Maybe ℕ) → Bool
  inlineL si ls = isChain (chainSemL imm-bound ls (SigOpInfo.sem si))

  inline? : ∀ {A B} → SigOpInfo A B → Bool
  inline? si = inlineL si (λ _ → nothing)

  litsOf : List Opnd → ℕ → Maybe ℕ
  litsOf []            i       = nothing
  litsOf (rg r ∷ os)   zero    = nothing
  litsOf (li n ∷ os)   zero    = just n
  litsOf (rg r ∷ os)   (suc i) = litsOf os i
  litsOf (li n ∷ os)   (suc i) = litsOf os i

  codeOr : List Opnd → Reg → Maybe Chain → List Ins
  codeOr rs d (just c) = chainCode rs d c
  codeOr rs d nothing  = trapI ∷ []

  -- ★ the lowering
  rsigop : ∀ {A B} → SigOpInfo A B → List Opnd → Reg → List Ins
  rsigop si rs d = codeOr rs d (chainSemL imm-bound (litsOf rs) (SigOpInfo.sem si))

  -- ★ D637: every instruction of the lowering is one of the arch record's (for a property of the
  -- arch's instructions, as "no label": `FlatComposition.reg-op-no-label`)
  record Each (P : Ins → Set) : Set where
    field
      par : ∀ d a b → P (addR d a b)
      psr : ∀ d a b → P (subR d a b)
      pmr : ∀ d a b → P (mulR d a b)
      pdr : ∀ d a b → P (divR d a b)
      prr : ∀ d a b → P (remR d a b)
      pan : ∀ d a n → P (addN d a n)
      psn : ∀ d a n → P (subN d a n)
      psh : ∀ d a k → P (shlN d a k)
      pli : ∀ d n → P (liN d n)
      pmv : ∀ d a → P (mvR d a)
      pt  : P trapI
      pcm : ∀ o d a b → All P (cmpR o d a b)

  module Only {P : Ins → Set} (E : Each P) where
    open Each E

    either : ∀ (b : Bool) {xs ys} → All P xs → All P ys → All P (if b then xs else ys)
    either true  px py = px
    either false px py = py

    mvIn-all : ∀ t a → All P (mvIn t a)
    mvIn-all t a = either (eqR a t) [] (pmv _ _ ∷ [])

    opR-all : ∀ t a o b → All P (opR t a o b)
    opR-all t a cadd b     = par _ _ _ ∷ []
    opR-all t a csub b     = psr _ _ _ ∷ []
    opR-all t a cmul b     = pmr _ _ _ ∷ []
    opR-all t a cdiv b     = pdr _ _ _ ∷ []
    opR-all t a crem b     = prr _ _ _ ∷ []
    opR-all t a (ccmp o) b = pcm _ _ _ _

    viaL-all : ∀ t a o n → All P (viaL t a o n)
    viaL-all t a o n = pli _ _ ∷ opR-all t a o spareL

    mulL-all : ∀ t a n f → All P (mulL t a n f)
    mulL-all t a n (pow k)   = psh _ _ _ ∷ []
    mulL-all t a n (pow+1 k) = psh _ _ _ ∷ par _ _ _ ∷ []
    mulL-all t a n other     = viaL-all t a cmul n

    opN-all : ∀ t a o n → All P (opN t a o n)
    opN-all t a cadd n     = either (n <ᵇ imm-bound) (pan _ _ _ ∷ []) (viaL-all t a cadd n)
    opN-all t a csub n     = either (n <ᵇ imm-bound) (psn _ _ _ ∷ []) (viaL-all t a csub n)
    opN-all t a cmul n     = mulL-all t a n (factor n)
    opN-all t a cdiv n     = viaL-all t a cdiv n
    opN-all t a crem n     = viaL-all t a crem n
    opN-all t a (ccmp o) n = viaL-all t a (ccmp o) n

    opOn-all : ∀ t a o b → All P (opOn t a o b)
    opOn-all t a o (rg b) = opR-all t a o b
    opOn-all t a o (li n) = opN-all t a o n

    opsOn-all : ∀ rs t os → All P (opsOn rs t os)
    opsOn-all rs t []             = []
    opsOn-all rs t ((o , l) ∷ os) = ++⁺ (opOn-all t t o (opnd rs l)) (opsOn-all rs t os)

    firstC-all : ∀ rs t f os → All P (firstC rs t f os)
    firstC-all rs t (rg a) []             = mvIn-all t a
    firstC-all rs t (rg a) ((o , l) ∷ os) = ++⁺ (opOn-all t a o (opnd rs l)) (opsOn-all rs t os)
    firstC-all rs t (li n) os             = pli _ _ ∷ opsOn-all rs t os

    chainCode-all : ∀ rs d c → All P (chainCode rs d c)
    chainCode-all rs d (chain f os) = ++⁺ (firstC-all rs t (opnd rs f) os) (mvIn-all d t)
      where t = if laterR rs d (opnd rs f) os then spare else d

    codeOr-all : ∀ rs d mc → All P (codeOr rs d mc)
    codeOr-all rs d (just c) = chainCode-all rs d c
    codeOr-all rs d nothing  = pt ∷ []

    rsigop-all : ∀ {A B} (si : SigOpInfo A B) rs d → All P (rsigop si rs d)
    rsigop-all si rs d = codeOr-all rs d (chainSemL imm-bound (litsOf rs) (SigOpInfo.sem si))
