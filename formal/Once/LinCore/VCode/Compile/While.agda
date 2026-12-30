-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.While — PROTOTYPE (plan 0.159, ana Part B, G2): a loop's round read as a WHILE, by the
-- lowering (`Lower.lowI`'s loop), as the cata arms read a fold's block where it is lowered.
--
-- A round is a straight test prefix `p` (to a sum), then a `case`; each arm a straight prefix, then the injection
-- that sends it out of the loop (`linl`) or round again (`linr`), then the environment pops of its lifts. The
-- lowering then lowers the test at the entry and again at the end of the arm that goes round (the loop rotated, as
-- the cata walks' loops are: the test at the back edge), each arm without its injection (the side known where the
-- arm is lowered, no sum built for the loop's dispatch).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat using (ℕ)

module Once.LinCore.VCode.Compile.While
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_; not)
open import Data.Nat using (_+_; _≡ᵇ_)
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; valloc; vfree; vfreec; vcall; vcallc; vcallt; vbump; jmp; brt; ret; leave)
import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Compile.Simplify
open import Once.LinCore.CoreOpt.Rewrite fmt using (wordsOnly)
import Once.LinCore.VCode.Compile.Alloc

-- VCode's sequencing (the Image's `_⨾_` is in scope)
pattern _⨾ᵛ_ i c = Once.LinCore.VCode.Syntax.VCode._⨾_ i c
infixr 4 _⨾ᵛ_
open import Data.Unit using (⊤; tt)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw

------------------------------------------------------------------------
-- straight code: instructions, no case
------------------------------------------------------------------------

data Pre : Sh → Sh → Set where
  []  : ∀ {sh} → Pre sh sh
  _∷_ : ∀ {sh sh′ sh″} → Insᴵ sh sh′ → Pre sh′ sh″ → Pre sh sh″

------------------------------------------------------------------------
-- ★ (G4) THE TWO LOOPS: an arm round again that allocates one cell and frees nothing, decided on its code here
-- (`oneRoll`); its loop then runs twice over (`Lower.lowT₁`): popping cells while the free list has one, then
-- bumping them (the list empty stays empty: the round frees nothing) — `hand/build.s`'s SPLITFL
------------------------------------------------------------------------

-- an instruction: nothing allocated or freed (0), a cell rolled (1), anything else (2: a call, a closure, a loop)
rollI : ∀ {sh sh′} → Insᴵ sh sh′ → Data.Nat.ℕ
rollI (prim ds lIn)            = 1
rollI (prim ds (lclo F p))     = 2
rollI (prim ds (llam b γ))     = 2
rollI (prim ds (llamω b γ))    = 2
rollI (prim ds (llamωᶜ b₀ γ))  = 2
rollI (prim ds lzero)          = 2
rollI (prim ds lout)           = 2
{-# CATCHALL #-}
rollI (prim ds t)              = 0
-- a copy or free of words only: renaming, no call (`Lower.flatK?`)
rollI (call (kcopy A)) = if wordsOnly A then 0 else 2
rollI (call (kfree A)) = if wordsOnly A then 0 else 2
rollI unpair  = 0
rollI pair    = 0
rollI swap    = 0
rollI unit    = 0
rollI untag   = 0
rollI elend   = 0
rollI eunlend = 0
rollI elift   = 0
rollI efst    = 0
rollI esnd    = 0
rollI epop    = 0
rollI eword   = 0
{-# CATCHALL #-}
rollI i       = 2

rollC : ∀ {sh T} → Codeᴵ sh T → Data.Nat.ℕ
rollC end     = 0
rollC (i ⨾ c) = rollI i + rollC c
{-# CATCHALL #-}
rollC c       = 2

oneRoll : ∀ {sh T} → Codeᴵ sh T → Bool
oneRoll c = rollC c ≡ᵇ 1

-- an instruction: an allocation, else anything (the view the code's reads below go by, so a proof follows them)
data AlV : VIns Data.Nat.ℕ → Set where
  al-a : ∀ d k → AlV (valloc d k)
  al-o : ∀ {i} → AlV i

alV : ∀ i → AlV i
alV (valloc d k) = al-a d k
{-# CATCHALL #-}
alV i            = al-o

-- the code's allocations (name, size), and whether it frees or calls
allocsK : VCode Data.Nat.ℕ → List (Data.Nat.ℕ × Data.Nat.ℕ)
allocsV : ∀ {i} → AlV i → VCode Data.Nat.ℕ → List (Data.Nat.ℕ × Data.Nat.ℕ)
allocsK (i ⨾ᵛ c)            = allocsV (alV i) c
allocsK (jmp l as)          = []
allocsK (brt t l₀ a₀ l₁ a₁) = []
allocsK (ret xs)            = []
allocsK leave               = []
allocsV (al-a d k) c = (d , k) ∷ allocsK c
allocsV al-o       c = allocsK c

freesK : VCode Data.Nat.ℕ → Bool
freesK (vfree p k ⨾ᵛ c)        = true
freesK (vfreec f l k ⨾ᵛ c)     = true
freesK (vcall f as rs ⨾ᵛ c)    = true
freesK (vcallc p w as rs ⨾ᵛ c) = true
freesK (vcallt f as rs ⨾ᵛ c)   = true
{-# CATCHALL #-}
freesK (i ⨾ᵛ c)                = freesK c
{-# CATCHALL #-}
freesK _                      = false

-- the names a code defines; a renaming of names `as` to `bs` (a copy of a code with names of its own, so each name is
-- still read where it is made: the emitter's fusions, `once`)
defsK : VCode Data.Nat.ℕ → List Data.Nat.ℕ
defsK (i ⨾ᵛ c) = Once.LinCore.VCode.Compile.Alloc.defI fmt i Data.List.++ defsK c
{-# CATCHALL #-}
defsK c        = []

renTo : List Data.Nat.ℕ → List Data.Nat.ℕ → Data.Nat.ℕ → Data.Nat.ℕ
renTo (a ∷ as) (b ∷ bs) n = if n ≡ᵇ a then b else renTo as bs n
{-# CATCHALL #-}
renTo as bs n = n

-- the popping round: its first allocation dropped (its cell the block's parameter of that name, taken off the list)
popK : VCode Data.Nat.ℕ → VCode Data.Nat.ℕ
popV : ∀ {i} → AlV i → VCode Data.Nat.ℕ → VCode Data.Nat.ℕ
popK (i ⨾ᵛ c)            = popV (alV i) c
popK (jmp l as)          = jmp l as
popK (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
popK (ret xs)            = ret xs
popK leave               = leave
popV (al-a d k)  c = c
popV {i} al-o    c = i ⨾ᵛ popK c

-- names all distinct (a block's parameters must be: `Check.Soundness.uniqB`)
uniqN : List Data.Nat.ℕ → Bool
uniqN []       = true
uniqN (p ∷ ps) = not (Once.LinCore.VCode.Compile.Alloc.memN fmt p ps) ∧ uniqN ps

-- the bumping round: its cell bumped, its back edge to itself (`l` the popping round's head, `l′` its own)
bumpK : Data.Nat.ℕ → Data.Nat.ℕ → VCode Data.Nat.ℕ → VCode Data.Nat.ℕ
bumpV : Data.Nat.ℕ → Data.Nat.ℕ → ∀ {i} → AlV i → VCode Data.Nat.ℕ → VCode Data.Nat.ℕ
bumpK l l′ (i ⨾ᵛ c)            = bumpV l l′ (alV i) c
bumpK l l′ (jmp m as)          = jmp (if m ≡ᵇ l then l′ else m) as
bumpK l l′ (brt t l₀ a₀ l₁ a₁) = brt t (if l₀ ≡ᵇ l then l′ else l₀) a₀ (if l₁ ≡ᵇ l then l′ else l₁) a₁
bumpK l l′ (ret xs)            = ret xs
bumpK l l′ leave               = leave
bumpV l l′ (al-a d k) c = vbump d k ⨾ᵛ bumpK l l′ c
bumpV l l′ {i} al-o   c = i ⨾ᵛ bumpK l l′ c

infixr 5 _▹_
_▹_ : ∀ {sh sh′ T} → Pre sh sh′ → Codeᴵ sh′ T → Codeᴵ sh T
[] ▹ c      = c
(i ∷ p) ▹ c = i ⨾ (p ▹ c)

-- environment pops (an arm's lifts closed after its injection), at any operand stack
data Pops : List LTy → List LTy → Set where
  p0 : ∀ {Es} → Pops Es Es
  p1 : ∀ {E Es Es′} → Pops Es Es′ → Pops (E ∷ Es) Es′

popsC : ∀ {Es Es′ O} → Pops Es Es′ → Codeᴵ (Es ∣ O) (Es′ ∣ O)
popsC p0     = end
popsC (p1 q) = epop ⨾ popsC q

------------------------------------------------------------------------
-- ★ the round: a test prefix, then a case
------------------------------------------------------------------------

data RoundV {sh T} : Codeᴵ sh T → Set where
  rnd : ∀ {Es X Y S} (p : Pre sh (Es ∣ (X ⊕t Y) ∷ S)) (c₁ : Codeᴵ (Es ∣ X ∷ S) T) (c₂ : Codeᴵ (Es ∣ Y ∷ S) T)
      → RoundV (p ▹ case c₁ c₂)
  rno : ∀ {c} → RoundV c

consR : ∀ {sh sh′ T} (i : Insᴵ sh sh′) {c : Codeᴵ sh′ T} → RoundV c → RoundV (i ⨾ c)
consR i (rnd p c₁ c₂) = rnd (i ∷ p) c₁ c₂
consR i rno           = rno

roundV : ∀ {sh T} (c : Codeᴵ sh T) → RoundV c
roundV (case c₁ c₂) = rnd [] c₁ c₂
roundV (i ⨾ c)      = consR i (roundV c)
{-# CATCHALL #-}
roundV c            = rno

------------------------------------------------------------------------
-- ★ an arm: a prefix, its injection, the pops
------------------------------------------------------------------------

data PopsV {Es O} : ∀ {T} → Codeᴵ (Es ∣ O) T → Set where
  pv  : ∀ {Es′} (q : Pops Es Es′) → PopsV (popsC {O = O} q)
  pvn : ∀ {T} {c : Codeᴵ (Es ∣ O) T} → PopsV c

consP : ∀ {E Es O T} {c : Codeᴵ (Es ∣ O) T} → PopsV c → PopsV {E ∷ Es} (epop ⨾ c)
consP (pv q) = pv (p1 q)
consP pvn    = pvn

popsV : ∀ {Es O T} (c : Codeᴵ (Es ∣ O) T) → PopsV c
popsV end          = pv p0
popsV (epop ⨾ c)   = consP (popsV c)
{-# CATCHALL #-}
popsV c            = pvn

-- the arm out of the loop (`linl`) or round again (`linr`), at its payload's code `q ▹ popsC pp`
data ArmV {sh} : ∀ {T} → Codeᴵ sh T → Set where
  aout  : ∀ {Γ} {ds : Defs Γ} {Es Es′ L R S} (q : Pre sh (Es ∣ L ∷ S)) (pp : Pops Es Es′)
        → ArmV (q ▹ (prim ds (linl {A = L} {B = R}) ⨾ popsC pp))
  around : ∀ {Γ} {ds : Defs Γ} {Es Es′ L R S} (q : Pre sh (Es ∣ R ∷ S)) (pp : Pops Es Es′)
        → ArmV (q ▹ (prim ds (linr {A = L} {B = R}) ⨾ popsC pp))
  ano   : ∀ {T} {c : Codeᴵ sh T} → ArmV c

consA : ∀ {sh sh′ T} (i : Insᴵ sh sh′) {c : Codeᴵ sh′ T} → ArmV c → ArmV (i ⨾ c)
consA i (aout q pp)   = aout (i ∷ q) pp
consA i (around q pp) = around (i ∷ q) pp
consA i ano           = ano

mutual
  armV : ∀ {sh T} (c : Codeᴵ sh T) → ArmV c
  armV (i ⨾ c) = armI i c
  {-# CATCHALL #-}
  armV c       = ano

  armI : ∀ {sh sh′ T} (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) → ArmV (i ⨾ c)
  armI (prim ds linl) c = outP c (popsV c) (armV c)
  armI (prim ds linr) c = roundP c (popsV c) (armV c)
  {-# CATCHALL #-}
  armI i c = consA i (armV c)

  -- the injection last but for pops: the arm; else the injection is inside the prefix
  outP : ∀ {Γ} {ds : Defs Γ} {Es L R S T} (c : Codeᴵ (Es ∣ (L ⊕t R) ∷ S) T) → PopsV c → ArmV c
       → ArmV (prim ds (linl {A = L} {B = R}) ⨾ c)
  outP _ (pv pp) _ = aout [] pp
  outP c pvn a     = consA _ a

  roundP : ∀ {Γ} {ds : Defs Γ} {Es L R S T} (c : Codeᴵ (Es ∣ (L ⊕t R) ∷ S) T) → PopsV c → ArmV c
         → ArmV (prim ds (linr {A = L} {B = R}) ⨾ c)
  roundP _ (pv pp) _ = around [] pp
  roundP c pvn a     = consA _ a

------------------------------------------------------------------------
-- what is lowered: the coverage of the pieces
------------------------------------------------------------------------

module Cov (U : Univ) where
  open In U

  cinPre : ∀ {sh sh′ T} (p : Pre sh sh′) {c : Codeᴵ sh′ T} → CIn (p ▹ c) → CIn (p ▹ end) × CIn c
  cinPre []      e        = tt , e
  cinPre (i ∷ p) (ei , e) = let r = cinPre p e in (ei , Data.Product.proj₁ r) , Data.Product.proj₂ r

  cinPops : ∀ {Es Es′ O} (pp : Pops Es Es′) → CIn (popsC {O = O} pp)
  cinPops p0     = tt
  cinPops (p1 q) = tt , cinPops q

  -- the arm without its injection
  cinArm : ∀ {sh sh′ T T′} (q : Pre sh sh′) {c : Codeᴵ sh′ T} {c′ : Codeᴵ sh′ T′} → CIn (q ▹ c) → CIn c′ → CIn (q ▹ c′)
  cinArm []      e        e′ = e′
  cinArm (i ∷ q) (ei , e) e′ = ei , cinArm q e e′
