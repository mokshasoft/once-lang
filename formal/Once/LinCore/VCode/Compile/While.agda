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
import Data.Product
open import Data.Bool using (Bool; true; false; _∧_; not)
import Once.LinCore.VCode.Compile.Alloc
open import Once.LinCore.VCode.Compile.WordSig fmt using (pureB)
open import Once.SigOp.Info using (effect)
open import Once.LinCore.CoreOpt.Rewrite fmt using (wordsOnly)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.LinCore.Core.TypeEquality fmt using (eqT)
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

-- names all distinct (a block's parameters must be: `Check.Soundness.uniqB`)
uniqN : List Data.Nat.ℕ → Bool
uniqN []       = true
uniqN (p ∷ ps) = not (Once.LinCore.VCode.Compile.Alloc.memN fmt p ps) ∧ uniqN ps

-- (plan 0.159, ana Part B, B3) none of the names `xs` among `ys`
disjN : List Data.Nat.ℕ → List Data.Nat.ℕ → Bool
disjN []       ys = true
disjN (x ∷ xs) ys = not (Once.LinCore.VCode.Compile.Alloc.memN fmt x ys) ∧ disjN xs ys

-- the pairs that move (a name moved to, from)
moved : List Data.Nat.ℕ → List Data.Nat.ℕ → List (Data.Nat.ℕ × Data.Nat.ℕ)
moved ds ss = Data.List.filterᵇ (λ p → not (Data.Product.proj₁ p Data.Nat.≡ᵇ Data.Product.proj₂ p)) (Data.List.zip ds ss)

-- ★ the moves one after another are a parallel move: the names moved to distinct, none a name moved from (a tree's
-- join, `Arm.Recursion.Moves`; a while's next state, `nextOK`)
movOK : List Data.Nat.ℕ → List Data.Nat.ℕ → Bool
movOK ds ss = uniqN (Data.List.map Data.Product.proj₁ (moved ds ss)) ∧ disjN (Data.List.map Data.Product.proj₁ (moved ds ss)) ss

-- the names all below a counter
belowB : Data.Nat.ℕ → List Data.Nat.ℕ → Bool
belowB c []       = true
belowB c (n ∷ ns) = (n Data.Nat.<ᵇ c) ∧ belowB c ns

-- ★ a while's next state may be moved to the loop's names `ds`: a parallel move, and the names below the counter `c`
-- (they are, the loop's names made before its arms'; decided here, so no arm's point carries it)
nextOK : Data.Nat.ℕ → List Data.Nat.ℕ → List Data.Nat.ℕ → Bool
nextOK c ds ss = movOK ds ss ∧ belowB c ds

infixr 5 _▹_
_▹_ : ∀ {sh sh′ T} → Pre sh sh′ → Codeᴵ sh′ T → Codeᴵ sh T
[] ▹ c      = c
(i ∷ p) ▹ c = i ⨾ (p ▹ c)

-- (plan 0.159, ana Part B, B3) a slot of type `E` over `Es` that may be a lent one (`Configurations.ln`, of type the
-- pair of the slot below's and its loan): only a view's pop is a step (`Image.Run.sh-epop`), so an arm's end pops no
-- slot of that shape, and then the image passes its pops whatever the slots hold
lentShape : LTy → List LTy → Bool
lentShape (E ⊗t X) (E′ ∷ _) = eqT E E′
{-# CATCHALL #-}
lentShape _ _ = false

-- environment pops (an arm's lifts closed after its injection), at any operand stack: views, as their types show
data Pops : List LTy → List LTy → Set where
  p0 : ∀ {Es} → Pops Es Es
  p1 : ∀ {E Es Es′} → lentShape E Es ≡ false → Pops Es Es′ → Pops (E ∷ Es) Es′

popsC : ∀ {Es Es′ O} → Pops Es Es′ → Codeᴵ (Es ∣ O) (Es′ ∣ O)
popsC p0       = end
popsC (p1 _ q) = epop ⨾ popsC q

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

consP : ∀ {E Es O T} {c : Codeᴵ (Es ∣ O) T} → (b : Bool) → lentShape E Es ≡ b → PopsV c → PopsV {E ∷ Es} (epop ⨾ c)
consP false e (pv q) = pv (p1 e q)
consP false e pvn    = pvn
consP true  e _      = pvn

popsV : ∀ {Es O T} (c : Codeᴵ (Es ∣ O) T) → PopsV c
popsV end          = pv p0
popsV (epop {E} {Es} ⨾ c) = consP (lentShape E Es) refl (popsV c)
{-# CATCHALL #-}
popsV c            = pvn

-- the arm out of the loop (`linl`) or round again (`linr`), at its payload's code `q ▹ popsC pp`
-- (plan 0.159, ana Part B, B2: moved here from `Lower`) an arm's last injection, else any instruction
data FinS : ∀ {sh sh′} → Insᴵ sh sh′ → Set where
  fin-l : ∀ {Γ} {ds : Defs Γ} {Es L R S} → FinS (prim ds {Es = Es} {S = S} (linl {A = L} {B = R}))
  fin-r : ∀ {Γ} {ds : Defs Γ} {Es L R S} → FinS (prim ds {Es = Es} {S = S} (linr {A = L} {B = R}))
  fin-o : ∀ {sh sh′} {i : Insᴵ sh sh′} → FinS i

finS : ∀ {sh sh′} (i : Insᴵ sh sh′) → FinS i
finS (prim ds linl) = fin-l
finS (prim ds linr) = fin-r
{-# CATCHALL #-}
finS i = fin-o

-- the views read as tests (`Lower.isPops`, `Lower.canWhile`)
popsOK : ∀ {Es O T} {c : Codeᴵ (Es ∣ O) T} → PopsV c → Bool
popsOK (pv _) = true
popsOK pvn    = false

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

  -- (plan 0.159, ana Part B, B2) read through `finS`, the view the lowering's arm walk (`Lower.lowArm`) reads
  armI : ∀ {sh sh′ T} (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) → ArmV (i ⨾ c)
  armI i c = armF i c (finS i)

  armF : ∀ {sh sh′ T} (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) → FinS i → ArmV (i ⨾ c)
  armF _ c fin-l = outP c (popsV c) (armV c)
  armF _ c fin-r = roundP c (popsV c) (armV c)
  armF i c fin-o = consA i (armV c)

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

-- a while's arm: an injection last, but for pops
armOK : ∀ {sh T} {c : Codeᴵ sh T} → ArmV c → Bool
armOK (aout _ _)   = true
armOK (around _ _) = true
armOK ano          = false

-- (plan 0.159, ana Part B, B3 CREDIT DECIDED) a QUIET instruction: a shuffle lowered to names only, a copy or free
-- of words, or a prim that is structure (unit, association, symmetry, distribution), a constant, an injection, the
-- braiding of a sum or a pure SigOp. It enters no code of its own (a word's copy or free is emitted as nothing) and
-- shows the world nothing, so no other round starts inside a test made of them, before its `brt`
quietP : ∀ {Γ A B} → LTm Γ A B → Bool
quietP ρl          = true
quietP ρl⁻         = true
quietP lul         = true
quietP lul⁻        = true
quietP lassoc      = true
quietP lassoc⁻     = true
quietP lswap       = true
quietP ldist       = true
quietP (lconst _)  = true
quietP linl        = true
quietP linr        = true
quietP (lcase _ _) = true
quietP (lop s)     = pureB (effect (Sig.info s))
{-# CATCHALL #-}
quietP _           = false

-- a copy or a free of a value of words (`Lower.FlatK`): the lowering emits nothing for it, the image runs its block
-- whole (`VCode.Sim.Land.FlatCall`)
quietK : ∀ {σ} → Key σ → Bool
quietK (kcopy A) = wordsOnly A
quietK (kfree A) = wordsOnly A
{-# CATCHALL #-}
quietK _         = false

quietI : ∀ {sh sh′} → Insᴵ sh sh′ → Bool
quietI unpair       = true
quietI pair         = true
quietI swap         = true
quietI unit         = true
quietI untag        = true
quietI untag₁       = true
quietI tag₁         = true
quietI elend        = true
quietI eunlend      = true
quietI elift        = true
quietI efst         = true
quietI esnd         = true
quietI (epair _ _)  = true
quietI eapp         = true
quietI epop         = true
quietI eword        = true
quietI (prim _ g)   = quietP g
quietI (call κ)     = quietK κ
{-# CATCHALL #-}
quietI _            = false

quietPre : ∀ {sh sh′} → Pre sh sh′ → Bool
quietPre []      = true
quietPre (i ∷ p) = quietI i ∧ quietPre p

-- a round lowered as a while: a quiet test prefix, then a case whose arms each end in an injection (then pops)
roundOK : ∀ {sh T} {c : Codeᴵ sh T} → RoundV c → Bool
roundOK (rnd p c₁ c₂) = quietPre p ∧ armOK (armV c₁) ∧ armOK (armV c₂)
roundOK rno           = false

module Cov (U : Univ) where
  open In U

  cinPre : ∀ {sh sh′ T} (p : Pre sh sh′) {c : Codeᴵ sh′ T} → CIn (p ▹ c) → CIn (p ▹ end) × CIn c
  cinPre []      e        = tt , e
  cinPre (i ∷ p) (ei , e) = let r = cinPre p e in (ei , Data.Product.proj₁ r) , Data.Product.proj₂ r

  cinPops : ∀ {Es Es′ O} (pp : Pops Es Es′) → CIn (popsC {O = O} pp)
  cinPops p0     = tt
  cinPops (p1 _ q) = tt , cinPops q

  -- the arm without its injection
  cinArm : ∀ {sh sh′ T T′} (q : Pre sh sh′) {c : Codeᴵ sh′ T} {c′ : Codeᴵ sh′ T′} → CIn (q ▹ c) → CIn c′ → CIn (q ▹ c′)
  cinArm []      e        e′ = e′
  cinArm (i ∷ q) (ei , e) e′ = ei , cinArm q e e′
