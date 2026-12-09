-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.Relation (was `VBaseR`, T4b) — plan 0.159 R2b (D706/D707): ★ THE BASE RELATION of
-- the ahead simulation (`VCode.Sim.AheadSimulation.Ahead`'s `R₀`), apart from its steps.
--
-- `BaseR`: the image's point related to the machine (`VRelated`), its code
-- halted-free (`HFree`: compiled code holds no `halted`; only a halting
-- op's step reaches one, and `step₀` answers that step by `VHalt`), and the
-- ids' placement one-to-one on what is held (`Inj`, the fold call's
-- premise). `HFree` gives `no-halted₀` at once.
--
-- `inj-keep`: a step that allocates nothing keeps `Inj` at the same
-- placement — the held counts after (`InvH` fixes them: `i-exact`) are the
-- trace's play on the counts before, which no event but `alloc` raises.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _+_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m∸n≤m)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Sim.Base.Relation
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Insᴵ; end; _⨾_; case; ecase; halted; loop; open1; openω; nopen; copen; fopen; call; Key; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; []ʳ; frm; _∷ⁱ_)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; loops; isLoop)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf; ioEvent)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; vctrls)
open import Once.LinCore.Image.Configurations fmt bw using (Cfg; Sh)
open import Once.LinCore.Core.Values fmt bw using (Ev; alloc; free; peek; io; stp; tmp; Trace; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (Heap; step; play; δ; ios)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; inv-stepH)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
import Data.Nat
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Trace.Residue

------------------------------------------------------------------------
-- 1. ★ HALTED-FREE CODE: no `halted` on the code or in a loop's body, and
-- (D712) no trampoline's cell part (`open1`, `openω`, `nopen`, `copen`,
-- `fopen`; D741: not `reclose`, a lowered instruction: only in the `ktr*` blocks, which are no universe
-- block — the VCode trampolines are `VCode.Compile.Lower.tramp`'s, run whole by a cell's
-- call). Block code: what a compiled block and main are.
------------------------------------------------------------------------

-- ★ a key other than a trampoline (D724: what a direct call may call)
NotTr : ∀ {σ} → Key σ → Set
NotTr (ktr1 _ _ _) = ⊥
NotTr (ktrω _ _ _) = ⊥
NotTr (ktro _ _ _) = ⊥
NotTr (ktrc _ _)   = ⊥
NotTr (ktrf _ _)   = ⊥
{-# CATCHALL #-}
NotTr _            = ⊤

mutual
  HFree : ∀ {sh U} → Codeᴵ sh U → Set
  HFree end         = ⊤
  HFree (i ⨾ k)     = HFreeI i × HFree k
  HFree (case a b)  = HFree a × HFree b
  HFree (ecase a b) = HFree a × HFree b
  HFree halted      = ⊥

  HFreeI : ∀ {sh sh′} → Insᴵ sh sh′ → Set
  HFreeI (loop b) = HFree b
  HFreeI (call κ) = NotTr κ
  HFreeI open1    = ⊥
  HFreeI openω    = ⊥
  HFreeI nopen    = ⊥
  HFreeI copen    = ⊥
  HFreeI fopen    = ⊥
  {-# CATCHALL #-}
  HFreeI _        = ⊤

-- ★ (D717) what the return stack resumes is block code too: each frame's and loop's code
HFreeR : ∀ {U T} → Ret U T → Set
HFreeR []ʳ             = ⊤
HFreeR (frm k es os r) = HFree k × HFreeR r
HFreeR (k ∷ⁱ r)        = HFree k × HFreeR r

hf-nh : ∀ {sh U} {c : Codeᴵ sh U} → HFree c → c ≡ halted → ⊥
hf-nh () refl

------------------------------------------------------------------------
-- 2. ★ THE PLACEMENT KEPT BY A STEP THAT ALLOCATES NOTHING
------------------------------------------------------------------------

NoA : Ev → Set
NoA (alloc _) = ⊥
{-# CATCHALL #-}
NoA _         = ⊤

NoAlloc : Trace → Set
NoAlloc = All NoA

step-le : ∀ e h → NoA e → ∀ j → step e h j ≤ h j
step-le (alloc i) h () j
step-le (free i) h _ j = m∸n≤m (h j) (δ i j)
step-le (peek i) h _ j = ≤-refl
step-le (io _ _ _) h _ j = ≤-refl
step-le (stp _ _) h _ j = ≤-refl
step-le (tmp _) h _ j = ≤-refl

play-le : ∀ t h → NoAlloc t → ∀ j → play t h j ≤ h j
play-le []      h []         j = ≤-refl
play-le (e ∷ t) h (na ∷ nas) j = ≤-trans (play-le t (step e h) nas j) (step-le e h na j)

-- ★ an event that touches no cell's birth and shows nothing: a free, a read, a temporary
Mute : Ev → Set
Mute (free _)    = ⊤
Mute (peek _)    = ⊤
Mute (tmp _)     = ⊤
Mute (alloc _)   = ⊥
Mute (io _ _ _)  = ⊥
Mute (stp _ _)   = ⊥

mute-na : ∀ {t} → All Mute t → NoAlloc t
mute-na []                        = []
mute-na {free _ ∷ _}    (_ ∷ ms)  = tt ∷ mute-na ms
mute-na {peek _ ∷ _}    (_ ∷ ms)  = tt ∷ mute-na ms
mute-na {tmp _ ∷ _}     (_ ∷ ms)  = tt ∷ mute-na ms
mute-na {alloc _ ∷ _}   (() ∷ _)
mute-na {io _ _ _ ∷ _}  (() ∷ _)
mute-na {stp _ _ ∷ _}   (() ∷ _)

mute-nio : ∀ {t} → All Mute t → ios t ≡ []
mute-nio []                       = refl
mute-nio {free _ ∷ _}   (_ ∷ ms)  = mute-nio ms
mute-nio {peek _ ∷ _}   (_ ∷ ms)  = mute-nio ms
mute-nio {tmp _ ∷ _}    (_ ∷ ms)  = mute-nio ms
mute-nio {alloc _ ∷ _}  (() ∷ _)
mute-nio {io _ _ _ ∷ _} (() ∷ _)
mute-nio {stp _ _ ∷ _}  (() ∷ _)

-- the invariant fixes the held counts
invH-unique : ∀ {sh U T} {m : Cfg sh} {r : Ret U T} {n h₁ h₂} → InvH m r n h₁ → InvH m r n h₂ → ∀ i → h₁ i ≡ h₂ i
invH-unique inv₁ inv₂ i = trans (InvH.i-exact inv₁ i) (sym (InvH.i-exact inv₂ i))

inj-less : ∀ {θ : Id → ℕ} {h h′ : Heap} → Inj θ h → (∀ i → h′ i ≤ h i) → Inj θ h′
inj-less inj le i j hi hj pos e = inj i j (≤-trans hi (le i)) (≤-trans hj (le j)) pos e

-- ★ a step allocating nothing keeps the placement one-to-one
inj-keep : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m m′ n n′ t h θ}
         → StepI c r m n t c′ r′ m′ n′ → InvH m r n h → NoAlloc t → Inj θ h
         → ∀ {h′} → InvH m′ r′ n′ h′ → Inj θ h′
inj-keep {t = t} {h = h} st inv na inj {h′} inv′ =
  inj-less inj (λ i → subst (_≤ h i) (invH-unique (proj₂ (inv-stepH st inv)) inv′ i) (play-le t h na i))

------------------------------------------------------------------------
-- 3. ★ THE BASE RELATION
------------------------------------------------------------------------

module BR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameOK)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState)

  record BaseR {sh U′} (c : Codeᴵ sh U′) (r : Ret U′ T₀) (m : Cfg sh) (n : ℕ) (σ : VState) (k : ℕ) : Set where
    constructor base
    field
      rel : VRelated c r m n σ
      hf  : HFree c
      inj : ∀ {h} → InvH m r n h → Inj (VRelated.v-θ rel) h
      hfr : HFreeR r
      -- (D722) the frames in force
      fok : FrameOK σ

  -- no base point is halted
  no-halted₀ : ∀ {sh U′} {r : Ret U′ T₀} {m n σ k} → BaseR (halted {sh} {U′}) r m n σ k → ⊥
  no-halted₀ b = BaseR.hf b

  -- ★ where a step of the base lands (`VCode.Sim.AheadSimulation.Ahead.AheadR`'s fields, the log and the credit):
  -- the machine `N` steps on, the image on an io-free path to a base point; a case's result, packed
  -- into `AheadR` by the assembly (so a case module applies no simulation module)
  module L (Pv : List (VFun ℕ)) where
    open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (stepsS)
    open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0)

    record Land {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′}
                (st : StepI c r m n t c′ r′ m′ n′) (σ : VState) (k : ℕ) : Set where
      constructor land
      field
        N k′     : ℕ
        {sh* U*} : Sh
        {c*}     : Codeᴵ sh* U*
        {r*}     : Ret U* T₀
        {m*}     : Cfg sh*
        {n* k₀}  : ℕ
        {mt}     : Trace
        path  : StepsI c′ r′ m′ n′ mt c* r* m* n*
        nio   : ios mt ≡ []
        base′ : BaseR c* r* m* n* (stepsS Pv N σ) k₀
        cred  : k′ ≡ loops path + k₀
        log   : LocState.ev-log (locOf {FS} ldConst fr (stepsS Pv N σ)) ≡ LocState.ev-log (locOf {FS} ldConst fr σ) ++ evsOf t
        bound : isLoop st + k′ ≤ vctrls {FS} ldConst fr Pv N σ + k
        -- ★ (D744) the residue along the machine's `N` steps
        tr    : Tr N σ

    -- ★ a step the machine does not take: the base at the image's next point, the credit kept
    stayL : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ σ k₀}
          → (st : StepI c r m n t c′ r′ m′ n′) → BaseR c′ r′ m′ n′ σ k₀ → ios t ≡ [] → isLoop st ≡ 0 → Land st σ k₀
    stayL {σ = σ} {k₀ = k₀} st b e l =
      land 0 k₀ done refl b refl
           (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) e) (++-identityʳ _)))
           (subst (λ z → z + k₀ ≤ k₀) (sym l) ≤-refl)
           (tr-0 {σ})
