-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitJoint — plan 0.159 R4 (D549): ★ THE STRAIGHT-LINE
-- STEP'S JOINT: a VCode step of a straight-line instruction against the
-- flat run of its code, at the level `EmitStep.StepSim` asks.
--
-- Part 1, the stretch's bookkeeping: a straight stretch that did not halt
-- moved the pc by its length (`runS-pc`), and one of instructions keeping the
-- frame (`Keeps`: its reservation and the current frame, on the step and on
-- its fault) keeps them (`runS-keeps`) — so the layout's facts at the start
-- (`EmitPost.P.FitsC`) hold at the end.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc; +-identityʳ; +-assoc)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (_∧_; _∨_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Relation.Nullary using (yes; no)
import Data.Nat
import Once.LinCore.EmitNames
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId)
open import Once.LinCore.Flat using (Lit)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)

module Once.LinCore.EmitJoint (fmt : TargetNum) {FS : FrameSemantics} where

open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; gate-ok)
open FlatState using (floc; falloc; fpc)
open import Once.LinCore.EmitFlat {FS} using (runS; runS-halted; pc-step; At; At-++ˡ; At-++ʳ; Straight; run-straight)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open import Once.LinCore.VAlloc fmt using (memN; unionN; minusN; useI; defI; copyOf; module Walk)

private
  true≢false : true ≡ false → ⊥
  true≢false ()

-- ★ a stretch that did not halt moved the pc by its length
runS-pc : ∀ t fs → LocState.halted (floc (runS t fs)) ≡ false → fpc (runS t fs) ≡ fpc fs + length t
runS-pc []      fs h = sym (+-identityʳ (fpc fs))
runS-pc (i ∷ t) fs h = go (LocState.halted (floc fs)) refl
  where
    fs₁ = flat-step-straight i fs
    go : ∀ b → LocState.halted (floc fs) ≡ b → fpc (runS (i ∷ t) fs) ≡ fpc fs + length (i ∷ t)
    go true  e = ⊥-elim (true≢false (trans (sym (trans (cong (λ z → LocState.halted (floc z)) run-eq) e)) h))
      where
        run-eq : runS (i ∷ t) fs ≡ fs
        run-eq = cong (λ b → if b then fs else runS t fs₁) e
    go false e = trans (cong fpc run-eq) (trans (runS-pc t fs₁ h′) (trans (cong (_+ length t) (pc-step i fs h₁)) (sym (+-suc (fpc fs) (length t)))))
      where
        run-eq : runS (i ∷ t) fs ≡ runS t fs₁
        run-eq = cong (λ b → if b then fs else runS t fs₁) e
        h′ : LocState.halted (floc (runS t fs₁)) ≡ false
        h′ = trans (cong (λ z → LocState.halted (floc z)) (sym run-eq)) h
        h₁ : LocState.halted (floc fs₁) ≡ false
        h₁ = byH (LocState.halted (floc fs₁)) refl
          where
            byH : ∀ b → LocState.halted (floc fs₁) ≡ b → LocState.halted (floc fs₁) ≡ false
            byH true  q = ⊥-elim (true≢false (trans (sym (trans (cong (λ z → LocState.halted (floc z)) (runS-halted t fs₁ q)) q)) h′))
            byH false q = q

-- ★ an instruction keeping the frame: the reservation and the current frame, stepped or faulted
record Keeps (i : AbstractInstr) : Set where
  field
    k-slots : ∀ fs → AllocState.frame-slots (falloc (flat-step-straight i fs)) ≡ AllocState.frame-slots (falloc fs)
    k-cur   : ∀ fs → AllocState.current-frame (falloc (flat-step-straight i fs)) ≡ AllocState.current-frame (falloc fs)

-- a straight step's allocator: the instruction's, or the start's on a fault
keeps-of : ∀ i → (∀ s al → AllocState.frame-slots (proj₂ (AbstractExec.exec-abstract {FS} i s al)) ≡ AllocState.frame-slots al)
         → (∀ s al → AllocState.current-frame (proj₂ (AbstractExec.exec-abstract {FS} i s al)) ≡ AllocState.current-frame al)
         → Keeps i
keeps-of i es ec = record { k-slots = λ fs → by-gate fs (λ a → AllocState.frame-slots a) (es (floc fs) (falloc fs))
                          ; k-cur   = λ fs → by-gate fs (λ a → AllocState.current-frame a) (ec (floc fs) (falloc fs)) }
  where
    by-gate : ∀ {X : Set} fs (g : AllocState {FS} → X) → g (proj₂ (AbstractExec.exec-abstract {FS} i (floc fs) (falloc fs))) ≡ g (falloc fs)
            → g (falloc (flat-step-straight i fs)) ≡ g (falloc fs)
    by-gate fs g e = go (gate-ok i (floc fs) (falloc fs))
      where
        go : ∀ b → g (falloc (straight-at b i fs)) ≡ g (falloc fs)
        go true  = e
        go false = refl

-- ★ a stretch of them keeps the frame
runS-keeps : ∀ t → All Keeps t → ∀ fs
           → (AllocState.frame-slots (falloc (runS t fs)) ≡ AllocState.frame-slots (falloc fs))
           × (AllocState.current-frame (falloc (runS t fs)) ≡ AllocState.current-frame (falloc fs))
runS-keeps []      []       fs = refl , refl
runS-keeps (i ∷ t) (K ∷ Ks) fs = go (LocState.halted (floc fs))
  where
    fs₁ = flat-step-straight i fs
    go : ∀ b → (AllocState.frame-slots (falloc (if b then fs else runS t fs₁)) ≡ AllocState.frame-slots (falloc fs))
             × (AllocState.current-frame (falloc (if b then fs else runS t fs₁)) ≡ AllocState.current-frame (falloc fs))
    go true  = refl , refl
    go false = trans (proj₁ (runS-keeps t Ks fs₁)) (Keeps.k-slots K fs) , trans (proj₂ (runS-keeps t Ks fs₁)) (Keeps.k-cur K fs)

-- the instructions the straight-line code uses
kp-load : ∀ s r → Keeps (instr-load s r)
kp-load s r = keeps-of (instr-load s r) (λ _ _ → refl) (λ _ _ → refl)

kp-store : ∀ r p → Keeps (instr-store r p)
kp-store r p = keeps-of (instr-store r p) (λ _ _ → refl) (λ _ _ → refl)

kp-alloc : ∀ n → Keeps (instr-alloc-heap n)
kp-alloc n = keeps-of (instr-alloc-heap n) (λ _ _ → refl) (λ _ _ → refl)

------------------------------------------------------------------------
-- Part 2: ★ THE RELATION, IN ONE FUNCTION'S FRAME, AND THE STRAIGHT STEP
------------------------------------------------------------------------

-- what a union holds: a name of one side
mem-union : ∀ n xs ys → memN n (unionN xs ys) ≡ true → (memN n xs ≡ true) ⊎ (memN n ys ≡ true)
mem-union n []       ys m = inj₂ m
mem-union n (x ∷ xs) ys m = go (memN x (unionN xs ys)) refl
  where
    acc = unionN xs ys
    left : memN n xs ≡ true → memN n (x ∷ xs) ≡ true
    left q = Once.LinCore.EmitNames.∨-l fmt (n Data.Nat.≡ᵇ x) q
    lift : (memN n xs ≡ true) ⊎ (memN n ys ≡ true) → (memN n (x ∷ xs) ≡ true) ⊎ (memN n ys ≡ true)
    lift (inj₁ q) = inj₁ (left q)
    lift (inj₂ q) = inj₂ q
    go : ∀ c → memN x acc ≡ c → (memN n (x ∷ xs) ≡ true) ⊎ (memN n ys ≡ true)
    go true  e = lift (mem-union n xs ys (subst (λ c → memN n (if c then acc else x ∷ acc) ≡ true) e m))
    go false e = byX (n Data.Nat.≡ᵇ x) refl
      where
        m′ : (n Data.Nat.≡ᵇ x) ∨ memN n acc ≡ true
        m′ = subst (λ c → memN n (if c then acc else x ∷ acc) ≡ true) e m
        byX : ∀ b → (n Data.Nat.≡ᵇ x) ≡ b → (memN n (x ∷ xs) ≡ true) ⊎ (memN n ys ≡ true)
        byX true  eb = inj₁ (subst (λ b → b ∨ memN n xs ≡ true) (sym eb) refl)
        byX false eb = lift (mem-union n xs ys (Once.LinCore.EmitNames.∨-r fmt (n Data.Nat.≡ᵇ x) m′ eb))

open import Data.Nat using (_<ᵇ_)
open import Once.LinCore.VCode fmt using (VFun; VIns; VCode; _⨾_; module Step; module Machine)
open import Once.LinCore.VCheck fmt using (apart; module Defd)
import Once.LinCore.VEmit
open import Once.LinCore.EmitLit fmt {FS} using (module Rel)
open import Once.LinCore.EmitPost fmt {FS} using (module P)
open import Once.LinCore.EmitNames fmt using (module Def; module OnWalk; not-one; ∧-r)

module Joint (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (LI Pm ps : ℕ → List ℕ)
             (image : AbstractTrace) (FR : ℕ)
             (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
             (slfit : ∀ n → (col n <ᵇ k) ≡ false → (suc (B + col n) <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; stepI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
  open Rel ldConst using (MemRel; module MemRel; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (insC; codeC)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)
  open Walk LI Pm using (walk)
  open OnWalk LI Pm col using (def-live; def-sep)
  open Defd LI Pm using (codeD)
  open P ldConst k B col using (FitsC)

  Defined : Env → List ℕ → Set
  Defined e D = ∀ n → memN n D ≡ true → Σ _ λ w → e n ≡ just w

  -- ★ THE RELATION, running, in one function's frame
  record Run (σ : VState) (fs : FlatState) : Set where
    field
      rel    : MemRel B (VState.vmem σ) fs
      runs   : LocState.halted (floc fs) ≡ false
      slots  : AllocState.frame-slots (falloc fs) ≡ FR
      names  : NamesAt (VState.env σ) fs (proj₁ (walk (VState.code σ)))
      apartC : apart col (proj₂ (walk (VState.code σ))) ≡ true
      D      : List ℕ
      defd   : codeD D (VState.code σ) ≡ true
      dfn    : Defined (VState.env σ) D
      lab    : ℕ
      at     : At image (fpc fs) (proj₁ (codeC ps lab (VState.code σ)))

  fits : ∀ fs → AllocState.frame-slots (falloc fs) ≡ FR → ∀ n → FitsC (col n) fs
  fits fs e n = gpfit n , λ q → subst (λ z → (suc (B + col n) <ᵇ z) ≡ true) (sym e) (slfit n q)

  -- ★ what a straight-line instruction defining one name (not a move) brings
  record InsFacts (i : VIns ℕ) (d : ℕ) (e : Env) (m : Mem) (fs : FlatState) : Set where
    field
      f-def  : defI i ≡ d ∷ []
      f-copy : copyOf i ≡ []
      f-str  : All Straight (insC i)
      f-keep : All Keeps (insC i)
      f-step : ∀ {Lin out : List ℕ} → NamesAt e fs Lin
             → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
             → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
             → MemRel B (proj₂ (stepI i e m)) (runS (insC i) fs) × NamesAt (proj₁ (stepI i e m)) (runS (insC i) fs) out
               × LocState.halted (floc (runS (insC i) fs)) ≡ false
      f-env  : ∀ n → n ≢ d → proj₁ (stepI i e m) n ≡ e n
      f-dn   : Σ _ λ w → proj₁ (stepI i e m) d ≡ just w

  -- ★★ THE STRAIGHT STEP: the VCode step against the flat run of the instruction's code
  straight : ∀ (i : VIns ℕ) d c frm bl e m st fs → Run (vstate frm bl (i ⨾ c) e m st) fs → InsFacts i d e m fs
           → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c (proj₁ (stepI i e m)) (proj₂ (stepI i e m)) st
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC i) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Run (stepS VP (vstate frm bl (i ⨾ c) e m st)) (runS (insC i) fs)
  straight i d c frm bl e m st fs Rn F step-eq =
    proj₁ chain , proj₁ (proj₂ chain) , proj₂ (proj₂ chain) , subst (λ σ → Run σ fs′) (sym step-eq) run′
    where
      open InsFacts F
      r = stepI i e m
      fs′ = runS (insC i) fs
      rest = proj₁ (codeC ps (Run.lab Rn) c)
      chain = run-straight image (insC i) fs (λ _ → At-++ˡ image (fpc fs) (insC i) rest (Run.at Rn)) f-str
      ds = def-sep i c d f-def f-copy (Run.apartC Rn)
      post = f-step {proj₁ (walk (i ⨾ c))} {proj₁ (walk c)} (Run.names Rn) (def-live i c d f-def) (proj₁ ds)
      dfn′ : Defined (proj₁ r) (unionN (defI i) (Run.D Rn))
      dfn′ n mn = byN (n Data.Nat.≟ d)
        where
          byN : Relation.Nullary.Dec (n ≡ d) → Σ _ λ w → proj₁ r n ≡ just w
          byN (yes refl) = f-dn
          byN (no ne)    = inD (mem-union n (defI i) (Run.D Rn) mn)
            where
              inD : (memN n (defI i) ≡ true) ⊎ (memN n (Run.D Rn) ≡ true) → Σ _ λ w → proj₁ r n ≡ just w
              inD (inj₁ q) = ⊥-elim (true≢false (trans (sym (subst (λ ds′ → memN n ds′ ≡ true) f-def q)) (not-one ne)))
              inD (inj₂ q) = let (w , ew) = Run.dfn Rn n q in w , trans (f-env n ne) ew
      run′ : Run (vstate frm bl c (proj₁ r) (proj₂ r) st) fs′
      run′ = record
        { rel    = proj₁ post
        ; runs   = proj₂ (proj₂ post)
        ; slots  = trans (proj₁ (runS-keeps (insC i) f-keep fs)) (Run.slots Rn)
        ; names  = proj₁ (proj₂ post)
        ; apartC = proj₂ ds
        ; D      = unionN (defI i) (Run.D Rn)
        ; defd   = ∧-r _ (Run.defd Rn)
        ; dfn    = dfn′
        ; lab    = Run.lab Rn
        ; at     = subst (λ p → At image p rest) (sym (runS-pc (insC i) fs (proj₂ (proj₂ post))))
                         (At-++ʳ image (fpc fs) (insC i) rest (Run.at Rn)) }

  ----------------------------------------------------------------------
  -- ★ the instances: their code's instructions, the step equation, the facts
  ----------------------------------------------------------------------

  open InFun owner B fb col using (put)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (set; outOf; run)
  open import Once.LinCore.EmitFlat {FS} using (st-load; st-store)

  -- `put d`'s one instruction
  put-all : ∀ {Q : AbstractInstr → Set} d → Q (instr-load (s-reg Output) (Gp (col d))) → Q (store-at-slot (suc (B + col d))) → All Q (put d)
  put-all {Q} d q₁ q₂ = go (col d <ᵇ k)
    where
      go : ∀ b → All Q (if b then instr-load (s-reg Output) (Gp (col d)) ∷ [] else store-at-slot (suc (B + col d)) ∷ [])
      go true  = q₁ ∷ []
      go false = q₂ ∷ []

  -- the environment after naming `d`
  set-other : ∀ (e : Env) d w n → n ≢ d → set e d w n ≡ e n
  set-other e d w n ne = go (n Data.Nat.≟ d)
    where
      go : (q : Relation.Nullary.Dec (n ≡ d)) → (if Relation.Nullary.does q then just w else e n) ≡ e n
      go (yes p) = ⊥-elim (ne p)
      go (no _)  = refl

  set-same : ∀ (e : Env) d w → set e d w d ≡ just w
  set-same e d w = go (d Data.Nat.≟ d)
    where
      go : (q : Relation.Nullary.Dec (d ≡ d)) → (if Relation.Nullary.does q then just w else e d) ≡ just w
      go (yes _) = refl
      go (no ¬p) = ⊥-elim (¬p refl)

  -- a running machine steps by its instruction
  step-eq : ∀ {σ X : VState} → stepS VP σ ≡ (if LocState.halted (Mem.loc (VState.vmem σ)) then σ else X)
          → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false → stepS VP σ ≡ X
  step-eq {σ} {X} e h = trans e (cong (λ b → if b then σ else X) h)

  vm-runs : ∀ {σ fs} → Run σ fs → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
  vm-runs Rn = trans (MemRel.hlt-eq (Run.rel Rn)) (Run.runs Rn)

  -- ★★ `vlit d v`
  open import Once.Type using (FitsInReg)
  open import Once.Semantics.Machine using (LitPayload)
  open import Once.LinCore.EmitLit fmt {FS} using (module LitStep)
  open LitStep ldConst k B owner fb col using (vlit-step)
  open import Once.LinCore.VCode fmt using (vlit)

  joint-vlit : ∀ {b} (v : Lit b) {A} {p : FitsInReg A} {x : LitPayload p} → ldConst v ≡ instr-load-const p x
             → ∀ d c frm bl e m st fs → Run (vstate frm bl (vlit d v ⨾ c) e m st) fs
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vlit d v)) fs)) λ ch
               → chain-ctrls ch ≡ 0 × Run (stepS VP (vstate frm bl (vlit d v ⨾ c) e m st)) (runS (insC (vlit d v)) fs)
  joint-vlit v {p = p} {x} eq d c frm bl e m st fs Rn =
    straight (vlit d v) d c frm bl e m st fs Rn facts (step-eq refl (vm-runs Rn))
    where
      facts : InsFacts (vlit d v) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = subst Straight (sym eq) (st-load (s-const p x) Output) ∷ put-all d (st-load (s-reg Output) (Gp (col d))) (st-store Output (p-slot (suc (B + col d))))
        ; f-keep = subst Keeps (sym eq) (kp-load (s-const p x) Output) ∷ put-all d (kp-load (s-reg Output) (Gp (col d))) (kp-store Output (p-slot (suc (B + col d))))
        ; f-step = λ {Lin} {out} nm live sep → vlit-step v eq d e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep
        ; f-env  = λ n ne → set-other e d (outOf (run (ldConst v) m)) n ne
        ; f-dn   = outOf (run (ldConst v) m) , set-same e d (outOf (run (ldConst v) m)) }

  -- `into d src`'s instructions
  open InFun owner B fb col using (into)
  into-all : ∀ {Q : AbstractInstr → Set} d src → Q (instr-load src (Gp (col d))) → Q (instr-load src Output) → Q (store-at-slot (suc (B + col d)))
           → All Q (into d src)
  into-all {Q} d src q₁ q₂ q₃ = go (col d <ᵇ k)
    where
      go : ∀ b → All Q (if b then instr-load src (Gp (col d)) ∷ [] else instr-load src Output ∷ store-at-slot (suc (B + col d)) ∷ [])
      go true  = q₁ ∷ []
      go false = q₂ ∷ q₃ ∷ []

  -- ★★ `vtag d t`, `vcode d ℓ`: a constant
  open import Once.LinCore.EmitInto fmt {FS} using (module IntoStep)
  open IntoStep ldConst k B owner fb col using (vtag-step; vcode-step)
  open import Once.LinCore.VCode fmt using (vtag; vcode; valloc)

  joint-vtag : ∀ d t c frm bl e m st fs → Run (vstate frm bl (vtag d t ⨾ c) e m st) fs
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vtag d t)) fs)) λ ch
               → chain-ctrls ch ≡ 0 × Run (stepS VP (vstate frm bl (vtag d t ⨾ c) e m st)) (runS (insC (vtag d t)) fs)
  joint-vtag d t c frm bl e m st fs Rn =
    straight (vtag d t) d c frm bl e m st fs Rn facts (step-eq refl (vm-runs Rn))
    where
      w = outOf (run (instr-load (s-tag t) Output) m)
      facts : InsFacts (vtag d t) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = into-all d (s-tag t) (st-load (s-tag t) (Gp (col d))) (st-load (s-tag t) Output) (st-store Output (p-slot (suc (B + col d))))
        ; f-keep = into-all d (s-tag t) (kp-load (s-tag t) (Gp (col d))) (kp-load (s-tag t) Output) (kp-store Output (p-slot (suc (B + col d))))
        ; f-step = λ {Lin} {out} nm live sep → vtag-step d t e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep
        ; f-env  = λ n ne → set-other e d w n ne
        ; f-dn   = w , set-same e d w }

  joint-vcode : ∀ d ℓ c frm bl e m st fs → Run (vstate frm bl (vcode d ℓ ⨾ c) e m st) fs
              → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vcode d ℓ)) fs)) λ ch
                → chain-ctrls ch ≡ 0 × Run (stepS VP (vstate frm bl (vcode d ℓ ⨾ c) e m st)) (runS (insC (vcode d ℓ)) fs)
  joint-vcode d ℓ c frm bl e m st fs Rn =
    straight (vcode d ℓ) d c frm bl e m st fs Rn facts (step-eq refl (vm-runs Rn))
    where
      w = outOf (run (instr-load (s-code ℓ) Output) m)
      facts : InsFacts (vcode d ℓ) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = into-all d (s-code ℓ) (st-load (s-code ℓ) (Gp (col d))) (st-load (s-code ℓ) Output) (st-store Output (p-slot (suc (B + col d))))
        ; f-keep = into-all d (s-code ℓ) (kp-load (s-code ℓ) (Gp (col d))) (kp-load (s-code ℓ) Output) (kp-store Output (p-slot (suc (B + col d))))
        ; f-step = λ {Lin} {out} nm live sep → vcode-step d ℓ e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep
        ; f-env  = λ n ne → set-other e d w n ne
        ; f-dn   = w , set-same e d w }

  -- ★★ `valloc d j`
  open import Once.LinCore.EmitOut fmt {FS} using (module OutStep)
  open OutStep ldConst k B owner fb col using (valloc-step)
  open import Once.LinCore.EmitFlat {FS} using (st-alloc)

  joint-valloc : ∀ d j c frm bl e m st fs → Run (vstate frm bl (valloc d j ⨾ c) e m st) fs
               → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (valloc d j)) fs)) λ ch
                 → chain-ctrls ch ≡ 0 × Run (stepS VP (vstate frm bl (valloc d j ⨾ c) e m st)) (runS (insC (valloc d j)) fs)
  joint-valloc d j c frm bl e m st fs Rn =
    straight (valloc d j) d c frm bl e m st fs Rn facts (step-eq refl (vm-runs Rn))
    where
      w = outOf (run (instr-alloc-heap j) m)
      facts : InsFacts (valloc d j) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = st-alloc j ∷ put-all d (st-load (s-reg Output) (Gp (col d))) (st-store Output (p-slot (suc (B + col d))))
        ; f-keep = kp-alloc j ∷ put-all d (kp-load (s-reg Output) (Gp (col d))) (kp-store Output (p-slot (suc (B + col d))))
        ; f-step = λ {Lin} {out} nm live sep → valloc-step d j e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep
        ; f-env  = λ n ne → set-other e d w n ne
        ; f-dn   = w , set-same e d w }
