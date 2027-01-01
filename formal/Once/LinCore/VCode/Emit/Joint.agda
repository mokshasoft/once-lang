-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Joint (was `EmitJoint`, T4b) — plan 0.159 R4 (D549): ★ THE STRAIGHT-LINE
-- STEP'S JOINT: a VCode step of a straight-line instruction against the
-- flat run of its code, at the level `VCode.Emit.StepSimulation.StepSim` asks.
--
-- Part 1, the stretch's bookkeeping: a straight stretch that did not halt
-- moved the pc by its length (`runS-pc`), and one of instructions keeping the
-- frame (`Keeps`: its reservation and the current frame, on the step and on
-- its fault) keeps them (`runS-keeps`) — so the layout's facts at the start
-- (`VCode.Emit.StraightPost.P.FitsC`) hold at the end.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_)
open import Data.Nat.Properties using (+-suc; +-identityʳ; +-assoc)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (_∧_; _∨_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≢_)
open import Relation.Nullary using (yes; no; Dec; does)
import Data.Nat
import Data.List.Properties
import Once.LinCore.VCode.Emit.Names
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId; LabelId)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Joint (fmt : TargetNum) {FS : FrameSemantics} where

open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; gate-ok; fetch; do-nz; by-push; by-call)
open import Once.CCC.Machine.SavedFrames {FS} using (savedOf)
open import Once.LinCore.VCode.Emit.Frames {FS} using (runS-saved)
open import Once.Type using (fits-int; fits-float)
open FlatState using (floc; falloc; fpc)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-halted; pc-step; At; At-++ˡ; At-++ʳ; Straight; run-straight)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; copyOf; pairs; none; module Walk)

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

-- a run that ends running started running
runS-back : ∀ t fs → LocState.halted (floc (runS t fs)) ≡ false → LocState.halted (floc fs) ≡ false
runS-back []      fs h = h
runS-back (i ∷ t) fs h = go (LocState.halted (floc fs)) refl
  where
    go : ∀ b → LocState.halted (floc fs) ≡ b → LocState.halted (floc fs) ≡ false
    go false e = e
    go true  e = ⊥-elim (true≢false (trans (sym e) (trans (sym (cong (λ z → LocState.halted (floc z)) (runS-halted (i ∷ t) fs e))) h)))

-- the instructions the straight-line code uses
kp-load : ∀ s r → Keeps (instr-load s r)
kp-load s r = keeps-of (instr-load s r) (λ _ _ → refl) (λ _ _ → refl)

kp-store : ∀ r p → Keeps (instr-store r p)
kp-store r p = keeps-of (instr-store r p) (λ _ _ → refl) (λ _ _ → refl)

kp-alloc : ∀ r n → Keeps (instr-alloc-heap r n)
kp-alloc r n = keeps-of (instr-alloc-heap r n) (λ _ _ → refl) (λ _ _ → refl)

kp-free : ∀ n → Keeps (instr-free-heap n)
kp-free n = keeps-of (instr-free-heap n) (λ _ _ → refl) (λ _ _ → refl)

-- (D650) the chain free marks blocks alone
kp-chain : ∀ n cf cl → Keeps (instr-free-chain n cf cl)
kp-chain n cf cl = keeps-of (instr-free-chain n cf cl)
  (λ s al → cong AllocState.frame-slots (proj₂ (AbstractExec.chain-alloc {FS} n (suc (AllocState.next-heap-ref al)) (readReg (LocState.regs s) cf) (readReg (LocState.regs s) cl) s al)))
  (λ s al → cong AllocState.current-frame (proj₂ (AbstractExec.chain-alloc {FS} n (suc (AllocState.next-heap-ref al)) (readReg (LocState.regs s) cf) (readReg (LocState.regs s) cl) s al)))

-- ★ D558: the flat `out-nz` — the frame kept; when it runs, the pc on by one
nz-slots : ∀ v fs → AllocState.frame-slots (falloc (do-nz v fs)) ≡ AllocState.frame-slots (falloc fs)
nz-slots (SV-Lit fits-int n)   fs = Keeps.k-slots (keeps-of (instr-reg-op out-nz) (λ _ _ → refl) (λ _ _ → refl)) fs
nz-slots (SV-Lit fits-float n) fs = refl
nz-slots (SV-Tag t)            fs = refl
nz-slots (SV-Ptr l)            fs = refl
nz-slots (SV-Code c)           fs = refl

-- (plan 0.159 arm 2) …and the saved frames
nz-saved : ∀ v fs → savedOf (falloc (do-nz v fs)) ≡ savedOf (falloc fs)
nz-saved (SV-Lit fits-int n)   fs = go (Registers.out-ok (LocState.regs (floc fs)) ∧ sv-word (Registers.output (LocState.regs (floc fs))))
  where
    go : ∀ b → savedOf (falloc (straight-at b (instr-reg-op out-nz) fs)) ≡ savedOf (falloc fs)
    go true  = refl
    go false = refl
nz-saved (SV-Lit fits-float n) fs = refl
nz-saved (SV-Tag t)            fs = refl
nz-saved (SV-Ptr l)            fs = refl
nz-saved (SV-Code c)           fs = refl

-- (plan 0.159 arm 2) the top frame entered by a push (`Flat.by-push`), index-based
pushedB : FlatState → Bool
pushedB fs = by-push (AllocState.saved-frames (falloc fs)) (AllocState.marks (falloc fs))

-- a call's mark on top: not a push's
call-unpushed : ∀ sv ms → by-call ms ≡ true → by-push sv ms ≡ false
call-unpushed sv       []          ()
call-unpushed sv       (false ∷ _) ()
call-unpushed []       (true ∷ _)  _ = refl
call-unpushed (_ ∷ _)  (true ∷ _)  _ = refl

not-pushed : ∀ fs → (pushedB fs ≡ true → ⊥) → pushedB fs ≡ false
not-pushed fs np = go (pushedB fs) refl
  where
    go : ∀ b → pushedB fs ≡ b → pushedB fs ≡ false
    go true  q = ⊥-elim (np q)
    go false q = q

pushed-kept : ∀ {fs fs′} → savedOf (falloc fs′) ≡ savedOf (falloc fs) → pushedB fs′ ≡ pushedB fs
pushed-kept s = cong (λ v → by-push (proj₁ v) (proj₂ v)) s

-- (plan 0.159 arm 2, the top call) SOME frame of the stack a push's: the running function's, or one a suspended caller
-- pushed before its top call (only a push function calls from a pushed state, and only itself: `Vop.pushOK`)
anyPush : List (FrameSemantics.Frame FS × ℕ) → List Bool → Bool
anyPush (_ ∷ svs) (false ∷ ms) = true
anyPush (_ ∷ svs) (true ∷ ms)  = anyPush svs ms
anyPush (_ ∷ svs) []           = false
anyPush []        ms           = false

anyB : FlatState → Bool
anyB fs = anyPush (AllocState.saved-frames (falloc fs)) (AllocState.marks (falloc fs))

push-any : ∀ svs ms → by-push svs ms ≡ true → anyPush svs ms ≡ true
push-any (_ ∷ _) (false ∷ _) _ = refl

pushed-any : ∀ fs → pushedB fs ≡ true → anyB fs ≡ true
pushed-any fs = push-any (AllocState.saved-frames (falloc fs)) (AllocState.marks (falloc fs))

any-kept : ∀ {fs fs′} → savedOf (falloc fs′) ≡ savedOf (falloc fs) → anyB fs′ ≡ anyB fs
any-kept s = cong (λ v → anyPush (proj₁ v) (proj₂ v)) s

nz-pc : ∀ v fs → LocState.halted (floc (do-nz v fs)) ≡ false → fpc (do-nz v fs) ≡ fpc fs + 1
nz-pc (SV-Lit fits-int n)   fs h = trans (pc-step (instr-reg-op out-nz) fs h) (sym (trans (+-suc (fpc fs) 0) (cong suc (+-identityʳ (fpc fs)))))
nz-pc (SV-Lit fits-float n) fs ()
nz-pc (SV-Tag t)            fs ()
nz-pc (SV-Ptr l)            fs ()
nz-pc (SV-Code c)           fs ()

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
    left q = Once.LinCore.VCode.Emit.Names.∨-l fmt (n Data.Nat.≡ᵇ x) q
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
        byX false eb = lift (mem-union n xs ys (Once.LinCore.VCode.Emit.Names.∨-r fmt (n Data.Nat.≡ᵇ x) m′ eb))

open import Data.Nat using (_<ᵇ_)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; _⨾_; module Step; module Machine; vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc; jmp; brt; ret; leave; vroom; vbumpt; vfits; vkeep; vpush; vpushz; vpop)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; module Defd)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.View
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel; Pub)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (module P)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; module OnWalk; not-one; ∧-r; mem-unionˡ; mem-unionʳ; mem-minus; refl-ᵇ; ≡ᵇ⇒≡′)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap; HeapNS; module Stopped; module Words)
open import Once.Memory.HeapAddress using (offsetHL)
open import Data.Maybe.Properties using (just-injective)
open import Once.Arith.CmpOp using (CmpOp)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (int; float)
import Data.Integer

module Joint (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
             (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
             (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
             (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; stepI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
  open Rel ldConst using (MemRel; module MemRel; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; regSig)
  open InFun owner B fb col us using (insC; codeC)
  private
    module IF = InFun owner B fb col us
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)
  open Walk none LI Pm using (walk)
  open OnWalk LI Pm col using (def-live; def-sep; move-sep; defs-live; defs-sep)
  open Defd LI Pm using (codeD)
  open P ldConst k ro B col using (FitsC)
  open Stopped ldConst using (Stop)
  open Words ldConst using (OutNS; run-ns; run-hns)

  Defined : Env → List ℕ → Set
  Defined e D = ∀ n → memN n D ≡ true → Σ _ λ w → e n ≡ just w

  lab′ : ℕ → LabelId
  lab′ = InFun.lab owner B fb col us

  ins-vop : ∀ s as rs → regSig s ≡ false → insC (vop s as rs) ≡ IF.vopBuf s as rs
  ins-vop s as rs rg = cong (λ b → if b then IF.vopReg s as rs (IF.opRegs IF.noMem (IF.spillFor s (IF.litsM IF.noMem as)) as) else IF.vopBuf s as rs) rg

  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (seqI; segV; own-code)

  -- an instruction that folds nothing: its own code, then the rest's
  seq-code : ∀ nx m i c → seqI i c ≡ true → proj₁ (codeC ps nx m (i ⨾ c)) ≡ insC i ++ proj₁ (codeC ps nx m c)
  seq-code nx m i c q = cong proj₁ (own-code (segV i c) q ps nx m)

  -- ★ (D627) the code at the pc, and the label after it, past a sequential instruction's code
  at-seq : ∀ p nx m i c → seqI i c ≡ true → At image p (proj₁ (codeC ps nx m (i ⨾ c)))
         → At image p (insC i ++ proj₁ (codeC ps nx m c))
  at-seq p nx m i c q a = subst (At image p) (seq-code nx m i c q) a

  at-tl : ∀ p nx m i c → seqI i c ≡ true → At image p (proj₁ (codeC ps nx m (i ⨾ c)))
        → At image (p + length (insC i)) (proj₁ (codeC ps nx m c))
  at-tl p nx m i c q a = At-++ʳ image p (insC i) (proj₁ (codeC ps nx m c)) (at-seq p nx m i c q a)

  -- (plan 0.159 C12.4) the bound on the code, split as the code is
  bel-hd : ∀ nx m i c → seqI i c ≡ true → All Bl (proj₁ (codeC ps nx m (i ⨾ c))) → All Bl (insC i)
  bel-hd nx m i c q b = ++⁻ˡ (insC i) (subst (All Bl) (seq-code nx m i c q) b)

  bel-tl : ∀ nx m i c → seqI i c ≡ true → All Bl (proj₁ (codeC ps nx m (i ⨾ c))) → All Bl (proj₁ (codeC ps nx m c))
  bel-tl nx m i c q b = ++⁻ʳ (insC i) (subst (All Bl) (seq-code nx m i c q) b)

  FallAt : ℕ → ℕ → AbstractTrace → Set
  FallAt p nx t = nx < nb → fetch image (p + length t) ≡ just (instr-ctrl (c-label (lab′ nx)))

  fall-++ : ∀ p nx t t′ → FallAt p nx (t ++ t′) → FallAt (p + length t) nx t′
  fall-++ p nx t t′ f lt =
    subst (λ z → fetch image z ≡ just (instr-ctrl (c-label (lab′ nx))))
          (trans (cong (p +_) (Data.List.Properties.length-++ t)) (sym (+-assoc p (length t) (length t′)))) (f lt)

  fall-tl : ∀ p nx m i c → seqI i c ≡ true → FallAt p nx (proj₁ (codeC ps nx m (i ⨾ c)))
          → FallAt (p + length (insC i)) nx (proj₁ (codeC ps nx m c))
  fall-tl p nx m i c q f = fall-++ p nx (insC i) (proj₁ (codeC ps nx m c)) (subst (FallAt p nx) (seq-code nx m i c q) f)

  -- (plan 0.159 arm 2) the frame's reservation: the function's own under a call's mark; under a push's (its frames
  -- one slot each) the function is bare, `FR ≡ 0`
  record SlotsOK (fs : FlatState) : Set where
    constructor slotsOK
    field
      own  : pushedB fs ≡ false → AllocState.frame-slots (falloc fs) ≡ FR
      bare : pushedB fs ≡ true → FR ≡ 0
      -- (plan 0.159 arm 2) a pushed frame holds its one word
      one  : pushedB fs ≡ true → AllocState.frame-slots (falloc fs) ≡ 1
      -- (the top call) a frame pushed anywhere: the function running is a push function, bare
      bareA : anyB fs ≡ true → FR ≡ 0

  slots-keep : ∀ {fs fs′} → AllocState.frame-slots (falloc fs′) ≡ AllocState.frame-slots (falloc fs) → savedOf (falloc fs′) ≡ savedOf (falloc fs)
             → SlotsOK fs → SlotsOK fs′
  slots-keep {fs} {fs′} e s o = slotsOK (λ q → trans e (SlotsOK.own o (trans (sym (pushed-kept {fs} {fs′} s)) q))) (λ q → SlotsOK.bare o (trans (sym (pushed-kept {fs} {fs′} s)) q))
                                         (λ q → trans e (SlotsOK.one o (trans (sym (pushed-kept {fs} {fs′} s)) q)))
                                         (λ q → SlotsOK.bareA o (trans (sym (any-kept {fs} {fs′} s)) q))

  bare-of : ∀ {fs} → SlotsOK fs → pushedB fs ≡ true → FR ≡ 0
  bare-of o = SlotsOK.bare o

  own-np : ∀ {fs} → SlotsOK fs → (pushedB fs ≡ true → ⊥) → AllocState.frame-slots (falloc fs) ≡ FR
  own-np {fs} o np = SlotsOK.own o (not-pushed fs np)

  own-call : ∀ {fs} → SlotsOK fs → by-call (AllocState.marks (falloc fs)) ≡ true → AllocState.frame-slots (falloc fs) ≡ FR
  own-call {fs} o mk = SlotsOK.own o (call-unpushed (AllocState.saved-frames (falloc fs)) (AllocState.marks (falloc fs)) mk)

  slots-al : ∀ {fs fs′} → falloc fs′ ≡ falloc fs → SlotsOK fs → SlotsOK fs′
  slots-al {fs} {fs′} e = slots-keep {fs} {fs′} (cong AllocState.frame-slots e) (cong savedOf e)

  -- a slot below the function's reservation is below the frame's
  slots-ᵇ : ∀ {fs} → SlotsOK fs → ∀ j → (j <ᵇ FR) ≡ true → (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
  slots-ᵇ {fs} o j q = go (pushedB fs) refl
    where
      go : ∀ b → pushedB fs ≡ b → (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
      go false e = subst (λ z → (j <ᵇ z) ≡ true) (sym (SlotsOK.own o e)) q
      go true  e = ⊥-elim (true≢false (trans (sym q) (subst (λ z → (j <ᵇ z) ≡ false) (sym (SlotsOK.bare o e)) refl)))

  -- ★ THE RELATION, running, in one function's frame
  record Run (σ : VState) (fs : FlatState) : Set where
    field
      rel    : MemRel B (VState.vmem σ) fs
      runs   : LocState.halted (floc fs) ≡ false
      slots  : SlotsOK fs
      names  : NamesAt (VState.env σ) fs (proj₁ (walk (VState.code σ)))
      apartC : apart col (proj₂ (walk (VState.code σ))) ≡ true
      D      : List ℕ
      defd   : codeD D (VState.code σ) ≡ true
      dfn    : Defined (VState.env σ) D
      -- ★ D556 (R4 (e)): no name and no heap word holds a stack pointer
      ns     : ∀ n w → VState.env σ n ≡ just w → NS w
      hns    : HeapNS (Mem.loc (VState.vmem σ))
      -- (D627) the block laid out next; the stub counter
      nx     : ℕ
      lab    : ℕ
      at     : At image (fpc fs) (proj₁ (codeC ps nx lab (VState.code σ)))
      -- plan 0.159 C12.4: what it writes and calls is within the function's bound (`SuspendedCallers.FunP.Bl`)
      bel    : All Bl (proj₁ (codeC ps nx lab (VState.code σ)))
      -- (D627) the code falls into block `nx`, when there is one: its label right after the code
      fall   : FallAt (fpc fs) nx (proj₁ (codeC ps nx lab (VState.code σ)))

  -- (a frame of the function's own reservation)
  fits≡ : ∀ fs → AllocState.frame-slots (falloc fs) ≡ FR → ∀ n → FitsC (col n) fs
  fits≡ fs e n = gpfit n , λ q → subst (λ z → (slot k B (col n) <ᵇ z) ≡ true) (sym e) (slfit n q)

  fits : ∀ fs → SlotsOK fs → ∀ n → FitsC (col n) fs
  fits fs e n = gpfit n , λ q → slots-ᵇ e (slot k B (col n)) (slfit n q)

  -- ★ what a straight-line instruction defining one name (not a move) brings
  record InsFacts (i : VIns ℕ) (d : ℕ) (e : Env) (m : Mem) (fs : FlatState) : Set where
    field
      f-def  : defI i ≡ d ∷ []
      f-copy : copyOf i ≡ []
      f-str  : All Straight (insC i)
      f-keep : All Keeps (insC i)
      f-step : ∀ {Lin out : List ℕ} → (∀ n w → e n ≡ just w → NS w) → (∀ n → memN n (useI i) ≡ true → memN n Lin ≡ true)
             → NamesAt e fs Lin
             → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
             → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
             → (MemRel B (proj₂ (stepI i e m)) (runS (insC i) fs) × NamesAt (proj₁ (stepI i e m)) (runS (insC i) fs) out
                × LocState.halted (floc (runS (insC i) fs)) ≡ false)
               ⊎ Stop (proj₂ (stepI i e m)) (runS (insC i) fs)
      f-env  : ∀ n → n ≢ d → proj₁ (stepI i e m) n ≡ e n
      f-dn   : Σ _ λ w → proj₁ (stepI i e m) d ≡ just w
      f-ns   : (∀ n w → e n ≡ just w → NS w) → HeapNS (Mem.loc m)
             → LocState.halted (Mem.loc (proj₂ (stepI i e m))) ≡ false → NS (proj₁ f-dn)
      f-hns  : (∀ n w → e n ≡ just w → NS w) → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (stepI i e m)))

  -- ★ where a step ends: related and running, or both stopped alike
  Ends : VState → FlatState → Set
  Ends σ fs = Run σ fs ⊎ Stop (VState.vmem σ) fs

  -- ★ D558: THE FLAT SIDE OF A STEP — a chain with no control step, the frame's reservation kept,
  -- the pc past `n` instructions when it ends running (and then it started running)
  record Flat (fs fs′ : FlatState) (n : ℕ) : Set where
    field
      e-M     : ℕ
      e-chain : FlatSteps image e-M fs fs′
      e-ctrl  : chain-ctrls e-chain ≡ 0
      e-slots : AllocState.frame-slots (falloc fs′) ≡ AllocState.frame-slots (falloc fs)
      e-saved : savedOf (falloc fs′) ≡ savedOf (falloc fs)
      e-pc    : LocState.halted (floc fs′) ≡ false → fpc fs′ ≡ fpc fs + n
      e-back  : LocState.halted (floc fs′) ≡ false → LocState.halted (floc fs) ≡ false

  straight-flat : ∀ t fs → (LocState.halted (floc fs) ≡ false → At image (fpc fs) t) → All Straight t → All Keeps t
                → Flat fs (runS t fs) (length t)
  straight-flat t fs a str kp = record
    { e-M = proj₁ ch ; e-chain = proj₁ (proj₂ ch) ; e-ctrl = proj₂ (proj₂ ch)
    ; e-slots = proj₁ (runS-keeps t kp fs) ; e-saved = runS-saved t fs ; e-pc = runS-pc t fs ; e-back = runS-back t fs }
    where
      ch = run-straight image t fs a str

  flat-++ : ∀ {fs₁ fs₂ fs₃ n₁ n₂} → Flat fs₁ fs₂ n₁ → Flat fs₂ fs₃ n₂ → Flat fs₁ fs₃ (n₁ + n₂)
  flat-++ {fs₁} {fs₂} {fs₃} {n₁} {n₂} F G = record
    { e-M = Flat.e-M F + Flat.e-M G
    ; e-chain = FlatSteps-++ (Flat.e-chain F) (Flat.e-chain G)
    ; e-ctrl = trans (chain-ctrls-++ (Flat.e-chain F) (Flat.e-chain G)) (cong₂ _+_ (Flat.e-ctrl F) (Flat.e-ctrl G))
    ; e-slots = trans (Flat.e-slots G) (Flat.e-slots F)
    ; e-saved = trans (Flat.e-saved G) (Flat.e-saved F)
    ; e-pc = λ h → trans (Flat.e-pc G h) (trans (cong (_+ n₂) (Flat.e-pc F (Flat.e-back G h))) (+-assoc (fpc fs₁) n₁ n₂))
    ; e-back = λ h → Flat.e-back F (Flat.e-back G h) }

  -- ★ the VCode side of a step defining one name, against any flat end state; `Sp` the names live after
  -- it (but `d`) that the colouring need not keep off `d`'s colour (none; a move's source, D559)
  record DefFacts (i : VIns ℕ) (d : ℕ) (Sp : ℕ → Set) (e : Env) (m : Mem) (fs fs′ : FlatState) : Set where
    field
      g-def  : defI i ≡ d ∷ []
      g-step : ∀ {Lin out : List ℕ} → (∀ n w → e n ≡ just w → NS w) → (∀ n → memN n (useI i) ≡ true → memN n Lin ≡ true)
             → NamesAt e fs Lin
             → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
             → (∀ n → memN n out ≡ true → n ≢ d → Sp n → col n ≢ col d)
             → (MemRel B (proj₂ (stepI i e m)) fs′ × NamesAt (proj₁ (stepI i e m)) fs′ out × LocState.halted (floc fs′) ≡ false)
               ⊎ Stop (proj₂ (stepI i e m)) fs′
      g-env  : ∀ n → n ≢ d → proj₁ (stepI i e m) n ≡ e n
      g-dn   : Σ _ λ w → proj₁ (stepI i e m) d ≡ just w
      g-ns   : (∀ n w → e n ≡ just w → NS w) → HeapNS (Mem.loc m)
             → LocState.halted (Mem.loc (proj₂ (stepI i e m))) ≡ false → NS (proj₁ g-dn)
      g-hns  : (∀ n w → e n ≡ just w → NS w) → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (stepI i e m)))

  -- ★ (D563) what an instruction defining the names `ds` brings (a sigop's results; one name: `DefFacts`)
  -- (plan 0.166, D788) `Xc`: what the instruction asks of each name live across it (a vop: kept off the block its
  -- SigOp clears), given by the walk
  record DefsFacts (i : VIns ℕ) (ds : List ℕ) (Sp Xc : ℕ → Set) (e : Env) (m : Mem) (fs fs′ : FlatState) : Set where
    field
      h-def  : defI i ≡ ds
      h-step : ∀ {Lin out : List ℕ} → (∀ n w → e n ≡ just w → NS w) → (∀ n → memN n (useI i) ≡ true → memN n Lin ≡ true)
             → NamesAt e fs Lin
             → (∀ n → memN n out ≡ true → memN n ds ≡ false → memN n Lin ≡ true)
             → (∀ n → memN n out ≡ true → memN n ds ≡ false → Sp n → ∀ d → memN d ds ≡ true → col n ≢ col d)
             → (∀ d d′ → memN d ds ≡ true → memN d′ ds ≡ true → d′ ≢ d → col d′ ≢ col d)
             → (∀ n → memN n out ≡ true → memN n ds ≡ false → Xc n)
             → (MemRel B (proj₂ (stepI i e m)) fs′ × NamesAt (proj₁ (stepI i e m)) fs′ out × LocState.halted (floc fs′) ≡ false)
               ⊎ Stop (proj₂ (stepI i e m)) fs′
      h-env  : ∀ n → memN n ds ≡ false → proj₁ (stepI i e m) n ≡ e n
      h-dn   : LocState.halted (Mem.loc (proj₂ (stepI i e m))) ≡ false → ∀ d → memN d ds ≡ true → Σ _ λ w → proj₁ (stepI i e m) d ≡ just w
      h-ns   : (∀ n w → e n ≡ just w → NS w) → HeapNS (Mem.loc m)
             → LocState.halted (Mem.loc (proj₂ (stepI i e m))) ≡ false → ∀ d w → memN d ds ≡ true → proj₁ (stepI i e m) d ≡ just w → NS w
      h-hns  : (∀ n w → e n ≡ just w → NS w) → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (stepI i e m)))

  -- ★★ THE DEFINING STEP: the VCode step against a flat run of the instruction's code
  steps-core : ∀ (i : VIns ℕ) ds {Sp Xc : ℕ → Set} c frm bl e m st fs fs′ → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true
             → (At image (fpc fs) (insC i) → Flat fs fs′ (length (insC i))) → DefsFacts i ds Sp Xc e m fs fs′
             → (∀ n → memN n (proj₁ (walk c)) ≡ true → memN n ds ≡ false → Sp n → ∀ d → memN d ds ≡ true → col n ≢ col d)
               × (∀ d d′ → memN d ds ≡ true → memN d′ ds ≡ true → d′ ≢ d → col d′ ≢ col d)
               × apart col (proj₂ (walk c)) ≡ true
             → (∀ n → memN n (proj₁ (walk c)) ≡ true → memN n ds ≡ false → Xc n)
             → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c (proj₁ (stepI i e m)) (proj₂ (stepI i e m)) st
             → Σ ℕ λ M → Σ (FlatSteps image M fs fs′) λ ch
               → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (i ⨾ c) e m st)) fs′
  steps-core i ds c frm bl e m st fs fs′ Rn sq FL F dsep xc step-eq =
    Flat.e-M Fl , Flat.e-chain Fl , Flat.e-ctrl Fl , subst (λ σ → Ends σ fs′) (sym step-eq) (fin post)
    where
      open DefsFacts F
      r = stepI i e m
      nx = Run.nx Rn
      pl = sq
      rest = proj₁ (codeC ps nx (Run.lab Rn) c)
      Fl = FL (At-++ˡ image (fpc fs) (insC i) rest (at-seq (fpc fs) nx (Run.lab Rn) i c pl (Run.at Rn)))
      uses : ∀ n → memN n (useI i) ≡ true → memN n (proj₁ (walk (i ⨾ c))) ≡ true
      uses n mn = mem-unionˡ n (useI i) (minusN (proj₁ (walk c)) (defI i)) mn
      Kept = MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ (proj₁ (walk c)) × LocState.halted (floc fs′) ≡ false
      post = h-step {proj₁ (walk (i ⨾ c))} {proj₁ (walk c)} (Run.ns Rn) uses (Run.names Rn) (defs-live i c ds h-def) (proj₁ dsep) (proj₁ (proj₂ dsep)) xc
      dfn′ : LocState.halted (Mem.loc (proj₂ r)) ≡ false → Defined (proj₁ r) (unionN (defI i) (Run.D Rn))
      dfn′ hv n mn = byM (memN n ds) refl
        where
          byM : ∀ b → memN n ds ≡ b → Σ _ λ w → proj₁ r n ≡ just w
          byM true  q = h-dn hv n q
          byM false q = inD (mem-union n (defI i) (Run.D Rn) mn)
            where
              inD : (memN n (defI i) ≡ true) ⊎ (memN n (Run.D Rn) ≡ true) → Σ _ λ w → proj₁ r n ≡ just w
              inD (inj₁ p) = ⊥-elim (true≢false (trans (sym (subst (λ ds′ → memN n ds′ ≡ true) h-def p)) q))
              inD (inj₂ p) = let (w , ew) = Run.dfn Rn n p in w , trans (h-env n q) ew
      ns′ : LocState.halted (Mem.loc (proj₂ r)) ≡ false → ∀ n w → proj₁ r n ≡ just w → NS w
      ns′ hv n w en = byM (memN n ds) refl
        where
          byM : ∀ b → memN n ds ≡ b → NS w
          byM true  q = h-ns (Run.ns Rn) (Run.hns Rn) hv n w q en
          byM false q = Run.ns Rn n w (trans (sym (h-env n q)) en)
      run′ : Kept → Run (vstate frm bl c (proj₁ r) (proj₂ r) st) fs′
      run′ post = record
        { rel    = proj₁ post
        ; runs   = proj₂ (proj₂ post)
        ; slots  = slots-keep (Flat.e-slots Fl) (Flat.e-saved Fl) (Run.slots Rn)
        ; names  = proj₁ (proj₂ post)
        ; apartC = proj₂ (proj₂ dsep)
        ; D      = unionN (defI i) (Run.D Rn)
        ; defd   = ∧-r _ (Run.defd Rn)
        ; dfn    = dfn′ hv
        ; ns     = ns′ hv
        ; hns    = h-hns (Run.ns Rn) (Run.hns Rn)
        ; nx     = nx
        ; lab    = Run.lab Rn
        ; at     = subst (λ p → At image p rest) (sym (Flat.e-pc Fl (proj₂ (proj₂ post))))
                         (at-tl (fpc fs) nx (Run.lab Rn) i c pl (Run.at Rn))
        ; bel    = bel-tl nx (Run.lab Rn) i c pl (Run.bel Rn)
        ; fall   = subst (λ p → FallAt p nx rest) (sym (Flat.e-pc Fl (proj₂ (proj₂ post))))
                         (fall-tl (fpc fs) nx (Run.lab Rn) i c pl (Run.fall Rn)) }
        where
          hv = trans (MemRel.hlt-eq (proj₁ post)) (proj₂ (proj₂ post))
      fin : Kept ⊎ Stop (proj₂ r) fs′ → Ends (vstate frm bl c (proj₁ r) (proj₂ r) st) fs′
      fin (inj₁ p) = inj₁ (run′ p)
      fin (inj₂ q) = inj₂ q

  -- one name: `d ∷ []`
  one-in : ∀ d → memN d (d ∷ []) ≡ true
  one-in d = cong (λ b → b Data.Bool.∨ false) (refl-ᵇ d)

  one-is : ∀ {n d} → memN n (d ∷ []) ≡ true → n ≡ d
  one-is {n} {d} q = ≡ᵇ⇒≡′ (∨f (n Data.Nat.≡ᵇ d) q)
    where
      ∨f : ∀ b → b Data.Bool.∨ false ≡ true → b ≡ true
      ∨f true  _ = refl
      ∨f false ()

  one-not : ∀ {n d} → memN n (d ∷ []) ≡ false → n ≢ d
  one-not {n} {d} q refl = true≢false (trans (sym (one-in n)) q)

  defs-one : ∀ {i d Sp e m fs fs′} → DefFacts i d Sp e m fs fs′ → DefsFacts i (d ∷ []) Sp (λ _ → ⊤) e m fs fs′
  defs-one {i} {d} {Sp} {e} {m} F = record
    { h-def  = g-def
    ; h-step = λ {Lin} {out} nsE us nm live sep _ _ → g-step {Lin} {out} nsE us nm (λ n mo ne → live n mo (not-one ne)) (λ n mo ne sp → sep n mo (not-one ne) sp d (one-in d))
    ; h-env  = λ n q → g-env n (one-not q)
    ; h-dn   = λ hv d′ q → subst (λ z → Σ _ λ w → proj₁ (stepI i e m) z ≡ just w) (sym (one-is q)) g-dn
    ; h-ns   = λ nsE H hv d′ w q en → subst NS (just-injective (trans (sym (proj₂ g-dn)) (subst (λ z → proj₁ (stepI i e m) z ≡ just w) (one-is q) en)))
                                                (g-ns nsE H hv)
    ; h-hns  = g-hns }
    where open DefFacts F

  -- ★★ THE ONE-NAME DEFINING STEP
  step-core : ∀ (i : VIns ℕ) d {Sp : ℕ → Set} c frm bl e m st fs fs′ → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true
            → (At image (fpc fs) (insC i) → Flat fs fs′ (length (insC i))) → DefFacts i d Sp e m fs fs′
            → (∀ n → memN n (proj₁ (walk c)) ≡ true → n ≢ d → Sp n → col n ≢ col d) × apart col (proj₂ (walk c)) ≡ true
            → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c (proj₁ (stepI i e m)) (proj₂ (stepI i e m)) st
            → Σ ℕ λ M → Σ (FlatSteps image M fs fs′) λ ch
              → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (i ⨾ c) e m st)) fs′
  step-core i d {Sp} c frm bl e m st fs fs′ Rn sq FL F ds step-eq =
    steps-core i (d ∷ []) {Sp} c frm bl e m st fs fs′ Rn sq FL (defs-one F)
      ((λ n mn nd sp d′ q → subst (λ z → col n ≢ col z) (sym (one-is q)) (proj₁ ds n mn (one-not nd) sp))
       , (λ x y mx my ne → ⊥-elim (ne (trans (one-is my) (sym (one-is mx))))) , proj₂ ds) (λ _ _ _ → tt) step-eq

  -- a definition's separation, with nothing exempt
  def-ds : ∀ (i : VIns ℕ) c d → defI i ≡ d ∷ [] → copyOf i ≡ [] → apart col (proj₂ (walk (i ⨾ c))) ≡ true
         → (∀ n → memN n (proj₁ (walk c)) ≡ true → n ≢ d → ⊤ → col n ≢ col d) × apart col (proj₂ (walk c)) ≡ true
  def-ds i c d eq cp a = (λ n mn ne _ → proj₁ ds n mn ne) , proj₂ ds
    where
      ds = def-sep i c d eq cp a

  -- ★★ THE STRAIGHT STEP: the defining step over the straight run of the instruction's code
  straight : ∀ (i : VIns ℕ) d c frm bl e m st fs → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true → InsFacts i d e m fs
           → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c (proj₁ (stepI i e m)) (proj₂ (stepI i e m)) st
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC i) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (i ⨾ c) e m st)) (runS (insC i) fs)
  straight i d c frm bl e m st fs Rn sq F step-eq =
    step-core i d c frm bl e m st fs (runS (insC i) fs) Rn sq (λ a → straight-flat (insC i) fs (λ _ → a) f-str f-keep) G
      (def-ds i c d f-def f-copy (Run.apartC Rn)) step-eq
    where
      open InsFacts F
      G : DefFacts i d (λ _ → ⊤) e m fs (runS (insC i) fs)
      G = record { g-def = f-def ; g-step = λ {Lin} {out} nsE us nm live sep → f-step {Lin} {out} nsE us nm live (λ n mn ne → sep n mn ne tt)
                 ; g-env = f-env ; g-dn = f-dn ; g-ns = f-ns ; g-hns = f-hns }

  ----------------------------------------------------------------------
  -- ★ the instances: their code's instructions, the step equation, the facts
  ----------------------------------------------------------------------

  open InFun owner B fb col us using (put)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (set; outOf; run)
  open import Once.LinCore.VCode.Emit.Straight {FS} using (st-load; st-store; st-free; st-free-chain)

  -- `put d`'s one instruction
  put-all : ∀ {Q : AbstractInstr → Set} d → Q (instr-load (s-reg Output) (Gp (col d))) → Q (store-at-slot (slot k B (col d))) → All Q (put d)
  put-all {Q} d q₁ q₂ = go (col d <ᵇ k)
    where
      go : ∀ b → All Q (if b then instr-load (s-reg Output) (Gp (col d)) ∷ [] else store-at-slot (slot k B (col d)) ∷ [])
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

  -- `into d src`'s instructions
  open InFun owner B fb col us using (into; litInto)
  into-all : ∀ {Q : AbstractInstr → Set} d src → Q (instr-load src (Gp (col d))) → Q (instr-load src Output) → Q (store-at-slot (slot k B (col d)))
           → All Q (into d src)
  into-all {Q} d src q₁ q₂ q₃ = go (col d <ᵇ k)
    where
      go : ∀ b → All Q (if b then instr-load src (Gp (col d)) ∷ [] else instr-load src Output ∷ store-at-slot (slot k B (col d)) ∷ [])
      go true  = q₁ ∷ []
      go false = q₂ ∷ q₃ ∷ []

  -- ★★ `vlit d v`
  open import Once.Type using (FitsInReg)
  open import Once.Semantics.Machine using (LitPayload)
  open import Once.LinCore.VCode.Emit.Into fmt {FS} using (module IntoStep)
  open IntoStep ldConst k ro B owner fb col us using (vlit-step; vtag-step; vcode-step)

  joint-vlit : ∀ {b} (v : Lit b) {A} {p : FitsInReg A} {x : LitPayload p} → ldConst v ≡ instr-load-const p x
             → ∀ d c frm bl e m st fs → Run (vstate frm bl (vlit d v ⨾ c) e m st) fs → seqI (vlit d v) c ≡ true
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vlit d v)) fs)) λ ch
               → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vlit d v ⨾ c) e m st)) (runS (insC (vlit d v)) fs)
  joint-vlit v {p = p} {x} eq d c frm bl e m st fs Rn q =
    straight (vlit d v) d c frm bl e m st fs Rn q facts (step-eq refl (vm-runs Rn))
    where
      facts : InsFacts (vlit d v) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = subst (λ I → All Straight (litInto d I)) (sym eq) (into-all d (s-const p x) (st-load (s-const p x) (Gp (col d))) (st-load (s-const p x) Output) (st-store Output (p-slot (slot k B (col d)))))
        ; f-keep = subst (λ I → All Keeps (litInto d I)) (sym eq) (into-all d (s-const p x) (kp-load (s-const p x) (Gp (col d))) (kp-load (s-const p x) Output) (kp-store Output (p-slot (slot k B (col d)))))
        ; f-step = λ {Lin} {out} _ _ nm live sep → inj₁ (vlit-step v eq d e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep)
        ; f-env  = λ n ne → set-other e d (outOf (run (ldConst v) m)) n ne
        ; f-dn   = outOf (run (ldConst v) m) , set-same e d (outOf (run (ldConst v) m))
        ; f-ns   = λ _ _ → subst (λ I → OutNS (run I m)) (sym eq) (run-ns (instr-load-const p x) (Mem.loc m) (Mem.alloc m) (λ _ → ns-lit))
        ; f-hns  = λ _ H → subst (λ I → HeapNS (Mem.loc (run I m))) (sym eq) (run-hns (instr-load-const p x) (Mem.loc m) (Mem.alloc m) H (λ H′ → H′)) }

  -- ★★ `vtag d t`, `vcode d ℓ`: a constant

  joint-vtag : ∀ d t c frm bl e m st fs → Run (vstate frm bl (vtag d t ⨾ c) e m st) fs → seqI (vtag d t) c ≡ true
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vtag d t)) fs)) λ ch
               → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vtag d t ⨾ c) e m st)) (runS (insC (vtag d t)) fs)
  joint-vtag d t c frm bl e m st fs Rn q =
    straight (vtag d t) d c frm bl e m st fs Rn q facts (step-eq refl (vm-runs Rn))
    where
      I = instr-load (s-tag t) Output
      w = outOf (run I m)
      facts : InsFacts (vtag d t) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = into-all d (s-tag t) (st-load (s-tag t) (Gp (col d))) (st-load (s-tag t) Output) (st-store Output (p-slot (slot k B (col d))))
        ; f-keep = into-all d (s-tag t) (kp-load (s-tag t) (Gp (col d))) (kp-load (s-tag t) Output) (kp-store Output (p-slot (slot k B (col d))))
        ; f-step = λ {Lin} {out} _ _ nm live sep → inj₁ (vtag-step d t e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep)
        ; f-env  = λ n ne → set-other e d w n ne
        ; f-dn   = w , set-same e d w
        ; f-ns   = λ _ _ → run-ns I (Mem.loc m) (Mem.alloc m) (λ _ → ns-tag)
        ; f-hns  = λ _ H → run-hns I (Mem.loc m) (Mem.alloc m) H (λ H′ → H′) }

  joint-vcode : ∀ d ℓ c frm bl e m st fs → Run (vstate frm bl (vcode d ℓ ⨾ c) e m st) fs
              → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vcode d ℓ)) fs)) λ ch
                → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vcode d ℓ ⨾ c) e m st)) (runS (insC (vcode d ℓ)) fs)
  joint-vcode d ℓ c frm bl e m st fs Rn =
    straight (vcode d ℓ) d c frm bl e m st fs Rn refl facts (step-eq refl (vm-runs Rn))
    where
      I = instr-load (s-code ℓ) Output
      w = outOf (run I m)
      facts : InsFacts (vcode d ℓ) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = into-all d (s-code ℓ) (st-load (s-code ℓ) (Gp (col d))) (st-load (s-code ℓ) Output) (st-store Output (p-slot (slot k B (col d))))
        ; f-keep = into-all d (s-code ℓ) (kp-load (s-code ℓ) (Gp (col d))) (kp-load (s-code ℓ) Output) (kp-store Output (p-slot (slot k B (col d))))
        ; f-step = λ {Lin} {out} _ _ nm live sep → inj₁ (vcode-step d ℓ e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep)
        ; f-env  = λ n ne → set-other e d w n ne
        ; f-dn   = w , set-same e d w
        ; f-ns   = λ _ _ → run-ns I (Mem.loc m) (Mem.alloc m) (λ _ → ns-code)
        ; f-hns  = λ _ H → run-hns I (Mem.loc m) (Mem.alloc m) H (λ H′ → H′) }

  -- ★★ `valloc d j`
  open import Once.LinCore.VCode.Emit.Output fmt {FS} using (module OutStep)
  open OutStep ldConst k ro B owner fb col us using (valloc-step)
  open import Once.LinCore.VCode.Emit.Straight {FS} using (st-alloc)

  -- (plan 0.159) the allocation's code, as the emission chooses it: into `d`'s register itself, or into
  -- `Output` and then `d`'s place
  alloc-by : ∀ {Q : AbstractInstr → Set} d j b → Q (instr-alloc-heap (Gp (col d)) j) → Q (instr-alloc-heap Output j) → All Q (put d)
           → All Q (if b then instr-alloc-heap (Gp (col d)) j ∷ [] else instr-alloc-heap Output j ∷ put d)
  alloc-by d j true  qg qo qp = qg ∷ []
  alloc-by d j false qg qo qp = qo ∷ qp

  joint-valloc : ∀ d j c frm bl e m st fs → Run (vstate frm bl (valloc d j ⨾ c) e m st) fs
               → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (valloc d j)) fs)) λ ch
                 → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (valloc d j ⨾ c) e m st)) (runS (insC (valloc d j)) fs)
  joint-valloc d j c frm bl e m st fs Rn =
    straight (valloc d j) d c frm bl e m st fs Rn refl facts (step-eq refl (vm-runs Rn))
    where
      I = instr-alloc-heap Output j
      w = outOf (run I m)
      facts : InsFacts (valloc d j) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = alloc-by d j (RegOps.alloc-any ro ∧ (col d <ᵇ k)) (st-alloc j) (st-alloc j)
                     (put-all d (st-load (s-reg Output) (Gp (col d))) (st-store Output (p-slot (slot k B (col d)))))
        ; f-keep = alloc-by d j (RegOps.alloc-any ro ∧ (col d <ᵇ k)) (kp-alloc (Gp (col d)) j) (kp-alloc Output j)
                     (put-all d (kp-load (s-reg Output) (Gp (col d))) (kp-store Output (p-slot (slot k B (col d)))))
        ; f-step = λ {Lin} {out} _ _ nm live sep → inj₁ (valloc-step d j e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep)
        ; f-env  = λ n ne → set-other e d w n ne
        ; f-dn   = w , set-same e d w
        ; f-ns   = λ _ _ → run-ns I (Mem.loc m) (Mem.alloc m) (λ _ → ns-heap)
        ; f-hns  = λ _ H → run-hns I (Mem.loc m) (Mem.alloc m) H (λ H′ → H′) }

  -- ★★ (D833 option a) `vbumpt d j`: as `valloc`'s, the block bumped (popped from its list at the expansion)
  open OutStep ldConst k ro B owner fb col us using (vbumpt-step)

  st-bumpt : ∀ r j → Straight (instr-list (l-bumpt r j))
  st-bumpt r j = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

  kp-bumpt : ∀ r j → Keeps (instr-list (l-bumpt r j))
  kp-bumpt r j = keeps-of (instr-list (l-bumpt r j)) (λ _ _ → refl) (λ _ _ → refl)

  -- (its code, as the emission chooses it: into `d`'s register itself, or into `Output` and then `d`'s slot)
  bumpt-by : ∀ {Q : AbstractInstr → Set} d j b → Q (instr-list (l-bumpt (Gp (col d)) j)) → Q (instr-list (l-bumpt Output j))
           → Q (instr-store Output (p-slot (slot k B (col d))))
           → All Q (if b then instr-list (l-bumpt (Gp (col d)) j) ∷ [] else instr-list (l-bumpt Output j) ∷ instr-store Output (p-slot (slot k B (col d))) ∷ [])
  bumpt-by d j true  qg qo qs = qg ∷ []
  bumpt-by d j false qg qo qs = qo ∷ qs ∷ []

  joint-vbumpt : ∀ d j c frm bl e m st fs → Run (vstate frm bl (vbumpt d j ⨾ c) e m st) fs → seqI (vbumpt d j) c ≡ true
               → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vbumpt d j)) fs)) λ ch
                 → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vbumpt d j ⨾ c) e m st)) (runS (insC (vbumpt d j)) fs)
  joint-vbumpt d j c frm bl e m st fs Rn q =
    straight (vbumpt d j) d c frm bl e m st fs Rn q facts (step-eq refl (vm-runs Rn))
    where
      I = instr-list (l-bumpt Output j)
      w = outOf (run I m)
      facts : InsFacts (vbumpt d j) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = bumpt-by d j (col d <ᵇ k) (st-bumpt _ j) (st-bumpt _ j) (st-store Output (p-slot (slot k B (col d))))
        ; f-keep = bumpt-by d j (col d <ᵇ k) (kp-bumpt _ j) (kp-bumpt _ j) (kp-store Output (p-slot (slot k B (col d))))
        ; f-step = λ {Lin} {out} _ _ nm live sep → inj₁ (vbumpt-step d j e m fs {Lin} {out} (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) d) nm live sep)
        ; f-env  = λ n ne → set-other e d w n ne
        ; f-dn   = w , set-same e d w
        ; f-ns   = λ _ _ → run-ns I (Mem.loc m) (Mem.alloc m) (λ _ → ns-heap)
        ; f-hns  = λ _ H → run-hns I (Mem.loc m) (Mem.alloc m) H (λ H′ → H′) }

  ----------------------------------------------------------------------
  -- ★★ D556: through a name's pointer — `vld`, `vaddr`: kept, or both stopped alike
  ----------------------------------------------------------------------

  open import Once.LinCore.VCode.Emit.Load fmt {FS} using (module LoadStep)
  open LoadStep ldConst k ro B owner fb col us using (vld-step; vldM; vld-ns; vld-hns)
  open import Once.LinCore.VCode.Emit.Addr fmt {FS} using (module AddrStep)
  open AddrStep ldConst k ro B owner fb col us using (vaddr-step; vadM; vaddr-ns; vaddr-hns)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (faultM)

  -- the pointer's base, then the rest of the code on the register that holds it
  open InFun owner B fb col us using (base)
  base-all : ∀ {Q : AbstractInstr → Set} p (rest : AbstractReg → AbstractTrace) → (∀ r → All Q (rest r))
           → Q (instr-load (s-word (p-slot (slot k B (col p)))) Input1)
           → All Q (proj₁ (base p) ++ rest (proj₂ (base p)))
  base-all {Q} p rest qr q = go (col p <ᵇ k)
    where
      bs : Bool → AbstractTrace × AbstractReg
      bs b = if b then ([] , Gp (col p)) else (instr-load (s-word (p-slot (slot k B (col p)))) Input1 ∷ [] , Input1)
      go : ∀ b → All Q (proj₁ (bs b) ++ rest (proj₂ (bs b)))
      go true  = qr (Gp (col p))
      go false = q ∷ qr Input1

  -- a name is among its own uses
  self-mem : ∀ p → memN p (p ∷ []) ≡ true
  self-mem p = cong (λ b → b ∨ false) (refl-ᵇ p)

  joint-vld : ∀ d p j c frm bl e m st fs {x} → e p ≡ just x → Run (vstate frm bl (vld d p j ⨾ c) e m st) fs → seqI (vld d p j) c ≡ true
            → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vld d p j)) fs)) λ ch
              → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vld d p j ⨾ c) e m st)) (runS (insC (vld d p j)) fs)
  joint-vld d p j c frm bl e m st fs {x} ep Rn sq =
    straight (vld d p j) d c frm bl e m st fs Rn sq facts (step-eq refl (vm-runs Rn))
    where
      w = outOf (vldM x j m)
      st-eq : stepI (vld d p j) e m ≡ (set e d w , vldM x j m)
      st-eq = cong (Data.Maybe.maybe′ (λ y → set e d (outOf (vldM y j m)) , vldM y j m) (e , faultM m)) ep
      T : AbstractReg → AbstractTrace
      T r = into d (s-word (p-at r j))
      facts : InsFacts (vld d p j) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = base-all p T (λ r → into-all d (s-word (p-at r j)) (st-load _ _) (st-load _ _) (st-store Output (p-slot (slot k B (col d)))))
                     (st-load _ _)
        ; f-keep = base-all p T (λ r → into-all d (s-word (p-at r j)) (kp-load _ _) (kp-load _ _) (kp-store Output (p-slot (slot k B (col d)))))
                     (kp-load _ _)
        ; f-step = λ {Lin} {out} nsE us nm live sep →
                     vld-step d p j e m fs {Lin} {out} {x} ep (us p (self-mem p)) (nsE p x ep) (Run.rel Rn) (Run.runs Rn)
                       (fits fs (Run.slots Rn) d) (fits fs (Run.slots Rn) p) nm live sep
        ; f-env  = λ n ne → trans (cong (λ r → proj₁ r n) st-eq) (set-other e d w n ne)
        ; f-dn   = w , trans (cong (λ r → proj₁ r d) st-eq) (set-same e d w)
        ; f-ns   = λ nsE H hv → vld-ns x j m (nsE p x ep) H (subst (λ r → LocState.halted (Mem.loc (proj₂ r)) ≡ false) st-eq hv)
        ; f-hns  = λ nsE H → subst (λ r → HeapNS (Mem.loc (proj₂ r))) (sym st-eq) (vld-hns x j m H) }

  joint-vaddr : ∀ d p j c frm bl e m st fs {x} → e p ≡ just x → Run (vstate frm bl (vaddr d p j ⨾ c) e m st) fs
              → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vaddr d p j)) fs)) λ ch
                → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vaddr d p j ⨾ c) e m st)) (runS (insC (vaddr d p j)) fs)
  joint-vaddr d p j c frm bl e m st fs {x} ep Rn =
    straight (vaddr d p j) d c frm bl e m st fs Rn refl facts (step-eq refl (vm-runs Rn))
    where
      w = outOf (vadM x j m)
      st-eq : stepI (vaddr d p j) e m ≡ (set e d w , vadM x j m)
      st-eq = cong (Data.Maybe.maybe′ (λ y → set e d (outOf (vadM y j m)) , vadM y j m) (e , faultM m)) ep
      T : AbstractReg → AbstractTrace
      T r = into d (s-addr-at r j)
      facts : InsFacts (vaddr d p j) d e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = base-all p T (λ r → into-all d (s-addr-at r j) (st-load _ _) (st-load _ _) (st-store Output (p-slot (slot k B (col d)))))
                     (st-load _ _)
        ; f-keep = base-all p T (λ r → into-all d (s-addr-at r j) (kp-load _ _) (kp-load _ _) (kp-store Output (p-slot (slot k B (col d)))))
                     (kp-load _ _)
        ; f-step = λ {Lin} {out} nsE us nm live sep →
                     vaddr-step d p j e m fs {Lin} {out} {x} ep (us p (self-mem p)) (Run.rel Rn) (Run.runs Rn)
                       (fits fs (Run.slots Rn) d) (fits fs (Run.slots Rn) p) nm live sep
        ; f-env  = λ n ne → trans (cong (λ r → proj₁ r n) st-eq) (set-other e d w n ne)
        ; f-dn   = w , trans (cong (λ r → proj₁ r d) st-eq) (set-same e d w)
        ; f-ns   = λ nsE H hv → vaddr-ns x j m (subst (λ r → LocState.halted (Mem.loc (proj₂ r)) ≡ false) st-eq hv)
        ; f-hns  = λ nsE H → subst (λ r → HeapNS (Mem.loc (proj₂ r))) (sym st-eq) (vaddr-hns x j m H) }

  ----------------------------------------------------------------------
  -- ★★ D557: a straight-line instruction that names nothing — `vst`, `vfree`
  ----------------------------------------------------------------------

  record KeepFacts (i : VIns ℕ) (e : Env) (m : Mem) (fs : FlatState) : Set where
    field
      k-def  : defI i ≡ []
      k-str  : All Straight (insC i)
      k-keep : All Keeps (insC i)
      k-step : ∀ {Lin out : List ℕ} → (∀ n w → e n ≡ just w → NS w) → (∀ n → memN n (useI i) ≡ true → memN n Lin ≡ true)
             → NamesAt e fs Lin → (∀ n → memN n out ≡ true → memN n Lin ≡ true)
             → (MemRel B (proj₂ (stepI i e m)) (runS (insC i) fs) × NamesAt (proj₁ (stepI i e m)) (runS (insC i) fs) out
                × LocState.halted (floc (runS (insC i) fs)) ≡ false)
               ⊎ Stop (proj₂ (stepI i e m)) (runS (insC i) fs)
      k-env  : ∀ n → proj₁ (stepI i e m) n ≡ e n
      k-hns  : (∀ n w → e n ≡ just w → NS w) → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (stepI i e m)))

  -- every name live after it is live before it; the rest of the code's edges are apart
  keep-live : ∀ (i : VIns ℕ) c → defI i ≡ [] → ∀ n → memN n (proj₁ (walk c)) ≡ true → memN n (proj₁ (walk (i ⨾ c))) ≡ true
  keep-live i c eq n mn = subst (λ ds → memN n (unionN (useI i) (minusN (proj₁ (walk c)) ds)) ≡ true) (sym eq)
                            (mem-unionʳ n (useI i) (minusN (proj₁ (walk c)) []) (mem-minus n (proj₁ (walk c)) [] mn refl))

  keep-apart : ∀ (i : VIns ℕ) c → defI i ≡ [] → apart col (proj₂ (walk (i ⨾ c))) ≡ true → apart col (proj₂ (walk c)) ≡ true
  keep-apart i c eq a = subst (λ ds → apart col (pairs ds (minusN (proj₁ (walk c)) (copyOf i)) ++ pairs ds ds ++ proj₂ (walk c)) ≡ true) eq a

  -- ★★ THE KEEPING STEP: a straight-line instruction that names nothing
  keep-straight : ∀ (i : VIns ℕ) c frm bl e m st fs → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true → KeepFacts i e m fs
                → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c (proj₁ (stepI i e m)) (proj₂ (stepI i e m)) st
                → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC i) fs)) λ ch
                  → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (i ⨾ c) e m st)) (runS (insC i) fs)
  keep-straight i c frm bl e m st fs Rn sq F step-eq =
    proj₁ chain , proj₁ (proj₂ chain) , proj₂ (proj₂ chain) , subst (λ σ → Ends σ fs′) (sym step-eq) (fin post)
    where
      open KeepFacts F
      r = stepI i e m
      fs′ = runS (insC i) fs
      nx = Run.nx Rn
      pl = sq
      rest = proj₁ (codeC ps nx (Run.lab Rn) c)
      chain = run-straight image (insC i) fs (λ _ → At-++ˡ image (fpc fs) (insC i) rest (at-seq (fpc fs) nx (Run.lab Rn) i c pl (Run.at Rn))) k-str
      uses : ∀ n → memN n (useI i) ≡ true → memN n (proj₁ (walk (i ⨾ c))) ≡ true
      uses n mn = mem-unionˡ n (useI i) (minusN (proj₁ (walk c)) (defI i)) mn
      Kept = MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ (proj₁ (walk c)) × LocState.halted (floc fs′) ≡ false
      post = k-step {proj₁ (walk (i ⨾ c))} {proj₁ (walk c)} (Run.ns Rn) uses (Run.names Rn) (keep-live i c k-def)
      dfn′ : Defined (proj₁ r) (unionN (defI i) (Run.D Rn))
      dfn′ n mn = inD (mem-union n (defI i) (Run.D Rn) mn)
        where
          inD : (memN n (defI i) ≡ true) ⊎ (memN n (Run.D Rn) ≡ true) → Σ _ λ w → proj₁ r n ≡ just w
          inD (inj₁ q) = ⊥-elim (true≢false (trans (sym q) (cong (memN n) k-def)))
          inD (inj₂ q) = let (w , ew) = Run.dfn Rn n q in w , trans (k-env n) ew
      run′ : Kept → Run (vstate frm bl c (proj₁ r) (proj₂ r) st) fs′
      run′ post = record
        { rel    = proj₁ post
        ; runs   = proj₂ (proj₂ post)
        ; slots  = slots-keep (proj₁ (runS-keeps (insC i) k-keep fs)) (runS-saved (insC i) fs) (Run.slots Rn)
        ; names  = proj₁ (proj₂ post)
        ; apartC = keep-apart i c k-def (Run.apartC Rn)
        ; D      = unionN (defI i) (Run.D Rn)
        ; defd   = ∧-r _ (Run.defd Rn)
        ; dfn    = dfn′
        ; ns     = λ n w en → Run.ns Rn n w (trans (sym (k-env n)) en)
        ; hns    = k-hns (Run.ns Rn) (Run.hns Rn)
        ; nx     = nx
        ; lab    = Run.lab Rn
        ; at     = subst (λ p → At image p rest) (sym (runS-pc (insC i) fs (proj₂ (proj₂ post))))
                         (at-tl (fpc fs) nx (Run.lab Rn) i c pl (Run.at Rn))
        ; bel    = bel-tl nx (Run.lab Rn) i c pl (Run.bel Rn)
        ; fall   = subst (λ p → FallAt p nx rest) (sym (runS-pc (insC i) fs (proj₂ (proj₂ post))))
                         (fall-tl (fpc fs) nx (Run.lab Rn) i c pl (Run.fall Rn)) }
      fin : Kept ⊎ Stop (proj₂ r) fs′ → Ends (vstate frm bl c (proj₁ r) (proj₂ r) st) fs′
      fin (inj₁ p) = inj₁ (run′ p)
      fin (inj₂ q) = inj₂ q

  open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
  open StoreStep ldConst k ro B owner fb col us using (vst-step; vstM; vst-hns)
  open import Once.LinCore.VCode.Emit.Free fmt {FS} using (module FreeStep)
  open FreeStep ldConst k ro B owner fb col us using (vfree-step; vfrM; vfree-hns; vfreec-step; vfcM; vfreec-hns)
  open import Data.Bool.Properties using (∨-zeroʳ)
  open InFun owner B fb col us using (get)

  -- the first of two names is among them
  first-mem : ∀ p s → memN p (p ∷ s ∷ []) ≡ true
  first-mem p s = cong (λ b → b ∨ memN p (s ∷ [])) (refl-ᵇ p)

  -- the second of two names is among them
  second-mem : ∀ p s → memN s (p ∷ s ∷ []) ≡ true
  second-mem p s = trans (cong (λ b → (s Data.Nat.≡ᵇ p) ∨ (b ∨ false)) (refl-ᵇ s)) (∨-zeroʳ (s Data.Nat.≡ᵇ p))

  joint-vst : ∀ p j s c frm bl e m st fs {x y} → e p ≡ just x → e s ≡ just y → Run (vstate frm bl (vst p j s ⨾ c) e m st) fs
            → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vst p j s)) fs)) λ ch
              → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vst p j s ⨾ c) e m st)) (runS (insC (vst p j s)) fs)
  joint-vst p j s c frm bl e m st fs {x} {y} ep es Rn =
    keep-straight (vst p j s) c frm bl e m st fs Rn refl facts (step-eq refl (vm-runs Rn))
    where
      st-eq : stepI (vst p j s) e m ≡ (e , vstM x y j m)
      st-eq = trans (cong (Data.Maybe.maybe′ (λ x′ → Data.Maybe.maybe′ (λ y′ → e , vstM x′ y′ j m) (e , faultM m) (e s)) (e , faultM m)) ep)
                    (cong (Data.Maybe.maybe′ (λ y′ → e , vstM x y′ j m) (e , faultM m)) es)
      Tv : AbstractReg → AbstractTrace
      Tv r = if col s <ᵇ k then instr-store (Gp (col s)) (p-at r j) ∷ []
             else instr-load (s-word (p-slot (slot k B (col s)))) Output ∷ instr-store Output (p-at r j) ∷ []
      tv-all : ∀ {Q : AbstractInstr → Set} → (∀ r′ r → Q (instr-store r′ (p-at r j))) → Q (instr-load (s-word (p-slot (slot k B (col s)))) Output)
             → ∀ r → All Q (Tv r)
      tv-all {Q} qs ql r = go (col s <ᵇ k)
        where
          go : ∀ b → All Q (if b then instr-store (Gp (col s)) (p-at r j) ∷ []
                            else instr-load (s-word (p-slot (slot k B (col s)))) Output ∷ instr-store Output (p-at r j) ∷ [])
          go true  = qs (Gp (col s)) r ∷ []
          go false = ql ∷ qs Output r ∷ []
      facts : KeepFacts (vst p j s) e m fs
      facts = record
        { k-def  = refl
        ; k-str  = base-all p Tv (tv-all (λ r′ r → st-store r′ (p-at r j)) (st-load _ _)) (st-load _ _)
        ; k-keep = base-all p Tv (tv-all (λ r′ r → kp-store r′ (p-at r j)) (kp-load _ _)) (kp-load _ _)
        ; k-step = λ {Lin} {out} nsE us nm live →
                     vst-step p j s e m fs {Lin} {out} {x} {y} ep es (us p (first-mem p s)) (us s (second-mem p s)) (nsE p x ep)
                       (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) p) (fits fs (Run.slots Rn) s) nm live
        ; k-env  = λ n → cong (λ r → proj₁ r n) st-eq
        ; k-hns  = λ nsE H → subst (λ r → HeapNS (Mem.loc (proj₂ r))) (sym st-eq) (vst-hns x y j m (nsE p x ep) (nsE s y es) H) }

  -- ★★ D650: `vfreec f l j` — `f`'s word into `Output`, `l`'s into `Input1`, the chain free
  joint-vfreec : ∀ f l j c frm bl e m st fs {x y} → e f ≡ just x → e l ≡ just y → Run (vstate frm bl (vfreec f l j ⨾ c) e m st) fs
               → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vfreec f l j)) fs)) λ ch
                 → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vfreec f l j ⨾ c) e m st)) (runS (insC (vfreec f l j)) fs)
  joint-vfreec f l j c frm bl e m st fs {x} {y} ef el Rn =
    keep-straight (vfreec f l j) c frm bl e m st fs Rn refl facts (step-eq refl (vm-runs Rn))
    where
      st-eq : stepI (vfreec f l j) e m ≡ (e , vfcM x y j m)
      st-eq = trans (cong (Data.Maybe.maybe′ (λ x′ → Data.Maybe.maybe′ (λ y′ → e , vfcM x′ y′ j m) (e , faultM m) (e l)) (e , faultM m)) ef)
                    (cong (Data.Maybe.maybe′ (λ y′ → e , vfcM x y′ j m) (e , faultM m)) el)
      gq : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ r n → Q (get r n)
      gq {Q} ql r n = go (col n <ᵇ k)
        where
          go : ∀ b → Q (if b then instr-load (s-reg (Gp (col n))) r else instr-load (s-word (p-slot (slot k B (col n)))) r)
          go true  = ql _ _
          go false = ql _ _
      -- (D813: a name in a register is no load, the chain's end its register)
      fq : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ cf cl → Q (instr-free-chain j cf cl))
         → ∀ bf bl → All Q ((if bf then [] else get Output f ∷ []) ++ ((if bl then [] else get Input1 l ∷ [])
                              ++ (instr-free-chain j (if bf then Gp (col f) else Output) (if bl then Gp (col l) else Input1) ∷ [])))
      fq {Q} ql qc true  true  = qc _ _ ∷ []
      fq {Q} ql qc true  false = gq {Q} ql Input1 l ∷ qc _ _ ∷ []
      fq {Q} ql qc false true  = gq {Q} ql Output f ∷ qc _ _ ∷ []
      fq {Q} ql qc false false = gq {Q} ql Output f ∷ gq {Q} ql Input1 l ∷ qc _ _ ∷ []
      facts : KeepFacts (vfreec f l j) e m fs
      facts = record
        { k-def  = refl
        ; k-str  = fq {Straight} st-load (λ _ _ → st-free-chain j) (col f <ᵇ k) (col l <ᵇ k)
        ; k-keep = fq {Keeps} kp-load (kp-chain j) (col f <ᵇ k) (col l <ᵇ k)
        ; k-step = λ {Lin} {out} nsE us nm live →
                     vfreec-step gpfit f l j e m fs {Lin} {out} {x} {y} ef el (us f (first-mem f l)) (us l (second-mem f l))
                       (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) f) (fits fs (Run.slots Rn) l) nm live
        ; k-env  = λ n → cong (λ r → proj₁ r n) st-eq
        ; k-hns  = λ nsE H → subst (λ r → HeapNS (Mem.loc (proj₂ r))) (sym st-eq) (vfreec-hns x y j m H) }

  joint-vfree : ∀ p j c frm bl e m st fs {x} → e p ≡ just x → Run (vstate frm bl (vfree p j ⨾ c) e m st) fs
              → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vfree p j)) fs)) λ ch
                → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vfree p j ⨾ c) e m st)) (runS (insC (vfree p j)) fs)
  joint-vfree p j c frm bl e m st fs {x} ep Rn =
    keep-straight (vfree p j) c frm bl e m st fs Rn refl facts (step-eq refl (vm-runs Rn))
    where
      st-eq : stepI (vfree p j) e m ≡ (e , vfrM x j m)
      st-eq = cong (Data.Maybe.maybe′ (λ x′ → e , vfrM x′ j m) (e , faultM m)) ep
      get-q : ∀ {Q : AbstractInstr → Set} → Q (instr-load (s-reg (Gp (col p))) Input1) → Q (instr-load (s-word (p-slot (slot k B (col p)))) Input1)
            → Q (get Input1 p)
      get-q {Q} q₁ q₂ = go (col p <ᵇ k)
        where
          go : ∀ b → Q (if b then instr-load (s-reg (Gp (col p))) Input1 else instr-load (s-word (p-slot (slot k B (col p)))) Input1)
          go true  = q₁
          go false = q₂
      -- (plan 0.159: the chain of one, its ends the name's register or `Input1` loaded)
      fq : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ cf cl → Q (instr-free-chain j cf cl))
         → ∀ b → All Q ((if b then [] else get Input1 p ∷ [])
                         ++ (instr-free-chain j (if b then Gp (col p) else Input1) (if b then Gp (col p) else Input1) ∷ []))
      fq {Q} ql qc true  = qc _ _ ∷ []
      fq {Q} ql qc false = get-q {Q} (ql _ _) (ql _ _) ∷ qc _ _ ∷ []
      facts : KeepFacts (vfree p j) e m fs
      facts = record
        { k-def  = refl
        ; k-str  = fq {Straight} st-load (λ _ _ → st-free-chain j) (col p <ᵇ k)
        ; k-keep = fq {Keeps} kp-load (kp-chain j) (col p <ᵇ k)
        ; k-step = λ {Lin} {out} nsE us nm live →
                     vfree-step gpfit p j e m fs {Lin} {out} {x} ep (us p (self-mem p)) (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn) p) nm live
        ; k-env  = λ n → cong (λ r → proj₁ r n) st-eq
        ; k-hns  = λ nsE H → subst (λ r → HeapNS (Mem.loc (proj₂ r))) (sym st-eq) (vfree-hns x j m H) }

  -- ★ (plan 0.159 arm 2) `vroom n` — the flat `l-room` on both sides, a no-op: neither memory changes, the pc moves on
  st-room : ∀ n → Straight (instr-list (l-room n))
  st-room n = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

  kp-room : ∀ n → Keeps (instr-list (l-room n))
  kp-room n = keeps-of (instr-list (l-room n)) (λ _ _ → refl) (λ _ _ → refl)

  joint-vroom : ∀ n c frm bl e m st fs → Run (vstate frm bl (vroom n ⨾ c) e m st) fs → seqI (vroom n) c ≡ true
              → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vroom n)) fs)) λ ch
                → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vroom n ⨾ c) e m st)) (runS (insC (vroom n)) fs)
  joint-vroom n c frm bl e m st fs Rn q =
    keep-straight (vroom n) c frm bl e m st fs Rn q facts (step-eq refl (vm-runs Rn))
    where
      fs′ : FlatState
      fs′ = record fs { fpc = suc (fpc fs) }
      -- the flat step: the pc on, from a running state
      run-eq : LocState.halted (floc fs) ≡ false → runS (insC (vroom n)) fs ≡ fs′
      run-eq h = cong (λ b → if b then fs else fs′) h
      R = Run.rel Rn
      rel′ : MemRel B m fs′
      rel′ = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R
                    ; log-eq = MemRel.log-eq R ; pub = MemRel.pub R }
      facts : KeepFacts (vroom n) e m fs
      facts = record
        { k-def  = refl
        ; k-str  = st-room n ∷ []
        ; k-keep = kp-room n ∷ []
        ; k-step = λ {Lin} {out} nsE us nm live →
                     inj₁ (subst (λ f → MemRel B m f × NamesAt e f out × LocState.halted (floc f) ≡ false) (sym (run-eq (Run.runs Rn)))
                                 (rel′ , (λ x mx w ex → nm x (live x mx) w ex) , Run.runs Rn))
        ; k-env  = λ _ → refl
        ; k-hns  = λ _ H → H }


  -- ★ (D833 option a) `vfits` — the flat `l-fits` on both sides, a no-op on this machine (the frontier against the
  -- limit is the arch's): neither memory changes, the pc moves on
  st-fits : Straight (instr-list l-fits)
  st-fits = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

  kp-fits : Keeps (instr-list l-fits)
  kp-fits = keeps-of (instr-list l-fits) (λ _ _ → refl) (λ _ _ → refl)

  joint-vfits : ∀ c frm bl e m st fs → Run (vstate frm bl (vfits ⨾ c) e m st) fs → seqI vfits c ≡ true
              → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC vfits) fs)) λ ch
                → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vfits ⨾ c) e m st)) (runS (insC vfits) fs)
  joint-vfits c frm bl e m st fs Rn q =
    keep-straight vfits c frm bl e m st fs Rn q facts (step-eq refl (vm-runs Rn))
    where
      fs′ : FlatState
      fs′ = record fs { fpc = suc (fpc fs) }
      -- the flat step: the pc on, from a running state
      run-eq : LocState.halted (floc fs) ≡ false → runS (insC vfits) fs ≡ fs′
      run-eq h = cong (λ b → if b then fs else fs′) h
      R = Run.rel Rn
      rel′ : MemRel B m fs′
      rel′ = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R
                    ; log-eq = MemRel.log-eq R ; pub = MemRel.pub R }
      facts : KeepFacts vfits e m fs
      facts = record
        { k-def  = refl
        ; k-str  = st-fits ∷ []
        ; k-keep = kp-fits ∷ []
        ; k-step = λ {Lin} {out} nsE us nm live →
                     inj₁ (subst (λ f → MemRel B m f × NamesAt e f out × LocState.halted (floc f) ≡ false) (sym (run-eq (Run.runs Rn)))
                                 (rel′ , (λ x mx w ex → nm x (live x mx) w ex) , Run.runs Rn))
        ; k-env  = λ _ → refl
        ; k-hns  = λ _ H → H }

  -- ★★ (plan 0.159 arm 2) `vkeep s` in a function with no frame (`FR ≡ 0`): every name in a register, its code the flat
  -- `c-keep` of `s`'s register; both machines push `s`'s word into a new frame of one slot (`Step.pushM`, `Flat.push-word`)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (pushM; pushzM; pushIf)
  open FlatMachine {FS} using (push-word; push-if; flat-exec-instr; enter-frame; present; tag-test; reg-test; flat-fault)
  open MemOps {FS} using (readLoc)
  open import Once.CCC.Machine.Locations using (AtDynamic)

  -- no frame: no slot colour
  reg0 : FR ≡ 0 → ∀ n → (col n <ᵇ k) ≡ true
  reg0 z n = go (col n <ᵇ k) refl
    where
      go : ∀ b → (col n <ᵇ k) ≡ b → b ≡ true
      go true  q = refl
      go false q = ⊥-elim (true≢false (trans (sym (slfit n q)) (cong (slot k B (col n) <ᵇ_) z)))

  private
    if-t : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
    if-t refl = refl

    rd-reg : ∀ {X : Set} b {r r′ s s′ : X} → b ≡ true → r ≡ r′ → (if b then r else s) ≡ (if b then r′ else s′)
    rd-reg true q e = e

  -- (the other tree walks W5) a push of one register's word, `vkeep`'s or `vpush`'s (the flat `c-keep`, `c-push`: both
  -- `do-push`): the facts of the instruction it needs given, each `refl` at both
  -- a name's word, in its register (no frame)
  opnd-reg : ∀ s cd frm bl e m st fs {x} → FR ≡ 0 → Run (vstate frm bl cd e m st) fs → memN s (proj₁ (walk cd)) ≡ true → e s ≡ just x
           → opndWord (floc fs) (ro-reg (Gp (col s))) ≡ just x
  opnd-reg s cd frm bl e m st fs {x} z Rn mn es =
    subst (λ b → ifRd (b ∧ reg-ok rgs (Gp cs)) (just (readReg rgs (Gp cs))) ≡ just x) (sym (gpfit s rk)) (fin (reg-ok rgs (Gp cs)) rd)
    where
      cs = col s
      rk = reg0 z s
      rgs = LocState.regs (floc fs)
      nmx : rdC fs cs ≡ just x
      nmx = Run.names Rn s mn x es
      rd : (if reg-ok rgs (Gp cs) then just (readReg rgs (Gp cs)) else nothing) ≡ just x
      rd = trans (sym (if-t rk)) nmx
      fin : ∀ o → (if o then just (readReg rgs (Gp cs)) else nothing) ≡ just x → ifRd o (just (readReg rgs (Gp cs))) ≡ just x
      fin true  p = p
      fin false ()

  -- the flat step of an instruction whose code is the flat `I` alone
  step-one : ∀ (i : VIns ℕ) I c frm bl e m st fs fs′ → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true → insC i ≡ I ∷ []
           → flat-exec-instr I image fs ≡ fs′ → FlatSteps image 1 fs fs′
  step-one i I c frm bl e m st fs fs′ Rn q ins ex =
    FlatStepsAPI._∷_ (Run.runs Rn , f₀) (subst (λ f → FlatSteps image 0 f fs′) (sym ex) FlatStepsAPI.[])
    where
      rest = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      a₀ : At image (fpc fs) (I ∷ rest)
      a₀ = subst (λ t → At image (fpc fs) (t ++ rest)) ins (at-seq (fpc fs) (Run.nx Rn) (Run.lab Rn) i c q (Run.at Rn))
      f₀ : fetch image (fpc fs) ≡ just I
      f₀ = subst (λ p → fetch image p ≡ just I) (+-identityʳ (fpc fs)) (a₀ 0 I refl)

  -- the run past an instruction that defines nothing: the code after its own, with what the step leaves given
  past : ∀ (i : VIns ℕ) c frm bl e m st fs m′ fs′ → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true
       → defI i ≡ [] → fpc fs′ ≡ fpc fs + length (insC i) → MemRel B m′ fs′ → LocState.halted (floc fs′) ≡ false → SlotsOK fs′
       → NamesAt e fs′ (proj₁ (walk c)) → HeapNS (Mem.loc m′) → Run (vstate frm bl c e m′ st) fs′
  past i c frm bl e m st fs m′ fs′ Rn q defI′ pc′ R′ h′ sl′ nm′ hn′ = record
        { rel    = R′
        ; runs   = h′
        ; slots  = sl′
        ; names  = nm′
        ; apartC = keep-apart i c defI′ (Run.apartC Rn)
        ; D      = unionN (defI i) (Run.D Rn)
        ; defd   = ∧-r _ (Run.defd Rn)
        ; dfn    = dfn′
        ; ns     = Run.ns Rn
        ; hns    = hn′
        ; nx     = nx
        ; lab    = Run.lab Rn
        ; at     = subst (λ p → At image p rest) (sym pc′) (at-tl (fpc fs) nx (Run.lab Rn) i c q (Run.at Rn))
        ; bel    = bel-tl nx (Run.lab Rn) i c q (Run.bel Rn)
        ; fall   = subst (λ p → FallAt p nx rest) (sym pc′) (fall-tl (fpc fs) nx (Run.lab Rn) i c q (Run.fall Rn)) }
    where
      nx = Run.nx Rn
      rest = proj₁ (codeC ps nx (Run.lab Rn) c)
      dfn′ : Defined e (unionN (defI i) (Run.D Rn))
      dfn′ n mn = Run.dfn Rn n (subst (λ d → memN n (unionN d (Run.D Rn)) ≡ true) defI′ mn)

  -- the run past an instruction that defines `d`, no copy: `v` in its colour, every other colour as it was
  past-def : ∀ (i : VIns ℕ) d v c frm bl e m st fs m′ fs′ → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true
           → defI i ≡ d ∷ [] → copyOf i ≡ [] → fpc fs′ ≡ fpc fs + length (insC i) → MemRel B m′ fs′ → LocState.halted (floc fs′) ≡ false → SlotsOK fs′
           → NS v → HeapNS (Mem.loc m′) → rdC fs′ (col d) ≡ just v → (∀ n → col n ≢ col d → rdC fs′ (col n) ≡ rdC fs (col n))
           → Run (vstate frm bl c (set e d v) m′ st) fs′
  past-def i d v c frm bl e m st fs m′ fs′ Rn q df cp pc′ R′ h′ sl′ nv hn′ new other = record
        { rel    = R′
        ; runs   = h′
        ; slots  = sl′
        ; names  = names′
        ; apartC = proj₂ sep
        ; D      = unionN (defI i) (Run.D Rn)
        ; defd   = ∧-r _ (Run.defd Rn)
        ; dfn    = λ n mn → dfn′ n (subst (λ ds → memN n (unionN ds (Run.D Rn)) ≡ true) df mn)
        ; ns     = ns′
        ; hns    = hn′
        ; nx     = nx
        ; lab    = Run.lab Rn
        ; at     = subst (λ p → At image p rest) (sym pc′) (at-tl (fpc fs) nx (Run.lab Rn) i c q (Run.at Rn))
        ; bel    = bel-tl nx (Run.lab Rn) i c q (Run.bel Rn)
        ; fall   = subst (λ p → FallAt p nx rest) (sym pc′) (fall-tl (fpc fs) nx (Run.lab Rn) i c q (Run.fall Rn)) }
    where
      nx = Run.nx Rn
      rest = proj₁ (codeC ps nx (Run.lab Rn) c)
      sep = def-sep i c d df cp (Run.apartC Rn)
      names′ : NamesAt (set e d v) fs′ (proj₁ (walk c))
      names′ n mn w en = go′ (n Data.Nat.≟ d) en
        where
          go′ : (dc : Dec (n ≡ d)) → (if does dc then just v else e n) ≡ just w → rdC fs′ (col n) ≡ just w
          go′ (yes refl) eq = trans new eq
          go′ (no ne)    eq = trans (other n (proj₁ sep n mn ne)) (Run.names Rn n (def-live i c d df n mn ne) w eq)
      dfn′ : ∀ n → memN n (unionN (d ∷ []) (Run.D Rn)) ≡ true → Σ _ λ w → set e d v n ≡ just w
      dfn′ n mn = by (n Data.Nat.≟ d)
        where
          inD : n ≢ d → (memN n (d ∷ []) ≡ true) ⊎ (memN n (Run.D Rn) ≡ true) → memN n (Run.D Rn) ≡ true
          inD ne (inj₁ p) = ⊥-elim (ne (one-is p))
          inD ne (inj₂ p) = p
          by : (dc : Dec (n ≡ d)) → Σ _ λ w → (if does dc then just v else e n) ≡ just w
          by (yes _) = v , refl
          by (no ne) = Run.dfn Rn n (inD ne (mem-union n (d ∷ []) (Run.D Rn) mn))
      ns′ : ∀ n w → set e d v n ≡ just w → NS w
      ns′ n w en = by (n Data.Nat.≟ d) en
        where
          by : (dc : Dec (n ≡ d)) → (if does dc then just v else e n) ≡ just w → NS w
          by (yes _) eq = subst NS (just-injective eq) nv
          by (no _)  eq = Run.ns Rn n w eq

  -- … its code one flat instruction
  run-past : ∀ (i : VIns ℕ) I c frm bl e m st fs m′ fs′ → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true → insC i ≡ I ∷ []
           → defI i ≡ [] → fpc fs′ ≡ suc (fpc fs) → MemRel B m′ fs′ → LocState.halted (floc fs′) ≡ false → SlotsOK fs′
           → NamesAt e fs′ (proj₁ (walk c)) → HeapNS (Mem.loc m′) → Run (vstate frm bl c e m′ st) fs′
  run-past i I c frm bl e m st fs m′ fs′ Rn q ins defI′ pc′ =
    past i c frm bl e m st fs m′ fs′ Rn q defI′
         (trans pc′ (sym (trans (cong (λ t → fpc fs + length t) ins) (Data.Nat.Properties.+-comm (fpc fs) 1))))

  -- a word pushed by such an instruction (no frame): on both sides into a new frame of one slot, at its slot 0
  push-run : ∀ (i : VIns ℕ) I c frm bl e m st fs v → FR ≡ 0 → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true
           → insC i ≡ I ∷ [] → defI i ≡ [] → flat-exec-instr I image fs ≡ push-word v fs
           → Σ (FlatSteps image 1 fs (push-word v fs)) λ ch → Run (vstate frm bl c e (pushM v m) st) (push-word v fs)
  push-run i I c frm bl e m st fs v z Rn q ins defI′ ex =
    step-one i I c frm bl e m st fs fs′ Rn q ins ex
    , run-past i I c frm bl e m st fs (pushM v m) fs′ Rn q ins defI′ refl rel′ (Run.runs Rn)
               (slotsOK (λ ()) (λ _ → z) (λ _ → refl) (λ _ → z)) names′ (Run.hns Rn)
    where
      fs′ = push-word v fs
      R = Run.rel Rn
      rel′ : MemRel B (pushM v m) fs′
      rel′ = record { al-eq = cong (enter-frame 1) (MemRel.al-eq R) ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                    ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = pub′ }
        where
          pub′ : ∀ l → Pub l → readLoc (Mem.loc (pushM v m)) l ≡ readLoc (floc fs′) l
          pub′ (AtDynamic hl) tt = MemRel.pub R (AtDynamic hl) tt
      names′ : NamesAt e fs′ (proj₁ (walk c))
      names′ n mn w en = trans (rd-reg (col n <ᵇ k) (reg0 z n) refl) (Run.names Rn n (keep-live i c defI′ n mn) w en)

  -- one that leaves both machines as they were, but for the pc
  skip-run : ∀ (i : VIns ℕ) I c frm bl e m st fs → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true
           → insC i ≡ I ∷ [] → defI i ≡ [] → flat-exec-instr I image fs ≡ record fs { fpc = suc (fpc fs) }
           → Σ (FlatSteps image 1 fs (record fs { fpc = suc (fpc fs) })) λ ch → Run (vstate frm bl c e m st) (record fs { fpc = suc (fpc fs) })
  skip-run i I c frm bl e m st fs Rn q ins defI′ ex =
    step-one i I c frm bl e m st fs _ Rn q ins ex
    , run-past i I c frm bl e m st fs m _ Rn q ins defI′ refl rel⁺ (Run.runs Rn) (slots-al refl (Run.slots Rn))
               (λ n mn → Run.names Rn n (keep-live i c defI′ n mn)) (Run.hns Rn)
    where
      R = Run.rel Rn
      rel⁺ : MemRel B m (record fs { fpc = suc (fpc fs) })
      rel⁺ = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                    ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = MemRel.pub R }

  -- (the other tree walks W5) a push of one register's word, `vkeep`'s or `vpush`'s (the flat `c-keep`, `c-push`: both
  -- `do-push`): the facts of the instruction it needs given, each `refl` at both
  joint-push1 : ∀ (i : VIns ℕ) I s c frm bl e m st fs {x} → FR ≡ 0 → e s ≡ just x → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true
              → ((col s <ᵇ k) ≡ true → insC i ≡ I ∷ [])
              → stepS VP (vstate frm bl (i ⨾ c) e m st)
                ≡ (if LocState.halted (Mem.loc m) then vstate frm bl (i ⨾ c) e m st
                   else vstate frm bl c (proj₁ (Data.Maybe.maybe′ (λ y → e , pushM y m) (e , faultM m) (e s)))
                                        (proj₂ (Data.Maybe.maybe′ (λ y → e , pushM y m) (e , faultM m) (e s))) st)
              → memN s (proj₁ (walk (i ⨾ c))) ≡ true → defI i ≡ []
              → (∀ f → flat-exec-instr I image f ≡ push-if (just false) (opndWord (floc f) (ro-reg (Gp (col s)))) f)
              → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e (pushM x m) st
                × Σ (FlatSteps image 1 fs (push-word x fs)) λ ch → Run (vstate frm bl c e (pushM x m) st) (push-word x fs)
  joint-push1 i I s c frm bl e m st fs {x} z es Rn q insI stI useI′ defI′ exI =
    step′ , push-run i I c frm bl e m st fs x z Rn q (insI (reg0 z s)) defI′
                     (trans (exI fs) (cong (λ w → push-if (just false) w fs) (opnd-reg s (i ⨾ c) frm bl e m st fs z Rn useI′ es)))
    where
      step′ : stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e (pushM x m) st
      step′ = trans (step-eq stI (vm-runs Rn))
                    (cong (λ r → vstate frm bl c (proj₁ r) (proj₂ r) st) (cong (Data.Maybe.maybe′ (λ y → e , pushM y m) (e , faultM m)) es))

  joint-vkeep : ∀ s c frm bl e m st fs {x} → FR ≡ 0 → e s ≡ just x → Run (vstate frm bl (vkeep s ⨾ c) e m st) fs → seqI (vkeep s) c ≡ true
              → stepS VP (vstate frm bl (vkeep s ⨾ c) e m st) ≡ vstate frm bl c e (pushM x m) st
                × Σ (FlatSteps image 1 fs (push-word x fs)) λ ch → Run (vstate frm bl c e (pushM x m) st) (push-word x fs)
  joint-vkeep s c frm bl e m st fs z es Rn q =
    joint-push1 (vkeep s) (instr-ctrl (c-keep (Gp (col s)))) s c frm bl e m st fs z es Rn q if-t refl
                (mem-unionˡ s (s ∷ []) (minusN (proj₁ (walk c)) []) (self-mem s)) refl (λ _ → refl)

  -- (the other tree walks W5) `vpush s`: the flat `c-push` of `s`'s register, the keep's step
  joint-vpush : ∀ s c frm bl e m st fs {x} → FR ≡ 0 → e s ≡ just x → Run (vstate frm bl (vpush s ⨾ c) e m st) fs → seqI (vpush s) c ≡ true
              → stepS VP (vstate frm bl (vpush s ⨾ c) e m st) ≡ vstate frm bl c e (pushM x m) st
                × Σ (FlatSteps image 1 fs (push-word x fs)) λ ch → Run (vstate frm bl c e (pushM x m) st) (push-word x fs)
  joint-vpush s c frm bl e m st fs z es Rn q =
    joint-push1 (vpush s) (instr-ctrl (c-push (Gp (col s)))) s c frm bl e m st fs z es Rn q if-t refl
                (mem-unionˡ s (s ∷ []) (minusN (proj₁ (walk c)) []) (self-mem s)) refl (λ _ → refl)

  -- ★★ (the other tree walks W5) `vpushz p j` in a function with no frame: the flat `c-push-at` of `p`'s register and
  -- `j`. Both read the cell's word through the frame gate — `p`'s word no stack pointer (`Run.ns`), the gate passes it
  -- on either allocator, the heap read alike (`MemRel.pub`) — then a null is left (`pz-skip`), any other word pushed
  -- (`pz-push`; a heap word, no stack pointer either: `Run.hns`), no word a fault on both (`pz-stop`)
  data PZ (c : VCode ℕ) frm bl e m st fs (σ′ : VState) : Set where
    pz-skip : σ′ ≡ vstate frm bl c e m st
            → Σ (FlatSteps image 1 fs (record fs { fpc = suc (fpc fs) })) (λ ch → Run (vstate frm bl c e m st) (record fs { fpc = suc (fpc fs) }))
            → PZ c frm bl e m st fs σ′
    pz-push : ∀ v → NS v → σ′ ≡ vstate frm bl c e (pushM v m) st
            → Σ (FlatSteps image 1 fs (push-word v fs)) (λ ch → Run (vstate frm bl c e (pushM v m) st) (push-word v fs))
            → PZ c frm bl e m st fs σ′
    pz-stop : σ′ ≡ vstate frm bl c e (faultM m) st → FlatSteps image 1 fs (flat-fault fs) → Stop (faultM m) (flat-fault fs)
            → PZ c frm bl e m st fs σ′

  private
    ifRd-just : ∀ {X : Set} b {v w : X} → ifRd b (just v) ≡ just w → (b ≡ true) × (v ≡ w)
    ifRd-just true  refl = refl , refl
    ifRd-just false ()

  joint-vpushz : ∀ p j c frm bl e m st fs {x} → FR ≡ 0 → e p ≡ just x → Run (vstate frm bl (vpushz p j ⨾ c) e m st) fs
               → seqI (vpushz p j) c ≡ true → PZ c frm bl e m st fs (stepS VP (vstate frm bl (vpushz p j ⨾ c) e m st))
  joint-vpushz p j c frm bl e m st fs {x} z ep Rn q = subst (PZ c frm bl e m st fs) (sym step′) (out tm wm (wns nsx) flat-ex)
    where
      r = Gp (col p)
      I = instr-ctrl (c-push-at r j)
      R = Run.rel Rn
      ins : insC (vpushz p j) ≡ I ∷ []
      ins = cong (λ b → proj₁ b ++ instr-ctrl (c-push-at (proj₂ b) j) ∷ []) (if-t {x = [] , r} (reg0 z p))
      -- `p`'s register: read, and its word `x`
      rx : (regRd (floc fs) r ≡ true) × (readReg (LocState.regs (floc fs)) r ≡ x)
      rx = ifRd-just (regRd (floc fs) r)
                     (opnd-reg p (vpushz p j ⨾ c) frm bl e m st fs z Rn (mem-unionˡ p (p ∷ []) (minusN (proj₁ (walk c)) []) (self-mem p)) ep)
      -- the flat test and word, at `x`
      wf : opndWord (floc fs) (ro-at r j) ≡ atWord (floc fs) j x
      wf = cong₂ (λ b v → ifRd b (atWord (floc fs) j v)) (proj₁ rx) (proj₂ rx)
      tf : reg-test (falloc fs) (floc fs) (cd-mem r j)
         ≡ ifRd (present (ExecFinal.frame-gate {FS} (falloc fs) j (sv-as-loc x)) ∧ true) (tag-test (atWord (floc fs) j x))
      tf = cong₂ (λ v w → ifRd (present (ExecFinal.frame-gate {FS} (falloc fs) j (sv-as-loc v)) ∧ true) (tag-test w)) (proj₂ rx) wf
      -- VCode's, the same, by the word's kind
      wm = atWord (Mem.loc m) j x
      tm = ifRd (present (ExecFinal.frame-gate {FS} (Mem.alloc m) j (sv-as-loc x))) (tag-test wm)
      both : ∀ {y} → NS y
           → (ifRd (present (ExecFinal.frame-gate {FS} (falloc fs) j (sv-as-loc y)) ∧ true) (tag-test (atWord (floc fs) j y))
              ≡ ifRd (present (ExecFinal.frame-gate {FS} (Mem.alloc m) j (sv-as-loc y))) (tag-test (atWord (Mem.loc m) j y)))
             × (atWord (floc fs) j y ≡ atWord (Mem.loc m) j y)
      both ns-lit  = refl , refl
      both ns-tag  = refl , refl
      both ns-code = refl , refl
      both (ns-heap {hl}) = cong tag-test hw , hw
        where
          hw = sym (MemRel.pub R (AtDynamic (offsetHL hl j)) tt)
      wns : ∀ {y} → NS y → ∀ v → atWord (Mem.loc m) j y ≡ just v → NS v
      wns ns-lit  v ()
      wns ns-tag  v ()
      wns ns-code v ()
      wns (ns-heap {hl}) v w = Run.hns Rn (offsetHL hl j) v w
      nsx = Run.ns Rn p x ep
      flat-ex : flat-exec-instr I image fs ≡ push-if tm wm fs
      flat-ex = cong₂ (λ t w → push-if t w fs) (trans tf (proj₁ (both nsx))) (trans wf (proj₂ (both nsx)))
      step′ : stepS VP (vstate frm bl (vpushz p j ⨾ c) e m st) ≡ vstate frm bl c e (pushzM j x m) st
      step′ = trans (step-eq refl (vm-runs Rn))
                    (cong (λ r′ → vstate frm bl c (proj₁ r′) (proj₂ r′) st) (cong (Data.Maybe.maybe′ (λ y → e , pushzM j y m) (e , faultM m)) ep))
      stp : Stop (faultM m) (flat-fault fs)
      stp = record { v-halted = refl ; f-halted = refl ; end-eq = cong (λ l′ → l′ , true) (MemRel.lft-eq R) ; log-eq = MemRel.log-eq R }
      out : ∀ t w → (∀ v → w ≡ just v → NS v) → flat-exec-instr I image fs ≡ push-if t w fs
          → PZ c frm bl e m st fs (vstate frm bl c e (pushIf t w m) st)
      out (just true)  w        nw ex = pz-skip refl (skip-run (vpushz p j) I c frm bl e m st fs Rn q ins refl ex)
      out (just false) (just v) nw ex = pz-push v (nw v refl) refl (push-run (vpushz p j) I c frm bl e m st fs v z Rn q ins refl ex)
      out (just false) nothing  nw ex = pz-stop refl (step-one (vpushz p j) I c frm bl e m st fs _ Rn q ins ex) stp
      out nothing      w        nw ex = pz-stop refl (step-one (vpushz p j) I c frm bl e m st fs _ Rn q ins ex) stp

  -- ★★ (plan 0.159 arm 2) `vpop d` in a function with no frame: the flat `c-pop` of `d`'s register. Over a pushed frame
  -- of one slot both machines pop its word (the same, `Live.vstk`) into `d`, back in the frame under it; else both fault
  open FlatMachine {FS} using (leave-frame; pop-at; pop-ok; pop-mem; do-pop)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (popM; mem)
  private
    gp-inj : ∀ {a b} → Gp a ≡ Gp b → a ≡ b
    gp-inj refl = refl

  -- its code: the one pop
  ins-vpop : FR ≡ 0 → ∀ d → insC (vpop d) ≡ instr-ctrl (c-pop (Gp (col d))) ∷ []
  ins-vpop z d = if-t (reg0 z d)

  -- the popped states, flat and VCode
  popF : AbstractReg → StoredValue FS → FlatState → FlatState
  popF r v fs = record fs { floc = pop-mem r (just v) (floc fs) ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }

  popV : StoredValue FS → Mem → Mem
  popV v m = mem (pop-mem Output (just v) (Mem.loc m)) (leave-frame (Mem.alloc m))

  -- (its end read through `Q`: the run on, the word `v` popped, or both stopped)
  joint-vpop : ∀ (Q : VState → FlatState → Set) d c frm bl e m st fs → FR ≡ 0 → Run (vstate frm bl (vpop d ⨾ c) e m st) fs → seqI (vpop d) c ≡ true
             → (pushedB fs ≡ true → LocState.stackMem (Mem.loc m) (AllocState.current-frame (Mem.alloc m)) 0
                                     ≡ LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0)
             → (pushedB fs ≡ true → ∀ w → LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0 ≡ just w → NS w)
             → (pushedB fs ≡ true → ∀ lc → SlotsOK (record fs { floc = lc ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }))
             → (∀ v → pushedB fs ≡ true → LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) 0 ≡ just v
                → Run (vstate frm bl c (set e d v) (popV v m) st) (popF (Gp (col d)) v fs)
                → Q (vstate frm bl c (set e d v) (popV v m) st) (popF (Gp (col d)) v fs))
             → (∀ σ f → Stop (VState.vmem σ) f → Q σ f)
             → stepS VP (vstate frm bl (vpop d ⨾ c) e m st) ≡ vstate frm bl c (proj₁ (stepI (vpop d) e m)) (proj₂ (stepI (vpop d) e m)) st
               × Σ (FlatSteps image 1 fs (do-pop (Gp (col d)) fs)) λ ch
                 → Q (vstate frm bl c (proj₁ (stepI (vpop d) e m)) (proj₂ (stepI (vpop d) e m)) st) (do-pop (Gp (col d)) fs)
  joint-vpop Q d c frm bl e m st fs z Rn q vw wns sl′ qr qs = step-eq refl (vm-runs Rn) , ch , E
    where
      cd = col d
      rk = reg0 z d
      r  = Gp cd
      I  = instr-ctrl (c-pop r)
      nx = Run.nx Rn
      rest = proj₁ (codeC ps nx (Run.lab Rn) c)
      R  = Run.rel Rn
      al  = falloc fs
      alv = Mem.alloc m
      rgs = LocState.regs (floc fs)
      ins-eq : insC (vpop d) ≡ I ∷ []
      ins-eq = if-t rk
      a₀ : At image (fpc fs) (I ∷ rest)
      a₀ = subst (λ t → At image (fpc fs) (t ++ rest)) ins-eq (at-seq (fpc fs) nx (Run.lab Rn) (vpop d) c q (Run.at Rn))
      f₀ : fetch image (fpc fs) ≡ just I
      f₀ = subst (λ p → fetch image p ≡ just I) (+-identityʳ (fpc fs)) (a₀ 0 I refl)
      ch : FlatSteps image 1 fs (do-pop r fs)
      ch = FlatStepsAPI._∷_ (Run.runs Rn , f₀) FlatStepsAPI.[]
      pc-eq : fpc fs + length (insC (vpop d)) ≡ suc (fpc fs)
      pc-eq = trans (cong (λ t → fpc fs + length t) ins-eq) (Data.Nat.Properties.+-comm (fpc fs) 1)
      -- the test, alike on both sides
      X  = (AllocState.frame-slots al Data.Nat.≡ᵇ 1) ∧ by-push (AllocState.saved-frames al) (AllocState.marks al)
      xv : ((AllocState.frame-slots alv Data.Nat.≡ᵇ 1) ∧ by-push (AllocState.saved-frames alv) (AllocState.marks alv)) ≡ X
      xv = cong (λ a → (AllocState.frame-slots a Data.Nat.≡ᵇ 1) ∧ by-push (AllocState.saved-frames a) (AllocState.marks a)) (MemRel.al-eq R)
      ok : pop-ok r al ≡ X
      ok = cong (_∧ X) (gpfit d rk)
      wv = LocState.stackMem (Mem.loc m) (AllocState.current-frame alv) 0
      wf = LocState.stackMem (floc fs) (AllocState.current-frame al) 0
      Mof : Maybe (StoredValue FS) → Mem
      Mof mv = mem (pop-mem Output mv (Mem.loc m)) (leave-frame alv)
      Fof : Maybe (StoredValue FS) → FlatState
      Fof mv = record fs { floc = pop-mem r mv (floc fs) ; falloc = leave-frame al ; fpc = suc (fpc fs) }
      pm : popM m ≡ (if X then Mof wv else faultM m)
      pm = cong (λ b → if b then Mof wv else faultM m) xv
      dp : do-pop r fs ≡ pop-at X r fs
      dp = cong (λ b → pop-at b r fs) ok
      flt : ∀ (M : Mem) (f : FlatState) → LocState.halted (Mem.loc M) ≡ true → LocState.halted (floc f) ≡ true
          → LocState.left (Mem.loc M) ≡ LocState.left (Mem.loc m) → LocState.left (floc f) ≡ LocState.left (floc fs)
          → LocState.faulted (Mem.loc M) ≡ true → LocState.faulted (floc f) ≡ true
          → LocState.ev-log (Mem.loc M) ≡ LocState.ev-log (Mem.loc m) → LocState.ev-log (floc f) ≡ LocState.ev-log (floc fs)
          → Stop M f
      flt M f hv hf lv lf fv ff gv gf =
        record { v-halted = hv ; f-halted = hf
               ; end-eq = cong₂ _,_ (trans lv (trans (MemRel.lft-eq R) (sym lf))) (trans fv (sym ff))
               ; log-eq = trans gv (trans (MemRel.log-eq R) (sym gf)) }
      -- the word popped into `d`'s register, every other colour's register as it was
      run′ : pushedB fs ≡ true → ∀ v → wf ≡ just v → Run (vstate frm bl c (set e d v) (Mof (just v)) st) (Fof (just v))
      run′ pb v qw = past-def (vpop d) d v c frm bl e m st fs (Mof (just v)) fsv Rn q refl refl (sym pc-eq) rel′ (Run.runs Rn)
                              (sl′ pb (pop-mem r (just v) (floc fs))) (wns pb v qw) (Run.hns Rn) rd-new (λ n → rd-other (col n) (reg0 z n))
        where
          fsv = Fof (just v)
          rel′ : MemRel B (Mof (just v)) fsv
          rel′ = record { al-eq = cong leave-frame (MemRel.al-eq R) ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                        ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = pub′ }
            where
              pub′ : ∀ l → Pub l → readLoc (Mem.loc (Mof (just v))) l ≡ readLoc (floc fsv) l
              pub′ (AtDynamic hl) tt = MemRel.pub R (AtDynamic hl) tt
          rd-new : rdC fsv cd ≡ just v
          rd-new = trans (if-t rk) (trans (cong (λ o → if o then just (readReg (writeReg rgs r v) r) else nothing) (gp-upd-same cd true (Registers.gp-ok rgs)))
                                          (cong just (writeReg-same rgs r v)))
          rd-other : ∀ c′ → (c′ <ᵇ k) ≡ true → c′ ≢ cd → rdC fsv c′ ≡ rdC fs c′
          rd-other c′ kc ne = rd-reg (c′ <ᵇ k) kc
            (cong₂ (λ o w′ → if o then just w′ else nothing) (gp-upd-other cd c′ true (Registers.gp-ok rgs) ne)
                   (writeReg-preserves rgs r (Gp c′) v (λ e′ → ne (gp-inj e′))))
      pmv : pushedB fs ≡ true → ∀ mv → wf ≡ mv → Q (vstate frm bl c (set e d (outOf (Mof mv))) (Mof mv) st) (Fof mv)
      pmv pb nothing  _  = qs _ _ (flt (Mof nothing) (Fof nothing) refl refl refl refl refl refl refl refl)
      pmv pb (just v) qw = qr v pb qw (run′ pb v qw)
      go : ∀ b → X ≡ b → Q (vstate frm bl c (set e d (outOf (if b then Mof wv else faultM m))) (if b then Mof wv else faultM m) st) (pop-at b r fs)
      go false _  = qs _ _ (flt (faultM m) (flat-fault fs) refl refl refl refl refl refl refl refl)
      go true  qX = subst (λ a → Q (vstate frm bl c (set e d (outOf (Mof a))) (Mof a) st) (Fof wf)) (sym (vw (∧-r (AllocState.frame-slots al Data.Nat.≡ᵇ 1) qX))) (pmv (∧-r (AllocState.frame-slots al Data.Nat.≡ᵇ 1) qX) wf refl)
      E : Q (vstate frm bl c (proj₁ (stepI (vpop d) e m)) (proj₂ (stepI (vpop d) e m)) st) (do-pop r fs)
      E = subst₂ (λ M f → Q (vstate frm bl c (set e d (outOf M)) M st) f) (sym pm) (sym dp) (go X refl)

  ----------------------------------------------------------------------
  -- ★★ D558: `vnz d s` — the load, the flat `out-nz` (`do-nz`), then `put d`
  ----------------------------------------------------------------------

  open import Once.LinCore.VCode.Emit.Nz fmt {FS} using (nzF; module NzStep)
  open NzStep ldConst k ro B owner fb col us using (vnz-step; vnzF; nz-ns; nz-hns)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (nzRun)

  -- the flat `out-nz` at its pc: one step, or none from a halted state
  nz-flat : ∀ fs₁ → (LocState.halted (floc fs₁) ≡ false → At image (fpc fs₁) (instr-reg-op out-nz ∷ [])) → Flat fs₁ (nzF fs₁) 1
  nz-flat fs₁ a = go (LocState.halted (floc fs₁)) refl
    where
      v = readReg (LocState.regs (floc fs₁)) Output
      go : ∀ b → LocState.halted (floc fs₁) ≡ b → Flat fs₁ (nzF fs₁) 1
      go true h = subst (λ z → Flat fs₁ z 1) (sym (cong (λ b → if b then fs₁ else do-nz v fs₁) h))
                    (record { e-M = 0 ; e-chain = FlatStepsAPI.[] ; e-ctrl = refl ; e-slots = refl ; e-saved = refl
                            ; e-pc = λ h′ → ⊥-elim (true≢false (trans (sym h) h′)) ; e-back = λ h′ → h′ })
      go false h = subst (λ z → Flat fs₁ z 1) (sym (cong (λ b → if b then fs₁ else do-nz v fs₁) h))
                    (record { e-M = 1 ; e-chain = FlatStepsAPI._∷_ (h , f₀) FlatStepsAPI.[] ; e-ctrl = refl
                            ; e-slots = nz-slots v fs₁ ; e-saved = nz-saved v fs₁ ; e-pc = nz-pc v fs₁ ; e-back = λ _ → h })
        where
          f₀ : fetch image (fpc fs₁) ≡ just (instr-reg-op out-nz)
          f₀ = subst (λ p → fetch image p ≡ just (instr-reg-op out-nz)) (+-identityʳ (fpc fs₁)) (a h 0 (instr-reg-op out-nz) refl)

  joint-vnz : ∀ d s c frm bl e m st fs {x} → e s ≡ just x → Run (vstate frm bl (vnz d s ⨾ c) e m st) fs
            → Σ ℕ λ M → Σ (FlatSteps image M fs (vnzF d s fs)) λ ch
              → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vnz d s ⨾ c) e m st)) (vnzF d s fs)
  joint-vnz d s c frm bl e m st fs {x} es Rn =
    step-core (vnz d s) d c frm bl e m st fs (vnzF d s fs) Rn refl FL facts (def-ds (vnz d s) c d refl refl (Run.apartC Rn)) (step-eq refl (vm-runs Rn))
    where
      w = outOf (nzRun x m)
      st-eq : stepI (vnz d s) e m ≡ (set e d w , nzRun x m)
      st-eq = cong (Data.Maybe.maybe′ (λ y → set e d (outOf (nzRun y m)) , nzRun y m) (e , faultM m)) es
      g₁ = get Output s
      P = put d
      fs₁ = runS (g₁ ∷ []) fs
      get-o : ∀ {Q : AbstractInstr → Set} → Q (instr-load (s-reg (Gp (col s))) Output) → Q (instr-load (s-word (p-slot (slot k B (col s)))) Output)
            → Q g₁
      get-o {Q} q₁ q₂ = go (col s <ᵇ k)
        where
          go : ∀ b → Q (if b then instr-load (s-reg (Gp (col s))) Output else instr-load (s-word (p-slot (slot k B (col s)))) Output)
          go true  = q₁
          go false = q₂
      FL : At image (fpc fs) (insC (vnz d s)) → Flat fs (vnzF d s fs) (length (insC (vnz d s)))
      FL a = flat-++ F₁₂ F₃
        where
          a₁ : At image (fpc fs + 1) (instr-reg-op out-nz ∷ P)
          a₁ = At-++ʳ image (fpc fs) (g₁ ∷ []) (instr-reg-op out-nz ∷ P) a
          a₂ : At image (fpc fs + 1 + 1) P
          a₂ = At-++ʳ image (fpc fs + 1) (instr-reg-op out-nz ∷ []) P a₁
          F₁ : Flat fs fs₁ 1
          F₁ = straight-flat (g₁ ∷ []) fs (λ _ → At-++ˡ image (fpc fs) (g₁ ∷ []) (instr-reg-op out-nz ∷ P) a)
                 (get-o {Straight} (st-load _ _) (st-load _ _) ∷ []) (get-o {Keeps} (kp-load _ _) (kp-load _ _) ∷ [])
          F₂ : Flat fs₁ (nzF fs₁) 1
          F₂ = nz-flat fs₁ (λ h → subst (λ p → At image p (instr-reg-op out-nz ∷ [])) (sym (Flat.e-pc F₁ h))
                                   (At-++ˡ image (fpc fs + 1) (instr-reg-op out-nz ∷ []) P a₁))
          F₁₂ : Flat fs (nzF fs₁) 2
          F₁₂ = flat-++ F₁ F₂
          F₃ : Flat (nzF fs₁) (vnzF d s fs) (length P)
          F₃ = straight-flat P (nzF fs₁)
                 (λ h → subst (λ p → At image p P) (sym (trans (Flat.e-pc F₁₂ h) (sym (+-assoc (fpc fs) 1 1)))) a₂)
                 (put-all d (st-load (s-reg Output) (Gp (col d))) (st-store Output (p-slot (slot k B (col d)))))
                 (put-all d (kp-load (s-reg Output) (Gp (col d))) (kp-store Output (p-slot (slot k B (col d)))))
      facts : DefFacts (vnz d s) d (λ _ → ⊤) e m fs (vnzF d s fs)
      facts = record
        { g-def  = refl
        ; g-step = λ {Lin} {out} nsE us nm live sep →
                     vnz-step d s e m fs {Lin} {out} {x} es (us s (self-mem s)) (Run.rel Rn) (Run.runs Rn)
                       (fits fs (Run.slots Rn) d) (fits fs (Run.slots Rn) s) nm live (λ n mn ne → sep n mn ne tt)
        ; g-env  = λ n ne → trans (cong (λ r → proj₁ r n) st-eq) (set-other e d w n ne)
        ; g-dn   = w , trans (cong (λ r → proj₁ r d) st-eq) (set-same e d w)
        ; g-ns   = λ nsE H hv → nz-ns x m (subst (λ r → LocState.halted (Mem.loc (proj₂ r)) ≡ false) st-eq hv)
        ; g-hns  = λ nsE H → subst (λ r → HeapNS (Mem.loc (proj₂ r))) (sym st-eq) (nz-hns x m H) }

  ----------------------------------------------------------------------
  -- ★★ (plan 0.159, the bool prototype's `vz`) `vz d s` — the load, `out-z`, then `put d`: straight, the
  -- domain in `out-z`'s gate (`VCode.Emit.Z`)
  ----------------------------------------------------------------------

  open import Once.LinCore.VCode.Emit.Z fmt {FS} using (module ZStep)
  open ZStep ldConst k ro B owner fb col us using (vz-step; vzF; z-ns; z-hns)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (zRun)
  open import Once.LinCore.VCode.Emit.Straight {FS} using (st-out-z)

  -- the load into `Output`, by where `s` lives
  getO : ∀ {Q : AbstractInstr → Set} s b → Q (instr-load (s-reg (Gp (col s))) Output) → Q (instr-load (s-word (p-slot (slot k B (col s)))) Output)
       → Q (if b then instr-load (s-reg (Gp (col s))) Output else instr-load (s-word (p-slot (slot k B (col s)))) Output)
  getO s true  q₁ q₂ = q₁
  getO s false q₁ q₂ = q₂

  vz-all : ∀ {Q : AbstractInstr → Set} d s → (∀ src r → Q (instr-load src r)) → (∀ r p → Q (instr-store r p)) → Q (instr-reg-op out-z)
         → All Q (insC (vz d s))
  vz-all {Q} d s ql qs qz =
    getO {Q} s (col s <ᵇ k) (ql _ _) (ql _ _) ∷ qz ∷ put-all {Q} d (ql (s-reg Output) (Gp (col d))) (qs Output (p-slot (slot k B (col d))))

  vzEq : ∀ d s (e : Env) m {x} → e s ≡ just x → stepI (vz d s) e m ≡ (set e d (outOf (zRun x m)) , zRun x m)
  vzEq d s e m es = cong (Data.Maybe.maybe′ (λ y → set e d (outOf (zRun y m)) , zRun y m) (e , faultM m)) es

  vzFacts : ∀ d s c (e : Env) m fs {x frm bl st} → e s ≡ just x → Run (vstate frm bl (vz d s ⨾ c) e m st) fs
          → DefFacts (vz d s) d (λ _ → ⊤) e m fs (runS (insC (vz d s)) fs)
  vzFacts d s c e m fs {x} es Rn = record
    { g-def  = refl
    ; g-step = λ {Lin} {out} nsE us nm live sep →
                 vz-step d s e m fs {Lin} {out} {x} es (us s (self-mem s)) (Run.rel Rn) (Run.runs Rn)
                   (fits fs (Run.slots Rn) d) (fits fs (Run.slots Rn) s) nm live (λ n mn ne → sep n mn ne tt)
    ; g-env  = λ n ne → trans (cong (λ r → proj₁ r n) (vzEq d s e m es)) (set-other e d (outOf (zRun x m)) n ne)
    ; g-dn   = outOf (zRun x m) , trans (cong (λ r → proj₁ r d) (vzEq d s e m es)) (set-same e d (outOf (zRun x m)))
    ; g-ns   = λ nsE H hv → z-ns x m (subst (λ r → LocState.halted (Mem.loc (proj₂ r)) ≡ false) (vzEq d s e m es) hv)
    ; g-hns  = λ nsE H → subst (λ r → HeapNS (Mem.loc (proj₂ r))) (sym (vzEq d s e m es)) (z-hns x m H) }

  joint-vz : ∀ d s c frm bl e m st fs {x} → e s ≡ just x → Run (vstate frm bl (vz d s ⨾ c) e m st) fs
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vz d s)) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vz d s ⨾ c) e m st)) (runS (insC (vz d s)) fs)
  joint-vz d s c frm bl e m st fs {x} es Rn =
    step-core (vz d s) d c frm bl e m st fs (runS (insC (vz d s)) fs) Rn refl
      (λ a → straight-flat (insC (vz d s)) fs (λ _ → a) (vz-all {Straight} d s st-load st-store st-out-z)
                           (vz-all {Keeps} d s kp-load kp-store (keeps-of (instr-reg-op out-z) (λ _ _ → refl) (λ _ _ → refl))))
      (vzFacts d s c e m fs es Rn) (def-ds (vz d s) c d refl refl (Run.apartC Rn)) (step-eq refl (vm-runs Rn))

  ----------------------------------------------------------------------
  -- ★★ D559: `vmov d s` — a copy; the source alone may share `d`'s colour
  ----------------------------------------------------------------------

  open import Once.LinCore.VCode.Emit.Mov fmt {FS} using (module MovStep)
  open MovStep ldConst k ro B owner fb col us using (vmov-step)
  open InFun owner B fb col us using (locN; inReg; gp; sl)

  -- the move's code: nothing, a register move, a store, or `into d` of the source's slot
  mov-all : ∀ {Q : AbstractInstr → Set} d s → (∀ src r → Q (instr-load src r)) → (∀ r p → Q (instr-store r p)) → All Q (insC (vmov d s))
  mov-all {Q} d s ql qs = go₀ (locN s Data.Nat.≡ᵇ locN d)
    where
      go₂ : ∀ b → All Q (if b then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
      go₂ true  = ql _ _ ∷ []
      go₂ false = qs _ _ ∷ []
      go₁ : ∀ b → All Q (if b then (if inReg d then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
                         else into d (s-word (p-slot (sl s))))
      go₁ true  = go₂ (inReg d)
      go₁ false = into-all d (s-word (p-slot (sl s))) (ql _ _) (ql _ _) (qs _ _)
      go₀ : ∀ b → All Q (if b then [] else (if inReg s then (if inReg d then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
                                            else into d (s-word (p-slot (sl s)))))
      go₀ true  = []
      go₀ false = go₁ (inReg s)

  joint-vmov : ∀ d s c frm bl e m st fs {x} → e s ≡ just x → Run (vstate frm bl (vmov d s ⨾ c) e m st) fs
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vmov d s)) fs)) λ ch
               → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vmov d s ⨾ c) e m st)) (runS (insC (vmov d s)) fs)
  joint-vmov d s c frm bl e m st fs {x} es Rn =
    step-core (vmov d s) d c frm bl e m st fs (runS (insC (vmov d s)) fs) Rn refl
      (λ a → straight-flat (insC (vmov d s)) fs (λ _ → a) (mov-all {Straight} d s st-load st-store) (mov-all {Keeps} d s kp-load kp-store))
      facts (move-sep c d s (Run.apartC Rn)) (step-eq refl (vm-runs Rn))
    where
      st-eq : stepI (vmov d s) e m ≡ (set e d x , m)
      st-eq = cong (Data.Maybe.maybe′ (λ y → set e d y , m) (e , faultM m)) es
      facts : DefFacts (vmov d s) d (λ n → n ≢ s) e m fs (runS (insC (vmov d s)) fs)
      facts = record
        { g-def  = refl
        ; g-step = λ {Lin} {out} nsE us nm live sep →
                     inj₁ (vmov-step d s e m fs {Lin} {out} {x} es (us s (self-mem s)) (Run.rel Rn) (Run.runs Rn)
                             (fits fs (Run.slots Rn) d) (fits fs (Run.slots Rn) s) nm live sep)
        ; g-env  = λ n ne → trans (cong (λ r → proj₁ r n) st-eq) (set-other e d x n ne)
        ; g-dn   = x , trans (cong (λ r → proj₁ r d) st-eq) (set-same e d x)
        ; g-ns   = λ nsE H hv → nsE s x es
        ; g-hns  = λ nsE H → subst (λ r → HeapNS (Mem.loc (proj₂ r))) (sym st-eq) H }
