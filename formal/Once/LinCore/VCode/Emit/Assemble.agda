-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Assemble (was `EmitAssemble`, T4b) — plan 0.159 R4 (g) (D577): ★ THE JOINTS
-- ASSEMBLED, part 1 — the suspended frames across a straight step.
--
-- Every VCode step is in the joint (D553–D576): each relates the running
-- frame (`Run`). Beside it the suspended callers (`VCode.Emit.SuspendedCallers.Frames`) must be
-- kept by a straight step (`frames-straight`): the flat code keeps the
-- current frame, the saved frames and the returns (`Keeps`, D571), every
-- other frame's cells (`OkRun`: a store through a register only into the
-- current frame or the heap) and the current frame's slot `B` (`OkBRun`).
-- `frames-run` is that, for any straight trace. Most instructions' code
-- stores only into names' slots (`slot k B c`) — `Free`/`FreeB` by their
-- forms (`SynI`, `synQ`); a store through a pointer (`vst`) and a sigop
-- (`vop`) need the registers' words at the step (left to their joints).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_; _≤_; _<_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Once.LinCore.VCode.Check.QuietOps
import Once.LinCore.VCode.Emit.View
import Once.LinCore.VCode.Emit.Placed
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Empty using (⊥; ⊥-elim)
open import Once.Type using (FitsInReg; fits-int; fits-float)
open import Once.Semantics.Machine using (LitPayload)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)

module Once.LinCore.VCode.Emit.Assemble (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vmov; vld; vaddr; valloc; vbumpt; vfits; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vroom)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; runS-keeps; pushedB; pushed-kept; anyB; any-kept)
import Once.LinCore.VCode.Compile.Bounds
open import Once.LinCore.VCode.Emit.Frames {FS} using (OkRun; OkBRun; Free; FreeB; runS-other; runS-slot; runS-saved; runS-fret; NoPtrStore; fl-free; fl-freeB; stack-kept-run)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (keeps-cur)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (kept-refl; module Bounded)

-- ★ a straight trace keeps the frames: what keeps the current one's other frames and its slot `b`
-- a constant's load: the machine's load of that literal (plan 0.159: the payload the literal itself)
litLd : ∀ {b} → Lit b → AbstractInstr
litLd {int}   z = instr-load-const fits-int z
litLd {float} d = instr-load-const fits-float d

module RunFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Calls ldConst fr VP k ro H image using (Frames; frames-straight)

  -- (`Bl h`: each instruction's writes are below the running function's bound, plan 0.159 C12.4)
  frames-run : ∀ t → All Keeps t → ∀ {b a h FR st fs} → All (Bounded.Fl H k h FR) t → OkRun t fs → OkBRun b t fs → Frames b a h st fs → Frames b a h st (runS t fs)
  frames-run t K {b} {a} {h} {FR} {st} {fs} bl ok okb F =
    frames-straight (Bounded.kept-run H k t fs bl) (proj₂ (runS-keeps t K fs)) (runS-saved t fs) (runS-fret t fs)
                    (runS-other t fs (keeps-cur K) ok) (runS-slot b t fs (keeps-cur K) okb) F

-- ★ the forms of most instructions' code: loads, stores into names' slots, the heap's and the register ops
module Forms (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC; get; put; into; litInto; base; locN; inReg; sl; gp)

  -- the instructions whose code has only these forms
  data SynI : VIns ℕ → Set where
    s-mov   : ∀ d s → SynI (vmov d s)
    s-ld    : ∀ d p j → SynI (vld d p j)
    s-addr  : ∀ d p j → SynI (vaddr d p j)
    s-alloc : ∀ d j → SynI (valloc d j)
    -- (D834 option a) the allocation with words pushed
    s-bumpt : ∀ d j → SynI (vbumpt d j)
    s-free  : ∀ p j → SynI (vfree p j)
    s-lit   : ∀ {b} d (v : Lit b) → SynI (vlit d v)
    s-tag   : ∀ d t → SynI (vtag d t)
    s-code  : ∀ d ℓ → SynI (vcode d ℓ)
    s-nz    : ∀ d s → SynI (vnz d s)
    s-z     : ∀ d s → SynI (vz d s)

  module _ {Q : AbstractInstr → Set}
           (q-ld    : ∀ src r → Q (instr-load src r))
           (q-sl    : ∀ r c → Q (instr-store r (p-slot (slot k B c))))
           (q-alloc : ∀ r j → Q (instr-alloc-heap r j))
           (q-bumpt : ∀ r j → Q (instr-list (l-bumpt r j)))
           (q-free  : ∀ j cf cl → Q (instr-free-chain j cf cl))
           (q-op    : ∀ o → Q (instr-reg-op o))
           -- (a constant's code is a load into `Output`: straight into the name's register where it has one)
           (q-lit   : ∀ {b} (v : Lit b) → Σ _ λ src → ldConst v ≡ instr-load src Output) where

    get-Q : ∀ r n → Q (get r n)
    get-Q r n = go (inReg n)
      where
        go : ∀ b → Q (if b then instr-load (s-reg (gp n)) r else instr-load (s-word (p-slot (sl n))) r)
        go true  = q-ld _ _
        go false = q-ld _ _

    put-Q : ∀ n → All Q (put n)
    put-Q n = go (inReg n)
      where
        go : ∀ b → All Q (if b then instr-load (s-reg Output) (gp n) ∷ [] else store-at-slot (sl n) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-sl _ _ ∷ []

    into-Q : ∀ n s → All Q (into n s)
    into-Q n s = go (inReg n)
      where
        go : ∀ b → All Q (if b then instr-load s (gp n) ∷ [] else instr-load s Output ∷ store-at-slot (sl n) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-ld _ _ ∷ q-sl _ _ ∷ []

    base-Q : ∀ n → All Q (proj₁ (base n))
    base-Q n = go (inReg n)
      where
        pr : AbstractTrace → AbstractReg → AbstractTrace × AbstractReg
        pr t r = t , r
        go : ∀ b → All Q (proj₁ (if b then pr [] (gp n) else pr (restore-input (sl n) ∷ []) Input1))
        go true  = []
        go false = q-ld _ _ ∷ []

    base-r : ∀ n (F : AbstractReg → AbstractTrace) → (∀ r → All Q (F r)) → All Q (proj₁ (base n) ++ F (proj₂ (base n)))
    base-r n F f = ++⁺ (base-Q n) (f (proj₂ (base n)))

    mov-Q : ∀ d s → All Q (insC (vmov d s))
    mov-Q d s = go (locN s Data.Nat.≡ᵇ locN d)
      where
        inner : ∀ b → All Q (if b then (if inReg d then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
                             else into d (s-word (p-slot (sl s))))
        inner true  = go′ (inReg d)
          where
            go′ : ∀ b → All Q (if b then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
            go′ true  = q-ld _ _ ∷ []
            go′ false = q-sl _ _ ∷ []
        inner false = into-Q d _
        go : ∀ b → All Q (if b then [] else (if inReg s then (if inReg d then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
                                             else into d (s-word (p-slot (sl s)))))
        go true  = []
        go false = inner (inReg s)

    -- (plan 0.159) the allocation, into its name's register or into `Output` and then its place
    alloc-Q : ∀ d j b → All Q (if b then instr-alloc-heap (gp d) j ∷ [] else instr-alloc-heap Output j ∷ put d)
    alloc-Q d j true  = q-alloc (gp d) j ∷ []
    alloc-Q d j false = q-alloc Output j ∷ put-Q d

    -- (D834 option a) the allocation with words pushed, into its name's register or into `Output` and then its slot
    bumpt-Q : ∀ d j b → All Q (if b then instr-list (l-bumpt (gp d) j) ∷ [] else instr-list (l-bumpt Output j) ∷ store-at-slot (sl d) ∷ [])
    bumpt-Q d j true  = q-bumpt (gp d) j ∷ []
    bumpt-Q d j false = q-bumpt Output j ∷ q-sl Output (col d) ∷ []

    -- (plan 0.159) a block's free: its pointer into `Input1` unless it has a register, then the chain of one
    ld-Q : ∀ n b → All Q (if b then [] else get Input1 n ∷ [])
    ld-Q n true  = []
    ld-Q n false = get-Q Input1 n ∷ []

    -- ★ every instruction of the forms
    synQ : ∀ {i} → SynI i → All Q (insC i)
    synQ (s-mov d s)     = mov-Q d s
    synQ (s-ld d p j)    = base-r p (λ r → into d (s-word (p-at r j))) (λ r → into-Q d _)
    synQ (s-addr d p j)  = base-r p (λ r → into d (s-addr-at r j)) (λ r → into-Q d _)
    synQ (s-alloc d j)   = alloc-Q d j (RegOps.alloc-any ro ∧ inReg d)
    synQ (s-bumpt d j)   = bumpt-Q d j (inReg d)
    synQ (s-free p j)    = ++⁺ (ld-Q p (col p <ᵇ k)) (q-free j _ _ ∷ [])
    synQ (s-lit d v)     = subst (λ I → All Q (litInto d I)) (sym (proj₂ (q-lit v))) (into-Q d (proj₁ (q-lit v)))
    synQ (s-tag d t)     = into-Q d _
    synQ (s-code d ℓ)    = into-Q d _
    synQ (s-nz d s)      = get-Q Output s ∷ q-op out-nz ∷ put-Q d
    synQ (s-z d s)       = get-Q Output s ∷ q-op out-z ∷ put-Q d

  private
    ne-B : ∀ c → ¬ slot k B c ≡ B
    ne-B c e = slot-past k B c (Data.Nat.Properties.n<1+n B) (sym e)

  -- ★ their code keeps the other frames and the slot `B`, whatever the state (a constant's load assumed a load)
  syn-free : (∀ {b} (v : Lit b) → Σ _ λ src → ldConst v ≡ instr-load src Output) → ∀ {i} → SynI i → All Free (insC i)
  syn-free ql = synQ (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ _ → tt) ql

  syn-freeB : (∀ {b} (v : Lit b) → Σ _ λ src → ldConst v ≡ instr-load src Output) → ∀ {i} → SynI i → All (FreeB B) (insC i)
  syn-freeB ql = synQ (λ _ _ _ _ → tt) (λ _ c _ _ → ne-B c) (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ _ → tt) ql

  -- (plan 0.159 arm 2) and through no pointer
  syn-nps : (∀ {b} (v : Lit b) → Σ _ λ src → ldConst v ≡ instr-load src Output) → ∀ {i} → SynI i → All NoPtrStore (insC i)
  syn-nps ql = synQ (λ _ _ → tt) (λ _ _ → tt) (λ _ _ → tt) (λ _ _ → tt) (λ _ _ _ → tt) (λ _ → tt) ql

----------------------------------------------------------------------
-- ★★ (D578) THE RELATION: the running function's `Run` and the frames below it
----------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Relation.Binary.PropositionalEquality.Core using (trans; cong)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VCode; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; defI; unionN)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (subN-mem)
open import Once.LinCore.VCode.Emit.Names fmt using (∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped; NS)
open import Once.LinCore.VCode.Emit.Frames {FS} using (free-run; freeB-run; other-refl)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.CCC.Machine.SavedFrames {FS} using (savedOf)
import Once.LinCore.VCode.Emit.Nz
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight; st-load; st-store)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; kp-load; kp-store; keeps-of; kp-chain)
open import Once.CCC.Machine.Flat using (module FlatMachine; litsOf)
open FlatMachine {FS} using (FlatState)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
import Data.Bool
import Data.Bool.Properties
import Once.LinCore.VCode.Emit.Names

-- each of the names defined: their words
gets-total : ∀ {ldConst : ∀ {b} → Lit b → AbstractInstr} (e : Step.Env {FS} {ℕ} Data.Nat._≟_ ldConst) ns
           → (∀ n → memN n ns ≡ true → Σ (StoredValue FS) λ w → e n ≡ just w)
           → Σ (List (StoredValue FS)) λ ws → Step.gets {FS} {ℕ} Data.Nat._≟_ ldConst e ns ≡ just ws
gets-total e []       d = [] , refl
gets-total {ldConst} e (n ∷ ns) d =
  proj₁ (d n hd) ∷ proj₁ IH
  , trans (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (Step.gets {FS} {ℕ} Data.Nat._≟_ ldConst e ns)) nothing) (proj₂ (d n hd)))
          (cong (maybe′ (λ ws → just (proj₁ (d n hd) ∷ ws)) nothing) (proj₂ IH))
  where
    hd : memN n (n ∷ ns) ≡ true
    hd = cong (Data.Bool._∨ memN n ns) (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt n)
    IH = gets-total e ns (λ x mx → d x (trans (cong (λ b → (x Data.Nat.≡ᵇ n) Data.Bool.∨ b) mx) (Data.Bool.Properties.∨-zeroʳ (x Data.Nat.≡ᵇ n))))

module Assemble (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; stepI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; susp)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; frames-straight; RetOK; OwnP; PushedIn; pushed-in-any)
  open VStack ldConst using (Keep0; keep0-refl; vmov-k0; vld-k0; vaddr-k0; valloc-k0; vbumpt-k0; vfree-k0; vfreec-k0; vlit-k0; vtag-k0; vcode-k0; vnz-k0; vz-k0)
  open Once.LinCore.VCode.Emit.Nz fmt {FS} using (nzF; module NzStep)
  open FlatMachine {FS} using (do-nz; flat-fault; flat-step-straight)
  open FlatMachine.FlatState using (floc; fpc)
  open Stopped ldConst using (Stop)
  open RunFrames ldConst fr VP k ro H image using (frames-run)
  open Once.LinCore.VCode.Emit.Placed fmt using (Pos; prevP; pos-tail)
  open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At; AtS; AtG; Stays; Past; stayG; past-tail)

  module CJ (P : FunP) = Joint ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P)
  module CFu (P : FunP) = Once.LinCore.VCode.Emit.View.View fmt ldConst k ro (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CF (P : FunP) = Forms ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) using (SynI; s-addr; s-alloc; s-bumpt; s-code; s-free; s-ld; s-lit; s-mov; s-nz; s-tag; s-z; syn-free; syn-freeB; syn-nps; synQ; base-r)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- (plan 0.159 arm 2) the words the running function pushed: slot 0 of its pushed frames, the same in the VCode
  -- memory and the flat one (no part of `MemRel`)
  record VStk (σ : VState) (fs : FlatState) : Set where
    constructor vstkC
    field
      at : ∀ g → PushedIn (AllocState.current-frame (FlatMachine.FlatState.falloc fs)) (proj₁ (savedOf (FlatMachine.FlatState.falloc fs)))
                             (proj₂ (savedOf (FlatMachine.FlatState.falloc fs))) g
           → LocState.stackMem (Step.Mem.loc (VState.vmem σ)) g 0 ≡ LocState.stackMem (FlatMachine.FlatState.floc fs) g 0
      -- …a name's word, no stack pointer (a pop names it, `Run.ns`)
      wns : ∀ g → PushedIn (AllocState.current-frame (FlatMachine.FlatState.falloc fs)) (proj₁ (savedOf (FlatMachine.FlatState.falloc fs)))
                             (proj₂ (savedOf (FlatMachine.FlatState.falloc fs))) g
            → ∀ w → LocState.stackMem (FlatMachine.FlatState.floc fs) g 0 ≡ just w → NS w

  -- flat steps that move no frame and write slot 0 of none
  record FK (fs fs′ : FlatState) : Set where
    constructor fk
    field
      k-cur : AllocState.current-frame (FlatMachine.FlatState.falloc fs′) ≡ AllocState.current-frame (FlatMachine.FlatState.falloc fs)
      k-sv  : savedOf (FlatMachine.FlatState.falloc fs′) ≡ savedOf (FlatMachine.FlatState.falloc fs)
      k-f   : ∀ g → LocState.stackMem (FlatMachine.FlatState.floc fs′) g 0 ≡ LocState.stackMem (FlatMachine.FlatState.floc fs) g 0

  fk-refl : ∀ fs → FK fs fs
  fk-refl fs = fk refl refl (λ g → refl)

  fk-trans : ∀ {fs₁ fs₂ fs₃} → FK fs₁ fs₂ → FK fs₂ fs₃ → FK fs₁ fs₃
  fk-trans a b = fk (trans (FK.k-cur b) (FK.k-cur a)) (trans (FK.k-sv b) (FK.k-sv a)) (λ g → trans (FK.k-f b g) (FK.k-f a g))

  -- … and the VCode step beside them
  record Kept0 (σ : VState) (fs : FlatState) (σ′ : VState) (fs′ : FlatState) : Set where
    constructor kept0
    field
      k-fl : FK fs fs′
      k-v  : Keep0 (VState.vmem σ) (VState.vmem σ′)

  vstk-kept : ∀ {σ fs σ′ fs′} → VStk σ fs → Kept0 σ fs σ′ fs′ → VStk σ′ fs′
  vstk-kept {σ} {fs} {σ′} {fs′} V K = vstkC (λ g p → trans (Kept0.k-v K g) (trans (VStk.at V g (back g p)) (sym (FK.k-f (Kept0.k-fl K) g))))
                                             (λ g p w q → VStk.wns V g (back g p) w (trans (sym (FK.k-f (Kept0.k-fl K) g)) q))
    where
      back : ∀ g → PushedIn (AllocState.current-frame (FlatMachine.FlatState.falloc fs′)) (proj₁ (savedOf (FlatMachine.FlatState.falloc fs′))) (proj₂ (savedOf (FlatMachine.FlatState.falloc fs′))) g
           → PushedIn (AllocState.current-frame (FlatMachine.FlatState.falloc fs)) (proj₁ (savedOf (FlatMachine.FlatState.falloc fs))) (proj₂ (savedOf (FlatMachine.FlatState.falloc fs))) g
      back g p = subst (λ v → PushedIn (AllocState.current-frame (FlatMachine.FlatState.falloc fs)) (proj₁ v) (proj₂ v) g) (FK.k-sv (Kept0.k-fl K))
                   (subst (λ c → PushedIn c (proj₁ (savedOf (FlatMachine.FlatState.falloc fs′))) (proj₂ (savedOf (FlatMachine.FlatState.falloc fs′))) g) (FK.k-cur (Kept0.k-fl K)) p)

  -- nothing pushed anywhere
  vstk-none : ∀ {σ fs} → (anyB fs ≡ true → ⊥) → VStk σ fs
  vstk-none {σ} {fs} np = vstkC (λ g p → ⊥-elim (np (pushed-in-any (AllocState.current-frame (FlatMachine.FlatState.falloc fs)) (AllocState.saved-frames (FlatMachine.FlatState.falloc fs)) (AllocState.marks (FlatMachine.FlatState.falloc fs)) g p))) (λ g p → ⊥-elim (np (pushed-in-any (AllocState.current-frame (FlatMachine.FlatState.falloc fs)) (AllocState.saved-frames (FlatMachine.FlatState.falloc fs)) (AllocState.marks (FlatMachine.FlatState.falloc fs)) g p)))

  -- ★ the running function's frame related, the suspended callers below it
  record Live (σ : VState) (fs : FlatState) : Set where
    field
      P      : FunP
      run    : CJ.Run P σ fs
      frames : Frames (FunP.B P) (keepsA P) (FunP.h P) (VState.stack σ) fs
      frm    : VState.frame σ ≡ FunP.FR P
      -- (D588) its code placed in its function
      place  : At (FunP.fn P) σ
      -- (plan 0.159 C12.4) … where a step may start
      own    : OwnP P (prevP {F = FunP.fn P} (proj₂ place)) (VState.code σ)
      -- (D607) its returns against the stack
      rok    : RetOK (FunP.fn P) (VState.stack σ)
      -- (plan 0.159 arm 2) what it pushed, alike on both sides
      vstk   : VStk σ fs

  -- ★ THE RELATION: running alike, or both stopped alike
  Rel : VState → FlatState → Set
  Rel σ fs = Live σ fs ⊎ Stop (VState.vmem σ) fs

  -- where a step of `P` ends (`OwnP`): after anything but a literal, and at a block's start, of any code
  after : ∀ P i → (∀ s as c → Once.LinCore.VCode.Compile.Emit.Emit.quietL fmt ldConst k ro (FunP.us P) (λ n → FunP.col P n <ᵇ k) i s as c ≡ false) → ∀ c → OwnP P i c
  after P i h c = Once.LinCore.VCode.Check.QuietOps.Regs.after-none fmt ldConst k ro H (FunP.us P) (λ n → FunP.col P n <ᵇ k) i h c

  AtO : FunP → List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr) → VState → Set
  AtO P = AtG (OwnP P) (FunP.fn P)

  stayO : ∀ P σ (a : At (FunP.fn P) σ) → Stays (VState.code σ) → OwnP P (prevP {F = FunP.fn P} (proj₂ a)) (VState.code σ)
        → Past (OwnP P) (VState.code σ) → AtO P (VState.stack σ) (stepS VP σ)
  stayO P = stayG (OwnP P) (after P nothing (λ _ _ _ → refl)) (FunP.fn P)

  -- two instructions on, the second no literal
  past₂ : ∀ P {bl i i′ c frm e m st} → bl ≡ VFun.blocks (FunP.fn P) → (p : Pos (FunP.fn P) (i ⨾ i′ ⨾ c)) → OwnP P (just i′) c
        → AtO P st (vstate frm bl c e m st)
  past₂ P q p o = ((q , pos-tail {F = FunP.fn P} (pos-tail {F = FunP.fn P} p)) , refl)
                  , past-tail (OwnP P) (after P nothing (λ _ _ _ → refl)) {FunP.fn P} (pos-tail {F = FunP.fn P} p) o

  -- a step in the running function: its end, the frames kept
  lift : ∀ {σ σ′ fs fs′} (L : Live σ fs) → CJ.Ends (Live.P L) σ′ fs′ → Frames (FunP.B (Live.P L)) (keepsA (Live.P L)) (FunP.h (Live.P L)) (VState.stack σ′) fs′
       → VState.frame σ′ ≡ VState.frame σ → AtO (Live.P L) (VState.stack σ) σ′ → (anyB fs′ ≡ true → Kept0 σ fs σ′ fs′) → Rel σ′ fs′
  lift {σ} {σ′} {fs} {fs′} L (inj₁ Rn) F e a K =
    inj₁ record { P = Live.P L ; run = Rn ; frames = F ; frm = trans e (Live.frm L) ; place = proj₁ (proj₁ a) ; own = proj₂ a
                ; rok = subst (RetOK (FunP.fn (Live.P L))) (sym (proj₂ (proj₁ a))) (Live.rok L)
                ; vstk = vstkC (λ g p → VStk.at (vstk-kept {σ} {fs} {σ′} {fs′} (Live.vstk L) (K (pushed-in-any (AllocState.current-frame (FlatMachine.FlatState.falloc fs′)) (AllocState.saved-frames (FlatMachine.FlatState.falloc fs′)) (AllocState.marks (FlatMachine.FlatState.falloc fs′)) g p))) g p)
                               (λ g p → VStk.wns (vstk-kept {σ} {fs} {σ′} {fs′} (Live.vstk L) (K (pushed-in-any (AllocState.current-frame (FlatMachine.FlatState.falloc fs′)) (AllocState.saved-frames (FlatMachine.FlatState.falloc fs′)) (AllocState.marks (FlatMachine.FlatState.falloc fs′)) g p))) g p) }
  lift L (inj₂ S)  F e a K = inj₂ S

  -- a straight run that is `Free`, and `FreeB` at slot 0
  fk-free : ∀ t fs → All Keeps t → All Free t → All (FreeB 0) t → FK fs (runS t fs)
  fk-free t fs K F FB =
    fk (proj₂ (runS-keeps t K fs)) (runS-saved t fs)
       (stack-kept-run 0 t fs (Data.List.Relation.Unary.All.map (λ k → Keeps.k-cur k) K) (free-run t F fs) (freeB-run 0 t FB fs))

  -- `out-nz`, faulting or not
  fk-nz : ∀ fs → FK fs (nzF fs)
  fk-nz fs = go (LocState.halted (floc fs)) refl
    where
      one : LocState.halted (floc fs) ≡ false → runS (instr-reg-op out-nz ∷ []) fs ≡ flat-step-straight (instr-reg-op out-nz) fs
      one h = cong (λ x → if x then fs else flat-step-straight (instr-reg-op out-nz) fs) h
      nzv : ∀ v → LocState.halted (floc fs) ≡ false → FK fs (do-nz v fs)
      nzv (SV-Lit fits-int _)   h = subst (FK fs) (one h)
                                      (fk-free (instr-reg-op out-nz ∷ []) fs (keeps-of (instr-reg-op out-nz) (λ _ _ → refl) (λ _ _ → refl) ∷ []) ((λ _ _ → tt) ∷ []) ((λ _ _ → tt) ∷ []))
      nzv (SV-Lit fits-float _) h = fk refl refl (λ g → refl)
      nzv (SV-Tag _)            h = fk refl refl (λ g → refl)
      nzv (SV-Ptr _)            h = fk refl refl (λ g → refl)
      nzv (SV-Code _)           h = fk refl refl (λ g → refl)
      go : ∀ x → LocState.halted (floc fs) ≡ x → FK fs (nzF fs)
      go true  h = subst (λ y → FK fs (if y then fs else do-nz (readReg (LocState.regs (floc fs)) Output) fs)) (sym h) (fk-refl fs)
      go false h = subst (λ y → FK fs (if y then fs else do-nz (readReg (LocState.regs (floc fs)) Output) fs)) (sym h) (nzv (readReg (LocState.regs (floc fs)) Output) h)

  -- ★ a straight run of a bare function's own code (`FR ≡ 0`): frameless (`Fl`), storing through no pointer, it
  -- writes no stack cell
  fk-run : ∀ (P : FunP) t fs → FunP.FR P ≡ 0 → All Keeps t → All NoPtrStore t → All (FunP.Bl P) t → FK fs (runS t fs)
  fk-run P t fs fr0 K N bl = fk-free t fs K (zipF t N fl) (zipB t N fl)
    where
      fl : All (λ i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true) t
      fl = Data.List.Relation.Unary.All.map (λ b → proj₂ b fr0) bl
      zipF : ∀ u → All NoPtrStore u → All (λ i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true) u → All Free u
      zipF []      []       []       = []
      zipF (i ∷ u) (n ∷ ns) (f ∷ fs′) = fl-free i f n ∷ zipF u ns fs′
      zipB : ∀ u → All NoPtrStore u → All (λ i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true) u → All (FreeB 0) u
      zipB []      []       []       = []
      zipB (i ∷ u) (n ∷ ns) (f ∷ fs′) = fl-freeB 0 i f n ∷ zipB u ns fs′

  -- the function running where a frame is pushed is bare
  fr0-of : ∀ {σ fs} (L : Live σ fs) fs′ → savedOf (FlatMachine.FlatState.falloc fs′) ≡ savedOf (FlatMachine.FlatState.falloc fs) → anyB fs′ ≡ true
         → FunP.FR (Live.P L) ≡ 0
  fr0-of {σ} {fs} L fs′ sv p = CJ.SlotsOK.bareA {Live.P L} (CJ.Run.slots {Live.P L} (Live.run L)) (trans (sym (any-kept {fs} {fs′} sv)) p)

  kept0-run : ∀ {σ fs σ′} (L : Live σ fs) t → All Keeps t → All NoPtrStore t → All (FunP.Bl (Live.P L)) t
            → Keep0 (VState.vmem σ) (VState.vmem σ′) → anyB (runS t fs) ≡ true → Kept0 σ fs σ′ (runS t fs)
  kept0-run {σ} {fs} L t K N bl kv p = kept0 (fk-run (Live.P L) t fs (fr0-of L (runS t fs) (runS-saved t fs) p) K N bl) kv

  -- (D588) a step but a call or a return: in the same function
  stays : ∀ {σ fs} (L : Live σ fs) → Stays (VState.code σ) → Past (OwnP (Live.P L)) (VState.code σ) → AtO (Live.P L) (VState.stack σ) (stepS VP σ)
  stays {σ} L t n = stayO (Live.P L) σ (Live.place L) t (Live.own L) n

  syn-stays : ∀ {P i c} → CF.SynI P i → Stays (i ⨾ c)
  syn-stays (CF.s-mov d s)    = tt
  syn-stays (CF.s-ld d p j)   = tt
  syn-stays (CF.s-addr d p j) = tt
  syn-stays (CF.s-alloc d j)  = tt
  syn-stays (CF.s-bumpt d j)  = tt
  syn-stays (CF.s-free p j)   = tt
  syn-stays (CF.s-lit d v)    = tt
  syn-stays (CF.s-tag d t)    = tt
  syn-stays (CF.s-code d ℓ)   = tt
  syn-stays (CF.s-nz d s)     = tt
  syn-stays (CF.s-z d s)      = tt

  -- (plan 0.159 C12.4) the instruction's own code is within its function's bound
  bl-own : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → CFu.seqI (Live.P L) i c ≡ true → All (FunP.Bl (Live.P L)) (CE.insC (Live.P L) i)
  bl-own {i} {c} L sq = CJ.bel-hd (Live.P L) (CJ.Run.nx {Live.P L} (Live.run L)) (CJ.Run.lab {Live.P L} (Live.run L)) i c sq (CJ.Run.bel {Live.P L} (Live.run L))

  private
    here : ∀ n ns → memN n (n ∷ ns) ≡ true
    here n ns = cong (Data.Bool._∨ memN n ns) (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt n)

  -- a name the instruction uses: defined
  def-use : ∀ P i {c frm bl e m st fs} → CJ.Run P (vstate frm bl (i ⨾ c) e m st) fs
          → ∀ n → memN n (useI i) ≡ true → Σ (StoredValue FS) λ w → e n ≡ just w
  def-use P i Rn n mn = CJ.Run.dfn {P} Rn n (subN-mem n (useI i) (CJ.Run.D {P} Rn) (∧-l _ (CJ.Run.defd {P} Rn)) mn)

  -- a constant's code: the load of that constant (plan 0.159: its payload the literal itself, which the
  -- emission reads as an immediate)
  LitC : Set
  LitC = ∀ {b} (v : Lit b) → ldConst v ≡ litLd v

  -- … a constant's load, of some payload
  lcEx : LitC → ∀ {b} (v : Lit b) → Σ _ λ A → Σ (FitsInReg A) λ p → Σ (LitPayload p) λ x → ldConst v ≡ instr-load-const p x
  lcEx lc {int}   z = _ , fits-int , z , lc z
  lcEx lc {float} d = _ , fits-float , d , lc d

  -- … into `Output`
  lit-src : LitC → ∀ {b} (v : Lit b) → Σ _ λ src → ldConst v ≡ instr-load src Output
  lit-src lc v = _ , proj₂ (proj₂ (proj₂ (lcEx lc v)))

  -- (plan 0.159 arm 2) a step that is its instruction's, or none on a halted machine: the VCode stack kept when the
  -- instruction's own step keeps it
  step-k0 : ∀ {σ₀ X : VState} → stepS VP σ₀ ≡ (if LocState.halted (Mem.loc (VState.vmem σ₀)) then σ₀ else X)
          → Keep0 (VState.vmem σ₀) (VState.vmem X) → Keep0 (VState.vmem σ₀) (VState.vmem (stepS VP σ₀))
  step-k0 {σ₀} {X} q kx = subst (λ σ → Keep0 (VState.vmem σ₀) (VState.vmem σ)) (sym q) (go (LocState.halted (Mem.loc (VState.vmem σ₀))))
    where
      go : ∀ b → Keep0 (VState.vmem σ₀) (VState.vmem (if b then σ₀ else X))
      go true  = keep0-refl (VState.vmem σ₀)
      go false = kx

  -- the forms' VCode steps write no stack cell
  syn-k0 : LitC → ∀ (P : FunP) {i} → CF.SynI P i → ∀ frm bl c e m st → Keep0 m (VState.vmem (stepS VP (vstate frm bl (i ⨾ c) e m st)))
  syn-k0 lc P (CF.s-mov d s)    frm bl c e m st = step-k0 {vstate frm bl (vmov d s ⨾ c) e m st} refl (vmov-k0 d s e m)
  syn-k0 lc P (CF.s-ld d p j)   frm bl c e m st = step-k0 {vstate frm bl (vld d p j ⨾ c) e m st} refl (vld-k0 d p j e m)
  syn-k0 lc P (CF.s-addr d p j) frm bl c e m st = step-k0 {vstate frm bl (vaddr d p j ⨾ c) e m st} refl (vaddr-k0 d p j e m)
  syn-k0 lc P (CF.s-alloc d j)  frm bl c e m st = step-k0 {vstate frm bl (valloc d j ⨾ c) e m st} refl (valloc-k0 d j e m)
  syn-k0 lc P (CF.s-bumpt d j)  frm bl c e m st = step-k0 {vstate frm bl (vbumpt d j ⨾ c) e m st} refl (vbumpt-k0 d j e m)
  syn-k0 lc P (CF.s-free p j)   frm bl c e m st = step-k0 {vstate frm bl (vfree p j ⨾ c) e m st} refl (vfree-k0 p j e m)
  syn-k0 lc P (CF.s-lit d v)    frm bl c e m st = step-k0 {vstate frm bl (vlit d v ⨾ c) e m st} refl (vlit-k0 d v e m (subst Free (sym (proj₂ (lit-src lc v))) (λ _ _ → tt))
                                                     (subst (FreeB 0) (sym (proj₂ (lit-src lc v))) (λ _ _ → tt)))
  syn-k0 lc P (CF.s-tag d t)    frm bl c e m st = step-k0 {vstate frm bl (vtag d t ⨾ c) e m st} refl (vtag-k0 d t e m)
  syn-k0 lc P (CF.s-code d ℓ)   frm bl c e m st = step-k0 {vstate frm bl (vcode d ℓ ⨾ c) e m st} refl (vcode-k0 d ℓ e m)
  syn-k0 lc P (CF.s-nz d s)     frm bl c e m st = step-k0 {vstate frm bl (vnz d s ⨾ c) e m st} refl (vnz-k0 d s e m)
  syn-k0 lc P (CF.s-z d s)      frm bl c e m st = step-k0 {vstate frm bl (vz d s ⨾ c) e m st} refl (vz-k0 d s e m)

  -- ★ a straight step of the forms (`SynI` but `vnz`, which ends at its own `vnzF`): its joint, the frames kept
  step-syn : LitC → ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → CF.SynI (Live.P L) i
           → (∀ d s → ¬ i ≡ vnz d s) → CFu.seqI (Live.P L) i c ≡ true → OwnP (Live.P L) (just i) c
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) i) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (i ⨾ c) e m st)) (runS (CE.insC (Live.P L) i) fs)
  step-syn lc {i} {c} {frm} {bl} {e} {m} {st} {fs} L sy nnz sq ow =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J)) , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (proj₁ G) (stays L (syn-stays {P} sy) ow)
      (kept0-run {σ′ = stepS VP (vstate frm bl (i ⨾ c) e m st)} L t K (CF.syn-nps P (lit-src lc) sy) (bl-own L sq) (syn-k0 lc P sy frm bl c e m st))
    where
      P = Live.P L
      W = StoredValue FS
      Out : VIns ℕ → Set
      Out i′ = Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC P i′) fs)) λ ch
                 → chain-ctrls ch ≡ 0 × CJ.Ends P (stepS VP (vstate frm bl (i′ ⨾ c) e m st)) (runS (CE.insC P i′) fs)
      fe : ∀ {σ₀ X : VState} → stepS VP σ₀ ≡ (if LocState.halted (Mem.loc (VState.vmem σ₀)) then σ₀ else X)
         → LocState.halted (Mem.loc (VState.vmem σ₀)) ≡ false → VState.frame (stepS VP σ₀) ≡ VState.frame X
      fe q h = cong VState.frame (CJ.step-eq P q h)
      se : ∀ {σ₀ X : VState} → stepS VP σ₀ ≡ (if LocState.halted (Mem.loc (VState.vmem σ₀)) then σ₀ else X)
         → LocState.halted (Mem.loc (VState.vmem σ₀)) ≡ false → VState.stack (stepS VP σ₀) ≡ VState.stack X
      se q h = cong VState.stack (CJ.step-eq P q h)
      -- the step and its joint, by the form
      go : ∀ {i′} → CF.SynI P i′ → (∀ d s → ¬ i′ ≡ vnz d s) → CFu.seqI P i′ c ≡ true → (Rn : CJ.Run P (vstate frm bl (i′ ⨾ c) e m st) fs)
         → VState.frame (stepS VP (vstate frm bl (i′ ⨾ c) e m st)) ≡ frm × VState.stack (stepS VP (vstate frm bl (i′ ⨾ c) e m st)) ≡ st × Out i′
      go (CF.s-mov d s) _ q Rn    = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vmov P d s c frm bl e m st fs (proj₂ (def-use P (vmov d s) Rn s (here s []))) Rn
      go (CF.s-ld d p j) _ q Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vld P d p j c frm bl e m st fs (proj₂ (def-use P (vld d p j) Rn p (here p []))) Rn q
      go (CF.s-addr d p j) _ q Rn = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vaddr P d p j c frm bl e m st fs (proj₂ (def-use P (vaddr d p j) Rn p (here p []))) Rn
      go (CF.s-alloc d j) _ q Rn  = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-valloc P d j c frm bl e m st fs Rn
      go (CF.s-bumpt d j) _ q Rn  = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vbumpt P d j c frm bl e m st fs Rn q
      go (CF.s-free p j) _ q Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vfree P p j c frm bl e m st fs (proj₂ (def-use P (vfree p j) Rn p (here p []))) Rn
      go (CF.s-lit d v) _ q Rn    = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vlit P v (proj₂ (proj₂ (proj₂ (lcEx lc v)))) d c frm bl e m st fs Rn q
      go (CF.s-tag d t′) _ q Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vtag P d t′ c frm bl e m st fs Rn q
      go (CF.s-code d ℓ) _ q Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vcode P d ℓ c frm bl e m st fs Rn
      go (CF.s-nz d s) n q Rn     = ⊥-elim (n d s refl)
      go (CF.s-z d s) _ q Rn      = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vz P d s c frm bl e m st fs (proj₂ (def-use P (vz d s) Rn s (here s []))) Rn
      G = go sy nnz sq (Live.run L)
      J = proj₂ (proj₂ G)
      t = CE.insC P i
      K : All Keeps t
      K = CF.synQ P kp-load (λ r c′ → kp-store r _) (λ r j → keeps-of (instr-alloc-heap r j) (λ _ _ → refl) (λ _ _ → refl)) (λ r j → keeps-of (instr-list (l-bumpt r j)) (λ _ _ → refl) (λ _ _ → refl))
                  kp-chain (λ o → keeps-of (instr-reg-op o) (λ _ _ → refl) (λ _ _ → refl)) (lit-src lc) sy
      frames′ : Frames (FunP.B P) (keepsA P) (FunP.h P) (VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st))) (runS t fs)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (runS t fs)) (sym (proj₁ (proj₂ G)))
                  (frames-run t K (bl-own L sq) (free-run t (CF.syn-free P (lit-src lc) sy) fs) (freeB-run (FunP.B P) t (CF.syn-freeB P (lit-src lc) sy) fs) (Live.frames L))

  -- ★ (D651) the chain free: its joint, the frames kept (two loads and the chain free write no slot)
  step-vfreec : ∀ {f l j c frm bl e m st fs} (L : Live (vstate frm bl (vfreec f l j ⨾ c) e m st) fs)
              → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vfreec f l j)) fs)) λ ch
                → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vfreec f l j ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vfreec f l j)) fs)
  step-vfreec {f} {l} {j} {c} {frm} {bl} {e} {m} {st} {fs} L =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J)) , lift L (proj₂ (proj₂ (proj₂ J))) frames′ fe′ (stays L tt (after P (just (vfreec f l j)) (λ _ _ _ → refl) c))
      (kept0-run {σ′ = stepS VP σ₀} L t K (fq {NoPtrStore} (λ _ _ → tt) (λ _ _ → tt) (CE.inReg P f) (CE.inReg P l)) (bl-own L refl) (step-k0 {σ₀} refl (vfreec-k0 f l j e m)))
    where
      P  = Live.P L
      Rn = Live.run L
      σ₀ = vstate frm bl (vfreec f l j ⨾ c) e m st
      J  = CJ.joint-vfreec P f l j c frm bl e m st fs (proj₂ (def-use P (vfreec f l j) Rn f (here f (l ∷ []))))
             (proj₂ (def-use P (vfreec f l j) Rn l (CJ.second-mem P f l))) Rn
      t  = CE.insC P (vfreec f l j)
      fe′ : VState.frame (stepS VP σ₀) ≡ frm
      fe′ = cong VState.frame (CJ.step-eq P {σ₀} refl (CJ.vm-runs P Rn))
      se′ : VState.stack (stepS VP σ₀) ≡ st
      se′ = cong VState.stack (CJ.step-eq P {σ₀} refl (CJ.vm-runs P Rn))
      gq : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ r n → Q (CE.get P r n)
      gq {Q} ql r n = go (CE.inReg P n)
        where
          go : ∀ b → Q (if b then instr-load (s-reg (CE.gp P n)) r else instr-load (s-word (p-slot (CE.sl P n))) r)
          go true  = ql _ _
          go false = ql _ _
      -- (D814: a name in a register is no load, the chain's end its register)
      fq : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ cf cl → Q (instr-free-chain j cf cl))
         → ∀ bf bl → All Q ((if bf then [] else CE.get P Output f ∷ []) ++ ((if bl then [] else CE.get P Input1 l ∷ [])
                              ++ (instr-free-chain j (if bf then CE.gp P f else Output) (if bl then CE.gp P l else Input1) ∷ [])))
      fq {Q} ql qc true  true  = qc _ _ ∷ []
      fq {Q} ql qc true  false = gq {Q} ql Input1 l ∷ qc _ _ ∷ []
      fq {Q} ql qc false true  = gq {Q} ql Output f ∷ qc _ _ ∷ []
      fq {Q} ql qc false false = gq {Q} ql Output f ∷ gq {Q} ql Input1 l ∷ qc _ _ ∷ []
      K : All Keeps t
      K = fq {Keeps} kp-load (kp-chain j) (CE.inReg P f) (CE.inReg P l)
      frames′ : Frames (FunP.B P) (keepsA P) (FunP.h P) (VState.stack (stepS VP σ₀)) (runS t fs)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (runS t fs)) (sym se′)
                  (frames-run t K (bl-own L refl) (free-run t (fq {Free} (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (CE.inReg P f) (CE.inReg P l)) fs)
                     (freeB-run (FunP.B P) t (fq {FreeB (FunP.B P)} (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (CE.inReg P f) (CE.inReg P l)) fs)
                     (Live.frames L))

  -- ★ (plan 0.159 arm 2) `vroom n`: the flat `l-room` on both sides, a no-op (`Joint.joint-vroom`); no stack cell written
  step-vroom : ∀ {n c frm bl e m st fs} (L : Live (vstate frm bl (vroom n ⨾ c) e m st) fs) → CFu.seqI (Live.P L) (vroom n) c ≡ true
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vroom n)) fs)) λ ch
               → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vroom n ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vroom n)) fs)
  step-vroom {n} {c} {frm} {bl} {e} {m} {st} {fs} L sq =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J)) , lift L (proj₂ (proj₂ (proj₂ J))) frames′ fe′ (stays L tt (after P (just (vroom n)) (λ _ _ _ → refl) c))
      (kept0-run {σ′ = stepS VP σ₀} L t K (tt ∷ []) (bl-own L sq) (step-k0 {σ₀} refl (λ g → refl)))
    where
      P  = Live.P L
      Rn = Live.run L
      σ₀ = vstate frm bl (vroom n ⨾ c) e m st
      J  = CJ.joint-vroom P n c frm bl e m st fs Rn sq
      t  = CE.insC P (vroom n)
      fe′ : VState.frame (stepS VP σ₀) ≡ frm
      fe′ = cong VState.frame (CJ.step-eq P {σ₀} refl (CJ.vm-runs P Rn))
      se′ : VState.stack (stepS VP σ₀) ≡ st
      se′ = cong VState.stack (CJ.step-eq P {σ₀} refl (CJ.vm-runs P Rn))
      K : All Keeps t
      K = keeps-of (instr-list (l-room n)) (λ _ _ → refl) (λ _ _ → refl) ∷ []
      frames′ : Frames (FunP.B P) (keepsA P) (FunP.h P) (VState.stack (stepS VP σ₀)) (runS t fs)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (runS t fs)) (sym se′)
                  (frames-run t K (bl-own L sq) (free-run t ((λ _ _ → tt) ∷ []) fs) (freeB-run (FunP.B P) t ((λ _ _ → tt) ∷ []) fs) (Live.frames L))

  -- ★ (D834 option a) `vfits`: the flat `l-fits` on both sides, a no-op on this machine (`Joint.joint-vfits`); no stack cell written
  step-vfits : ∀ {c frm bl e m st fs} (L : Live (vstate frm bl (vfits ⨾ c) e m st) fs) → CFu.seqI (Live.P L) vfits c ≡ true
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) vfits) fs)) λ ch
               → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vfits ⨾ c) e m st)) (runS (CE.insC (Live.P L) vfits) fs)
  step-vfits {c} {frm} {bl} {e} {m} {st} {fs} L sq =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J)) , lift L (proj₂ (proj₂ (proj₂ J))) frames′ fe′ (stays L tt (after P (just vfits) (λ _ _ _ → refl) c))
      (kept0-run {σ′ = stepS VP σ₀} L t K (tt ∷ []) (bl-own L sq) (step-k0 {σ₀} refl (λ g → refl)))
    where
      P  = Live.P L
      Rn = Live.run L
      σ₀ = vstate frm bl (vfits ⨾ c) e m st
      J  = CJ.joint-vfits P c frm bl e m st fs Rn sq
      t  = CE.insC P vfits
      fe′ : VState.frame (stepS VP σ₀) ≡ frm
      fe′ = cong VState.frame (CJ.step-eq P {σ₀} refl (CJ.vm-runs P Rn))
      se′ : VState.stack (stepS VP σ₀) ≡ st
      se′ = cong VState.stack (CJ.step-eq P {σ₀} refl (CJ.vm-runs P Rn))
      K : All Keeps t
      K = keeps-of (instr-list l-fits) (λ _ _ → refl) (λ _ _ → refl) ∷ []
      frames′ : Frames (FunP.B P) (keepsA P) (FunP.h P) (VState.stack (stepS VP σ₀)) (runS t fs)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (runS t fs)) (sym se′)
                  (frames-run t K (bl-own L sq) (free-run t ((λ _ _ → tt) ∷ []) fs) (freeB-run (FunP.B P) t ((λ _ _ → tt) ∷ []) fs) (Live.frames L))

  -- ★ `out-nz` keeps the frames, faulting or not
  frames-nz : ∀ {b a bd st fs} → Frames b a bd st fs → Frames b a bd st (nzF fs)
  frames-nz {b} {a} {bd} {st} {fs} F = go (LocState.halted (floc fs)) refl
    where
      flt : Frames b a bd st (flat-fault (record fs { fpc = suc (fpc fs) }))
      flt = frames-straight (kept-refl bd (LocState.regs (floc fs))) refl refl refl (other-refl _ (floc fs)) refl F
      one : LocState.halted (floc fs) ≡ false → runS (instr-reg-op out-nz ∷ []) fs ≡ flat-step-straight (instr-reg-op out-nz) fs
      one h = cong (λ x → if x then fs else flat-step-straight (instr-reg-op out-nz) fs) h
      nzv : ∀ v → LocState.halted (floc fs) ≡ false → Frames b a bd st (do-nz v fs)
      nzv (SV-Lit fits-int _)   h = subst (Frames b a bd st) (one h)
                                      (frames-run (instr-reg-op out-nz ∷ []) (keeps-of (instr-reg-op out-nz) (λ _ _ → refl) (λ _ _ → refl) ∷ []) {FR = 0} (((λ _ → tt , tt) , (λ _ → refl)) ∷ [])
                                                  (free-run (instr-reg-op out-nz ∷ []) ((λ _ _ → tt) ∷ []) fs) (freeB-run b (instr-reg-op out-nz ∷ []) ((λ _ _ → tt) ∷ []) fs) F)
      nzv (SV-Lit fits-float _) h = flt
      nzv (SV-Tag _)            h = flt
      nzv (SV-Ptr _)            h = flt
      nzv (SV-Code _)           h = flt
      go : ∀ x → LocState.halted (floc fs) ≡ x → Frames b a bd st (nzF fs)
      go true  h = subst (λ y → Frames b a bd st (if y then fs else do-nz (readReg (LocState.regs (floc fs)) Output) fs)) (sym h) F
      go false h = subst (λ y → Frames b a bd st (if y then fs else do-nz (readReg (LocState.regs (floc fs)) Output) fs)) (sym h) (nzv (readReg (LocState.regs (floc fs)) Output) h)

  private
    module CZ (P : FunP) = NzStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) using (vnzF)

  -- the step's frame and stack, when it runs: the clause's
  step-frame : ∀ P {σ₀ X : VState} → stepS VP σ₀ ≡ (if LocState.halted (Mem.loc (VState.vmem σ₀)) then σ₀ else X)
             → LocState.halted (Mem.loc (VState.vmem σ₀)) ≡ false → VState.frame (stepS VP σ₀) ≡ VState.frame X
  step-frame P q h = cong VState.frame (CJ.step-eq P q h)

  step-stack : ∀ P {σ₀ X : VState} → stepS VP σ₀ ≡ (if LocState.halted (Mem.loc (VState.vmem σ₀)) then σ₀ else X)
             → LocState.halted (Mem.loc (VState.vmem σ₀)) ≡ false → VState.stack (stepS VP σ₀) ≡ VState.stack X
  step-stack P q h = cong VState.stack (CJ.step-eq P q h)

  -- ★ `vnz d s`: its joint (the load, `out-nz`, the put), the frames kept through `nzF`
  step-vnz : LitC → ∀ {d s c frm bl e m st fs} (L : Live (vstate frm bl (vnz d s ⨾ c) e m st) fs)
           → Σ ℕ λ M → Σ (FlatSteps image M fs (CZ.vnzF (Live.P L) d s fs)) λ ch
             → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vnz d s ⨾ c) e m st)) (CZ.vnzF (Live.P L) d s fs)
  step-vnz lc {d} {s} {c} {frm} {bl} {e} {m} {st} {fs} L =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₂ (proj₂ (proj₂ J))) (subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (CZ.vnzF P d s fs)) (sym sq) F₃) (step-frame P refl (CJ.vm-runs P Rn)) (stays L tt (after P (just (vnz d s)) (λ _ _ _ → refl) c))
      (λ p → kept0 (fl0 (fr0-of L (CZ.vnzF P d s fs) sv1 p))
                   (syn-k0 lc P (CF.s-nz {P} d s) frm bl c e m st))
    where
      P = Live.P L
      Rn = Live.run L
      sq : VState.stack (stepS VP (vstate frm bl (vnz d s ⨾ c) e m st)) ≡ st
      sq = step-stack P refl (CJ.vm-runs P Rn)
      J = CJ.joint-vnz P d s c frm bl e m st fs (proj₂ (def-use P (vnz d s) Rn s (here s []))) Rn
      sy = CF.s-nz {P} d s
      SF = CF.syn-free P (lit-src lc) sy
      SB = CF.syn-freeB P (lit-src lc) sy
      SK : All Keeps (CE.insC P (vnz d s))
      SK = CF.synQ P kp-load (λ r c′ → kp-store r _) (λ r j → keeps-of (instr-alloc-heap r j) (λ _ _ → refl) (λ _ _ → refl)) (λ r j → keeps-of (instr-list (l-bumpt r j)) (λ _ _ → refl) (λ _ _ → refl))
                   kp-chain (λ o → keeps-of (instr-reg-op o) (λ _ _ → refl) (λ _ _ → refl)) (lit-src lc) sy
      g = CE.get P Output s ∷ []
      blI = bl-own L refl
      F₁ = frames-run g (Data.List.Relation.Unary.All.head SK ∷ []) (Data.List.Relation.Unary.All.head blI ∷ []) (free-run g (Data.List.Relation.Unary.All.head SF ∷ []) fs)
                      (freeB-run (FunP.B P) g (Data.List.Relation.Unary.All.head SB ∷ []) fs) (Live.frames L)
      F₂ = frames-nz F₁
      tl : ∀ {Q : AbstractInstr → Set} {a b : AbstractInstr} {t} → All Q (a ∷ b ∷ t) → All Q t
      tl (_ ∷ _ ∷ x) = x
      F₃ = frames-run (CE.put P d) (tl SK) (tl blI) (free-run (CE.put P d) (tl SF) _) (freeB-run (FunP.B P) (CE.put P d) (tl SB) _) F₂
      NP = CF.syn-nps P (lit-src lc) sy
      -- (plan 0.159 arm 2) the three parts, keeping the stack: under a pushed top the function is bare
      sv1 : savedOf (FlatMachine.FlatState.falloc (CZ.vnzF P d s fs)) ≡ savedOf (FlatMachine.FlatState.falloc fs)
      sv1 = trans (runS-saved (CE.put P d) (nzF (runS g fs))) (trans (FK.k-sv (fk-nz (runS g fs))) (runS-saved g fs))
      fl0 : FunP.FR P ≡ 0 → FK fs (CZ.vnzF P d s fs)
      fl0 fr0 = fk-trans {fs} {runS g fs} (fk-run P g fs fr0 (Data.List.Relation.Unary.All.head SK ∷ []) (Data.List.Relation.Unary.All.head NP ∷ []) (Data.List.Relation.Unary.All.head blI ∷ []))
                  (fk-trans {runS g fs} {nzF (runS g fs)} (fk-nz (runS g fs)) (fk-run P (CE.put P d) (nzF (runS g fs)) fr0 (tl SK) (tl NP) (tl blI)))
