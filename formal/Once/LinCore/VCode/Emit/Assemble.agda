-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Assemble (was `EmitAssemble`, T4b) — plan 0.159 R4 (g) (D576): ★ THE JOINTS
-- ASSEMBLED, part 1 — the suspended frames across a straight step.
--
-- Every VCode step is in the joint (D552–D575): each relates the running
-- frame (`Run`). Beside it the suspended callers (`VCode.Emit.SuspendedCallers.Frames`) must be
-- kept by a straight step (`frames-straight`): the flat code keeps the
-- current frame, the saved frames and the returns (`Keeps`, D570), every
-- other frame's cells (`OkRun`: a store through a register only into the
-- current frame or the heap) and the current frame's slot `B` (`OkBRun`).
-- `frames-run` is that, for any straight trace. Most instructions' code
-- stores only into names' slots (`slot k B c`) — `Free`/`FreeB` by their
-- forms (`SynI`, `synQ`); a store through a pointer (`vst`) and a sigop
-- (`vop`) need the registers' words at the step (left to their joints).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_; _≤_; _<_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Compile.Check
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Empty using (⊥-elim)
open import Once.Type using (FitsInReg; fits-int; fits-float)
open import Once.Semantics.Machine using (LitPayload)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)

module Once.LinCore.VCode.Emit.Assemble (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Jump
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; runS-keeps)
open import Once.LinCore.VCode.Emit.Frames {FS} using (OkRun; OkBRun; Free; FreeB; runS-other; runS-slot; runS-saved; runS-fret)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (keeps-cur)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)

-- ★ a straight trace keeps the frames: what keeps the current one's other frames and its slot `b`
-- a constant's load: the machine's load of that literal (plan 0.159: the payload the literal itself)
litLd : ∀ {b} → Lit b → AbstractInstr
litLd {int}   z = instr-load-const fits-int z
litLd {float} d = instr-load-const fits-float d

module RunFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Calls ldConst fr VP k ro image using (Frames; frames-straight)

  frames-run : ∀ t → All Keeps t → ∀ {b a st fs} → OkRun t fs → OkBRun b t fs → Frames b a st fs → Frames b a st (runS t fs)
  frames-run t K {b} {a} {st} {fs} ok okb F =
    frames-straight (proj₂ (runS-keeps t K fs)) (runS-saved t fs) (runS-fret t fs)
                    (runS-other t fs (keeps-cur K) ok) (runS-slot b t fs (keeps-cur K) okb) F

-- ★ the forms of most instructions' code: loads, stores into names' slots, the heap's and the register ops
module Forms (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC; get; put; into; base; locN; inReg; sl; gp)

  -- the instructions whose code has only these forms
  data SynI : VIns ℕ → Set where
    s-mov   : ∀ d s → SynI (vmov d s)
    s-ld    : ∀ d p j → SynI (vld d p j)
    s-addr  : ∀ d p j → SynI (vaddr d p j)
    s-alloc : ∀ d j → SynI (valloc d j)
    s-free  : ∀ p j → SynI (vfree p j)
    s-lit   : ∀ {b} d (v : Lit b) → SynI (vlit d v)
    s-tag   : ∀ d t → SynI (vtag d t)
    s-code  : ∀ d ℓ → SynI (vcode d ℓ)
    s-nz    : ∀ d s → SynI (vnz d s)

  module _ {Q : AbstractInstr → Set}
           (q-ld    : ∀ src r → Q (instr-load src r))
           (q-sl    : ∀ r c → Q (instr-store r (p-slot (slot k B c))))
           (q-alloc : ∀ r j → Q (instr-alloc-heap r j))
           (q-free  : ∀ j → Q (instr-free-heap j))
           (q-nz    : Q (instr-reg-op out-nz))
           (q-lit   : ∀ {b} (v : Lit b) → Q (ldConst v)) where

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

    -- ★ every instruction of the forms
    synQ : ∀ {i} → SynI i → All Q (insC i)
    synQ (s-mov d s)     = mov-Q d s
    synQ (s-ld d p j)    = base-r p (λ r → into d (s-word (p-at r j))) (λ r → into-Q d _)
    synQ (s-addr d p j)  = base-r p (λ r → into d (s-addr-at r j)) (λ r → into-Q d _)
    synQ (s-alloc d j)   = alloc-Q d j (RegOps.alloc-any ro ∧ inReg d)
    synQ (s-free p j)    = get-Q Input1 p ∷ q-free j ∷ []
    synQ (s-lit d v)     = q-lit v ∷ put-Q d
    synQ (s-tag d t)     = into-Q d _
    synQ (s-code d ℓ)    = into-Q d _
    synQ (s-nz d s)      = get-Q Output s ∷ q-nz ∷ put-Q d

  private
    ne-B : ∀ c → ¬ slot k B c ≡ B
    ne-B c e = slot-past k B c (Data.Nat.Properties.n<1+n B) (sym e)

  -- ★ their code keeps the other frames and the slot `B`, whatever the state (a constant's load assumed a load)
  syn-free : (∀ {b} (v : Lit b) → Free (ldConst v)) → ∀ {i} → SynI i → All Free (insC i)
  syn-free ql = synQ (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ → tt) ql

  syn-freeB : (∀ {b} (v : Lit b) → FreeB B (ldConst v)) → ∀ {i} → SynI i → All (FreeB B) (insC i)
  syn-freeB ql = synQ (λ _ _ _ _ → tt) (λ _ c _ _ → ne-B c) (λ _ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ → tt) ql

----------------------------------------------------------------------
-- ★★ (D577) THE RELATION: the running function's `Run` and the frames below it
----------------------------------------------------------------------

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality.Core using (trans; cong; subst)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VCode; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; defI; unionN)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (subN-mem)
open import Once.LinCore.VCode.Emit.Names fmt using (∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped)
open import Once.LinCore.VCode.Emit.Frames {FS} using (free-run; freeB-run; other-refl)
import Once.LinCore.VCode.Emit.Nz
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight; st-load; st-store)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; module Fusion; kp-load; kp-store; keeps-of; kp-chain)
open import Once.CCC.Machine.Flat using (module FlatMachine)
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

module Assemble (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; stepI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; susp)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; Frames; keepsA; frames-straight; RetOK)
  open Once.LinCore.VCode.Emit.Nz fmt {FS} using (nzF; module NzStep)
  open FlatMachine {FS} using (do-nz; flat-fault; flat-step-straight)
  open FlatMachine.FlatState using (floc; fpc)
  open Stopped ldConst using (Stop)
  open RunFrames ldConst fr VP k ro image using (frames-run)
  open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At; AtS; Stays; stayS)

  module CJ (P : FunP) = Joint ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P)
  module CFu (P : FunP) = Fusion ldConst k ro (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CF (P : FunP) = Forms ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CD (P : FunP) = Defd (FunP.LI P) (FunP.Pm P)

  -- ★ the running function's frame related, the suspended callers below it
  record Live (σ : VState) (fs : FlatState) : Set where
    field
      P      : FunP
      run    : CJ.Run P σ fs
      frames : Frames (FunP.B P) (keepsA P) (VState.stack σ) fs
      frm    : VState.frame σ ≡ FunP.FR P
      -- (D587) its code placed in its function
      place  : At (FunP.fn P) σ
      -- (D606) its returns against the stack
      rok    : RetOK (FunP.fn P) (VState.stack σ)

  -- ★ THE RELATION: running alike, or both stopped alike
  Rel : VState → FlatState → Set
  Rel σ fs = Live σ fs ⊎ Stop (VState.vmem σ) fs

  -- a step in the running function: its end, the frames kept
  lift : ∀ {σ σ′ fs fs′} (L : Live σ fs) → CJ.Ends (Live.P L) σ′ fs′ → Frames (FunP.B (Live.P L)) (keepsA (Live.P L)) (VState.stack σ′) fs′
       → VState.frame σ′ ≡ VState.frame σ → AtS (FunP.fn (Live.P L)) (VState.stack σ) σ′ → Rel σ′ fs′
  lift L (inj₁ Rn) F e a = inj₁ record { P = Live.P L ; run = Rn ; frames = F ; frm = trans e (Live.frm L) ; place = proj₁ a
                                       ; rok = subst (RetOK (FunP.fn (Live.P L))) (sym (proj₂ a)) (Live.rok L) }
  lift L (inj₂ S)  F e a = inj₂ S

  -- (D587) a step but a call or a return: in the same function
  stays : ∀ {σ fs} (L : Live σ fs) → Stays (VState.code σ) → AtS (FunP.fn (Live.P L)) (VState.stack σ) (stepS VP σ)
  stays {σ} L t = stayS (FunP.fn (Live.P L)) σ (Live.place L) t

  syn-stays : ∀ {P i c} → CF.SynI P i → Stays (i ⨾ c)
  syn-stays (CF.s-mov d s)    = tt
  syn-stays (CF.s-ld d p j)   = tt
  syn-stays (CF.s-addr d p j) = tt
  syn-stays (CF.s-alloc d j)  = tt
  syn-stays (CF.s-free p j)   = tt
  syn-stays (CF.s-lit d v)    = tt
  syn-stays (CF.s-tag d t)    = tt
  syn-stays (CF.s-code d ℓ)   = tt
  syn-stays (CF.s-nz d s)     = tt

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

  -- (its keep facts)
  module _ where
    lit-free : LitC → ∀ {b} (v : Lit b) → Free (ldConst v)
    lit-free lc v = subst Free (sym (proj₂ (proj₂ (proj₂ (lcEx lc v))))) (λ _ _ → tt)

    lit-freeB : LitC → ∀ B → ∀ {b} (v : Lit b) → FreeB B (ldConst v)
    lit-freeB lc B v = subst (FreeB B) (sym (proj₂ (proj₂ (proj₂ (lcEx lc v))))) (λ _ _ → tt)

    lit-keeps : LitC → ∀ {b} (v : Lit b) → Keeps (ldConst v)
    lit-keeps lc v = subst Keeps (sym (proj₂ (proj₂ (proj₂ (lcEx lc v))))) (kp-load _ _)

  -- ★ a straight step of the forms (`SynI` but `vnz`, which ends at its own `vnzF`): its joint, the frames kept
  step-syn : LitC → ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → CF.SynI (Live.P L) i
           → (∀ d s → ¬ i ≡ vnz d s) → CFu.seqI (Live.P L) i c ≡ true
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) i) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (i ⨾ c) e m st)) (runS (CE.insC (Live.P L) i) fs)
  step-syn lc {i} {c} {frm} {bl} {e} {m} {st} {fs} L sy nnz sq =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J)) , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (proj₁ G) (stays L (syn-stays {P} sy))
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
      go (CF.s-free p j) _ q Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vfree P p j c frm bl e m st fs (proj₂ (def-use P (vfree p j) Rn p (here p []))) Rn
      go (CF.s-lit d v) _ q Rn    = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vlit P v (proj₂ (proj₂ (proj₂ (lcEx lc v)))) d c frm bl e m st fs Rn q
      go (CF.s-tag d t′) _ q Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vtag P d t′ c frm bl e m st fs Rn q
      go (CF.s-code d ℓ) _ q Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vcode P d ℓ c frm bl e m st fs Rn
      go (CF.s-nz d s) n q Rn     = ⊥-elim (n d s refl)
      G = go sy nnz sq (Live.run L)
      J = proj₂ (proj₂ G)
      t = CE.insC P i
      K : All Keeps t
      K = CF.synQ P kp-load (λ r c′ → kp-store r _) (λ r j → keeps-of (instr-alloc-heap r j) (λ _ _ → refl) (λ _ _ → refl))
                  (λ j → keeps-of (instr-free-heap j) (λ _ _ → refl) (λ _ _ → refl)) (keeps-of (instr-reg-op out-nz) (λ _ _ → refl) (λ _ _ → refl)) (lit-keeps lc) sy
      frames′ : Frames (FunP.B P) (keepsA P) (VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st))) (runS t fs)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (runS t fs)) (sym (proj₁ (proj₂ G)))
                  (frames-run t K (free-run t (CF.syn-free P (lit-free lc) sy) fs) (freeB-run (FunP.B P) t (CF.syn-freeB P (lit-freeB lc (FunP.B P)) sy) fs) (Live.frames L))

  -- ★ (D650) the chain free: its joint, the frames kept (two loads and the chain free write no slot)
  step-vfreec : ∀ {f l j c frm bl e m st fs} (L : Live (vstate frm bl (vfreec f l j ⨾ c) e m st) fs)
              → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vfreec f l j)) fs)) λ ch
                → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vfreec f l j ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vfreec f l j)) fs)
  step-vfreec {f} {l} {j} {c} {frm} {bl} {e} {m} {st} {fs} L =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J)) , lift L (proj₂ (proj₂ (proj₂ J))) frames′ fe′ (stays L tt)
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
      K : All Keeps t
      K = gq {Keeps} kp-load Output f ∷ gq {Keeps} kp-load Input1 l ∷ kp-chain j ∷ []
      frames′ : Frames (FunP.B P) (keepsA P) (VState.stack (stepS VP σ₀)) (runS t fs)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (runS t fs)) (sym se′)
                  (frames-run t K (free-run t (gq {Free} (λ _ _ _ _ → tt) Output f ∷ gq {Free} (λ _ _ _ _ → tt) Input1 l ∷ (λ _ _ → tt) ∷ []) fs)
                     (freeB-run (FunP.B P) t (gq {FreeB (FunP.B P)} (λ _ _ _ _ → tt) Output f ∷ gq {FreeB (FunP.B P)} (λ _ _ _ _ → tt) Input1 l ∷ (λ _ _ → tt) ∷ []) fs)
                     (Live.frames L))

  -- ★ `out-nz` keeps the frames, faulting or not
  frames-nz : ∀ {b a st fs} → Frames b a st fs → Frames b a st (nzF fs)
  frames-nz {b} {a} {st} {fs} F = go (LocState.halted (floc fs)) refl
    where
      flt : Frames b a st (flat-fault (record fs { fpc = suc (fpc fs) }))
      flt = frames-straight refl refl refl (other-refl _ (floc fs)) refl F
      one : LocState.halted (floc fs) ≡ false → runS (instr-reg-op out-nz ∷ []) fs ≡ flat-step-straight (instr-reg-op out-nz) fs
      one h = cong (λ x → if x then fs else flat-step-straight (instr-reg-op out-nz) fs) h
      nzv : ∀ v → LocState.halted (floc fs) ≡ false → Frames b a st (do-nz v fs)
      nzv (SV-Lit fits-int _)   h = subst (Frames b a st) (one h)
                                      (frames-run (instr-reg-op out-nz ∷ []) (keeps-of (instr-reg-op out-nz) (λ _ _ → refl) (λ _ _ → refl) ∷ [])
                                                  (free-run (instr-reg-op out-nz ∷ []) ((λ _ _ → tt) ∷ []) fs) (freeB-run b (instr-reg-op out-nz ∷ []) ((λ _ _ → tt) ∷ []) fs) F)
      nzv (SV-Lit fits-float _) h = flt
      nzv (SV-Tag _)            h = flt
      nzv (SV-Ptr _)            h = flt
      nzv (SV-Code _)           h = flt
      go : ∀ x → LocState.halted (floc fs) ≡ x → Frames b a st (nzF fs)
      go true  h = subst (λ y → Frames b a st (if y then fs else do-nz (readReg (LocState.regs (floc fs)) Output) fs)) (sym h) F
      go false h = subst (λ y → Frames b a st (if y then fs else do-nz (readReg (LocState.regs (floc fs)) Output) fs)) (sym h) (nzv (readReg (LocState.regs (floc fs)) Output) h)

  module CZ (P : FunP) = NzStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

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
    , lift L (proj₂ (proj₂ (proj₂ J))) (subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (CZ.vnzF P d s fs)) (sym sq) F₃) (step-frame P refl (CJ.vm-runs P Rn)) (stays L tt)
    where
      P = Live.P L
      Rn = Live.run L
      sq : VState.stack (stepS VP (vstate frm bl (vnz d s ⨾ c) e m st)) ≡ st
      sq = step-stack P refl (CJ.vm-runs P Rn)
      J = CJ.joint-vnz P d s c frm bl e m st fs (proj₂ (def-use P (vnz d s) Rn s (here s []))) Rn
      sy = CF.s-nz {P} d s
      SF = CF.syn-free P (lit-free lc) sy
      SB = CF.syn-freeB P (lit-freeB lc (FunP.B P)) sy
      SK : All Keeps (CE.insC P (vnz d s))
      SK = CF.synQ P kp-load (λ r c′ → kp-store r _) (λ r j → keeps-of (instr-alloc-heap r j) (λ _ _ → refl) (λ _ _ → refl))
                   (λ j → keeps-of (instr-free-heap j) (λ _ _ → refl) (λ _ _ → refl)) (keeps-of (instr-reg-op out-nz) (λ _ _ → refl) (λ _ _ → refl)) (lit-keeps lc) sy
      g = CE.get P Output s ∷ []
      F₁ = frames-run g (Data.List.Relation.Unary.All.head SK ∷ []) (free-run g (Data.List.Relation.Unary.All.head SF ∷ []) fs)
                      (freeB-run (FunP.B P) g (Data.List.Relation.Unary.All.head SB ∷ []) fs) (Live.frames L)
      F₂ = frames-nz F₁
      tl : ∀ {Q : AbstractInstr → Set} {a b : AbstractInstr} {t} → All Q (a ∷ b ∷ t) → All Q t
      tl (_ ∷ _ ∷ x) = x
      F₃ = frames-run (CE.put P d) (tl SK) (free-run (CE.put P d) (tl SF) _) (freeB-run (FunP.B P) (CE.put P d) (tl SB) _) F₂

----------------------------------------------------------------------
-- ★★ (D578) a store through a name's word keeps the other frames and slot `B`
----------------------------------------------------------------------

open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap)
open import Once.LinCore.VCode.Emit.Frames {FS} using (InF; Away)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; module P)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open MemOps {FS} using (readLoc)
open FlatMachine {FS} using (straight-at; flat-step-straight)
open ExecFinal {FS} using (exec-load-with-value)
open import Once.LinCore.VCode.Syntax fmt using (vst)
import Once.LinCore.VCode.Compile.Alloc
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ)

-- a name's word: not into a frame
ns-in : ∀ f {w} → NS w → InF f (sv-as-loc w)
ns-in f ns-lit  = tt
ns-in f ns-tag  = tt
ns-in f ns-code = tt
ns-in f ns-heap = tt

ns-away : ∀ f b n j {w} → NS w → ∀ loc → sv-as-loc w ≡ just loc → Away f b n (just (offsetLoc loc j))
ns-away f b n j ns-heap _ refl = tt

-- both: the other frames, the slot `b`
Both : ℕ → AbstractTrace → FlatState → Set
Both b t fs = OkRun t fs × OkBRun b t fs

-- the store through a register holding a name's word
store-both : ∀ b r r′ j fs {x} → NS x → readReg (LocState.regs (FlatMachine.FlatState.floc fs)) r′ ≡ x
           → Both b (instr-store r (p-at r′ j) ∷ []) fs
store-both b r r′ j fs {x} ns q =
  (subst (λ w → InF _ (sv-as-loc w)) (sym q) (ns-in _ ns) , tt)
  , ((λ loc e → ns-away _ b 1 j ns loc (trans (cong sv-as-loc (sym q)) e)) , tt)

module StoreOk (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Rel ldConst using (cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC)
  open MemOps {FS} using ()

  Ts : ℕ → ℕ → AbstractReg → AbstractTrace
  Ts s j r = if col s <ᵇ k then instr-store (Gp (col s)) (p-at r j) ∷ []
             else load-from-slot (slot k B (col s)) ∷ instr-store Output (p-at r j) ∷ []

  -- from a state whose register `r` (not `Output`) holds the pointer
  ts-both : ∀ x y j s r fsB → NS x → FitsC (col s) fsB → ¬ r ≡ Output
          → readReg (LocState.regs (FlatMachine.FlatState.floc fsB)) r ≡ x → rdC fsB (col s) ≡ just y → Both B (Ts s j r) fsB
  ts-both x y j s r fsB ns Fs nO Hx rs = go (col s <ᵇ k) refl
    where
      sB  = FlatMachine.FlatState.floc fsB
      rgB = LocState.regs sB
      al  = FlatMachine.FlatState.falloc fsB
      cs  = col s
      js  = slot k B cs
      T = instr-store Output (p-at r j) ∷ []
      rd : ∀ b → (cs <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rgB cs then just (Registers.gp rgB cs) else nothing)
                                    else readLoc sB (AtStack (cur al) js)) ≡ just y
      rd b es = subst (λ b′ → (if b′ then (if Registers.gp-ok rgB cs then just (Registers.gp rgB cs) else nothing)
                                 else readLoc sB (AtStack (cur al) js)) ≡ just y) es rs
      fsC = record fsB { floc = record sB { regs = writeReg rgB Output y } ; fpc = suc (FlatMachine.FlatState.fpc fsB) }
      go : ∀ b → (cs <ᵇ k) ≡ b → Both B (if b then instr-store (Gp cs) (p-at r j) ∷ [] else load-from-slot js ∷ T) fsB
      go true es = store-both B (Gp cs) r j fsB ns Hx
      go false es =
        let tl = subst (λ G → Both B T (straight-at G (load-from-slot js) fsB)) (sym (proj₂ Fs es))
                   (subst (λ mv → Both B T (record fsB { floc = exec-load-with-value Output mv sB ; fpc = suc (FlatMachine.FlatState.fpc fsB) }))
                          (sym (rd false es))
                          (store-both B Output r j fsC ns (trans (writeReg-preserves rgB Output r y nO) Hx)))
        in (tt , proj₁ tl) , (tt , proj₂ tl)

  -- ★ `vst p j s`'s code: the other frames and slot `B` kept
  vst-both : ∀ p j s x y fs → NS x → FitsC (col p) fs → FitsC (col s) fs
           → rdC fs (col p) ≡ just x → rdC fs (col s) ≡ just y → Both B (insC (vst p j s)) fs
  vst-both p j s x y fs ns Fp Fs rp rs = go (col p <ᵇ k) refl
    where
      s₀ = FlatMachine.FlatState.floc fs
      rg = LocState.regs s₀
      al = FlatMachine.FlatState.falloc fs
      cp = col p
      jp = slot k B cp
      bse : Bool → AbstractTrace × AbstractReg
      bse b = if b then ([] , Gp cp) else (restore-input jp ∷ [] , Input1)
      rd : ∀ b → (cp <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                    else readLoc s₀ (AtStack (cur al) jp)) ≡ just x
      rd b ep = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jp)) ≡ just x) ep rp
      fsB = record fs { floc = record s₀ { regs = writeReg rg Input1 x } ; fpc = suc (FlatMachine.FlatState.fpc fs) }
      go : ∀ b → (cp <ᵇ k) ≡ b → Both B (proj₁ (bse b) ++ Ts s j (proj₂ (bse b))) fs
      go true ep =
        let ov = okval (Registers.gp-ok rg cp) (Registers.gp rg cp) x (rd true ep)
        in ts-both x y j s (Gp cp) fs ns Fs (λ ()) (proj₂ ov) rs
      go false ep =
        let tl = subst (λ G → Both B (Ts s j Input1) (straight-at G (restore-input jp) fs)) (sym (proj₂ Fp ep))
                   (subst (λ mv → Both B (Ts s j Input1) (record fs { floc = exec-load-with-value Input1 mv s₀ ; fpc = suc (FlatMachine.FlatState.fpc fs) }))
                          (sym (rd false ep))
                          (ts-both x y j s Input1 fsB ns Fs (λ ()) refl rs))
        in (tt , proj₁ tl) , (tt , proj₂ tl)

-- ★ `vst p j s` in the relation
module AssembleSt (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; susp)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; Frames; keepsA; RetOK)
  open RunFrames ldConst fr VP k ro image using (frames-run)
  module CT (P : FunP) = StoreOk ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CW (P : FunP) = Once.LinCore.VCode.Compile.Alloc.Walk fmt (FunP.LI P) (FunP.Pm P)

  step-vst : LitC → ∀ {p j s c frm bl e m st fs} (L : Live (vstate frm bl (vst p j s ⨾ c) e m st) fs)
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vst p j s)) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vst p j s ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vst p j s)) fs)
  step-vst lc {p} {j} {s} {c} {frm} {bl} {e} {m} {st} {fs} L =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (step-frame P refl (CJ.vm-runs P Rn)) (stays L tt)
    where
      P = Live.P L
      Rn = Live.run L
      i = vst p j s
      t = CE.insC P i
      xp = def-use P i Rn p (CJ.first-mem P p s)
      ys = def-use P i Rn s (CJ.second-mem P p s)
      J = CJ.joint-vst P p j s c frm bl e m st fs (proj₂ xp) (proj₂ ys) Rn
      lv : ∀ n → memN n (useI i) ≡ true → memN n (proj₁ (CW.walk P (i ⨾ c))) ≡ true
      lv n mn = mem-unionˡ n (useI i) (Once.LinCore.VCode.Compile.Alloc.minusN fmt (proj₁ (CW.walk P c)) (defI i)) mn
      rp = CJ.Run.names {P} Rn p (lv p (CJ.first-mem P p s)) (proj₁ xp) (proj₂ xp)
      rs = CJ.Run.names {P} Rn s (lv s (CJ.second-mem P p s)) (proj₁ ys) (proj₂ ys)
      BT = CT.vst-both P p j s (proj₁ xp) (proj₁ ys) fs (CJ.Run.ns {P} Rn p (proj₁ xp) (proj₂ xp))
                        (CJ.fits P fs (CJ.Run.slots {P} Rn) p) (CJ.fits P fs (CJ.Run.slots {P} Rn) s) rp rs
      K : All Keeps t
      K = CF.base-r P kp-load (λ r c′ → kp-store r _) (λ r j′ → keeps-of (instr-alloc-heap r j′) (λ _ _ → refl) (λ _ _ → refl))
                   (λ j′ → keeps-of (instr-free-heap j′) (λ _ _ → refl) (λ _ _ → refl)) (keeps-of (instr-reg-op out-nz) (λ _ _ → refl) (λ _ _ → refl))
                   (lit-keeps lc) p _ (λ r → ks r (CE.inReg P s))
        where
          ks : ∀ r b → All Keeps (if b then instr-store (CE.gp P s) (p-at r j) ∷ [] else load-from-slot (CE.sl P s) ∷ instr-store Output (p-at r j) ∷ [])
          ks r true  = kp-store _ _ ∷ []
          ks r false = kp-load _ _ ∷ kp-store _ _ ∷ []
      sq : VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st)) ≡ st
      sq = step-stack P refl (CJ.vm-runs P Rn)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (runS t fs)) (sym sq) (frames-run t K (proj₁ BT) (proj₂ BT) (Live.frames L))

----------------------------------------------------------------------
-- ★★ (D579) a sigop's code keeps the other frames and slot `B`: the arguments
-- into the buffer below `B`, the answer (in memory) at the buffer's slot `a`
-- with `a + tsize ≤ B` (the layout's `bufI`), a register answer writes none
----------------------------------------------------------------------

import Once.Spec.Type
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect)
open AbstractExec {FS} using (tsize)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Keeps)
open import Once.LinCore.VCode.Emit.ParamsIn fmt {FS} using (module ToBufFrames)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (module FromBufFrames)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.List using (length)

-- the flat steps through a trace, halted or not (what `OkRun` reads)
goS : AbstractTrace → FlatState → FlatState
goS []      fs = fs
goS (i ∷ t) fs = goS t (flat-step-straight i fs)

both-++ : ∀ b t u fs → Both b t fs → Both b u (goS t fs) → Both b (t ++ u) fs
both-++ b []      u fs _ U = U
both-++ b (i ∷ t) u fs ((o , os) , (ob , obs)) U = let r = both-++ b t u _ (os , obs) U in (o , proj₁ r) , (ob , proj₂ r)

both-all : ∀ b t fs → All Free t → All (FreeB b) t → Both b t fs
both-all b t fs F FB = free-run t F fs , freeB-run b t FB fs

goS-keeps : ∀ t → All Keeps t → ∀ fs → (AllocState.frame-slots (FlatMachine.FlatState.falloc (goS t fs)) ≡ AllocState.frame-slots (FlatMachine.FlatState.falloc fs))
                                     × (AllocState.current-frame (FlatMachine.FlatState.falloc (goS t fs)) ≡ AllocState.current-frame (FlatMachine.FlatState.falloc fs))
goS-keeps []      []       fs = refl , refl
goS-keeps (i ∷ t) (K ∷ Ks) fs = let r = goS-keeps t Ks (flat-step-straight i fs) in trans (proj₁ r) (Keeps.k-slots K fs) , trans (proj₂ r) (Keeps.k-cur K fs)

module VopOk (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; Kind; k-reg; k-mem; k-none; kind)
  open InFun owner B fb col us using (insC; toBuf; fromBuf; argC; ansC; outC; get; put; inReg; gp; sl)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB)
  open FromBufFrames ldConst k ro B owner fb col us using (fromBuf-free; fromBuf-freeB)

  private
    ne-B : ∀ c → ¬ slot k B c ≡ B
    ne-B c e = slot-past k B c (Data.Nat.Properties.n<1+n B) (sym e)

  get-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ r n → Q (get r n)
  get-all {Q} ql r n = go (inReg n)
    where
      go : ∀ b → Q (if b then instr-load (s-reg (gp n)) r else instr-load (s-word (p-slot (sl n))) r)
      go true  = ql _ _
      go false = ql _ _

  put-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ c → Q (store-at-slot (slot k B c))) → ∀ n → All Q (put n)
  put-all {Q} ql qs n = go (inReg n)
    where
      go : ∀ b → All Q (if b then instr-load (s-reg Output) (gp n) ∷ [] else store-at-slot (sl n) ∷ [])
      go true  = ql _ _ ∷ []
      go false = qs _ ∷ []

  argC-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ kA as → All Q (argC kA as)
  argC-all {Q} ql k-reg  (a ∷ _) = get-all {Q} ql Input1 a ∷ []
  argC-all ql k-reg  []      = ql _ _ ∷ ql _ _ ∷ []
  argC-all ql k-mem  as      = ql _ _ ∷ ql _ _ ∷ []
  argC-all ql k-none as      = ql _ _ ∷ ql _ _ ∷ []

  -- the register answer's code (`put`): its slot is a name's
  outR-both : ∀ a rs fs → Both B (outC k-reg a rs) fs
  outR-both a []      fs = tt , tt
  outR-both a (r ∷ _) fs = both-all B (put r) fs (put-all {Free} (λ _ _ _ _ → tt) (λ _ _ _ → tt) r) (put-all {FreeB B} (λ _ _ _ _ → tt) (λ c _ _ → ne-B c) r)

  -- ★ the sigop's code, over its answer's base
  core : ∀ {A₀ Bt : Once.Spec.Type.Ty 0} (si : SigOpInfo A₀ Bt) (kA : Kind) (cb : Once.Spec.Type.Base Once.Spec.Type.∅ₖ Bt) as rs fs
       → All Keeps (toBuf 0 as ++ argC kA as ++ ansC (kind cb) (length as) ++ instr-sigop si ∷ outC (kind cb) (length as) rs)
       → length as + length rs ≤ B → (in-memory? Bt ≡ true → tsize Bt ≤ length rs)
       → (length as <ᵇ AllocState.frame-slots (FlatMachine.FlatState.falloc fs)) ≡ true
       → Both B (toBuf 0 as ++ argC kA as ++ ansC (kind cb) (length as) ++ instr-sigop si ∷ outC (kind cb) (length as) rs) fs
  core {A₀} {Bt} si kA cb as rs fs K lb ts gt =
    both-++ B (toBuf 0 as) _ fs (both-all B _ fs (toBuf-free 0 as) (toBuf-freeB 0 as (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) (length rs)) lb)))
      (both-++ B (argC kA as) _ fs₁ (both-all B _ fs₁ (argC-all {Free} (λ _ _ _ _ → tt) kA as) (argC-all {FreeB B} (λ _ _ _ _ → tt) kA as)) (go cb))
    where
      a = length as
      fs₁ = goS (toBuf 0 as) fs
      fs₂ = goS (argC kA as) fs₁
      Kt = ++⁻ˡ (toBuf 0 as) K
      Ka = ++⁻ˡ (argC kA as) (++⁻ʳ (toBuf 0 as) K)
      gt₂ : (a <ᵇ AllocState.frame-slots (FlatMachine.FlatState.falloc fs₂)) ≡ true
      gt₂ = trans (cong (a <ᵇ_) (trans (proj₁ (goS-keeps (argC kA as) Ka fs₁)) (proj₁ (goS-keeps (toBuf 0 as) Kt fs)))) gt
      cur₂ = AllocState.current-frame (FlatMachine.FlatState.falloc fs₂)
      -- the answer in memory: at the buffer's slot `a`, below `B`
      mem-both : (in-memory? Bt ≡ true) → Both B (lea-slot a ∷ instr-sigop si ∷ fromBuf a rs) fs₂
      mem-both im =
        let tl = subst (λ G → Both B (instr-sigop si ∷ fromBuf a rs) (straight-at G (lea-slot a) fs₂)) (sym gt₂)
                   (((λ _ → refl) , free-run (fromBuf a rs) (fromBuf-free a rs) _)
                   , ((λ _ loc e → away loc e) , freeB-run B (fromBuf a rs) (fromBuf-freeB a rs) _))
        in (tt , proj₁ tl) , (tt , proj₂ tl)
        where
          away : ∀ loc → just (AtStack cur₂ a) ≡ just loc → Away cur₂ B (tsize Bt) (just loc)
          away _ refl _ = inj₁ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ a (ts im)) lb)
      -- no answer in memory: the sigop writes none
      reg-both : ∀ kB → in-memory? Bt ≡ false → (∀ fs′ → Both B (outC kB a rs) fs′) → Both B (instr-sigop si ∷ outC kB a rs) fs₂
      reg-both kB nm O = ((λ im → ⊥-elim (f≢t (trans (sym nm) im))) , proj₁ (O _)) , ((λ im → ⊥-elim (f≢t (trans (sym nm) im))) , proj₂ (O _))
        where
          f≢t : ¬ false ≡ true
          f≢t ()
      go : ∀ (cb′ : Once.Spec.Type.Base Once.Spec.Type.∅ₖ Bt) → Both B (ansC (kind cb′) a ++ instr-sigop si ∷ outC (kind cb′) a rs) fs₂
      go (Once.Spec.Type.b-var {i = ()} _)
      go Once.Spec.Type.b-Unit    = reg-both k-none refl (λ _ → tt , tt)
      go Once.Spec.Type.b-Void    = reg-both k-none refl (λ _ → tt , tt)
      go Once.Spec.Type.b-Int     = reg-both k-reg refl (outR-both a rs)
      go Once.Spec.Type.b-Float   = reg-both k-reg refl (outR-both a rs)
      go (Once.Spec.Type.b-* _ _) = mem-both refl
      go (Once.Spec.Type.b-+ _ _) = mem-both refl

-- ★ `vop s as rs` in the relation
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module JointVop; module VopStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (vop)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module JointRSig; module RSigStep; module RegAns; kp-rsig)
open import Once.LinCore.VCode.Emit.FusedLoad fmt {FS} using (module JointFuse)
open import Once.LinCore.VCode.Emit.Load fmt {FS} using (module LoadStep)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (module RegExOf; Inst; module Inst)

module AssembleOp (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; susp)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; Frames; keepsA; RetOK)
  open RunFrames ldConst fr VP k ro image using (frames-run)
  module CV (P : FunP) = JointVop ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CVS (P : FunP) = VopStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module COp (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CVo (P : FunP) = VopOk ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- an answer in memory: its words, the results
  ts-of : ∀ P {Bt} (cb : Once.Spec.Type.Base Once.Spec.Type.∅ₖ Bt) a rs → CVS.AnsOK P Bt (kind cb) a rs → in-memory? Bt ≡ true → tsize Bt ≤ length rs
  ts-of P (Once.Spec.Type.b-var {i = ()} _)
  ts-of P Once.Spec.Type.b-Unit    a rs ok ()
  ts-of P Once.Spec.Type.b-Void    a rs ok ()
  ts-of P Once.Spec.Type.b-Int     a rs ok ()
  ts-of P Once.Spec.Type.b-Float   a rs ok ()
  ts-of P (Once.Spec.Type.b-* _ _) a rs ok _ = Data.Nat.Properties.≤-reflexive (sym (proj₁ ok))
  ts-of P (Once.Spec.Type.b-+ _ _) a rs ok _ = Data.Nat.Properties.≤-reflexive (sym (proj₁ ok))

  -- ★ the vop: its joint (hypotheses: the checker's shape, the answer's existence, the buffer's size), the frames kept
  step-vop : ∀ {s as rs c frm bl e m st fs} (L : Live (vstate frm bl (vop s as rs ⨾ c) e m st) fs)
           → CE.insC (Live.P L) (vop s as rs) ≡ CE.vopBuf (Live.P L) s as rs
           → length as + length rs ≤ FunP.B (Live.P L)
           → CVS.ArgOK (Live.P L) (Sig.sA s) (kind (SigOpInfo.baseA (Sig.info s))) as
           → CVS.AnsOK (Live.P L) (Sig.sB s) (kind (SigOpInfo.conB (Sig.info s))) (length as) rs
           → (∀ {ws} → gets e as ≡ just ws → CVS.AnsEx (Live.P L) s ws m)
           → CFu.seqI (Live.P L) (vop s as rs) c ≡ true
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vop s as rs)) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vop s as rs ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vop s as rs)) fs)
  step-vop {s} {as} {rs} {c} {frm} {bl} {e} {m} {st} {fs} L bv vb aok nok ex sqi =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (step-frame P refl (CJ.vm-runs P Rn)) (stays L tt)
    where
      P = Live.P L
      Rn = Live.run L
      i = vop s as rs
      t = CE.insC P i
      G = gets-total e as (λ n mn → def-use P i Rn n mn)
      ws = proj₁ G
      ln : length as ≡ length ws
      ln = COp.gets-len P e as (proj₂ G)
      la : length as ≤ FunP.B P
      la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) (length rs)) vb
      J = CV.joint-vop P s as rs c frm bl e m st fs bv (proj₂ G) Rn sqi
            (subst (_≤ suc (FunP.B P)) ln (Data.Nat.Properties.m≤n⇒m≤1+n la)) aok
            (subst (λ a → CVS.AnsOK P (Sig.sB s) (kind (SigOpInfo.conB (Sig.info s))) a rs) ln nok) (ex (proj₂ G))
            (FunP.crossS P (proj₂ (Live.place L)))
      K : All Keeps t
      K = CV.vop-all P (CV.LK P) s as rs bv
      gt : (length as <ᵇ AllocState.frame-slots (FlatMachine.FlatState.falloc fs)) ≡ true
      gt = subst (λ z → (length as <ᵇ z) ≡ true) (sym (CJ.Run.slots {P} Rn)) (FunP.bufit P (length as) (Data.Nat.s≤s la))
      eqT : t ≡ CE.vopBuf P s as rs
      eqT = bv
      KB : All Keeps (CE.vopBuf P s as rs)
      KB = subst (All Keeps) eqT K
      BT = CVo.core P (Sig.info s) (Once.LinCore.VCode.Compile.Emit.Emit.kind fmt ldConst k ro (SigOpInfo.baseA (Sig.info s))) (SigOpInfo.conB (Sig.info s)) as rs fs KB vb (ts-of P (SigOpInfo.conB (Sig.info s)) (length as) rs nok) gt
      sq : VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st)) ≡ st
      sq = step-stack P refl (CJ.vm-runs P Rn)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (runS t fs)) (sym sq)
                  (subst (λ t′ → Frames (FunP.B P) (keepsA P) st (runS t′ fs)) (sym eqT) (frames-run _ KB (proj₁ BT) (proj₂ BT) (Live.frames L)))

  -- ★ (D650) the register SigOp: its joint, the frames kept (loads, the `r-sigop`, a store to the result's slot)
  module CR (P : FunP) = JointRSig ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P)
  module CRS (P : FunP) = RSigStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CRX (P : FunP) = RegExOf ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- ★ (D655) the register SigOp's residue `RegEx` at a running VCode memory with the run's allocator, from what
  -- is left (`RegIn`: the words decode, the body inline) and the layout (the buffer in the frame, the operands
  -- in the buffer)
  -- (plan 0.159) … over the machine's own fact (`fs-rsig`) and the rest of the emission's test
  regXby : ∀ {σ fs} (L : Live σ fs) s as ws (e′ : Env) (m′ : Mem) → FrameSemantics.fs-rsig FS (Sig.info s) ≡ true
         → (CRS.E.pureE (Live.P L) (effect (Sig.info s)) ∧ CRS.E.wordsB (Live.P L) (SigOpInfo.baseA (Sig.info s))
            ∧ CRS.E.regK (Live.P L) (CRS.E.kind (Live.P L) (SigOpInfo.conB (Sig.info s)))) ≡ true
         → gets e′ as ≡ just ws
         → CRX.RegIn (Live.P L) s ws → LocState.halted (Mem.loc m′) ≡ false → Mem.alloc m′ ≡ Mem.alloc (VState.vmem σ)
         → length as ≤ FunP.B (Live.P L) → RegAns.RegEx ldConst s ws m′
  regXby {σ} {fs} L s as ws e′ m′ rs r₁ g ri hm am la = CRX.regEx-by P s ws m′ rs r₁ ri hm bf le
    where
      P = Live.P L
      Rn = Live.run L
      bf : ∀ j′ → j′ < suc (FunP.B P) → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m′)) ≡ true
      bf j′ lt = subst (λ q → (j′ <ᵇ AllocState.frame-slots q) ≡ true) (sym (trans am (Rel.MemRel.al-eq (CJ.Run.rel {P} Rn))))
                   (subst (λ z → (j′ <ᵇ z) ≡ true) (sym (CJ.Run.slots {P} Rn)) (FunP.bufit P j′ lt))
      le : length ws ≤ suc (FunP.B P)
      le = subst (_≤ suc (FunP.B P)) (COp.gets-len P e′ as g) (Data.Nat.Properties.m≤n⇒m≤1+n la)

  regX : ∀ (I : Inst ro) {σ fs} (L : Live σ fs) s as ws (e′ : Env) (m′ : Mem) → CRS.E.regSig (Live.P L) s ≡ true → gets e′ as ≡ just ws
       → CRX.RegIn (Live.P L) s ws → LocState.halted (Mem.loc m′) ≡ false → Mem.alloc m′ ≡ Mem.alloc (VState.vmem σ)
       → length as ≤ FunP.B (Live.P L) → RegAns.RegEx ldConst s ws m′
  regX I L s as ws e′ m′ rg = regXby L s as ws e′ m′ (Inst.inl I (Sig.info s) (∧-l (CRS.E.inlOp (Live.P L) (Sig.info s)) rg)) (∧-r (CRS.E.inlOp (Live.P L) (Sig.info s)) rg)

  private
    ne-B : ∀ b c → ¬ slot k b c ≡ b
    ne-B b c e = slot-past k b c (Data.Nat.Properties.n<1+n b) (sym e)

  step-vopR : ∀ {s as r c₀ ars c frm bl e m st fs} (L : Live (vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st) fs)
            → CRS.E.regSig (Live.P L) s ≡ true → CE.opRegs (Live.P L) (CE.noMem (Live.P L)) (CE.spillRegs (Live.P L)) as ≡ just (c₀ , ars)
            → (∀ {ws} → gets e as ≡ just ws → RegAns.RegEx ldConst s ws m)
            → CFu.seqI (Live.P L) (vop s as (r ∷ [])) c ≡ true
            → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vop s as (r ∷ []))) fs)) λ ch
              → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vop s as (r ∷ []))) fs)
  step-vopR {s} {as} {r} {c₀} {ars} {c} {frm} {bl} {e} {m} {st} {fs} L rg oe ex sqi =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (step-frame P refl (CJ.vm-runs P Rn)) (stays L tt)
    where
      P  = Live.P L
      Rn = Live.run L
      i  = vop s as (r ∷ [])
      t  = CE.insC P i
      G  = gets-total e as (λ n mn → def-use P i Rn n mn)
      J  = CR.joint-vopR P s as r c₀ ars c frm bl e m st fs rg oe (proj₂ G) (ex (proj₂ G)) Rn sqi
      K : All Keeps t
      K = CRS.vopR-all P kp-load kp-rsig s as r c₀ ars (kp-store Output _) rg oe
      Fr : All Free t
      Fr = CRS.vopR-all P {Free} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) s as r c₀ ars (λ _ _ → tt) rg oe
      FB : All (FreeB (FunP.B P)) t
      FB = CRS.vopR-all P {FreeB (FunP.B P)} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) s as r c₀ ars (λ _ _ → ne-B (FunP.B P) (FunP.col P r)) rg oe
      sq : VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st)) ≡ st
      sq = step-stack P refl (CJ.vm-runs P Rn)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (runS t fs)) (sym sq)
                  (frames-run t K (free-run t Fr fs) (freeB-run (FunP.B P) t FB fs) (Live.frames L))

  -- ★ (D652) the fused load and register SigOp: the two VCode steps, one flat stretch (the SigOp's code, `h`
  -- read from memory), the frames kept
  module CFz (P : FunP) = JointFuse ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P)

  module CL (P : FunP) = LoadStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  step-fused : ∀ (I : Inst ro) {h p j s as r c′ c₀ ars frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
             → CE.fuse? (Live.P L) h p s as ≡ true
             → CE.opRegs (Live.P L) (CE.atH (Live.P L) h (ro-at (CE.gp (Live.P L) p) j)) (CE.spillRegs (Live.P L)) as ≡ just (c₀ , ars)
             → memN h (proj₁ (Once.LinCore.VCode.Compile.Alloc.Walk.walk fmt (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) c′)) ≡ false
             → CFz.FzEx (Live.P L) e m h p j (vop s as (r ∷ []) ⨾ c′)
             → length as ≤ FunP.B (Live.P L)
             → Σ (StoredValue FS) λ x → Σ (StoredValue FS) λ w → Σ (List (StoredValue FS)) λ ws
               → RegAns.RegEx ldConst s ws (CL.vldM (Live.P L) x j m)
               × stepS VP (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st)
                 ≡ vstate frm bl (vop s as (r ∷ []) ⨾ c′) (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) (CL.vldM (Live.P L) x j m) st
               × stepS VP (vstate frm bl (vop s as (r ∷ []) ⨾ c′) (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) (CL.vldM (Live.P L) x j m) st)
                 ≡ vstate frm bl c′ (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) r (RegAns.rAns ldConst s ws))
                                    (proj₂ (Step.opRun {FS} {ℕ} Data.Nat._≟_ ldConst s ws 1 (CL.vldM (Live.P L) x j m))) st
               × Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → chain-ctrls ch ≡ 0
                 × Rel (vstate frm bl c′ (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) r (RegAns.rAns ldConst s ws))
                               (proj₂ (Step.opRun {FS} {ℕ} Data.Nat._≟_ ldConst s ws 1 (CL.vldM (Live.P L) x j m))) st) fs′
  step-fused I {h} {p} {j} {s} {as} {r} {c′} {c₀} {ars} {frm} {bl} {e} {m} {st} {fs} L fq oe dead Z la =
    x , w , ws , X , proj₁ C , proj₁ (proj₂ C) , proj₁ (proj₂ (proj₂ C)) , runS t fs , proj₁ (proj₂ (proj₂ (proj₂ C)))
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ C))))
    , lift L (inj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C)))))) frames′ refl ((proj₁ (Live.place L) , pos2) , refl)
    where
      P  = Live.P L
      Rn = Live.run L
      i₀ = vld h p j
      ep = def-use P i₀ Rn p (cong (Data.Bool._∨ false) (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt p))
      x  = proj₁ ep
      Zx = Z (proj₂ ep)
      w  = proj₁ Zx
      e₁ = Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w
      -- the SigOp's operands defined at the loaded state: `h` just set, the rest before (the code's definedness)
      dfA : ∀ n → memN n as ≡ true → Σ (StoredValue FS) λ w′ → e₁ n ≡ just w′
      dfA n mn = CFz.def-set P e h w (CJ.Run.D {P} Rn) (CJ.Run.dfn {P} Rn) n
                   (subN-mem n as (unionN (h ∷ []) (CJ.Run.D {P} Rn))
                     (∧-l _ (∧-r (Once.LinCore.VCode.Compile.Check.subN fmt (p ∷ []) (CJ.Run.D {P} Rn)) (CJ.Run.defd {P} Rn))) mn)
      G  = gets-total e₁ as dfA
      ws = proj₁ G
      -- (D655) the SigOp's residue at the loaded state, of the VCode run
      VK = CFz.vld-ok P Rn p j (proj₂ ep) (proj₁ (proj₂ Zx))
      X  = regX I L s as ws e₁ (CL.vldM P x j m) (∧-l _ fq) (proj₂ G) (proj₂ (proj₂ Zx) (proj₂ G)) (proj₁ VK) (proj₂ VK) la
      t  = c₀ ++ CRS.tailR P s ars r
      C  = CFz.fused-core P h p j s as r c′ c₀ ars frm bl e m st fs Rn fq oe dead (proj₂ ep) (proj₁ (proj₂ Zx)) (Inst.memop I) (proj₂ G) X
      mf = CE.atH P h (ro-at (CE.gp P p) j)
      K : All Keeps t
      K = CRS.vopR-allM P kp-load kp-rsig mf s as r c₀ ars (kp-store Output _) oe
      Fr : All Free t
      Fr = CRS.vopR-allM P {Free} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) mf s as r c₀ ars (λ _ _ → tt) oe
      FB : All (FreeB (FunP.B P)) t
      FB = CRS.vopR-allM P {FreeB (FunP.B P)} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) mf s as r c₀ ars (λ _ _ → ne-B (FunP.B P) (FunP.col P r)) oe
      frames′ = frames-run t K (free-run t Fr fs) (freeB-run (FunP.B P) t FB fs) (Live.frames L)
      pos2 = Once.LinCore.VCode.Emit.Placed.pos-tail fmt {F = FunP.fn P} (Once.LinCore.VCode.Emit.Placed.pos-tail fmt {F = FunP.fn P} (proj₂ (Live.place L)))

----------------------------------------------------------------------
-- ★★ (D580) the control steps in the relation: jmp
----------------------------------------------------------------------

open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JointJmp; module Differ)
open import Once.LinCore.VCode.Emit.Branch fmt {FS} using (module JointBrt)
open import Once.LinCore.VCode.Syntax fmt using (VBlock; module VBlock; jmp)

module AssembleJmp (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; blockAt)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; Frames; keepsA; frames-straight; RetOK)
  open RunFrames ldConst fr VP k ro image using (frames-run)
  module CJm (P : FunP) = JointJmp ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module COp (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CVj (P : FunP) = JointVop ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CTB (P : FunP) = ToBufFrames ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CFB (P : FunP) = FromBufFrames ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CDf (P : FunP) = Differ ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CB (P : FunP) = JointBrt ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)

  -- the frames: what a branch, or a jump's moves, keeps
  frames-kept : ∀ P st → CB.Kept P (Frames (FunP.B P) (keepsA P) st)
  frames-kept P st = record
    { k-run = λ t fs₀ K F FB fr₀ → frames-run t K (free-run t F fs₀) (freeB-run (FunP.B P) t FB fs₀) fr₀
    ; k-pc  = λ fs₀ n fr₀ → frames-straight refl refl refl (other-refl _ (FlatMachine.FlatState.floc fs₀)) refl fr₀
    ; k-flt = λ fs₀ fr₀ → frames-straight refl refl refl (other-refl _ (FlatMachine.FlatState.floc fs₀)) refl fr₀ }

  -- ★ the jump: its joint (hypotheses: the target block, its arity, the buffer's size), the frames kept
  step-jmp : ∀ {l as frm bl e m st fs b} (L : Live (vstate frm bl (jmp l as) e m st) fs)
           → blockAt bl l ≡ just b → Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro (FunP.B (Live.P L)) (FunP.owner (Live.P L)) (FunP.fb (Live.P L)) (FunP.col (Live.P L)) (FunP.us (Live.P L)) (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (FunP.ps (Live.P L)) (FunP.nb (Live.P L)) image l b
           → length as ≡ length (VBlock.params b) → length as ≤ FunP.B (Live.P L) → 0 < FunP.B (Live.P L)
           → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP (vstate frm bl (jmp l as) e m st)) fs′ × 1 ≤ chain-ctrls ch
  step-jmp {l} {as} {frm} {bl} {e} {m} {st} {fs} {b} L bq BA lp lb bp =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₁ (proj₂ (proj₂ (proj₂ J)))) (subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (proj₁ (proj₂ J))) (sym sq) F₃) fq (stays L tt)
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ J))))
    where
      P = Live.P L
      Rn = Live.run L
      σ = vstate frm bl (jmp l as) e m st
      G = gets-total e as (λ n mn → CJ.Run.dfn {P} Rn n (subN-mem n as (CJ.Run.D {P} Rn) (∧-l _ (CJ.Run.defd {P} Rn)) mn))
      J = CJm.joint-jmp P l as frm bl e m st fs bq (proj₂ G) BA Rn lp (Data.Nat.Properties.m≤n⇒m≤1+n lb)
      s-eq : stepS VP σ ≡ vstate frm bl (VBlock.body b) (Step.sets {FS} {ℕ} Data.Nat._≟_ ldConst e (VBlock.params b) (proj₁ G)) m st
      s-eq = trans (CJ.step-eq P {σ} refl (CJ.vm-runs P Rn)) (CJm.jump-eq P σ l as bq (proj₂ G))
      sq : VState.stack (stepS VP σ) ≡ st
      sq = cong VState.stack s-eq
      fq : VState.frame (stepS VP σ) ≡ frm
      fq = cong VState.frame s-eq
      -- (D580) the frames, through the moves (`CB.moves-kept`), then the pc's move
      F₃ : Frames (FunP.B P) (keepsA P) st (proj₁ (proj₂ J))
      F₃ = subst (Frames (FunP.B P) (keepsA P) st) (sym (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J))))))
                 (CB.Kept.k-pc {P} (frames-kept P st) _ _ (CB.moves-kept P (frames-kept P st) bp l as fs lb (Live.frames L)))

-- ★ brt in the relation
open import Once.LinCore.VCode.Syntax fmt using (brt; leave)

module AssembleBrt (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets; use)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; jumpS; faultS; blockAt)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; Frames; keepsA; frames-straight; RetOK)
  open RunFrames ldConst fr VP k ro image using (frames-run)
  module CB (P : FunP) = JointBrt ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)

  open AssembleJmp ldConst fr VP k ro image using (frames-kept)

  -- the frame and the stack kept
  SF : VState → VState → Set
  SF σ σ′ = VState.frame σ′ ≡ VState.frame σ × VState.stack σ′ ≡ VState.stack σ

  maybe-SF : ∀ {σ} {A : Set} (f : A → VState) d mx → (∀ a → SF σ (f a)) → SF σ d → SF σ (maybe′ f d mx)
  maybe-SF f d (just a) fa sd = fa a
  maybe-SF f d nothing  fa sd = sd

  jump-SF : ∀ σ l as → SF σ (jumpS σ l as)
  jump-SF σ l as = maybe-SF {σ} _ (faultS σ) (blockAt (VState.blocks σ) l) (λ b → maybe-SF {σ} _ (faultS σ) (gets (VState.env σ) as) (λ ws → refl , refl) (refl , refl)) (refl , refl)

  -- ★ the branch: its joint (hypotheses: its own label found, the arms' targets, a buffer), the frames kept
  step-brt : ∀ {t l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs)
           → (∀ p → FlatMachine.fetch {FS} image p ≡ just (instr-ctrl (c-label (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L)))))
              → FlatMachine.find-label {FS} image (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) ≡ just p)
           → CB.Arm (Live.P L) bl e l₀ a₀ → CB.Arm (Live.P L) bl e l₁ a₁ → 0 < FunP.B (Live.P L)
           → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)) fs′ × 1 ≤ chain-ctrls ch
  step-brt {t} {l₀} {a₀} {l₁} {a₁} {frm} {bl} {e} {m} {st} {fs} L fl A₀ A₁ bp =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₁ (proj₂ (proj₂ (proj₂ J)))) (subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (proj₁ (proj₂ J))) (sym (proj₂ sf)) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J))))))
           (proj₁ sf) (stays L tt)
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ J))))
    where
      P = Live.P L
      Rn = Live.run L
      σ = vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st
      J = CB.joint-brt P t l₀ a₀ l₁ a₁ frm bl e m st fs Rn fl A₀ A₁ (frames-kept P st) (Live.frames L) bp
      K : Bool → VState
      K z = if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁
      kz : ∀ z → SF σ (K z)
      kz true  = jump-SF σ l₀ a₀
      kz false = jump-SF σ l₁ a₁
      sf₀ : SF σ (use e t m (λ x → maybe′ K (faultS σ) (FlatMachine.tag-test {FS} (just x))) (λ m′ → record σ { vmem = m′ }))
      sf₀ = maybe-SF {σ} _ _ (e t) (λ x → maybe-SF {σ} K (faultS σ) (FlatMachine.tag-test {FS} (just x)) kz (refl , refl)) (refl , refl)
      sf : SF σ (stepS VP σ)
      sf = subst (SF σ) (sym (CJ.step-eq P {σ} refl (CJ.vm-runs P Rn))) sf₀

  -- ★ leave: both halt, having left
  step-leave : ∀ {frm bl e m st fs} (L : Live (vstate frm bl leave e m st) fs)
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → Rel (stepS VP (vstate frm bl leave e m st)) fs′ × 1 ≤ chain-ctrls ch
  step-leave {frm} {bl} {e} {m} {st} {fs} L =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₁ (proj₂ (proj₂ (proj₂ J))))
           (subst (λ st₀ → Frames (FunP.B P) (keepsA P) st₀ (proj₁ (proj₂ J))) (sym (proj₂ sf))
                  (frames-straight refl refl refl (other-refl _ (FlatMachine.FlatState.floc fs)) refl (Live.frames L)))
           (proj₁ sf) (stays L tt)
    , proj₂ (proj₂ (proj₂ (proj₂ J)))
    where
      P = Live.P L
      Rn = Live.run L
      σ = vstate frm bl leave e m st
      J = CB.joint-leave P frm bl e m st fs Rn
      sf : SF σ (stepS VP σ)
      sf = subst (SF σ) (sym (CJ.step-eq P {σ} refl (CJ.vm-runs P Rn))) (refl , refl)

----------------------------------------------------------------------
-- ★★ (D581) ret in the relation: the caller's frame running, one frame fewer below
----------------------------------------------------------------------

open import Once.LinCore.VCode.Emit.Return fmt {FS} using (module JointRet)
open import Once.LinCore.VCode.Syntax fmt using (ret)

module AssembleRet (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; Susp; module Susp)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; Frames; keepsA; module Top; chain-inv; module SavedAt; RetOK)
  module CR (P : FunP) = JointRet ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module COr (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- ★ the return, a caller suspended: its joint (hypothesis: the results' arity; the caller's buffer from its saved
  -- place, D587)
  step-ret : ∀ {xs frm bl e m sp st fs} (L : Live (vstate frm bl (ret xs) e m (sp ∷ st)) fs)
           → length (Susp.sres sp) ≡ length xs
           → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP (vstate frm bl (ret xs) e m (sp ∷ st))) fs′ × 1 ≤ chain-ctrls ch
  step-ret {xs} {frm} {bl} {e} {m} {sp} {st} {fs} L lr =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , inj₁ (subst (λ σ₀ → Live σ₀ (proj₁ (proj₂ J))) (sym v-eq)
             record { P = P′ ; run = proj₁ (proj₂ R) ; frames = proj₁ (proj₂ (proj₂ R)) ; frm = SavedAt.fr-eq (Top.saved T)
                    ; place = SavedAt.sblk (Top.saved T) , SavedAt.spos (Top.saved T) ; rok = Top.rok T })
    , proj₂ (proj₂ (proj₂ R))
    where
      P = Live.P L
      Rn = Live.run L
      T = chain-inv (Live.frames L)
      P′ = Top.P T
      lB : length xs ≤ FunP.B P′
      lB = subst (_≤ FunP.B P′) lr (SavedAt.rbuf (Top.saved T))
      G = gets-total e xs (λ n mn → CJ.Run.dfn {P} Rn n (subN-mem n xs (CJ.Run.D {P} Rn) (CJ.Run.defd {P} Rn) mn))
      ln : length xs ≡ length (proj₁ G)
      ln = COr.gets-len P e xs (proj₂ G)
      J = CR.joint-ret P xs frm bl e m sp st fs Rn (Live.frames L) (proj₂ G) (Live.frm L) (FunP.fbfr P)
            (trans lr ln) (subst (_≤ FunP.B P′) ln lB)
            (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.code-buf fmt ldConst k ro (FunP.fn P) (proj₂ (Live.place L))) (FunP.fnbuf P))
            (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.buf-pos fmt ldConst k ro (FunP.fn P′)) (FunP.fnbuf P′))
            (Once.LinCore.VCode.Emit.Placed.Sizes.rets-keeps fmt ldConst k ro (FunP.fn P) (proj₂ (Live.place L)))
      R = proj₂ (proj₂ (proj₂ J))
      v-eq = proj₁ R

----------------------------------------------------------------------
-- ★★ (D581) the calls in the relation: the callee's frame running, the caller one frame below
----------------------------------------------------------------------

open import Once.LinCore.VCode.Emit.Enter fmt {FS} using (module JointCall)
open import Once.LinCore.VCode.Syntax fmt using (vcall; vcallc)
open import Once.CCC.Label using (e-fn; e-thunk)
open import Once.Memory.HeapAddress using (offsetHL)
open ExecFinal {FS} using (in-block?)
open import Data.Nat using (_∸_)

module AssembleCall (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; susp)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; Frames; keepsA; RetOK)
  open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At)
  module CC (P : FunP) = JointCall ldConst fr VP k ro image P
  module CW′ (P : FunP) = Once.LinCore.VCode.Compile.Alloc.Walk fmt (FunP.LI P) (FunP.Pm P)

  -- the names live across the call, but its results: in slots (R3b's checker, D537)
  Cross : FunP → VCode ℕ → List ℕ → Set
  Cross P c rs = ∀ n → memN n (Once.LinCore.VCode.Compile.Alloc.minusN fmt (proj₁ (CW′.walk P c)) rs) ≡ true → (FunP.col P n <ᵇ k) ≡ false

  -- (D587) the callee's place: its entry, under its blocks
  entered : ∀ P {q ws rs′} (Ce : CC.Callee P q ws rs′) {frm bl e c rs m st}
          → At (FunP.fn (CC.Callee.P {P} Ce)) (CC.called P Ce frm bl e c rs m st)
  entered P Ce {frm} {bl} {e} {c} {rs} {m} {st} = subst (λ G → At G (CC.called P Ce frm bl e c rs m st)) (sym (CC.Callee.fnF {P} Ce)) (refl , inj₁ Once.LinCore.VCode.Emit.Placed.here)

  -- (D587) a call's place: the caller's continuation, its results within its buffer (the call's buffer need)
  CallRs : VIns ℕ → List ℕ → Set
  CallRs i rs = length rs ≤ Once.LinCore.VCode.Compile.Emit.Emit.bufI fmt ldConst k ro i

  callPl : ∀ {i c frm bl e m st fs rs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → {ci : CallRs i rs} → CC.CallPl (Live.P L) bl c rs
  callPl {i} {c} L {ci} =
    proj₁ (Live.place L) , Once.LinCore.VCode.Emit.Placed.pos-tail fmt {F = FunP.fn (Live.P L)} (proj₂ (Live.place L))
    , Data.Nat.Properties.≤-trans ci (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.ins-buf fmt ldConst k ro (FunP.fn (Live.P L)) (proj₂ (Live.place L)))
                                                                  (FunP.fnbuf (Live.P L)))

  -- ★ a call of a function: its joint (hypotheses: the callee's facts, the cross names, the buffer)
  step-vcall : ∀ {fn as rs c frm bl e m st fs} (L : Live (vstate frm bl (vcall fn as rs ⨾ c) e m st) fs)
             → length as ≤ FunP.B (Live.P L) → Cross (Live.P L) c rs
             → (∀ {ws} → gets e as ≡ just ws → CC.Callee (Live.P L) (e-fn fn) ws rs)
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → Rel (stepS VP (vstate frm bl (vcall fn as rs ⨾ c) e m st)) fs′ × 1 ≤ chain-ctrls ch
  step-vcall {fn} {as} {rs} {c} {frm} {bl} {e} {m} {st} {fs} L la xc ce =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , inj₁ (subst (λ σ₀ → Live σ₀ (proj₁ (proj₂ J))) (sym (proj₁ R))
             record { P = Callee.P Ce ; run = proj₁ (proj₂ R) ; frames = proj₁ (proj₂ (proj₂ R)) ; frm = Callee.frF Ce
                    ; place = entered P Ce {frm} {bl} {e} {c} {rs} {m} {st}
                    ; rok = subst (λ G → RetOK G (susp frm bl e c rs ∷ st)) (sym (Callee.fnF Ce)) (Callee.rets Ce) })
    , proj₂ (proj₂ (proj₂ R))
    where
      P = Live.P L
      Rn = Live.run L
      G = gets-total e as (λ n mn → def-use P (vcall fn as rs) Rn n mn)
      Ce = ce (proj₂ G)
      open CC P using (module Callee)
      J = CC.joint-call P fn as rs c frm bl e m st fs Rn (Live.frames L) (proj₂ G) (Live.frm L) la (callPl {rs = rs} L {Data.Nat.Properties.m≤n⊔m (length as) (length rs)}) xc (Live.rok L) Ce
      R = proj₂ (proj₂ (proj₂ J))

  -- ★ a closure's call: its joint (hypotheses as a function's, and the closure's: a heap pointer, its code word
  -- at `w`, the cell before it in the block)
  step-vcallc : ∀ {x w as rs c frm bl e m st fs hl ℓ} (L : Live (vstate frm bl (vcallc x w as rs ⨾ c) e m st) fs)
              → e x ≡ just (SV-Ptr (AtDynamic hl)) → 1 ≤ w
              → LocState.heapMem (FlatMachine.FlatState.floc fs) (offsetHL hl w) ≡ just (SV-Code ℓ)
              → in-block? (AllocState.block-size (FlatMachine.FlatState.falloc fs)) (AtDynamic (offsetHL hl (w ∸ 1))) ≡ true
              → length as ≤ FunP.B (Live.P L) → Cross (Live.P L) c rs
              → (∀ {ws} → gets e as ≡ just ws → CC.Callee (Live.P L) (e-thunk ℓ) ws rs)
              → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → Rel (stepS VP (vstate frm bl (vcallc x w as rs ⨾ c) e m st)) fs′ × 1 ≤ chain-ctrls ch
  step-vcallc {x} {w} {as} {rs} {c} {frm} {bl} {e} {m} {st} {fs} {hl} {ℓ} L ex w1 cw ib la xc ce =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , inj₁ (subst (λ σ₀ → Live σ₀ (proj₁ (proj₂ J))) (sym (proj₁ R))
             record { P = Callee.P Ce ; run = proj₁ (proj₂ R) ; frames = proj₁ (proj₂ (proj₂ R)) ; frm = Callee.frF Ce
                    ; place = entered P Ce {frm} {bl} {e} {c} {rs} {m} {st}
                    ; rok = subst (λ G → RetOK G (susp frm bl e c rs ∷ st)) (sym (Callee.fnF Ce)) (Callee.rets Ce) })
    , proj₂ (proj₂ (proj₂ R))
    where
      P = Live.P L
      Rn = Live.run L
      G = gets-total e as (λ n mn → def-use P (vcallc x w as rs) Rn n
                                     (trans (cong (λ b → (n Data.Nat.≡ᵇ x) Data.Bool.∨ b) mn) (Data.Bool.Properties.∨-zeroʳ (n Data.Nat.≡ᵇ x))))
      Ce = ce (proj₂ G)
      open CC P using (module Callee)
      J = CC.joint-callc P x w as rs c frm bl e m st fs Rn (Live.frames L) ex w1 cw ib (proj₂ G) (Live.frm L) la (callPl {rs = rs} L {Data.Nat.Properties.m≤n⊔m (length as) (length rs)}) xc (Live.rok L) Ce
      R = proj₂ (proj₂ (proj₂ J))
