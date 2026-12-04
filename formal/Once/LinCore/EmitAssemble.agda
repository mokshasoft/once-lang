-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitAssemble — plan 0.159 R4 (g) (D576): ★ THE JOINTS
-- ASSEMBLED, part 1 — the suspended frames across a straight step.
--
-- Every VCode step is in the joint (D552–D575): each relates the running
-- frame (`Run`). Beside it the suspended callers (`EmitCall.Frames`) must be
-- kept by a straight step (`frames-straight`): the flat code keeps the
-- current frame, the saved frames and the returns (`Keeps`, D570), every
-- other frame's cells (`OkRun`: a store through a register only into the
-- current frame or the heap) and the current frame's slot `B` (`OkBRun`).
-- `frames-run` is that, for any straight trace. Most instructions' code
-- stores only into names' slots (`suc (B + c)`) — `Free`/`FreeB` by their
-- forms (`SynI`, `synQ`); a store through a pointer (`vst`) and a sigop
-- (`vop`) need the registers' words at the step (left to their joints).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)
open import Once.Type using (FitsInReg)
open import Once.Semantics.Machine using (LitPayload)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.EmitAssemble (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VEmit
open import Once.LinCore.VCode fmt using (VFun; VIns; vmov; vld; vaddr; valloc; vfree; vlit; vtag; vcode; vnz)
open import Once.LinCore.EmitFlat {FS} using (runS)
open import Once.LinCore.EmitJoint fmt {FS} using (Keeps; runS-keeps)
open import Once.LinCore.EmitFrames {FS} using (OkRun; OkBRun; Free; FreeB; runS-other; runS-slot; runS-saved; runS-fret)
open import Once.LinCore.EmitRet fmt {FS} using (keeps-cur)
open import Once.LinCore.EmitCall fmt {FS} using (module Calls)

-- ★ a straight trace keeps the frames: what keeps the current one's other frames and its slot `b`
module RunFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (k : ℕ) (image : AbstractTrace) where
  open Calls ldConst fr k image using (Frames; frames-straight)

  frames-run : ∀ t → All Keeps t → ∀ {b st fs} → OkRun t fs → OkBRun b t fs → Frames b st fs → Frames b st (runS t fs)
  frames-run t K {b} {st} {fs} ok okb F =
    frames-straight (proj₂ (runS-keeps t K fs)) (runS-saved t fs) (runS-fret t fs)
                    (runS-other t fs (keeps-cur K) ok) (runS-slot b t fs (keeps-cur K) okb) F

-- ★ the forms of most instructions' code: loads, stores into names' slots, the heap's and the register ops
module Forms (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (insC; get; put; into; base; locN; inReg; sl; gp)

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
           (q-sl    : ∀ r c → Q (instr-store r (p-slot (suc (B + c)))))
           (q-alloc : ∀ j → Q (instr-alloc-heap j))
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

    -- ★ every instruction of the forms
    synQ : ∀ {i} → SynI i → All Q (insC i)
    synQ (s-mov d s)     = mov-Q d s
    synQ (s-ld d p j)    = base-r p (λ r → into d (s-word (p-at r j))) (λ r → into-Q d _)
    synQ (s-addr d p j)  = base-r p (λ r → into d (s-addr-at r j)) (λ r → into-Q d _)
    synQ (s-alloc d j)   = q-alloc j ∷ put-Q d
    synQ (s-free p j)    = get-Q Input1 p ∷ q-free j ∷ []
    synQ (s-lit d v)     = q-lit v ∷ put-Q d
    synQ (s-tag d t)     = into-Q d _
    synQ (s-code d ℓ)    = into-Q d _
    synQ (s-nz d s)      = get-Q Output s ∷ q-nz ∷ put-Q d

  private
    ne-B : ∀ c → ¬ suc (B + c) ≡ B
    ne-B c e = Data.Nat.Properties.<-irrefl (sym e) (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n B c))

  -- ★ their code keeps the other frames and the slot `B`, whatever the state (a constant's load assumed a load)
  syn-free : (∀ {b} (v : Lit b) → Free (ldConst v)) → ∀ {i} → SynI i → All Free (insC i)
  syn-free ql = synQ (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ → tt) ql

  syn-freeB : (∀ {b} (v : Lit b) → FreeB B (ldConst v)) → ∀ {i} → SynI i → All (FreeB B) (insC i)
  syn-freeB ql = synQ (λ _ _ _ _ → tt) (λ _ c _ _ → ne-B c) (λ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ → tt) ql

----------------------------------------------------------------------
-- ★★ (D577) THE RELATION: the running function's `Run` and the frames below it
----------------------------------------------------------------------

open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ)
open import Relation.Binary.PropositionalEquality using (trans; cong; subst)
open import Once.LinCore.VCode fmt using (module Step; module Machine; VCode; _⨾_)
open import Once.LinCore.VAlloc fmt using (memN; useI; defI)
open import Once.LinCore.VCheck fmt using (module Defd)
open import Once.LinCore.EmitJump fmt {FS} using (subN-mem)
open import Once.LinCore.EmitNames fmt using (∧-l)
open import Once.LinCore.EmitStop fmt {FS} using (module Stopped)
open import Once.LinCore.EmitFrames {FS} using (free-run; freeB-run)
open import Once.LinCore.EmitFlat {FS} using (Straight; st-load; st-store)
open import Once.LinCore.EmitJoint fmt {FS} using (module Joint; kp-load; kp-store; keeps-of)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
import Data.Bool
import Data.Bool.Properties
import Once.LinCore.EmitNames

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
    hd = cong (Data.Bool._∨ memN n ns) (Once.LinCore.EmitNames.refl-ᵇ fmt n)
    IH = gets-total e ns (λ x mx → d x (trans (cong (λ b → (x Data.Nat.≡ᵇ n) Data.Bool.∨ b) mx) (Data.Bool.Properties.∨-zeroʳ (x Data.Nat.≡ᵇ n))))

module Assemble (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (image : AbstractTrace) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; stepI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
  open Calls ldConst fr k image using (FunP; module FunP; Frames)
  open Stopped ldConst using (Stop)
  open RunFrames ldConst fr k image using (frames-run)

  module CJ (P : FunP) = Joint ldConst fr VP k (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P)
  module CF (P : FunP) = Forms ldConst k (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P)
  module CD (P : FunP) = Defd (FunP.LI P) (FunP.Pm P)

  -- ★ the running function's frame related, the suspended callers below it
  record Live (σ : VState) (fs : FlatState) : Set where
    field
      P      : FunP
      run    : CJ.Run P σ fs
      frames : Frames (FunP.B P) (VState.stack σ) fs
      frm    : VState.frame σ ≡ FunP.FR P
      fbq    : FunP.fb P ≡ FunP.FR P

  -- ★ THE RELATION: running alike, or both stopped alike
  Rel : VState → FlatState → Set
  Rel σ fs = Live σ fs ⊎ Stop (VState.vmem σ) fs

  -- a step in the running function: its end, the frames kept
  lift : ∀ {σ σ′ fs fs′} (L : Live σ fs) → CJ.Ends (Live.P L) σ′ fs′ → Frames (FunP.B (Live.P L)) (VState.stack σ′) fs′
       → VState.frame σ′ ≡ VState.frame σ → Rel σ′ fs′
  lift L (inj₁ Rn) F e = inj₁ record { P = Live.P L ; run = Rn ; frames = F ; frm = trans e (Live.frm L) ; fbq = Live.fbq L }
  lift L (inj₂ S)  F e = inj₂ S

  private
    here : ∀ n ns → memN n (n ∷ ns) ≡ true
    here n ns = cong (Data.Bool._∨ memN n ns) (Once.LinCore.EmitNames.refl-ᵇ fmt n)

  -- a name the instruction uses: defined
  def-use : ∀ P i {c frm bl e m st fs} → CJ.Run P (vstate frm bl (i ⨾ c) e m st) fs
          → ∀ n → memN n (useI i) ≡ true → Σ (StoredValue FS) λ w → e n ≡ just w
  def-use P i Rn n mn = CJ.Run.dfn {P} Rn n (subN-mem n (useI i) (CJ.Run.D {P} Rn) (∧-l _ (CJ.Run.defd {P} Rn)) mn)

  -- a constant's code: a constant's load
  LitC : Set
  LitC = ∀ {b} (v : Lit b) → Σ _ λ A → Σ (FitsInReg A) λ p → Σ (LitPayload p) λ x → ldConst v ≡ instr-load-const p x

  private
    lit-free : LitC → ∀ {b} (v : Lit b) → Free (ldConst v)
    lit-free lc v = subst Free (sym (proj₂ (proj₂ (proj₂ (lc v))))) (λ _ _ → tt)

    lit-freeB : LitC → ∀ B → ∀ {b} (v : Lit b) → FreeB B (ldConst v)
    lit-freeB lc B v = subst (FreeB B) (sym (proj₂ (proj₂ (proj₂ (lc v))))) (λ _ _ → tt)

    lit-keeps : LitC → ∀ {b} (v : Lit b) → Keeps (ldConst v)
    lit-keeps lc v = subst Keeps (sym (proj₂ (proj₂ (proj₂ (lc v))))) (kp-load _ _)

  -- ★ a straight step of the forms (`SynI` but `vnz`, which ends at its own `vnzF`): its joint, the frames kept
  step-syn : LitC → ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → CF.SynI (Live.P L) i
           → (∀ d s → ¬ i ≡ vnz d s)
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) i) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (i ⨾ c) e m st)) (runS (CE.insC (Live.P L) i) fs)
  step-syn lc {i} {c} {frm} {bl} {e} {m} {st} {fs} L sy nnz =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J)) , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (proj₁ G)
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
      go : ∀ {i′} → CF.SynI P i′ → (∀ d s → ¬ i′ ≡ vnz d s) → (Rn : CJ.Run P (vstate frm bl (i′ ⨾ c) e m st) fs)
         → VState.frame (stepS VP (vstate frm bl (i′ ⨾ c) e m st)) ≡ frm × VState.stack (stepS VP (vstate frm bl (i′ ⨾ c) e m st)) ≡ st × Out i′
      go (CF.s-mov d s) _ Rn    = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vmov P d s c frm bl e m st fs (proj₂ (def-use P (vmov d s) Rn s (here s []))) Rn
      go (CF.s-ld d p j) _ Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vld P d p j c frm bl e m st fs (proj₂ (def-use P (vld d p j) Rn p (here p []))) Rn
      go (CF.s-addr d p j) _ Rn = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vaddr P d p j c frm bl e m st fs (proj₂ (def-use P (vaddr d p j) Rn p (here p []))) Rn
      go (CF.s-alloc d j) _ Rn  = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-valloc P d j c frm bl e m st fs Rn
      go (CF.s-free p j) _ Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vfree P p j c frm bl e m st fs (proj₂ (def-use P (vfree p j) Rn p (here p []))) Rn
      go (CF.s-lit d v) _ Rn    = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vlit P v (proj₂ (proj₂ (proj₂ (lc v)))) d c frm bl e m st fs Rn
      go (CF.s-tag d t′) _ Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vtag P d t′ c frm bl e m st fs Rn
      go (CF.s-code d ℓ) _ Rn   = fe refl (CJ.vm-runs P Rn) , se refl (CJ.vm-runs P Rn) , CJ.joint-vcode P d ℓ c frm bl e m st fs Rn
      go (CF.s-nz d s) n Rn     = ⊥-elim (n d s refl)
      G = go sy nnz (Live.run L)
      J = proj₂ (proj₂ G)
      t = CE.insC P i
      K : All Keeps t
      K = CF.synQ P kp-load (λ r c′ → kp-store r _) (λ j → keeps-of (instr-alloc-heap j) (λ _ _ → refl) (λ _ _ → refl))
                  (λ j → keeps-of (instr-free-heap j) (λ _ _ → refl) (λ _ _ → refl)) (keeps-of (instr-reg-op out-nz) (λ _ _ → refl) (λ _ _ → refl)) (lit-keeps lc) sy
      frames′ : Frames (FunP.B P) (VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st))) (runS t fs)
      frames′ = subst (λ st₀ → Frames (FunP.B P) st₀ (runS t fs)) (sym (proj₁ (proj₂ G)))
                  (frames-run t K (free-run t (CF.syn-free P (lit-free lc) sy) fs) (freeB-run (FunP.B P) t (CF.syn-freeB P (lit-freeB lc (FunP.B P)) sy) fs) (Live.frames L))
