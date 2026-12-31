-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandDispatch — one primitive step, simulated (D470, 3c3b).
--
-- An instruction the primitive program fetches (an emittable one: no start, no
-- room check, no fixed-offset or frame form, no record word) and steps without
-- faulting is matched by its expansion's steps, the relation kept: one step
-- for an instruction the expansion keeps, the push's six for a free, the splice's five for a
-- chain free (D633), the pop's
-- eight or the bump's five for an alloc.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandDispatch {FS : FrameSemantics} where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; z≤n)
import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; flat-exec-instr)
open FlatState
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (FlatSteps; _∷_; [])
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatEventTrace {FS} using (ctrl-of; chain-ctrls)
open import Once.CCC.Machine.FrameFree using (ImageI; RoomL)
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.CCC.Codegen.AllocExpandRel {FS} using (Rel; module Rel)
open import Once.CCC.Codegen.AllocExpandPc {FS} using (fetch-exp)
open import Once.CCC.Codegen.AllocExpandStep {FS} using (module L)
import Once.CCC.Codegen.AllocExpandSim
import Once.CCC.Codegen.AllocExpandFree
import Once.CCC.Codegen.AllocExpandChain
import Once.CCC.Codegen.AllocExpandAlloc
import Once.CCC.Machine.FlatStoreWF

module _ (C : Classes) (P : AbstractTrace) (Sz : ℕ → Set)
         (uniform  : ∀ k k′ → Sz k → Sz k′ → cls C k ≡ cls C k′ → bsz C k ≡ bsz C k′)
         (fits     : ∀ k → k ≤ bsz C k)
         (in-range : ∀ k → cls C k < count C)
         (sz-alloc : ∀ n t r k → fetch P n ≡ just (allocI t r k) → Sz k)
         (sz-free  : ∀ n k → fetch P n ≡ just (instr-free-heap k) → Sz k)
         (sz-chain : ∀ n k {cf cl} → fetch P n ≡ just (instr-free-chain k cf cl) → Sz k)
         (img      : ∀ n m → fetch P n ≡ just (instr-ctrl (c-label m)) → ImgL m)
         (jmp-lbl  : ∀ n m → fetch P n ≡ just (instr-ctrl (c-jmp m)) → ImgL m)
         (br-lbl   : ∀ n m → fetch P n ≡ just (instr-ctrl (c-branch-tag-zero m)) → ImgL m)
         (brr-lbl  : ∀ n r z m → fetch P n ≡ just (instr-ctrl (c-branch-reg r z m)) → ImgL m) where
  open Rel
  module S = Once.CCC.Codegen.AllocExpandSim {FS}
  E = expand C P
  private
    module FR = Once.CCC.Codegen.AllocExpandFree.Step {FS} C P Sz uniform fits in-range sz-free
    module CH = Once.CCC.Codegen.AllocExpandChain.Step {FS} C P Sz uniform fits in-range sz-chain
    module AL = Once.CCC.Codegen.AllocExpandAlloc.AStep {FS} C P Sz uniform fits in-range sz-alloc img
  private
    module WF = Once.CCC.Machine.FlatStoreWF FS

  -- at least one expanded step, counting at least the primitive's control steps
  Step : AbstractInstr → FlatState → FlatState → Set
  Step i fs gs = Σ ℕ λ N → Σ FlatState λ gs′ → Σ (FlatSteps E (suc N) gs gs′) λ c
               → (ctrl-of i ≤ chain-ctrls c) × Rel C P Sz (flat-exec-instr i P fs) gs′

  -- the primitive program has no record word (the expansion adds them), and holds no free list itself (a loop's
  -- own hold on one, `instr-list`: its run needs the lists in the primitive's state, plan 0.159); its one list op a
  -- push's room asked (`FrameFree.RoomL`, plan 0.159 arm 2)
  NoRecI : AbstractInstr → Set
  NoRecI i = (∀ k r → i ≡ instr-load (s-word (p-rec k)) r → ⊥) × (∀ k r → i ≡ instr-store r (p-rec k) → ⊥) × (∀ o → i ≡ instr-list o → RoomL o)

  -- an instruction the expansion keeps: one step
  kept : ∀ {fs gs} (R : Rel C P Sz fs gs) i → fetch P (fpc fs) ≡ just i → expand-at C (fpc fs + 0) i ≡ i ∷ []
       → LocState.halted (floc fs) ≡ false
       → Rel C P Sz (flat-exec-instr i P fs) (flat-exec-instr i E gs)
       → Step i fs gs
  kept {fs} {gs} R i f ex h R′ =
    0 , _ , (trans (L.LRel.l-halt (r-loc R)) h , fe) ∷ [] , Data.Nat.Properties.≤-reflexive (sym (Data.Nat.Properties.+-identityʳ (ctrl-of i))) , R′
    where
      fe : fetch E (fpc gs) ≡ just i
      fe = subst (λ z → fetch E z ≡ just i) (trans (Data.Nat.Properties.+-identityʳ _) (sym (r-pc R)))
                 (fetch-exp C 0 P (fpc fs) i f 0 i (cong (λ xs → fetch xs 0) ex))

  -- the alloc: the pop if the class's list holds a block, else the bump
  -- (its write check passed: the primitive's step did not fault)
  alloc-in : ∀ {fs} t d k b → regIn FS d ≡ b → LocState.faulted (floc (FlatMachine.straight-at {FS} b (allocI t d k) fs)) ≡ false → regIn FS d ≡ true
  alloc-in t d k true  e _ = e
  alloc-in t d k false e ()

  -- either allocation transfers no control
  alloc-ctrl : ∀ t d k {n} → ctrl-of (allocI t d k) ≤ n
  alloc-ctrl false d k = z≤n
  alloc-ctrl true  d k = z≤n

  alloc-by : ∀ {fs gs} (R : Rel C P Sz fs gs) t d k → (f : fetch P (fpc fs) ≡ just (allocI t d k)) → (h : LocState.halted (floc fs) ≡ false)
           → (wf : WF.StoreWF (AllocState.next-heap-ref (falloc fs)) (floc fs)) → (cw : WF.sv-below (AllocState.next-heap-ref (falloc fs)) (fclosure fs))
           → (rd : regIn FS d ≡ true) → ∀ l → lists R (cls C k) ≡ l → Step (allocI t d k) fs gs
  alloc-by R t d k f h wf cw rd (b ∷ bs) e =
    5 , AL.PopStep.G R t d k f h rd wf cw b bs e , AL.PopStep.PP.run R t d k f h rd wf cw b bs e , alloc-ctrl t d k
      , subst (λ x → Rel C P Sz x (AL.PopStep.G R t d k f h rd wf cw b bs e)) (sym (AL.Setup.step-is R t d k f h rd)) (AL.PopStep.R′ R t d k f h rd wf cw b bs e)
  alloc-by R t d k f h wf cw rd [] e =
    4 , AL.BumpStep.G R t d k f h rd wf cw e , AL.BumpStep.BB.run R t d k f h rd wf cw e , alloc-ctrl t d k
      , subst (λ x → Rel C P Sz x (AL.BumpStep.G R t d k f h rd wf cw e)) (sym (AL.Setup.step-is R t d k f h rd)) (AL.BumpStep.R′ R t d k f h rd wf cw e)

  -- (D833 option a) either allocation, the class's bump or the pushed one: its write check, the same gate
  alloc-gate : ∀ {fs} t d k → flat-exec-instr (allocI t d k) P fs ≡ FlatMachine.straight-at {FS} (regIn FS d) (allocI t d k) fs
  alloc-gate false d k = refl
  alloc-gate true  d k = refl

  alloc-step : ∀ {fs gs} (R : Rel C P Sz fs gs) t d k → fetch P (fpc fs) ≡ just (allocI t d k) → LocState.halted (floc fs) ≡ false
             → LocState.faulted (floc (flat-exec-instr (allocI t d k) P fs)) ≡ false
             → WF.StoreWF (AllocState.next-heap-ref (falloc fs)) (floc fs) → WF.sv-below (AllocState.next-heap-ref (falloc fs)) (fclosure fs)
             → Step (allocI t d k) fs gs
  alloc-step {fs} {gs} R t d k f h nf wf cw =
    alloc-by R t d k f h wf cw (alloc-in t d k (regIn FS d) refl (subst (λ x → LocState.faulted (floc x) ≡ false) (alloc-gate t d k) nf)) (lists R (cls C k)) refl

  -- ★ one primitive step, by its instruction
  dispatch : ∀ {fs gs} (R : Rel C P Sz fs gs) i → fetch P (fpc fs) ≡ just i → ImageI i → (∀ b r → i ≡ instr-ctrl (c-start b r) → ⊥) → NoRecI i
           → LocState.halted (floc fs) ≡ false → LocState.faulted (floc (flat-exec-instr i P fs)) ≡ false
           → WF.StoreWF (AllocState.next-heap-ref (falloc fs)) (floc fs) → WF.sv-below (AllocState.next-heap-ref (falloc fs)) (fclosure fs)
           → Step i fs gs
  dispatch R (instr-load src r) f em ns nr h nf wf cw =
    kept R _ f refl h (S.step-load C P Sz R src r (λ k e → proj₁ nr k r (cong (λ x → instr-load x r) e)) f nf)
  dispatch R (instr-store r pl) f em ns nr h nf wf cw =
    kept R _ f refl h (S.step-store C P Sz R r pl (λ k e → proj₁ (proj₂ nr) k r (cong (instr-store r) e)) f nf)
  dispatch R instr-call-closure f em ns nr h nf wf cw = kept R _ f refl h (S.step-call-clo C P Sz R f nf)
  dispatch R (instr-sigop si) f em ns nr h nf wf cw = kept R _ f refl h (S.step-sigop C P Sz R si f nf)
  dispatch R instr-save-closure-reg f em ns nr h nf wf cw = kept R _ f refl h (S.step-save-clo C P Sz R f nf)
  dispatch R (instr-alloc-heap ar k) f em ns nr h nf wf cw = alloc-step R false ar k f h nf wf cw
  dispatch R (instr-reg-op out-nz) f em ns nr h nf wf cw = kept R _ f refl h (S.step-nz C P Sz R f nf)
  dispatch R (instr-reg-op out-z) f em ns nr h nf wf cw = kept R _ f refl h (S.step-z C P Sz R f nf)
  dispatch R (instr-reg-op (r-dead d)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-dead C P Sz R d f)
  dispatch R (instr-reg-op (r-bit d)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-bit C P Sz R d f nf)
  dispatch R (instr-reg-op (r-sigop si as d)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-rsigop C P Sz R si as d f nf)
  dispatch R (instr-free-heap k) f em ns nr h nf wf cw = 5 , free-run (FR.step-free R k f h nf)
    where
      free-run : ∀ {fs gs} → Σ FlatState (λ gs′ → FlatSteps E 6 gs gs′ × Rel C P Sz fs gs′)
               → Σ FlatState λ gs′ → Σ (FlatSteps E 6 gs gs′) λ c → (0 ≤ chain-ctrls c) × Rel C P Sz fs gs′
      free-run (gs′ , c , R′) = gs′ , c , z≤n , R′
  dispatch R (instr-free-chain k cf cl) f em ns nr h nf wf cw = 1 , chain-run (CH.step-chain R k f h nf)
    where
      chain-run : ∀ {fs gs} → Σ FlatState (λ gs′ → FlatSteps E 2 gs gs′ × Rel C P Sz fs gs′)
                → Σ FlatState λ gs′ → Σ (FlatSteps E 2 gs gs′) λ c → (0 ≤ chain-ctrls c) × Rel C P Sz fs gs′
      chain-run (gs′ , c , R′) = gs′ , c , z≤n , R′
  dispatch {fs} R (instr-ctrl (c-label l)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-label C P Sz R l f)
  dispatch {fs} R (instr-ctrl (c-jmp l)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-jmp C P Sz R l (jmp-lbl (fpc fs) l f) f)
  dispatch {fs} R (instr-ctrl (c-branch-tag-zero l)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-branch C P Sz R l (br-lbl (fpc fs) l f) f nf)
  dispatch {fs} R (instr-ctrl (c-branch-reg r z l)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-branch-reg C P Sz R r z l (brr-lbl (fpc fs) r z l f) f nf)
  dispatch R (instr-ctrl (c-entry e b)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-entry C P Sz R e b f)
  dispatch R (instr-ctrl (c-call-fn fn)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-call-fn C P Sz R fn f)
  dispatch R (instr-ctrl (c-ret b)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-ret C P Sz R b f)
  dispatch R (instr-ctrl c-leave) f em ns nr h nf wf cw = kept R _ f refl h (S.step-leave C P Sz R f)
  dispatch R i@(instr-ctrl (c-push r)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-push C P Sz R r (S.next-pc C P Sz R i f refl) nf)
  dispatch R i@(instr-ctrl (c-keep r)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-push C P Sz R r (S.next-pc C P Sz R i f refl) nf)
  dispatch R i@(instr-ctrl (c-push-at r k)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-push-at C P Sz R r k (S.next-pc C P Sz R i f refl) nf)
  dispatch R i@(instr-ctrl (c-pop r)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-pop C P Sz R r (S.next-pc C P Sz R i f refl))
  dispatch R (instr-ctrl (c-call-top fn)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-call-top C P Sz R fn f)
  dispatch R (instr-list (l-room n)) f em ns nr h nf wf cw = kept R _ f refl h (S.step-room C P Sz R n f)
  dispatch R (instr-list (l-take d k)) f em ns nr h nf wf cw = ⊥-elim (proj₂ (proj₂ nr) _ refl)
  dispatch R (instr-list (l-give d k)) f em ns nr h nf wf cw = ⊥-elim (proj₂ (proj₂ nr) _ refl)
  dispatch R (instr-list (l-bump d k)) f em ns nr h nf wf cw = ⊥-elim (proj₂ (proj₂ nr) _ refl)
  dispatch R (instr-list (l-bumpt d k)) f em ns nr h nf wf cw = alloc-step R true d k f h nf wf cw
  dispatch R (instr-list l-fits) f em ns nr h nf wf cw = kept R _ f refl h (S.step-fits C P Sz R f)
  dispatch R (instr-list (l-link r w)) f em ns nr h nf wf cw = ⊥-elim (proj₂ (proj₂ nr) _ refl)
  dispatch R (instr-list (l-next r w)) f em ns nr h nf wf cw = ⊥-elim (proj₂ (proj₂ nr) _ refl)
  -- the instructions an image holds none of
  dispatch R (instr-room _) f () ns nr h nf wf cw
  dispatch R (instr-ctrl (c-start b rsv)) f em ns nr h nf wf cw = ⊥-elim (ns b rsv refl)
