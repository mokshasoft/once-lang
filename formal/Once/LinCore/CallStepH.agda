-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CallStepH — plan 0.146 B1.4b (D444): ★ A MANY-USE BODY'S
-- CALL, from its trampoline (beside `CallStep`).
--
-- The trampoline hands its dispatcher's area through (its one save slot,
-- 0, into `Input1`) and the body's view by pointer (the cell's contents'
-- address, already in `Output`); the body's entry saves both and reads the
-- argument from the area, the view from the cell (`SimF.enter-jh`). What
-- the return needs is `CalledH`: as `Called`, the body's first save slot
-- the area's pointer (in the dispatcher's frame, not the caller's).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool using (true)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≤_; _<_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (false)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-fn)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)

module Once.LinCore.CallStepH
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; Cfg; _∥_)
open import Once.LinCore.Image.Machine fmt bw
open BSig using (top)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Layout fmt bw
open import Once.LinCore.Lower fmt bw
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.LowerSimF fmt ans bw using (module SimF)
open import Once.LinCore.Image.ProgramPoints fmt ans bw using (whole)
open import Once.LinCore.Labels fmt ans bw using (module NoLabels)
open import Once.LinCore.EntriesI fmt ans bw using (module ImgE)
open import Once.LinCore.Image.UniverseRun fmt ans bw using (module ProgramRun)
open import Once.LinCore.CallStep fmt ans bw using (module Calls)
import Once.LinCore.Moves

------------------------------------------------------------------------
-- 1. WHAT THE CALL LEAVES FOR ITS RETURN.
------------------------------------------------------------------------

module FramesH {FS : FrameSemantics} where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc; falloc; fpc; fret)
  open import Once.LinCore.LowerSimE {FS} using (callee-frame)
  open import Once.LinCore.Moves {FS} using (slot; Old; InBlk; win-push; keep-freed-eq)

  -- the return pc `r`, the callee's budget `b`, its first save slot `sv`, the area's pointer `ap`
  record CalledH (fs fs′ : FlatState) (r b sv : ℕ) (ap : StoredValue FS) : Set where
    field
      dh-ret    : fret fs′ ≡ r ∷ fret fs
      dh-saved  : AllocState.saved-frames (falloc fs′)
                  ≡ (AllocState.current-frame (falloc fs) , AllocState.frame-slots (falloc fs)) ∷ AllocState.saved-frames (falloc fs)
      dh-frame  : AllocState.current-frame (falloc fs′) ≡ callee-frame (AllocState.current-frame (falloc fs)) b
      dh-others : ∀ f′ x → ¬ callee-frame (AllocState.current-frame (falloc fs)) b ≡ f′
                → LocState.stackMem (floc fs′) f′ x ≡ LocState.stackMem (floc fs) f′ x
      dh-area   : slot fs′ sv ≡ just ap
      dh-next   : AllocState.next-heap-ref (falloc fs′) ≡ AllocState.next-heap-ref (falloc fs)
      -- D471: the allocator's blocks untouched
      dh-freed  : ∀ q → AllocState.freed (falloc fs′) q ≡ AllocState.freed (falloc fs) q
      dh-bsize  : ∀ q → q < AllocState.next-heap-ref (falloc fs) → AllocState.block-size (falloc fs′) q ≡ AllocState.block-size (falloc fs) q
      dh-old    : Old (AllocState.next-heap-ref (falloc fs)) [] fs fs′
      dh-inb    : InBlk fs → InBlk fs′
      dh-log    : LocState.ev-log (floc fs′) ≡ LocState.ev-log (floc fs)

------------------------------------------------------------------------
-- 2. ★ THE CALL.
------------------------------------------------------------------------

module CallsH {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
              (ldConst : ∀ {b} → Lit b → AbstractInstr)
              (ld-nl : ∀ {b} (v : Lit b) → NoLabels.mark {FS} (ldConst v) ≡ nothing)
              (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Program ds f using (U)
  open Program ds f using (ncty)
  open Program′ ds f ldConst using (image)
  open Lowering U ncty ldConst
  open ImgE {FS} ds f ldConst ld-nl using (image-fn)
  open Rel {FS} U wordOf
  open SimF {FS} U wordOf using (enter-jh)
  open FramesH {FS}
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc; falloc; fpc; fret)
  open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
  open FrameSemantics FS using (_≺_; ≺-trans; ≺-irrefl)
  open Calls {FS} ds f ldConst ld-nl wordOf using (module K; module CalleeV)
  open import Once.LinCore.LowerSim fmt ans bw using (module Sim)
  open Sim {FS} U wordOf using (slots-frame)
  open import Once.LinCore.LowerSimE {FS}
    using (CallInH; module CallInH; call-in-h; call-in-c; callee-frame; callee-below; callee-≢)
  open CallInH using (ch-frame; ch-saved; ch-slots; ch-ret; ch-pc; ch-in; ch-io; ch-s₁; ch-s₂; ch-other; ch-heap; ch-next; ch-size; ch-freed; ch-halt; ch-log)
  open import Once.LinCore.Moves {FS}
    using (Seg; slot; Ran; module Ran; module Keep; r-inb; inb-pt; win-push; keep-freed-eq)
  open Ran using (r-keep; r-pc; r-next; r-old)
  open Keep using (k-frame; k-slots; k-saved; k-ret; k-other; k-halt; k-log; k-size)

  private
    sv-ne : ∀ n → ¬ n ≡ suc n
    sv-ne n ()

    shuffle-v : ∀ x y p → (x + suc y) + suc (suc (suc (suc p))) ≡ p + suc (suc (suc (suc (x + suc y))))
    shuffle-v = solve-∀

    ≺-≢ : ∀ {f g} → f ≺ g → f ≡ g → ⊥
    ≺-≢ lt refl = ≺-irrefl lt

  -- ★ the callee's entry after a call prefix (`call-in-h`, `call-in-c`): the area's pointer saved
  -- (in frame `cf`, not the callee's), the view's pointer (offset `o₀` in cell `i`)
  call-core-g : ∀ {X A B} {κ : Key (bsig (just X) A B)} (p : (bsig (just X) A B , κ) ∈ allK U)
                  (cf : FrameSemantics.Frame FS) (area o₀ : ℕ) (i : Id) {x : MV X} {a : MV A} {fs fs₁} (wx wa : List W) (n r : ℕ)
              → FlatSteps image n fs fs₁
              → CallInH fs fs₁ (fbudget (frameOf (blockᴵ κ))) (sv₁ (frameOf (blockᴵ κ))) (sv₂ (frameOf (blockᴵ κ))) (CalleeV.q p) r
                        (SV-Ptr (AtStack cf area)) (SV-Ptr (AtDynamic (cellLoc i o₀)))
              → LocState.halted (floc fs) ≡ false
              → ¬ callee-frame (AllocState.current-frame (falloc fs)) (fbudget (frameOf (blockᴵ κ))) ≡ cf
              → VW (LocState.heapMem (floc fs)) x wx → At (LocState.heapMem (floc fs)) i o₀ wx
              → VW (LocState.heapMem (floc fs)) a wa → SlotsAt (LocState.stackMem (floc fs) cf) (((wsz A ⊔ wsz B) ∸ wsz A) + area) wa
              → (∀ k → k Data.Nat.< wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) cf ((k + ((wsz A ⊔ wsz B) ∸ wsz A)) + area) ≡ true)
              → Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps image N fs fs′
                  × K.Here p whole (vw x []ᵉ ∥ a ∷ˢ []ˢ) fs′
                  × CalledH fs fs′ r (fbudget (frameOf (blockᴵ κ))) (sv₁ (frameOf (blockᴵ κ))) (SV-Ptr (AtStack cf area))
  call-core-g {X} {A} {B} {κ} p cf area o₀ i {x} {a} {fs} {fs₁} wx wa n r st₁ CH h callee≢ px ax pa sa win =
    fin₂ (enter-jh image fs₁ φ′ cf area (M ∸ wsz A) (sv₂ φ′) {X} {A} {x} {a} i o₀ wx wa ne₁ (ch-in CH) (ch-io CH) sv₂-at
            (Data.Nat.Properties.n≤1+n (budget φ′)) pa₁ sa₁ px₁ ax₁
            (λ k k< → win-push (falloc fs) (falloc fs₁) cf _ (ch-saved CH) (win k k<)) seg₂ h₁
            (subst (budget φ′ Data.Nat.≤_) (sym (ch-slots CH)) (Data.Nat.Properties.m≤n⇒m≤1+n (Data.Nat.Properties.n≤1+n (budget φ′))))
            (subst (sv₂ φ′ Data.Nat.<_) (sym (ch-slots CH)) (Data.Nat.Properties.n<1+n (suc (budget φ′))))
            (proj₁ (K.shape-fits p whole)) (proj₂ (K.shape-fits p whole)))
    where
      import Data.Nat.Properties
      open CalleeV p
      b = fbudget φ′
      ap = SV-Ptr (AtStack cf area)
      vp = SV-Ptr (AtDynamic (cellLoc i o₀))
      ne₁ : ¬ AllocState.current-frame (falloc fs₁) ≡ cf
      ne₁ e′ = callee≢ (trans (sym (ch-frame CH)) e′)
      h₁ : LocState.halted (floc fs₁) ≡ false
      h₁ = trans (ch-halt CH) h
      sv₂-at : slot fs₁ (sv₂ φ′) ≡ just vp
      sv₂-at = subst (λ g → LocState.stackMem (floc fs₁) g (sv₂ φ′) ≡ just vp) (sym (ch-frame CH)) (ch-s₂ CH)
      pa₁ : VW (LocState.heapMem (floc fs₁)) a wa
      pa₁ = subst (λ r′ → VW r′ a wa) (sym (ch-heap CH)) pa
      px₁ : VW (LocState.heapMem (floc fs₁)) x wx
      px₁ = subst (λ r′ → VW r′ x wx) (sym (ch-heap CH)) px
      ax₁ : At (LocState.heapMem (floc fs₁)) i o₀ wx
      ax₁ = subst (λ r′ → At r′ i o₀ wx) (sym (ch-heap CH)) ax
      sa₁ : SlotsAt (LocState.stackMem (floc fs₁) cf) ((M ∸ wsz A) + area) wa
      sa₁ = slots-frame {LocState.stackMem (floc fs) cf} {LocState.stackMem (floc fs₁) cf} wa
              (λ k _ → ch-other CH cf (k + ((M ∸ wsz A) + area)) callee≢) sa
      seg₂ : Seg image (fpc fs₁) (argMv ++ viewMv)
      seg₂ = subst (λ z → Seg image z (argMv ++ viewMv)) (sym (ch-pc CH)) pro-seg
      nE = Once.LinCore.Moves.ln {FS} (wsz A) + suc (Once.LinCore.Moves.ln {FS} (wsz X))
      fin₂ : Σ FlatState (λ fs₂ → FlatSteps image nE fs₁ fs₂
               × CfgW (LocState.heapMem (floc fs₂)) (slot fs₂) φ′ (vw x []ᵉ ∥ a ∷ˢ []ˢ)
               × Ran nE [] [] (AllocState.next-heap-ref (falloc fs₁)) (budget φ′) fs₁ fs₂
               × (∀ y → budget φ′ ≤ y → slot fs₂ y ≡ slot fs₁ y))
           → _
      fin₂ (fs₂ , st₂ , C₂ , Rn , top) =
        _ , fs₂ , FlatSteps-++ st₁ st₂ ,
        record { h-pc  = trans (r-pc Rn) (trans (cong (nE +_) (ch-pc CH)) (trans (shuffle-v _ _ q) (sym start-pos)))
               ; h-run = trans (k-halt (r-keep Rn)) h₁
               ; h-cfg = C₂
               ; h-slots = trans (k-slots (r-keep Rn)) (ch-slots CH) } ,
        record { dh-ret    = trans (k-ret (r-keep Rn)) (ch-ret CH)
               ; dh-saved  = trans (k-saved (r-keep Rn)) (ch-saved CH)
               ; dh-frame  = trans (k-frame (r-keep Rn)) (ch-frame CH)
               ; dh-others = λ f′ y ne → trans (k-other (r-keep Rn) f′ y (λ e′ → ne (trans (sym (ch-frame CH)) (sym e′))))
                                               (ch-other CH f′ y ne)
               ; dh-area   = trans (top (sv₁ φ′) ≤-refl)
                               (subst (λ g → LocState.stackMem (floc fs₁) g (sv₁ φ′) ≡ just ap) (sym (ch-frame CH)) (ch-s₁ CH))
               ; dh-next   = trans (r-next Rn) (ch-next CH)

               ; dh-freed  = λ q → trans (keep-freed-eq (r-keep Rn) q) (cong (λ fr → fr q) (ch-freed CH))

               ; dh-bsize  = λ q lt → trans (k-size (r-keep Rn) q (subst (q <_) (sym (ch-next CH)) lt)) (cong (λ bs → bs q) (ch-size CH))
               ; dh-old    = λ hl lt′ f → trans (r-old Rn hl (subst (_ <_) (sym (ch-next CH)) lt′) f) (cong (λ h′ → h′ hl) (ch-heap CH))
               ; dh-inb    = λ I → r-inb Rn (inb-pt {fs} {fs₁} (λ hl → cong (λ h′ → h′ hl) (ch-heap CH)) (ch-next CH) (ch-size CH) I)
               ; dh-log    = trans (k-log (r-keep Rn)) (ch-log CH) }

  -- ★ from a many-use trampoline's frame (below the area's, `cf`): its save slot 0
  -- the area's pointer, the contents' address in `Output` (D444)
  call-core-h : ∀ {X A B} {κ : Key (bsig (just X) A B)} (p : (bsig (just X) A B , κ) ∈ allK U)
                  (cf : FrameSemantics.Frame FS) (area o₀ : ℕ) (i : Id) {x : MV X} {a : MV A} {fs} (wx wa : List W)
              → Seg image (fpc fs) (restore-input 0 ∷ instr-ctrl (c-call-fn (nameOf (idx p))) ∷ [])
              → LocState.halted (floc fs) ≡ false → 0 Data.Nat.< AllocState.frame-slots (falloc fs)
              → slot fs 0 ≡ just (SV-Ptr (AtStack cf area))
              → AllocState.current-frame (falloc fs) ≺ cf
              → readReg (LocState.regs (floc fs)) Output ≡ SV-Ptr (AtDynamic (cellLoc i o₀))
              → Registers.out-ok (LocState.regs (floc fs)) ≡ true
              → VW (LocState.heapMem (floc fs)) x wx → At (LocState.heapMem (floc fs)) i o₀ wx
              → VW (LocState.heapMem (floc fs)) a wa → SlotsAt (LocState.stackMem (floc fs) cf) (((wsz A ⊔ wsz B) ∸ wsz A) + area) wa
              → (∀ k → k Data.Nat.< wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) cf ((k + ((wsz A ⊔ wsz B) ∸ wsz A)) + area) ≡ true)
              → Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps image N fs fs′
                  × K.Here p whole (vw x []ᵉ ∥ a ∷ˢ []ˢ) fs′
                  × CalledH fs fs′ (suc (suc (fpc fs))) (fbudget (frameOf (blockᴵ κ))) (sv₁ (frameOf (blockᴵ κ))) (SV-Ptr (AtStack cf area))
  call-core-h {X} {A} {B} {κ} p cf area o₀ i {x} {a} {fs} wx wa seg h z0 s0 lt out oo px ax pa sa win =
    fin (call-in-h image fs 0 (SV-Ptr (AtStack cf area)) (SV-Ptr (AtDynamic (cellLoc i o₀))) (nameOf (idx p)) (e-fn (nameOf (idx p)))
           (CalleeV.q p) (fbudget (frameOf (blockᴵ κ))) (sv₁ (frameOf (blockᴵ κ))) (sv₂ (frameOf (blockᴵ κ)))
           (sv-ne (budget (frameOf (blockᴵ κ)))) s0 out oo seg (image-fn p) (CalleeV.entry-seg p) h
           z0 (sv₁<fb (frameOf (blockᴵ κ))) (sv₂<fb (frameOf (blockᴵ κ))))
    where
      cur = AllocState.current-frame (falloc fs)
      fin : Σ FlatState (λ fs₁ → FlatSteps image 6 fs fs₁ × CallInH fs fs₁ (fbudget (frameOf (blockᴵ κ))) (sv₁ (frameOf (blockᴵ κ)))
                (sv₂ (frameOf (blockᴵ κ))) (CalleeV.q p) (suc (suc (fpc fs))) (SV-Ptr (AtStack cf area)) (SV-Ptr (AtDynamic (cellLoc i o₀)))) → _
      fin (fs₁ , st₁ , CH) =
        call-core-g p cf area o₀ i wx wa 6 (suc (suc (fpc fs))) st₁ CH h
          (λ e → ≺-≢ (≺-trans (callee-below cur (fbudget (frameOf (blockᴵ κ)))) lt) e) px ax pa sa win

  -- ★ from a copy trampoline's frame: its own bottom the area (`lea-slot 0`), the view's pointer
  -- in a save slot `s` (the contents' address)
  call-core-c : ∀ {X A B} {κ : Key (bsig (just X) A B)} (p : (bsig (just X) A B , κ) ∈ allK U)
                  (s o₀ : ℕ) (i : Id) {x : MV X} {a : MV A} {fs} (wx wa : List W)
              → Seg image (fpc fs) (lea-slot 0 ∷ mov-to-input ∷ load-from-slot s ∷ instr-ctrl (c-call-fn (nameOf (idx p))) ∷ [])
              → LocState.halted (floc fs) ≡ false → 0 Data.Nat.< AllocState.frame-slots (falloc fs) → s Data.Nat.< AllocState.frame-slots (falloc fs)
              → slot fs s ≡ just (SV-Ptr (AtDynamic (cellLoc i o₀)))
              → VW (LocState.heapMem (floc fs)) x wx → At (LocState.heapMem (floc fs)) i o₀ wx
              → VW (LocState.heapMem (floc fs)) a wa → SlotsAt (slot fs) (((wsz A ⊔ wsz B) ∸ wsz A) + 0) wa
              → (∀ k → k Data.Nat.< wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) (AllocState.current-frame (falloc fs)) ((k + ((wsz A ⊔ wsz B) ∸ wsz A)) + 0) ≡ true)
              → Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps image N fs fs′
                  × K.Here p whole (vw x []ᵉ ∥ a ∷ˢ []ˢ) fs′
                  × CalledH fs fs′ (suc (suc (suc (suc (fpc fs))))) (fbudget (frameOf (blockᴵ κ))) (sv₁ (frameOf (blockᴵ κ)))
                            (SV-Ptr (AtStack (AllocState.current-frame (falloc fs)) 0))
  call-core-c {X} {A} {B} {κ} p s o₀ i {x} {a} {fs} wx wa seg h z0 ls sv px ax pa sa win =
    fin (call-in-c image fs s (SV-Ptr (AtDynamic (cellLoc i o₀))) (nameOf (idx p)) (e-fn (nameOf (idx p)))
           (CalleeV.q p) (fbudget (frameOf (blockᴵ κ))) (sv₁ (frameOf (blockᴵ κ))) (sv₂ (frameOf (blockᴵ κ)))
           (sv-ne (budget (frameOf (blockᴵ κ)))) sv seg (image-fn p) (CalleeV.entry-seg p) h
           z0 ls (sv₁<fb (frameOf (blockᴵ κ))) (sv₂<fb (frameOf (blockᴵ κ))))
    where
      cur = AllocState.current-frame (falloc fs)
      fin : Σ FlatState (λ fs₁ → FlatSteps image 8 fs fs₁ × CallInH fs fs₁ (fbudget (frameOf (blockᴵ κ))) (sv₁ (frameOf (blockᴵ κ)))
                (sv₂ (frameOf (blockᴵ κ))) (CalleeV.q p) (suc (suc (suc (suc (fpc fs))))) (SV-Ptr (AtStack cur 0)) (SV-Ptr (AtDynamic (cellLoc i o₀)))) → _
      fin (fs₁ , st₁ , CH) =
        call-core-g p cur 0 o₀ i wx wa 8 (suc (suc (suc (suc (fpc fs))))) st₁ CH h (callee-≢ cur (fbudget (frameOf (blockᴵ κ)))) px ax pa sa win
