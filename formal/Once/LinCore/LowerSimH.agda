-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.LowerSimH — plan 0.146 B1.4b, `LowerSim` layer (4),
-- continued: A ONE-SHOT TRAMPOLINE'S CELL PART (`open1`, D440). With the
-- cell in `Input1` and its first save slot `M`, the caller's area in its
-- second `suc M`: the cell's contents to the top of the frame `frame 0 M`,
-- the caller's argument after them, the cell freed. Then the operand's
-- words are the frame's top value, as in a block's frame.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool using (true)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (+-assoc; +-comm; +-suc; ≤-trans; <-≤-trans; ≤-reflexive; m≤m+n; m≤n+m)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Bool using (false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (heap-loc; mkHeapRef)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)

module Once.LinCore.LowerSimH
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; serial; Id; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Image.Configurations fmt bw using (Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; _∥_)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Layout fmt bw using (Frame; frame; budget; ws; module Frame)
open Frame using (EP; OP)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.LowerSim fmt ans bw using (module Sim)
open import Once.LinCore.LowerSimF fmt ans bw using (module SimF)
open import Once.LinCore.MoveCode using (mvPS)
import Once.LinCore.Moves

module SimH {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf
  open Sim {FS} U wordOf using (slots-def; slots-join; slots-frame; len-mvPS)
  open SimF {FS} U wordOf using (slots-movedP; cell-slots-at; at-def-o)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc; falloc; fpc)
  open FlatStepsAPI {FS} using (FlatSteps; step-at; FlatSteps-++)
  open import Once.LinCore.Moves {FS}
    using (Seg; Seg-++ˡ; Seg-++ʳ; slot; Fr; infr; mvPS-run; MovedP; module MovedP
          ; restore-step; free-step; freed-st; ran-free; ran-free-at; Ran; ranP; ran-trans; ran-regs; ran-pc; gate-stack)
  open MovedP using (p-pc; p-alloc; p-heap; p-halt; p-in; p-io; p-moved; p-rest; p-frame)
  open import Once.LinCore.Live fmt bw using (LiveB; live-gate)
  open Once.CCC.Machine.SMCore.AbstractExec {FS} using (freeMem-miss)
  open FlatMachine {FS} using (block-base?)

  private
    frame-eq : ∀ {f g x y} → AtStack {FS} f x ≡ AtStack g y → f ≡ g
    frame-eq refl = refl


  private
    import Data.Nat.Properties
    neq< : ∀ {x y} → x < y → ¬ y ≡ x
    neq< lt e = Data.Nat.Properties.<-irrefl (sym e) lt

    -- a slot below `lim` from `b`, `n` of them: it is below `lim`
    in-run : ∀ {k b n lim} → k < n → b + n ≤ lim → k + b < lim
    in-run {k} {b} {n} k< le = <-≤-trans (Data.Nat.Properties.+-monoˡ-< b k<) (≤-trans (≤-reflexive (+-comm n b)) le)

  -- ★ THE ONE-SHOT CELL PART: the contents, then the argument, the cell freed
  open1-sim : ∀ prog (fs : FlatState) (cfc : FrameSemantics.Frame FS) (area M Mc o fr : ℕ) {X A} {x : MV X} {a : MV A}
                (i : Id) (wx wa : List W)
            → wsz X + wsz A ≤ M
            → ¬ cfc ≡ AllocState.current-frame (falloc fs)
            → readReg (LocState.regs (floc fs)) Input1 ≡ cellPtr i
            → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
            → slot fs M ≡ just (cellPtr i) → slot fs (suc M) ≡ just (SV-Ptr (AtStack cfc area))
            → VW (LocState.heapMem (floc fs)) x wx → At (LocState.heapMem (floc fs)) i o wx
            → VW (LocState.heapMem (floc fs)) a wa → SlotsAt (LocState.stackMem (floc fs) cfc) ((Mc ∸ wsz A) + area) wa
            → (∀ k → k < wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) cfc ((k + (Mc ∸ wsz A)) + area) ≡ true)
            → Seg prog (fpc fs) (mvPS o (M ∸ (wsz X + wsz A)) (wsz X)
                                 ++ restore-input (suc M) ∷ mvPS (Mc ∸ wsz A) ((M ∸ (wsz X + wsz A)) + wsz X) (wsz A)
                                 ++ restore-input M ∷ instr-free-heap fr ∷ [])
            → LocState.halted (floc fs) ≡ false → suc M < Fr fs
            -- D470: the cell's block is live at the free's size, and neither value held shares it
            → LiveB (falloc fs) fr i → 0 < fr → (∀ j → 1 ≤ cnt x j + cnt a j → ¬ serial j ≡ serial i)
            → Σ FlatState λ fs′
                → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz X) + (1 + (Once.LinCore.Moves.ln {FS} (wsz A) + (1 + 1)))) fs fs′
                × CfgW (LocState.heapMem (floc fs′)) (slot fs′) (frame 0 M) ([]ᵉ ∥ mpair x a ∷ˢ []ˢ)
                × Ran (Once.LinCore.Moves.ln {FS} (wsz X) + (1 + (Once.LinCore.Moves.ln {FS} (wsz A) + (1 + 1)))) [] (serial i ∷ [])
                      (AllocState.next-heap-ref (falloc fs)) M fs fs′
  open1-sim prog fs cfc area M Mc o fr {X} {A} {x} {a} i wx wa le ne inp io eM eM′ px ax pa sa win seg h lM lv pos nd =
    after₁ (mvPS-run prog fs (AtDynamic (cellLoc i 0)) o a′ (wsz X) seg₁ h inp io def₁ (λ k _ → refl) (λ k k′ _ _ ()) (infr MleF b₁))
    where
      MleF : M ≤ Fr fs
      MleF = ≤-trans (Data.Nat.Properties.n≤1+n M) (Data.Nat.Properties.<⇒≤ lM)
      wX = wsz X ; wA = wsz A
      a′ = M ∸ (wX + wA)
      a′-top : a′ + (wX + wA) ≡ M
      a′-top = Data.Nat.Properties.m∸n+n≡m le
      b₁ : a′ + wX ≤ M
      b₁ = ≤-trans (Data.Nat.Properties.+-monoʳ-≤ a′ (m≤m+n wX wA)) (≤-reflexive a′-top)
      b₃ : (a′ + wX) + wA ≤ M
      b₃ = ≤-reflexive (trans (+-assoc a′ wX wA) a′-top)
      MV₁ = mvPS o a′ wX
      MV₃ = mvPS (Mc ∸ wA) (a′ + wX) wA
      seg₁ : Seg prog (fpc fs) MV₁
      seg₁ = Seg-++ˡ prog (fpc fs) MV₁ _ seg
      def₁ : ∀ k → k < wX → Σ W λ v → MemOps.readLoc {FS} (floc fs) (offsetLoc (AtDynamic (cellLoc i 0)) (k + o)) ≡ just v
      def₁ k k< = rd (at-def-o wx ax k (subst (k <_) (sym (vw-len px)) k<))
        where
          rd : Σ W (λ v → LocState.heapMem (floc fs) (cellLoc i (k + o)) ≡ just v)
             → Σ W λ v → MemOps.readLoc {FS} (floc fs) (offsetLoc (AtDynamic (cellLoc i 0)) (k + o)) ≡ just v
          rd (v , e) = v , trans (cong (λ z → LocState.heapMem (floc fs) (heap-loc (mkHeapRef (serial i)) z)) (Data.Nat.Properties.+-identityʳ (k + o))) e
      after₁ : Σ FlatState (λ fs₁ → FlatSteps prog (Once.LinCore.Moves.ln {FS} wX) fs fs₁ × MovedP fs fs₁ (AtDynamic (cellLoc i 0)) o a′ wX) → _
      after₁ (fs₁ , st₁ , M₁) = after₃ (mvPS-run prog fs₂ (AtStack cfc area) (Mc ∸ wA) (a′ + wX) wA seg₃ h₁ refl refl def₃
                                          (λ k k< → gate-stack (falloc fs₂) (k + (Mc ∸ wA)) cfc area
                                                      (subst (λ al → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} al) cfc ((k + (Mc ∸ wA)) + area) ≡ true)
                                                             (sym (p-alloc M₁)) (win k k<)))
                                          (λ k k′ _ _ e → ne₂ (frame-eq e))
                                          (infr (subst (M ≤_) (sym (cong AllocState.frame-slots (p-alloc M₁))) MleF) b₃))
        where
          h₁ : LocState.halted (floc fs₁) ≡ false
          h₁ = trans (p-halt M₁) h
          rest₁ : Seg prog (fpc fs₁) (restore-input (suc M) ∷ MV₃ ++ restore-input M ∷ instr-free-heap fr ∷ [])
          rest₁ = subst (λ z → Seg prog z (restore-input (suc M) ∷ MV₃ ++ restore-input M ∷ instr-free-heap fr ∷ []))
                    (trans (cong (fpc fs +_) (len-mvPS o a′ wX)) (trans (+-comm (fpc fs) _) (sym (p-pc M₁))))
                    (Seg-++ʳ prog (fpc fs) MV₁ _ seg)
          eM′₁ : slot fs₁ (suc M) ≡ just (SV-Ptr (AtStack cfc area))
          eM′₁ = trans (p-rest M₁ (suc M) (λ k k< → neq< (<-≤-trans (in-run k< b₁) (Data.Nat.Properties.n≤1+n M)))) eM′
          fs₂ = record fs₁ { floc = record (floc fs₁) { regs = writeReg (LocState.regs (floc fs₁)) Input1 (SV-Ptr (AtStack cfc area)) }
                           ; fpc = suc (fpc fs₁) }
          ne₂ : ¬ AllocState.current-frame (falloc fs₂) ≡ cfc
          ne₂ e = ne (trans (sym e) (cong AllocState.current-frame (p-alloc M₁)))
          seg₃ : Seg prog (fpc fs₂) MV₃
          seg₃ = Seg-++ˡ prog (fpc fs₂) MV₃ _ (proj₂ rest₁)
          sa₂ : SlotsAt (LocState.stackMem (floc fs₂) cfc) ((Mc ∸ wA) + area) wa
          sa₂ = slots-frame {LocState.stackMem (floc fs) cfc} {LocState.stackMem (floc fs₂) cfc} wa
                  (λ k _ → p-frame M₁ cfc (k + ((Mc ∸ wA) + area)) ne) sa
          def₃ : ∀ k → k < wA → Σ W λ v → MemOps.readLoc {FS} (floc fs₂) (offsetLoc (AtStack cfc area) (k + (Mc ∸ wA))) ≡ just v
          def₃ k k< = rd (slots-def wa sa₂ k (subst (k <_) (sym (vw-len pa)) k<))
            where
              rd : Σ W (λ v → LocState.stackMem (floc fs₂) cfc (k + ((Mc ∸ wA) + area)) ≡ just v)
                 → Σ W λ v → MemOps.readLoc {FS} (floc fs₂) (offsetLoc (AtStack cfc area) (k + (Mc ∸ wA))) ≡ just v
              rd (v , e) = v , trans (cong (LocState.stackMem (floc fs₂) cfc) (+-assoc k (Mc ∸ wA) area)) e
          after₃ : Σ FlatState (λ fs₃ → FlatSteps prog (Once.LinCore.Moves.ln {FS} wA) fs₂ fs₃ × MovedP fs₂ fs₃ (AtStack cfc area) (Mc ∸ wA) (a′ + wX) wA) → _
          after₃ (fs₃ , st₃ , M₃) =
            fs₅ ,
            FlatSteps-++ st₁ (step-at fs₂ (h₁ , proj₁ rest₁) (restore-step fs₁ (suc M) (subst (suc M <_) (sym (cong AllocState.frame-slots (p-alloc M₁))) lM) eM′₁)
              (FlatSteps-++ st₃ (step-at fs₄ (h₃ , proj₁ rest₃) (restore-step fs₃ M (subst (M <_) (sym (cong AllocState.frame-slots (trans (p-alloc M₃) (p-alloc M₁)))) (Data.Nat.Properties.<-trans (Data.Nat.Properties.n<1+n M) lM)) eM₃)
                (step-at fs₅ (h₃ , proj₁ (proj₂ rest₃)) (free-step fs₄ fr gate₄ refl) FlatStepsAPI.[])))) ,
            record { c-env = tt
                   ; c-stk = ((wx ++ wa , vpair (vw-frame (subst (λ r → VW r x wx) (sym hp) px) (λ j k c → miss j k (nd j (≤-trans c (m≤m+n (cnt x j) (cnt a j))))))
                                                (vw-frame (subst (λ r → VW r a wa) (sym hp) pa) (λ j k c → miss j k (nd j (≤-trans c (m≤n+m (cnt a j) (cnt x j))))))
                             , subst (λ z → SlotsAt (slot fs₃) z (wx ++ wa)) (cong (M ∸_) (sym (Data.Nat.Properties.+-identityʳ (wX + wA)))) both) , tt)
                   ; c-efit = z≤n
                   ; c-sfit = ≤-trans (≤-reflexive (Data.Nat.Properties.+-identityʳ (wX + wA))) le } ,
            ran-trans (ranP M₁ b₁) (ran-trans (ran-regs _) (ran-trans (ranP M₃ b₃) (ran-trans (ran-regs _) (ran-free fs₄))))
            where
              h₃ : LocState.halted (floc fs₃) ≡ false
              h₃ = trans (p-halt M₃) h₁
              rest₃ : Seg prog (fpc fs₃) (restore-input M ∷ instr-free-heap fr ∷ [])
              rest₃ = subst (λ z → Seg prog z (restore-input M ∷ instr-free-heap fr ∷ []))
                        (trans (cong (fpc fs₂ +_) (len-mvPS (Mc ∸ wA) (a′ + wX) wA)) (trans (+-comm (fpc fs₂) _) (sym (p-pc M₃))))
                        (Seg-++ʳ prog (fpc fs₂) MV₃ _ (proj₂ rest₁))
              eM₃ : slot fs₃ M ≡ just (cellPtr i)
              eM₃ = trans (p-rest M₃ M (λ k k< → neq< (in-run k< b₃)))
                          (trans (p-rest M₁ M (λ k k< → neq< (in-run k< b₁))) eM)
              fs₄ = record fs₃ { floc = record (floc fs₃) { regs = writeReg (LocState.regs (floc fs₃)) Input1 (cellPtr i) } ; fpc = suc (fpc fs₃) }
              fs₅ = freed-st fs₄
              -- the gate: `Input1` the cell's pointer, the allocator as it was
              gate₄ : block-base? fr (readReg (LocState.regs (floc fs₄)) Input1) (falloc fs₄) ≡ true
              gate₄ = subst (λ al → block-base? fr (cellPtr i) al ≡ true) (sym (trans (p-alloc M₃) (p-alloc M₁)))
                        (live-gate (falloc fs) i pos lv)
              -- the cleared block is neither value's
              miss : ∀ j k → ¬ serial j ≡ serial i → LocState.heapMem (floc fs₅) (cellLoc j k) ≡ LocState.heapMem (floc fs₃) (cellLoc j k)
              miss j k ne = freeMem-miss (LocState.heapMem (floc fs₃)) (cellLoc i 0) (serial i) (cellLoc j k) ne refl
              hp : LocState.heapMem (floc fs₃) ≡ LocState.heapMem (floc fs)
              hp = trans (p-heap M₃) (p-heap M₁)
              sx : SlotsAt (slot fs₃) a′ wx
              sx = slots-frame {slot fs₁} {slot fs₃} wx
                     (λ k k< → p-rest M₃ (k + a′) (λ k′ k′< e → Data.Nat.Properties.<-irrefl e
                        (<-≤-trans (Data.Nat.Properties.+-monoˡ-< a′ (subst (k <_) (vw-len px) k<))
                          (≤-trans (≤-reflexive (+-comm wX a′)) (m≤n+m (a′ + wX) k′)))))
                     (cell-slots-at wx (subst (MovedP fs fs₁ (AtDynamic (cellLoc i 0)) o a′) (sym (vw-len px)) M₁) ax)
              sa₃ : SlotsAt (slot fs₃) (a′ + wX) wa
              sa₃ = slots-movedP wa (subst (MovedP fs₂ fs₃ (AtStack cfc area) (Mc ∸ wA) (a′ + wX)) (sym (vw-len pa)) M₃) sa₂
              both : SlotsAt (slot fs₃) a′ (wx ++ wa)
              both = slots-join wx wa sx (subst (λ z → SlotsAt (slot fs₃) z wa) (trans (+-comm a′ wX) (cong (_+ a′) (sym (vw-len px)))) sa₃)

  -- ★ AN OBSERVATION'S CELL PART (`nopen`, D440): the contents to the top of
  -- the frame `frame 0 M`, the cell freed (no argument from the caller)
  open0-sim : ∀ prog (fs : FlatState) (M o fr : ℕ) {X} {x : MV X} (i : Id) (wx : List W)
            → wsz X ≤ M
            → readReg (LocState.regs (floc fs)) Input1 ≡ cellPtr i
            → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
            → slot fs M ≡ just (cellPtr i)
            → VW (LocState.heapMem (floc fs)) x wx → At (LocState.heapMem (floc fs)) i o wx
            → Seg prog (fpc fs) (mvPS o (M ∸ wsz X) (wsz X) ++ restore-input M ∷ instr-free-heap fr ∷ [])
            → LocState.halted (floc fs) ≡ false → M < Fr fs
            -- D470: the cell's block is live at the free's size, and the value held does not share it
            → LiveB (falloc fs) fr i → 0 < fr → (∀ j → 1 ≤ cnt x j → ¬ serial j ≡ serial i)
            → Σ FlatState λ fs′
                → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz X) + (1 + 1)) fs fs′
                × CfgW (LocState.heapMem (floc fs′)) (slot fs′) (frame 0 M) ([]ᵉ ∥ x ∷ˢ []ˢ)
                × Ran (Once.LinCore.Moves.ln {FS} (wsz X) + (1 + 1)) [] (serial i ∷ []) (AllocState.next-heap-ref (falloc fs)) M fs fs′
  open0-sim prog fs M o fr {X} {x} i wx le inp io eM px ax seg h lM lv pos nd =
    after₁ (mvPS-run prog fs (AtDynamic (cellLoc i 0)) o a′ (wsz X) seg₁ h inp io def₁ (λ k _ → refl) (λ k k′ _ _ ()) (infr (Data.Nat.Properties.<⇒≤ lM) b₁))
    where
      wX = wsz X
      a′ = M ∸ wX
      b₁ : a′ + wX ≤ M
      b₁ = ≤-reflexive (Data.Nat.Properties.m∸n+n≡m le)
      MV₁ = mvPS o a′ wX
      seg₁ : Seg prog (fpc fs) MV₁
      seg₁ = Seg-++ˡ prog (fpc fs) MV₁ _ seg
      def₁ : ∀ k → k < wX → Σ W λ v → MemOps.readLoc {FS} (floc fs) (offsetLoc (AtDynamic (cellLoc i 0)) (k + o)) ≡ just v
      def₁ k k< = rd (at-def-o wx ax k (subst (k <_) (sym (vw-len px)) k<))
        where
          rd : Σ W (λ v → LocState.heapMem (floc fs) (cellLoc i (k + o)) ≡ just v)
             → Σ W λ v → MemOps.readLoc {FS} (floc fs) (offsetLoc (AtDynamic (cellLoc i 0)) (k + o)) ≡ just v
          rd (v , e) = v , trans (cong (λ z → LocState.heapMem (floc fs) (heap-loc (mkHeapRef (serial i)) z)) (Data.Nat.Properties.+-identityʳ (k + o))) e
      after₁ : Σ FlatState (λ fs₁ → FlatSteps prog (Once.LinCore.Moves.ln {FS} wX) fs fs₁ × MovedP fs fs₁ (AtDynamic (cellLoc i 0)) o a′ wX) → _
      after₁ (fs₁ , st₁ , M₁) =
        fs₃ ,
        FlatSteps-++ st₁ (step-at fs₂ (h₁ , proj₁ rest₁) (restore-step fs₁ M (subst (M <_) (sym (cong AllocState.frame-slots (p-alloc M₁))) lM) eM₁)
          (step-at fs₃ (h₁ , proj₁ (proj₂ rest₁)) (free-step fs₂ fr gate₂ refl) FlatStepsAPI.[])) ,
        record { c-env = tt
               ; c-stk = ((wx , vw-frame (subst (λ r → VW r x wx) (sym hp) px) (λ j k c → miss j k (nd j c))
                          , subst (λ z → SlotsAt (slot fs₁) z wx) (cong (M ∸_) (sym (Data.Nat.Properties.+-identityʳ wX))) sx) , tt)
               ; c-efit = z≤n
               ; c-sfit = ≤-trans (≤-reflexive (Data.Nat.Properties.+-identityʳ wX)) le } ,
        ran-trans (ranP M₁ b₁) (ran-trans (ran-regs _) (ran-free fs₂))
        where
          h₁ : LocState.halted (floc fs₁) ≡ false
          h₁ = trans (p-halt M₁) h
          rest₁ : Seg prog (fpc fs₁) (restore-input M ∷ instr-free-heap fr ∷ [])
          rest₁ = subst (λ z → Seg prog z (restore-input M ∷ instr-free-heap fr ∷ []))
                    (trans (cong (fpc fs +_) (len-mvPS o a′ wX)) (trans (+-comm (fpc fs) _) (sym (p-pc M₁))))
                    (Seg-++ʳ prog (fpc fs) MV₁ _ seg)
          eM₁ : slot fs₁ M ≡ just (cellPtr i)
          eM₁ = trans (p-rest M₁ M (λ k k< → neq< (in-run k< b₁))) eM
          fs₂ = record fs₁ { floc = record (floc fs₁) { regs = writeReg (LocState.regs (floc fs₁)) Input1 (cellPtr i) } ; fpc = suc (fpc fs₁) }
          fs₃ = freed-st fs₂
          gate₂ : block-base? fr (readReg (LocState.regs (floc fs₂)) Input1) (falloc fs₂) ≡ true
          gate₂ = subst (λ al → block-base? fr (cellPtr i) al ≡ true) (sym (p-alloc M₁)) (live-gate (falloc fs) i pos lv)
          miss : ∀ j k → ¬ serial j ≡ serial i → LocState.heapMem (floc fs₃) (cellLoc j k) ≡ LocState.heapMem (floc fs₁) (cellLoc j k)
          miss j k ne = freeMem-miss (LocState.heapMem (floc fs₁)) (cellLoc i 0) (serial i) (cellLoc j k) ne refl
          hp : LocState.heapMem (floc fs₁) ≡ LocState.heapMem (floc fs)
          hp = p-heap M₁
          sx : SlotsAt (slot fs₁) a′ wx
          sx = cell-slots-at wx (subst (MovedP fs fs₁ (AtDynamic (cellLoc i 0)) o a′) (sym (vw-len px)) M₁) ax

  -- ★ a free trampoline's cell part (D436, `fopen`): the cell from its save
  -- slot `M`, its contents into the frame's slots below `M`, the cell freed
  fopen-sim : ∀ prog (fs : FlatState) (M o fr : ℕ) {X} {x : MV X} (i : Id) (wx : List W)
            → wsz X ≤ M
            → slot fs M ≡ just (cellPtr i)
            → VW (LocState.heapMem (floc fs)) x wx → At (LocState.heapMem (floc fs)) i o wx
            → Seg prog (fpc fs) (restore-input M ∷ mvPS o (M ∸ wsz X) (wsz X) ++ instr-free-heap fr ∷ [])
            → LocState.halted (floc fs) ≡ false → M < Fr fs
            -- D470: the cell's block is live at the free's size, and the value held does not share it
            → LiveB (falloc fs) fr i → 0 < fr → (∀ j → 1 ≤ cnt x j → ¬ serial j ≡ serial i)
            → Σ FlatState λ fs′
                → FlatSteps prog (1 + (Once.LinCore.Moves.ln {FS} (wsz X) + 1)) fs fs′
                × CfgW (LocState.heapMem (floc fs′)) (slot fs′) (frame 0 M) ([]ᵉ ∥ x ∷ˢ []ˢ)
                × Ran (1 + (Once.LinCore.Moves.ln {FS} (wsz X) + 1)) [] (serial i ∷ []) (AllocState.next-heap-ref (falloc fs)) M fs fs′
  fopen-sim prog fs M o fr {X} {x} i wx le eM px ax seg h lM lv pos nd =
    after₁ (mvPS-run prog fs₁ (AtDynamic (cellLoc i 0)) o a′ (wsz X) seg₁ h refl refl def₁ (λ k _ → refl) (λ k k′ _ _ ()) (infr (Data.Nat.Properties.<⇒≤ lM) b₁))
    where
      wX = wsz X
      a′ = M ∸ wX
      b₁ : a′ + wX ≤ M
      b₁ = ≤-reflexive (Data.Nat.Properties.m∸n+n≡m le)
      MV₁ = mvPS o a′ wX
      fs₁ = record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Input1 (cellPtr i) } ; fpc = suc (fpc fs) }
      seg₁ : Seg prog (fpc fs₁) MV₁
      seg₁ = Seg-++ˡ prog (fpc fs₁) MV₁ _ (proj₂ seg)
      def₁ : ∀ k → k < wX → Σ W λ v → MemOps.readLoc {FS} (floc fs₁) (offsetLoc (AtDynamic (cellLoc i 0)) (k + o)) ≡ just v
      def₁ k k< = rd (at-def-o wx ax k (subst (k <_) (sym (vw-len px)) k<))
        where
          rd : Σ W (λ v → LocState.heapMem (floc fs) (cellLoc i (k + o)) ≡ just v)
             → Σ W λ v → MemOps.readLoc {FS} (floc fs₁) (offsetLoc (AtDynamic (cellLoc i 0)) (k + o)) ≡ just v
          rd (v , e) = v , trans (cong (λ z → LocState.heapMem (floc fs) (heap-loc (mkHeapRef (serial i)) z)) (Data.Nat.Properties.+-identityʳ (k + o))) e
      after₁ : Σ FlatState (λ fs₂ → FlatSteps prog (Once.LinCore.Moves.ln {FS} wX) fs₁ fs₂ × MovedP fs₁ fs₂ (AtDynamic (cellLoc i 0)) o a′ wX) → _
      after₁ (fs₂ , st₁ , M₁) =
        fs₃ ,
        step-at fs₁ (h , proj₁ seg) (restore-step fs M lM eM)
          (FlatSteps-++ st₁ (step-at fs₃ (h₂ , proj₁ rest₁) (free-step fs₂ fr gate₂ (p-io M₁)) FlatStepsAPI.[])) ,
        record { c-env = tt
               ; c-stk = ((wx , vw-frame (subst (λ r → VW r x wx) (sym hp) px) (λ j k c → miss j k (nd j c))
                          , subst (λ z → SlotsAt (slot fs₂) z wx) (cong (M ∸_) (sym (Data.Nat.Properties.+-identityʳ wX))) sx) , tt)
               ; c-efit = z≤n
               ; c-sfit = ≤-trans (≤-reflexive (Data.Nat.Properties.+-identityʳ wX)) le } ,
        ran-trans (ran-regs _) (ran-trans (ranP M₁ b₁) (ran-free-at fs₂ (p-in M₁)))
        where
          h₂ : LocState.halted (floc fs₂) ≡ false
          h₂ = trans (p-halt M₁) h
          rest₁ : Seg prog (fpc fs₂) (instr-free-heap fr ∷ [])
          rest₁ = subst (λ z → Seg prog z (instr-free-heap fr ∷ []))
                    (trans (cong (fpc fs₁ +_) (len-mvPS o a′ wX)) (trans (+-comm (fpc fs₁) _) (sym (p-pc M₁))))
                    (Seg-++ʳ prog (fpc fs₁) MV₁ _ (proj₂ seg))
          fs₃ = freed-st fs₂
          gate₂ : block-base? fr (readReg (LocState.regs (floc fs₂)) Input1) (falloc fs₂) ≡ true
          gate₂ = subst₂ (λ w al → block-base? fr w al ≡ true) (sym (p-in M₁)) (sym (p-alloc M₁)) (live-gate (falloc fs) i pos lv)
          miss : ∀ j k → ¬ serial j ≡ serial i → LocState.heapMem (floc fs₃) (cellLoc j k) ≡ LocState.heapMem (floc fs₂) (cellLoc j k)
          miss j k ne = trans (cong (λ w → Once.CCC.Machine.SMCore.AbstractExec.freeMem {FS} w (LocState.heapMem (floc fs₂)) (cellLoc j k)) (p-in M₁))
                              (freeMem-miss (LocState.heapMem (floc fs₂)) (cellLoc i 0) (serial i) (cellLoc j k) ne refl)
          hp : LocState.heapMem (floc fs₂) ≡ LocState.heapMem (floc fs)
          hp = p-heap M₁
          sx : SlotsAt (slot fs₂) a′ wx
          sx = cell-slots-at wx (subst (MovedP fs₁ fs₂ (AtDynamic (cellLoc i 0)) o a′) (sym (vw-len px)) M₁) ax
