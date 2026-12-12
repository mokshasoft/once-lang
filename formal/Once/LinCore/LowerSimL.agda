-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.LowerSimL — plan 0.157 S2 step 7, D513 (2): `LowerSim`
-- continued, the LIST COPY LOOP (`CopyLoop.copyLoop`) on the flat machine.
-- First its pieces, each a short straight run over the scratch slots and
-- one node's block: a slot moved, a tag set, a node read into the buffer,
-- the buffer written into a node, a fresh cell made from the buffer, and the
-- control steps (a label, a jump, a branch on a node's tag). Then the two
-- loops, by induction on the list: down the spine reversing its links
-- (`CopySpine.Rv`), back up restoring them while the copy grows from its
-- tail (post-order, `Core.Values.copy`'s).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n; _⊔_; _<ᵇ_)
import Data.Nat.Properties
open import Data.Nat.Properties using (+-comm; ≤-trans; <-≤-trans; m≤n+m; m≤m+n; +-identityʳ)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)
open import Function using (case_of_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
  using ( StoredValue; SV-Ptr; SV-Tag; readReg; writeReg; Input1; Output; offsetLoc; AbstractTrace
        ; instr-ctrl; c-label; c-jmp; c-branch-tag-zero; store-at-slot; restore-input; mov-to-input; mov-to-output
        ; instr-alloc-heap; instr-load-tag-lit
        ; module LocState; module AllocState; module MemOps; module ExecFinal)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef)

module Once.LinCore.LowerSimL
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.FlatTypes using (⟦_⟧b)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.LowerSim fmt ans bw using (module Sim)
open import Once.LinCore.MoveCode using (mvPS; mvSP; mvSS)

module SimL {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf
  open Sim {FS} U wordOf using (cell-slots; at-def; slots-def; slots-frame; <ᵇ-true; len-mvPS; len-mvSP)
  open import Once.LinCore.Moves {FS}
    using ( Seg; Seg-++ˡ; Seg-++ʳ; slot; Fr; InFr; mkInFr; infr; ln; mvPS-run; mvSP-run; mvSS-run
          ; MovedP; module MovedP; MovedW; module MovedW; MovedS; module MovedS
          ; Keep; keep-refl; keep-trans; keepS; keepP; keepW; keep-regs; keep-store; keep-pc
          ; restore-step; store-step; tag-step; mov-in-step; mov-out-step; alloc-step; InBlk; inb-write
          ; store-same; store-other; Ran; ran-trans; ran-heap; ran-regs; ran-store; ranW; fresh-block)
  open InFr using (in-fr)
  open import Once.CCC.Machine.Flat using (module FlatMachine)
  open FlatMachine {FS} using (FlatState; fetch; find-label; do-jump; module FlatState)
  open FlatState using (floc; falloc; fpc)
  open LocState using (heapMem; regs; halted)
  open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
  open FlatStepsAPI {FS} using (FlatSteps; step-at; FlatSteps-++; flat-label; flat-jmp; flat-tag-branch-yes; flat-tag-branch-not)

  ----------------------------------------------------------------------
  -- 1. A STRAIGHT PIECE: what every piece keeps.
  ----------------------------------------------------------------------

  -- a piece of `n` code words that leaves the allocation state and the heap
  record Same (n : ℕ) (fs fs′ : FlatState) : Set where
    field
      s-pc    : fpc fs′ ≡ n + fpc fs
      s-keep  : Keep [] fs fs′
      s-alloc : falloc fs′ ≡ falloc fs
      s-heap  : heapMem (floc fs′) ≡ heapMem (floc fs)
  open Same

  ----------------------------------------------------------------------
  -- 2. THE PIECES.
  ----------------------------------------------------------------------

  module Steps (prog : AbstractTrace) where

    -- ★ one slot's word to another
    mv1 : ∀ (fs : FlatState) x y {v} → Seg prog (fpc fs) (mvSS x y 1) → halted (floc fs) ≡ false
        → x < Fr fs → y < Fr fs → slot fs x ≡ just v
        → Σ FlatState λ fs′ → FlatSteps prog 2 fs fs′ × Same 2 fs fs′
            × slot fs′ y ≡ just v × (∀ z → ¬ z ≡ y → slot fs′ z ≡ slot fs z)
            × readReg (regs (floc fs′)) Input1 ≡ readReg (regs (floc fs)) Input1
    mv1 fs x y {v} s h x< y< e = case mvSS-run prog fs x y 1 s h (fr1 x<) (fr1 y<) (λ { zero _ → v , e ; (suc k) (s≤s ()) }) (λ { _ (suc k′) _ (s≤s ()) }) of λ where
        (fs′ , st , M) → fs′ , st
                       , record { s-pc = MovedS.m-pc M ; s-keep = keepS M ; s-alloc = MovedS.m-alloc M ; s-heap = MovedS.m-heap M }
                       , trans (MovedS.m-moved M 0 (s≤s z≤n)) e
                       , (λ z ne → MovedS.m-rest M z (λ { zero _ eq → ne eq ; (suc k) (s≤s ()) _ }))
                       , MovedS.m-in M
      where
        fr1 : ∀ {z} → z < Fr fs → InFr fs z 1
        fr1 {z} lt = infr {hi = suc z} lt (Data.Nat.Properties.≤-reflexive (+-comm z 1))

    -- ★ a tag into a slot
    tag1 : ∀ (fs : FlatState) k y → Seg prog (fpc fs) (instr-load-tag-lit k ∷ store-at-slot y ∷ []) → halted (floc fs) ≡ false
         → y < Fr fs
         → Σ FlatState λ fs′ → FlatSteps prog 2 fs fs′ × Same 2 fs fs′
             × slot fs′ y ≡ just (SV-Tag k) × (∀ z → ¬ z ≡ y → slot fs′ z ≡ slot fs z)
             × readReg (regs (floc fs′)) Input1 ≡ readReg (regs (floc fs)) Input1
    tag1 fs k y (f₁ , f₂ , _) h y< =
      fs₂ , step-at fs₁ (h , f₁) (tag-step fs k) (step-at fs₂ (h , f₂) (store-step fs₁ y y< refl) FlatStepsAPI.[])
      , record { s-pc = refl ; s-keep = keep-trans (keep-regs _ _) (keep-store fs₁ y _) ; s-alloc = refl ; s-heap = refl }
      , store-same (floc fs₁) cf y _
      , (λ z ne → store-other (floc fs₁) cf y _ z (λ e → ne (sym e)))
      , refl
      where
        cf = AllocState.current-frame (falloc fs)
        fs₁ = record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) Output (SV-Tag k) } ; fpc = suc (fpc fs) }
        fs₂ = record fs₁ { floc = MemOps.writeLoc {FS} (floc fs₁) (AtStack cf y) (SV-Tag k) ; fpc = suc (fpc fs₁) }

    -- the pointer register, at a cell's block: its words at offsets
    private
      off≡ : ∀ i k → offsetLoc (AtDynamic {FS} (cellLoc i 0)) (k + 0) ≡ AtDynamic (cellLoc i k)
      off≡ i k = cong (λ z → AtDynamic (heap-loc (mkHeapRef (serial i)) z))
                      (trans (+-identityʳ (k + 0)) (+-identityʳ k))

      sfx : ∀ n p → n + suc p ≡ suc (n + p)
      sfx n p = Data.Nat.Properties.+-suc n p

    -- ★ a node's words into the buffer `b…`
    rd1 : ∀ (fs : FlatState) x b wl {i} (w : List W) → Seg prog (fpc fs) (restore-input x ∷ mvPS 0 b wl)
        → halted (floc fs) ≡ false → x < Fr fs → slot fs x ≡ just (cellPtr i)
        → At (heapMem (floc fs)) i 0 w → length w ≡ wl → InFr fs b wl
        → Σ FlatState λ fs′ → FlatSteps prog (suc (ln wl)) fs fs′ × Same (suc (ln wl)) fs fs′
            × SlotsAt (slot fs′) b w × (∀ z → (∀ k → k < wl → ¬ z ≡ k + b) → slot fs′ z ≡ slot fs z)
            × readReg (regs (floc fs′)) Input1 ≡ cellPtr i
    rd1 fs x b wl {i} w (f₀ , s) h x< ex a len fr =
      case mvPS-run prog fs₁ loc 0 b wl s h refl refl def (λ k _ → refl) (λ k k′ _ _ ()) (mkInFr (in-fr fr)) of λ where
        (fs′ , st , P) → fs′ , step-at fs₁ (h , f₀) (restore-step fs x x< ex) st
                       , record { s-pc = trans (MovedP.p-pc P) (sfx (ln wl) (fpc fs)) ; s-keep = keep-trans (keep-regs _ _) (keepP P)
                                ; s-alloc = MovedP.p-alloc P ; s-heap = MovedP.p-heap P }
                       , cell-slots w P a len
                       , MovedP.p-rest P
                       , MovedP.p-in P
      where
        loc = AtDynamic {FS} (cellLoc i 0)
        fs₁ = record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) Input1 (cellPtr i) } ; fpc = suc (fpc fs) }
        def : ∀ k → k < wl → Σ W λ v → MemOps.readLoc {FS} (floc fs₁) (offsetLoc loc (k + 0)) ≡ just v
        def k k< = case at-def w a k (subst (k <_) (sym len) k<) of λ where
          (v , ev) → v , trans (cong (MemOps.readLoc {FS} (floc fs)) (off≡ i k)) (trans (cong (λ z → heapMem (floc fs) (cellLoc i z)) (sym (+-identityʳ k))) ev)

    -- the buffer's words, now a node's
    private
      at-of : ∀ {fs fs′ : FlatState} {i b n} (w : List W) → MovedW fs fs′ (AtDynamic (cellLoc i 0)) b 0 n
            → SlotsAt (slot fs) b w → length w ≡ n → At (heapMem (floc fs′)) i 0 w
      at-of {fs} {fs′} {i} {b} {n} w M sa refl = go w 0 sa (λ k k< → MovedW.w-moved M k k<)
        where
          go : ∀ (v : List W) j → SlotsAt (slot fs) (j + b) v
             → (∀ k → k < j + length v → MemOps.readLoc {FS} (floc fs′) (offsetLoc (AtDynamic (cellLoc i 0)) (k + 0)) ≡ slot fs (k + b))
             → At (heapMem (floc fs′)) i j v
          go []      j sa hh = tt
          go (x ∷ v) j (e , sa) hh =
            trans (sym (cong (MemOps.readLoc {FS} (floc fs′)) (off≡ i j))) (trans (hh j (subst (j <_) (sym (sfx j (length v))) (s≤s (m≤m+n j (length v))))) e) ,
            go v (suc j) sa (λ k k< → hh k (subst (k <_) (sym (sfx j (length v))) k<))

    -- ★ the buffer `b…` into a node's block (a cell the copy restores before its step ends)
    wr1 : ∀ (fs : FlatState) x b wl {i} (w : List W) → Seg prog (fpc fs) (restore-input x ∷ mvSP b 0 wl)
        → halted (floc fs) ≡ false → x < Fr fs → slot fs x ≡ just (cellPtr i)
        → SlotsAt (slot fs) b w → length w ≡ wl → InFr fs b wl
        → wl ≤ AllocState.block-size (falloc fs) (serial i) → AllocState.freed (falloc fs) (serial i) ≡ false
        → serial i < AllocState.next-heap-ref (falloc fs)
        → Σ FlatState λ fs′ → FlatSteps prog (suc (ln wl)) fs fs′ × fpc fs′ ≡ suc (ln wl) + fpc fs × Keep [] fs fs′
            × falloc fs′ ≡ falloc fs × At (heapMem (floc fs′)) i 0 w
            × (∀ hl → (∀ k → k < wl → ¬ hl ≡ cellLoc i k) → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
            × (∀ z → slot fs′ z ≡ slot fs z) × readReg (regs (floc fs′)) Input1 ≡ cellPtr i
    wr1 fs x b wl {i} w (f₀ , s) h x< ex sa len fr bs nf lt =
      case mvSP-run prog fs₁ loc b 0 wl s h refl refl def (λ k _ → refl) ib nf (λ k k′ _ _ ()) (mkInFr (in-fr fr)) of λ where
        (fs′ , st , M) → fs′ , step-at fs₁ (h , f₀) (restore-step fs x x< ex) st
                       , trans (MovedW.w-pc M) (sfx (ln wl) (fpc fs))
                       , keep-trans (keep-regs _ _) (keepW M (λ f z ne k k< ()) (inb-write (serial i) M lt bnd))
                       , MovedW.w-alloc M
                       , at-of w M sa len
                       , (λ hl ne → MovedW.w-rest M (AtDynamic hl) (λ k k< e → ne k k< (unDyn (trans e (off≡ i k)))))
                       , (λ z → trans (cong (λ al → LocState.stackMem (floc fs′) (AllocState.current-frame al) z) (MovedW.w-alloc M))
                                      (MovedW.w-rest M (AtStack (AllocState.current-frame (falloc fs)) z) (λ k k< ())))
                       , MovedW.w-in M
      where
        loc = AtDynamic {FS} (cellLoc i 0)
        fs₁ = record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) Input1 (cellPtr i) } ; fpc = suc (fpc fs) }
        def : ∀ k → k < wl → Σ W λ v → slot fs₁ (k + b) ≡ just v
        def k k< = slots-def w sa k (subst (k <_) (sym len) k<)
        bnd : ∀ k → k < wl → (k + 0) < AllocState.block-size (falloc fs₁) (serial i)
        bnd k k< = <-≤-trans (subst (_< wl) (sym (+-identityʳ k)) k<) bs
        ib : ∀ k → k < wl → ExecFinal.in-block? {FS} (AllocState.block-size (falloc fs₁)) (offsetLoc loc (k + 0)) ≡ true
        ib k k< = <ᵇ-true (subst (_< AllocState.block-size (falloc fs) (serial i)) (sym (+-identityʳ (k + 0))) (bnd k k<))
        unDyn : ∀ {h₁ h₂ : HeapLocation} → AtDynamic {FS} h₁ ≡ AtDynamic h₂ → h₁ ≡ h₂
        unDyn refl = refl

    -- ★ a label: the pc moves on
    lab1 : ∀ (fs : FlatState) L → Seg prog (fpc fs) (instr-ctrl (c-label L) ∷ []) → halted (floc fs) ≡ false
         → Σ FlatState λ fs′ → FlatSteps prog 1 fs fs′ × Same 1 fs fs′ × (∀ z → slot fs′ z ≡ slot fs z)
             × readReg (regs (floc fs′)) Input1 ≡ readReg (regs (floc fs)) Input1
    lab1 fs L (f₀ , _) h =
      record fs { fpc = suc (fpc fs) } , step-at _ (h , f₀) (flat-label prog fs L) FlatStepsAPI.[]
      , record { s-pc = refl ; s-keep = keep-pc _ ; s-alloc = refl ; s-heap = refl } , (λ _ → refl) , refl

    -- ★ a jump: the pc at the label
    jmp1 : ∀ (fs : FlatState) L {q} → Seg prog (fpc fs) (instr-ctrl (c-jmp L) ∷ []) → halted (floc fs) ≡ false
         → find-label prog L ≡ just q
         → Σ FlatState λ fs′ → FlatSteps prog 1 fs fs′ × fpc fs′ ≡ q × Keep [] fs fs′ × falloc fs′ ≡ falloc fs
             × heapMem (floc fs′) ≡ heapMem (floc fs) × (∀ z → slot fs′ z ≡ slot fs z)
             × readReg (regs (floc fs′)) Input1 ≡ readReg (regs (floc fs)) Input1
    jmp1 fs L {q} (f₀ , _) h fl =
      record fs { fpc = q } , step-at _ (h , f₀) (trans (flat-jmp prog fs L) (cong (λ m → do-jump m fs) fl)) FlatStepsAPI.[]
      , refl , keep-pc _ , refl , refl , (λ _ → refl) , refl

    -- ★ a branch on the tag of the node slot `x` points at: tag 0, to the label
    br-yes : ∀ (fs : FlatState) x L {i q} → Seg prog (fpc fs) (restore-input x ∷ instr-ctrl (c-branch-tag-zero L) ∷ [])
           → halted (floc fs) ≡ false → x < Fr fs → slot fs x ≡ just (cellPtr i)
           → heapMem (floc fs) (cellLoc i 0) ≡ just (SV-Tag 0) → find-label prog L ≡ just q
           → Σ FlatState λ fs′ → FlatSteps prog 2 fs fs′ × fpc fs′ ≡ q × Keep [] fs fs′ × falloc fs′ ≡ falloc fs
               × heapMem (floc fs′) ≡ heapMem (floc fs) × (∀ z → slot fs′ z ≡ slot fs z)
               × readReg (regs (floc fs′)) Input1 ≡ cellPtr i
    br-yes fs x L {i} {q} (f₀ , f₁ , _) h x< ex et fl =
      record fs₁ { fpc = q }
      , step-at fs₁ (h , f₀) (restore-step fs x x< ex)
          (step-at _ (h , f₁) (trans (flat-tag-branch-yes prog fs₁ L (cong (FlatMachine.tag-test {FS}) et)) (cong (λ m → do-jump m fs₁) fl)) FlatStepsAPI.[])
      , refl , keep-trans {fs₂ = fs₁} (keep-regs _ _) (keep-pc q) , refl , refl , (λ _ → refl) , refl
      where
        fs₁ = record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) Input1 (cellPtr i) } ; fpc = suc (fpc fs) }

    -- … tag 1: on
    br-no : ∀ (fs : FlatState) x L {i} → Seg prog (fpc fs) (restore-input x ∷ instr-ctrl (c-branch-tag-zero L) ∷ [])
          → halted (floc fs) ≡ false → x < Fr fs → slot fs x ≡ just (cellPtr i)
          → heapMem (floc fs) (cellLoc i 0) ≡ just (SV-Tag 1)
          → Σ FlatState λ fs′ → FlatSteps prog 2 fs fs′ × Same 2 fs fs′ × (∀ z → slot fs′ z ≡ slot fs z)
              × readReg (regs (floc fs′)) Input1 ≡ cellPtr i
    br-no fs x L {i} (f₀ , f₁ , _) h x< ex et =
      record fs₁ { fpc = suc (fpc fs₁) }
      , step-at fs₁ (h , f₀) (restore-step fs x x< ex)
          (step-at _ (h , f₁) (flat-tag-branch-not prog fs₁ L (cong (FlatMachine.tag-test {FS}) et)) FlatStepsAPI.[])
      , record { s-pc = refl ; s-keep = keep-trans {fs₂ = fs₁} (keep-regs _ _) (keep-pc (suc (fpc fs₁))) ; s-alloc = refl ; s-heap = refl } , (λ _ → refl) , refl
      where
        fs₁ = record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) Input1 (cellPtr i) } ; fpc = suc (fpc fs) }

    -- ★ a fresh cell, the counter's block, holding the buffer `b…`; its pointer into slot `a`
    new1 : ∀ (fs : FlatState) a b wl sz (w : List W)
         → Seg prog (fpc fs) (instr-alloc-heap (1 ⊔ wl) ∷ mov-to-input ∷ mvSP b 0 wl ++ mov-to-output ∷ store-at-slot a ∷ [])
         → halted (floc fs) ≡ false → a < Fr fs → InFr fs b wl
         → SlotsAt (slot fs) b w → length w ≡ wl
         → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
         → let n = AllocState.next-heap-ref (falloc fs) in
           Σ FlatState λ fs′ → FlatSteps prog (suc (suc (ln wl + 2))) fs fs′
             × Ran (suc (suc (ln wl + 2))) ((1 ⊔ wl) ∷ []) [] n (suc a) fs fs′
             × At (heapMem (floc fs′)) (sz , n) 0 w
             × slot fs′ a ≡ just (cellPtr (sz , n)) × (∀ z → ¬ z ≡ a → slot fs′ z ≡ slot fs z)
    new1 fs a b wl sz w (f₀ , f₁ , s) h a< fr sa len fz =
      case mvSP-run prog fs₂ loc b 0 wl (Seg-++ˡ prog (suc (suc (fpc fs))) (mvSP b 0 wl) _ s) h refl refl def (λ k _ → refl) ib fz (λ k k′ _ _ ()) (mkInFr (in-fr fr)) of λ where
        (fs₃ , st₃ , Wd) → fin fs₃ st₃ Wd
      where
        r = AllocState.next-heap-ref (falloc fs)
        loc = AtDynamic {FS} (heap-loc (mkHeapRef r) 0)
        fs₁ = record fs { floc   = record (floc fs) { regs = writeReg (regs (floc fs)) Output (SV-Ptr loc) }
                        ; falloc = record (falloc fs) { next-heap-ref = suc r ; block-size = Once.CCC.Machine.SMCore.size-with (1 ⊔ wl) r (AllocState.block-size (falloc fs)) }
                        ; fpc    = suc (fpc fs) }
        fs₂ = record fs₁ { floc = record (floc fs₁) { regs = writeReg (regs (floc fs₁)) Input1 (SV-Ptr loc) } ; fpc = suc (fpc fs₁) }
        rest′ = Seg-++ʳ prog (suc (suc (fpc fs))) (mvSP b 0 wl) _ s
        def : ∀ k → k < wl → Σ W λ v → slot fs₂ (k + b) ≡ just v
        def k k< = slots-def w sa k (subst (k <_) (sym len) k<)
        szs = Sim.size-with-same {FS} U wordOf (1 ⊔ wl) r (AllocState.block-size (falloc fs))
        bnd₂ : ∀ k → k < wl → (k + 0) < AllocState.block-size (falloc fs₂) r
        bnd₂ k k< = subst (k + 0 <_) (sym szs) (<-≤-trans (subst (_< wl) (sym (+-identityʳ k)) k<) (Data.Nat.Properties.m≤n⊔m 1 wl))
        ib : ∀ k → k < wl → ExecFinal.in-block? {FS} (AllocState.block-size (falloc fs₂)) (offsetLoc loc (k + 0)) ≡ true
        ib k k< = <ᵇ-true (subst (_< AllocState.block-size (falloc fs₂) r) (sym (+-identityʳ (k + 0))) (bnd₂ k k<))
        lt₂ : r < AllocState.next-heap-ref (falloc fs₂)
        lt₂ = Data.Nat.Properties.n<1+n r
        Goal : Set
        Goal = Σ FlatState λ fs′ → FlatSteps prog (suc (suc (ln wl + 2))) fs fs′
                 × Ran (suc (suc (ln wl + 2))) ((1 ⊔ wl) ∷ []) [] r (suc a) fs fs′
                 × At (heapMem (floc fs′)) (sz , r) 0 w
                 × slot fs′ a ≡ just (cellPtr (sz , r)) × (∀ z → ¬ z ≡ a → slot fs′ z ≡ slot fs z)
        fin : ∀ fs₃ → FlatSteps prog (ln wl) fs₂ fs₃ → MovedW fs₂ fs₃ loc b 0 wl → Goal
        fin fs₃ st₃ Wd =
          fs₅ ,
          step-at fs₁ (h , f₀) (alloc-step fs (1 ⊔ wl)) (step-at fs₂ (h , f₁) (mov-in-step fs₁ refl)
            (FlatSteps-++ st₃ (step-at fs₄ (h₃ , f₄) (mov-out-step fs₃ (MovedW.w-io Wd)) (step-at fs₅ (h₃ , f₅) (store-step fs₄ a a<₄ refl) FlatStepsAPI.[])))) ,
          ran-trans (ran-heap fs (1 ⊔ wl)) (ran-trans (ran-regs _)
            (ran-trans (ranW Wd (λ f x ne k k< ()) (λ x k k< ()) (λ hl lt k k< → fresh-block r hl (k + 0) lt) (inb-write r Wd lt₂ bnd₂))
                       (ran-trans (ran-regs _) (ran-store fs₄ a _ (Data.Nat.Properties.n<1+n a))))) ,
          cell , top₅ , stk-kept
          where
            fs₄ = record fs₃ { floc = record (floc fs₃) { regs = writeReg (regs (floc fs₃)) Output (readReg (regs (floc fs₃)) Input1) }
                             ; fpc = suc (fpc fs₃) }
            cf₄ = AllocState.current-frame (falloc fs₄)
            fs₅ = record fs₄ { floc = MemOps.writeLoc {FS} (floc fs₄) (AtStack cf₄ a) (readReg (regs (floc fs₄)) Output)
                             ; fpc = suc (fpc fs₄) }
            h₃ : halted (floc fs₃) ≡ false
            h₃ = trans (MovedW.w-halt Wd) h
            a<₄ : a < AllocState.frame-slots (falloc fs₄)
            a<₄ = subst (λ al → a < AllocState.frame-slots al) (sym (MovedW.w-alloc Wd)) a<
            pcEq : suc (suc (fpc fs)) + length (mvSP b 0 wl) ≡ fpc fs₃
            pcEq = trans (cong (suc (suc (fpc fs)) +_) (len-mvSP b 0 wl)) (trans (+-comm (suc (suc (fpc fs))) (ln wl)) (sym (MovedW.w-pc Wd)))
            f₄ : fetch prog (fpc fs₃) ≡ just mov-to-output
            f₄ = subst (λ z → fetch prog z ≡ just mov-to-output) pcEq (proj₁ rest′)
            f₅ : fetch prog (fpc fs₄) ≡ just (store-at-slot a)
            f₅ = subst (λ z → fetch prog (suc z) ≡ just (store-at-slot a)) pcEq (proj₁ (proj₂ rest′))
            cfEq : AllocState.current-frame (falloc fs₃) ≡ AllocState.current-frame (falloc fs)
            cfEq = cong AllocState.current-frame (MovedW.w-alloc Wd)
            stk-kept : ∀ z → ¬ z ≡ a → slot fs₅ z ≡ slot fs z
            stk-kept z ne =
              trans (store-other (floc fs₄) cf₄ a _ z (λ e → ne (sym e)))
                (trans (MovedW.w-rest Wd (AtStack cf₄ z) (λ k′ _ ()))
                       (cong (λ f → LocState.stackMem (floc fs) f z) cfEq))
            cell : At (heapMem (floc fs₅)) (sz , r) 0 w
            cell = at-of w Wd sa len
            top₅ : slot fs₅ a ≡ just (cellPtr (sz , r))
            top₅ = trans (store-same (floc fs₄) cf₄ a _) (cong just (MovedW.w-in Wd))

    ----------------------------------------------------------------------
    -- 3. A RUN: steps that keep the frame; a segment after a run.
    ----------------------------------------------------------------------

    record Go (fs fs′ : FlatState) : Set where
      constructor go
      field
        g-n    : ℕ
        g-st   : FlatSteps prog g-n fs fs′
        g-keep : Keep [] fs fs′
    open Go

    go-trans : ∀ {fs₁ fs₂ fs₃} → Go fs₁ fs₂ → Go fs₂ fs₃ → Go fs₁ fs₃
    go-trans (go n₁ s₁ k₁) (go n₂ s₂ k₂) = go (n₁ + n₂) (FlatSteps-++ s₁ s₂) (keep-trans k₁ k₂)

    seq : ∀ {pc} (xs ys : AbstractTrace) (fs : FlatState) → Seg prog pc (xs ++ ys) → fpc fs ≡ length xs + pc → Seg prog (fpc fs) ys
    seq {pc} xs ys fs s e = subst (λ z → Seg prog z ys) (trans (+-comm pc (length xs)) (sym e)) (Seg-++ʳ prog pc xs ys s)
