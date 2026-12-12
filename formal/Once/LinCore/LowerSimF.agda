-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.LowerSimF — plan 0.146 B1.4b, `LowerSim` layer (4),
-- continued: A BLOCK'S PROLOGUE. After the call's way in (`call-in`,
-- `call-in-v`), `Input1` is the caller's argument area; the prologue copies
-- the argument's words to the top of the callee's operand region, and a
-- block that reads the caller's top view copies its words to the bottom of
-- the environment region (`view-in`). Then the callee's configuration — its
-- view, the argument — is in its frame.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (+-assoc; +-comm; +-suc; ≤-trans; <-≤-trans; ≤-reflexive; m≤m+n; m≤n+m)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Function using (case_of_)
open import Data.Unit using (tt)
open import Data.Bool using (false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Data.Bool using (true)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (heap-loc; mkHeapRef)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)

module Once.LinCore.LowerSimF
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Core.Values fmt bw using (MV; serial; Id; wsz; hdr)
open import Once.LinCore.Image.Configurations fmt bw using (Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; _∥_)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Layout fmt bw
open Frame using (EP; OP)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.LowerSim fmt ans bw
open import Once.LinCore.MoveCode using (mvPS)
import Once.LinCore.Moves

module SimF {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf
  open Sim {FS} U wordOf
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc; falloc; fpc; fret)
  open FlatStepsAPI {FS} using (FlatSteps; step-at; FlatSteps-++)
  open import Once.LinCore.Moves {FS}
    using (Seg; Seg-++ˡ; Seg-++ʳ; slot; Fr; InFr; infr; mvPS-run; MovedP; module MovedP; restore-step; Ran; ranP; ran-trans; ran-regs; gate-stack)
  open MovedP using (p-pc; p-alloc; p-ret; p-clo; p-link; p-heap; p-halt; p-log; p-in; p-io; p-moved; p-rest; p-frame)

  private
    frame-eq : ∀ {f g x y} → AtStack {FS} f x ≡ AtStack g y → f ≡ g
    frame-eq refl = refl

  -- words read through a pointer into another frame, at the destination
  slots-movedP : ∀ {fs fs′ cf area o b} (w : List W)
               → MovedP fs fs′ (AtStack cf area) o b (length w)
               → SlotsAt (LocState.stackMem (floc fs) cf) (o + area) w → SlotsAt (slot fs′) b w
  slots-movedP {fs} {fs′} {cf} {area} {o} {b} w M s = go w 0 s (λ k k< → p-moved M k k<)
    where
      go : ∀ (v : List W) j → SlotsAt (LocState.stackMem (floc fs) cf) (j + (o + area)) v
         → (∀ k → k < j + length v → slot fs′ (k + b) ≡ LocState.stackMem (floc fs) cf ((k + o) + area))
         → SlotsAt (slot fs′) (j + b) v
      go []      j s h = tt
      go (x ∷ v) j (e , s) h =
        trans (h j (subst (j <_) (sym (+-suc j (length v))) (Data.Nat.s≤s (m≤m+n j (length v)))))
              (trans (cong (LocState.stackMem (floc fs) cf) (+-assoc j o area)) e) ,
        go v (suc j) s (λ k k< → h k (subst (k <_) (sym (+-suc j (length v))) k<))

  private
    -- words defined, read through the pointer
    def-at : ∀ {fs cf area o} (w : List W) → SlotsAt (LocState.stackMem (floc fs) cf) (o + area) w
           → ∀ k → k < length w → Σ W λ v → MemOps.readLoc {FS} (floc fs) (offsetLoc (AtStack cf area) (k + o)) ≡ just v
    def-at {fs} {cf} {area} {o} w s k k< = case slots-def {LocState.stackMem (floc fs) cf} {o + area} w s k k< of λ where
      (v , e) → v , trans (cong (LocState.stackMem (floc fs) cf) (+-assoc k o area)) e

  ----------------------------------------------------------------------
  -- ★ THE ARGUMENT IN: its words from the caller's area to the top of the
  -- callee's operand region.
  ----------------------------------------------------------------------

  arg-in : ∀ prog (fs : FlatState) (φ′ : Frame) (cf : FrameSemantics.Frame FS) (area o : ℕ) {A} {a : MV A} (wa : List W)
         → ¬ AllocState.current-frame (falloc fs) ≡ cf
         → readReg (LocState.regs (floc fs)) Input1 ≡ SV-Ptr (AtStack cf area)
         → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
         → VW (LocState.heapMem (floc fs)) a wa → SlotsAt (LocState.stackMem (floc fs) cf) (o + area) wa
         → (∀ k → k < wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) cf ((k + o) + area) ≡ true)
         → Seg prog (fpc fs) (mvPS o (budget φ′ ∸ ws (A ∷ [])) (wsz A))
         → LocState.halted (floc fs) ≡ false → InFr fs (budget φ′ ∸ ws (A ∷ [])) (wsz A)
         → Σ FlatState λ fs′ → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz A)) fs fs′
             × VW (LocState.heapMem (floc fs′)) a wa × SlotsAt (slot fs′) (budget φ′ ∸ ws (A ∷ [])) wa
             × MovedP fs fs′ (AtStack cf area) o (budget φ′ ∸ ws (A ∷ [])) (wsz A)
  arg-in prog fs φ′ cf area o {A} {a} wa ne inp io pa sa win seg h rd =
    case mvPS-run prog fs (AtStack cf area) o (budget φ′ ∸ ws (A ∷ [])) (wsz A) seg h inp io
           (λ k k< → def-at {fs} {cf} {area} {o} wa sa k (subst (k <_) (sym (vw-len pa)) k<))
           (λ k k< → gate-stack (falloc fs) (k + o) cf area (win k k<))
           (λ k k′ _ _ e → ne (frame-eq e)) rd of λ where
      (fs′ , st , M) →
        fs′ , st , subst (λ r → VW r a wa) (sym (p-heap M)) pa ,
        slots-movedP wa (subst (MovedP fs fs′ (AtStack cf area) o (budget φ′ ∸ ws (A ∷ []))) (sym (vw-len pa)) M) sa , M

  ----------------------------------------------------------------------
  -- ★ THE CALLEE'S CONFIGURATION: the argument alone, or the caller's top
  -- view beside it. The slots from the region's top up (the save slots) as
  -- they were.
  ----------------------------------------------------------------------

  private
    -- a word moved below the region's top is not at or above it
    under-top : ∀ B n k x → n ≤ B → k < n → B ≤ x → ¬ x ≡ k + (B ∸ n)
    under-top B n k x le k< B≤x e =
      Data.Nat.Properties.<-irrefl (sym e)
        (<-≤-trans (Data.Nat.Properties.+-monoˡ-< (B ∸ n) k<)
          (≤-trans (≤-reflexive (Data.Nat.Properties.m+[n∸m]≡n le)) B≤x))
      where import Data.Nat.Properties

    -- the argument's words end at the region's top
    bnd-arg : ∀ (φ′ : Frame) A → ws (A ∷ []) ≤ OP φ′ → (budget φ′ ∸ ws (A ∷ [])) + wsz A ≤ budget φ′
    bnd-arg φ′ A fit = ≤-trans (Data.Nat.Properties.+-monoʳ-≤ (budget φ′ ∸ ws (A ∷ [])) (m≤m+n (wsz A) 0))
                         (≤-reflexive (Data.Nat.Properties.m∸n+n≡m (≤-trans fit (m≤n+m (OP φ′) (EP φ′)))))
      where import Data.Nat.Properties

    lt0 : ∀ {k n} → k < n → k < n + 0
    lt0 {k} {n} k< = subst (k <_) (sym (Data.Nat.Properties.+-identityʳ n)) k<
      where import Data.Nat.Properties

  enter-n : ∀ prog (fs : FlatState) (φ′ : Frame) (cf : FrameSemantics.Frame FS) (area o : ℕ) {A} {a : MV A} (wa : List W)
          → ¬ AllocState.current-frame (falloc fs) ≡ cf
          → readReg (LocState.regs (floc fs)) Input1 ≡ SV-Ptr (AtStack cf area)
          → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
          → VW (LocState.heapMem (floc fs)) a wa → SlotsAt (LocState.stackMem (floc fs) cf) (o + area) wa
          → (∀ k → k < wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) cf ((k + o) + area) ≡ true)
          → Seg prog (fpc fs) (mvPS o (budget φ′ ∸ ws (A ∷ [])) (wsz A))
          → LocState.halted (floc fs) ≡ false → budget φ′ ≤ Fr fs
          → ws (A ∷ []) ≤ OP φ′
          → Σ FlatState λ fs′ → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz A)) fs fs′
              × CfgW (LocState.heapMem (floc fs′)) (slot fs′) φ′ ([]ᵉ ∥ a ∷ˢ []ˢ)
              × Ran (Once.LinCore.Moves.ln {FS} (wsz A)) [] [] (AllocState.next-heap-ref (falloc fs)) (budget φ′) fs fs′
              × (∀ x → budget φ′ ≤ x → slot fs′ x ≡ slot fs x)
  enter-n prog fs φ′ cf area o {A} {a} wa ne inp io pa sa win seg h B′ fit =
    case arg-in prog fs φ′ cf area o wa ne inp io pa sa win seg h (infr {fs = fs} B′ (bnd-arg φ′ A fit)) of λ where
      (fs′ , st , pa′ , sa′ , M) →
        fs′ , st ,
        record { c-env = tt ; c-stk = ((wa , pa′ , sa′) , tt) ; c-efit = z≤n ; c-sfit = fit } ,
        ranP M (bnd-arg φ′ A fit) ,
        (λ x B≤x → p-rest M x (λ k k< → under-top (budget φ′) (ws (A ∷ [])) k x (≤-trans fit (m≤n+m (OP φ′) (EP φ′))) (lt0 k<) B≤x))

  enter-j : ∀ prog (fs : FlatState) (φ′ : Frame) (cf : FrameSemantics.Frame FS) (area o v sv : ℕ) {E A} {e : MV E} {a : MV A}
              (we wa : List W)
          → ¬ AllocState.current-frame (falloc fs) ≡ cf
          → readReg (LocState.regs (floc fs)) Input1 ≡ SV-Ptr (AtStack cf area)
          → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
          → slot fs sv ≡ just (SV-Ptr (AtStack cf v)) → budget φ′ ≤ sv
          → VW (LocState.heapMem (floc fs)) a wa → SlotsAt (LocState.stackMem (floc fs) cf) (o + area) wa
          → VW (LocState.heapMem (floc fs)) e we → SlotsAt (LocState.stackMem (floc fs) cf) v we
          → (∀ k → k < wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) cf ((k + o) + area) ≡ true)
          → (∀ k → k < wsz E → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) cf ((k + 0) + v) ≡ true)
          → Seg prog (fpc fs) (mvPS o (budget φ′ ∸ ws (A ∷ [])) (wsz A) ++ restore-input sv ∷ mvPS 0 0 (wsz E))
          → LocState.halted (floc fs) ≡ false → budget φ′ ≤ Fr fs → sv < Fr fs
          → ws (E ∷ []) ≤ EP φ′ → ws (A ∷ []) ≤ OP φ′
          → Σ FlatState λ fs′ → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz A) + suc (Once.LinCore.Moves.ln {FS} (wsz E))) fs fs′
              × CfgW (LocState.heapMem (floc fs′)) (slot fs′) φ′ (vw e []ᵉ ∥ a ∷ˢ []ˢ)
              × Ran (Once.LinCore.Moves.ln {FS} (wsz A) + suc (Once.LinCore.Moves.ln {FS} (wsz E))) [] [] (AllocState.next-heap-ref (falloc fs)) (budget φ′) fs fs′
              × (∀ x → budget φ′ ≤ x → slot fs′ x ≡ slot fs x)
  enter-j prog fs φ′ cf area o v sv {E} {A} {e} {a} we wa ne inp io ev sv≥ pa sa pe se win winv seg h B′ lsv fitE fitA =
    case arg-in prog fs φ′ cf area o wa ne inp io pa sa win (Seg-++ˡ prog (fpc fs) (mvPS o dst (wsz A)) _ seg) h (infr {fs = fs} B′ (bnd-arg φ′ A fitA)) of λ where
      (fs₁ , st₁ , pa₁ , sa₁ , M₁) → run₂ fs₁ st₁ pa₁ sa₁ M₁
    where
      import Data.Nat.Properties
      dst = budget φ′ ∸ ws (A ∷ [])
      envE : 0 + wsz E ≤ budget φ′
      envE = ≤-trans (≤-reflexive (sym (Data.Nat.Properties.+-identityʳ (wsz E)))) (≤-trans fitE (m≤m+n (EP φ′) (OP φ′)))
      B≤ : ws (A ∷ []) ≤ budget φ′
      B≤ = ≤-trans fitA (m≤n+m (OP φ′) (EP φ′))
      Goal : Set
      Goal = Σ FlatState λ fs′ → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz A) + suc (Once.LinCore.Moves.ln {FS} (wsz E))) fs fs′
               × CfgW (LocState.heapMem (floc fs′)) (slot fs′) φ′ (vw e []ᵉ ∥ a ∷ˢ []ˢ)
               × Ran (Once.LinCore.Moves.ln {FS} (wsz A) + suc (Once.LinCore.Moves.ln {FS} (wsz E))) [] [] (AllocState.next-heap-ref (falloc fs)) (budget φ′) fs fs′
               × (∀ x → budget φ′ ≤ x → slot fs′ x ≡ slot fs x)
      -- the caller's view, after the argument
      run₂ : ∀ fs₁ (st₁ : FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz A)) fs fs₁)
               (pa₁ : VW (LocState.heapMem (floc fs₁)) a wa) (sa₁ : SlotsAt (slot fs₁) dst wa)
               (M₁ : MovedP fs fs₁ (AtStack cf area) o dst (wsz A))
           → Goal
      run₂ fs₁ st₁ pa₁ sa₁ M₁ =
        fin (mvPS-run prog fs₂ (AtStack cf v) 0 0 (wsz E) seg₃ h₁ refl refl def₃
               (λ k k< → gate-stack (falloc fs₂) (k + 0) cf v (subst (λ al → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} al) cf ((k + 0) + v) ≡ true) (sym (Once.LinCore.Moves.MovedP.p-alloc M₁)) (winv k k<)))
               (λ k k′ _ _ e′ → ne₁ (frame-eq e′)) (infr {fs = fs₂} B₂ envE))
        where
        lsv₁ : sv < Fr fs₁
        lsv₁ = subst (sv <_) (sym (cong AllocState.frame-slots (Once.LinCore.Moves.MovedP.p-alloc M₁))) lsv
        top₁ : ∀ x → budget φ′ ≤ x → slot fs₁ x ≡ slot fs x
        top₁ x B≤x = p-rest M₁ x (λ k k< → under-top (budget φ′) (ws (A ∷ [])) k x B≤ (lt0 k<) B≤x)
        h₁ : LocState.halted (floc fs₁) ≡ false
        h₁ = trans (p-halt M₁) h
        fs₂ = record fs₁ { floc = record (floc fs₁) { regs = writeReg (LocState.regs (floc fs₁)) Input1 (SV-Ptr (AtStack cf v)) } ; fpc = suc (fpc fs₁) }
        B₂ : budget φ′ ≤ Fr fs₂
        B₂ = subst (budget φ′ ≤_) (sym (cong AllocState.frame-slots (Once.LinCore.Moves.MovedP.p-alloc M₁))) B′
        rest₁ : Seg prog (fpc fs₁) (restore-input sv ∷ mvPS 0 0 (wsz E))
        rest₁ = subst (λ z → Seg prog z (restore-input sv ∷ mvPS 0 0 (wsz E)))
                  (trans (cong (fpc fs +_) (len-mvPS o dst (wsz A))) (trans (Data.Nat.Properties.+-comm (fpc fs) _) (sym (p-pc M₁))))
                  (Seg-++ʳ prog (fpc fs) (mvPS o dst (wsz A)) _ seg)
        seg₃ : Seg prog (fpc fs₂) (mvPS 0 0 (wsz E))
        seg₃ = proj₂ rest₁
        ne₁ : ¬ AllocState.current-frame (falloc fs₂) ≡ cf
        ne₁ = λ e′ → ne (trans (sym (cong AllocState.current-frame (Once.LinCore.Moves.MovedP.p-alloc M₁))) e′)
        -- the caller's frame, as it was
        cfr : ∀ x → LocState.stackMem (floc fs₂) cf x ≡ LocState.stackMem (floc fs) cf x
        cfr x = Once.LinCore.Moves.MovedP.p-frame M₁ cf x (λ e′ → ne (sym e′))
        se₂ : SlotsAt (LocState.stackMem (floc fs₂) cf) (0 + v) we
        se₂ = slots-frame {LocState.stackMem (floc fs) cf} {LocState.stackMem (floc fs₂) cf} we (λ k _ → cfr (k + v)) se
        def₃ : ∀ k → k < wsz E → Σ W λ x → MemOps.readLoc {FS} (floc fs₂) (offsetLoc (AtStack cf v) (k + 0)) ≡ just x
        def₃ k k< = def-at {fs₂} {cf} {v} {0} we se₂ k (subst (k <_) (sym (vw-len pe)) k<)
        fin : Σ FlatState (λ fs₃ → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz E)) fs₂ fs₃ × MovedP fs₂ fs₃ (AtStack cf v) 0 0 (wsz E)) → Goal
        fin (fs₃ , st₃ , M₃) =
          fs₃ ,
          FlatSteps-++ st₁ (step-at fs₂ (h₁ , proj₁ rest₁) (restore-step fs₁ sv lsv₁ (trans (top₁ sv sv≥) ev)) st₃) ,
          record { c-env = ((we , subst (λ r → VW r e we) (sym hp) pe
                           , slots-movedP we (subst (MovedP fs₂ fs₃ (AtStack cf v) 0 0) (sym (vw-len pe)) M₃) se₂) , tt)
                 ; c-stk = ((wa , subst (λ r → VW r a wa) (sym (p-heap M₃)) pa₁
                           , slots-frame {slot fs₁} {slot fs₃} wa (λ k k< → p-rest M₃ (k + dst) (λ k′ k′< e′ → past-env k k′ k′< e′)) sa₁) , tt)
                 ; c-efit = fitE ; c-sfit = fitA } ,
          ran-trans (ranP M₁ (bnd-arg φ′ A fitA)) (ran-trans (ran-regs _) (ranP M₃ (≤-trans (≤-trans (≤-reflexive (sym (Data.Nat.Properties.+-identityʳ (wsz E)))) fitE) (m≤m+n (EP φ′) (OP φ′))))) ,
          (λ x B≤x → trans (p-rest M₃ x (λ k′ k′< e′ → Data.Nat.Properties.<-irrefl (sym e′) (<-≤-trans (lt-env k′ k′<) (≤-trans dst≤B B≤x))))
                           (top₁ x B≤x))
          where
          hp : LocState.heapMem (floc fs₃) ≡ LocState.heapMem (floc fs)
          hp = trans (p-heap M₃) (p-heap M₁)
          wE≤dst : wsz E ≤ dst
          wE≤dst = ≤-trans (≤-trans (≤-reflexive (sym (Data.Nat.Properties.+-identityʳ (wsz E)))) fitE) (env-below φ′ (ws (A ∷ [])) fitA)
          dst≤B : dst ≤ budget φ′
          dst≤B = Data.Nat.Properties.m∸n≤m (budget φ′) (ws (A ∷ []))
          lt-env : ∀ k′ → k′ < wsz E → k′ + 0 < dst
          lt-env k′ k′< = <-≤-trans (subst (_< wsz E) (sym (Data.Nat.Properties.+-identityʳ k′)) k′<) wE≤dst
          past-env : ∀ k k′ → k′ < wsz E → ¬ k + dst ≡ k′ + 0
          past-env k k′ k′< e′ = Data.Nat.Properties.<-irrefl (sym e′) (<-≤-trans (lt-env k′ k′<) (m≤n+m dst k))

  ----------------------------------------------------------------------
  -- ★ THE WAY OUT: the result's words into the caller's area, the return;
  -- the caller's configuration, with the result on top, in its frame.
  ----------------------------------------------------------------------

  open import Once.LinCore.LowerSimE {FS} using (CallOut; call-out; module CallOutA)
  open CallOutA using (co-frame; co-moved; co-rest; co-halt)
  open import Once.LinCore.MoveCode using (mvSP)

  -- words copied, slot by slot
  slots-copied : ∀ {sm sm′ : ℕ → Maybe W} {src d} (w : List W)
               → (∀ k → k < length w → sm′ (k + d) ≡ sm (k + src)) → SlotsAt sm src w → SlotsAt sm′ d w
  slots-copied {sm} {sm′} {src} {d} w h s = go w 0 s (λ k k< → h k k<)
    where
      go : ∀ (v : List W) j → SlotsAt sm (j + src) v → (∀ k → k < j + length v → sm′ (k + d) ≡ sm (k + src)) → SlotsAt sm′ (j + d) v
      go []      j s h′ = tt
      go (x ∷ v) j (e , s) h′ =
        trans (h′ j (subst (j <_) (sym (+-suc j (length v))) (Data.Nat.s≤s (m≤m+n j (length v))))) e ,
        go v (suc j) s (λ k k< → h′ k (subst (k <_) (sym (+-suc j (length v))) k<))

  -- a value of `M` words' room below the stack's rest: where a part of it starts
  area-gen : ∀ Bg wX M s → wX ≤ M → M + s ≤ Bg → (M ∸ wX) + ((Bg ∸ s) ∸ M) ≡ Bg ∸ (wX + s)
  area-gen Bg wX M s le fit =
    trans (+-comm (M ∸ wX) _)
      (trans (sym (Data.Nat.Properties.+-∸-assoc ((Bg ∸ s) ∸ M) le))
        (trans (cong (_∸ wX) (Data.Nat.Properties.m∸n+n≡m M≤))
          (trans (Data.Nat.Properties.∸-+-assoc Bg s wX) (cong (Bg ∸_) (+-comm s wX)))))
    where
      import Data.Nat.Properties
      M≤ : M ≤ Bg ∸ s
      M≤ = ≤∸ M s Bg fit

  -- D454: a word of an answer moved into the area at the caller's operand top
  -- lies below the caller's frame budget
  area-bnd : ∀ Bg s M wB k → k < wB → wB ≤ M → M + s ≤ Bg → (k + (M ∸ wB)) + ((Bg ∸ s) ∸ M) < Bg
  area-bnd Bg s M wB k k< le fit =
    Data.Nat.Properties.<-≤-trans
      (Data.Nat.Properties.+-monoˡ-< ((Bg ∸ s) ∸ M)
        (subst (k + (M ∸ wB) <_) (Data.Nat.Properties.m+[n∸m]≡n le) (Data.Nat.Properties.+-monoˡ-< (M ∸ wB) k<)))
      (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (Data.Nat.Properties.m+[n∸m]≡n (≤∸ M s Bg fit)))
        (Data.Nat.Properties.m∸n≤m Bg s))
    where import Data.Nat.Properties

  private
    slot-eq : ∀ {f g x y} → AtStack {FS} f x ≡ AtStack g y → x ≡ y
    slot-eq refl = refl

  leave : ∀ prog (fs : FlatState) (φ φ′ : Frame) (cfc : FrameSemantics.Frame FS) (s₀ area M bb pc : ℕ) (rest : List ℕ)
            (sv : List (FrameSemantics.Frame FS × ℕ)) (sl : ℕ) {Es B S} {es : Slots Es} {os : Stk S} {b : MV B} (wb : List W)
        → fret fs ≡ pc ∷ rest → bb ≡ AllocState.frame-slots (falloc fs) → AllocState.saved-frames (falloc fs) ≡ (cfc , sl) ∷ sv
        → budget φ ≤ sl
        → ¬ cfc ≡ AllocState.current-frame (falloc fs)
        → slot fs s₀ ≡ just (SV-Ptr (AtStack cfc area))
        → VW (LocState.heapMem (floc fs)) b wb → SlotsAt (slot fs) (budget φ′ ∸ ws (B ∷ [])) wb
        → EnvW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) es
        → StkW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) φ os
        → area ≡ (budget φ ∸ ws S) ∸ M → wsz B ≤ M → M + ws S ≤ OP φ → ws Es ≤ EP φ → ws (B ∷ S) ≤ OP φ
        → Seg prog (fpc fs) (restore-input s₀ ∷ mvSP (budget φ′ ∸ ws (B ∷ [])) (M ∸ wsz B) (wsz B) ++ instr-ctrl (c-ret bb) ∷ [])
        → LocState.halted (floc fs) ≡ false → s₀ < Fr fs → InFr fs (budget φ′ ∸ ws (B ∷ [])) (wsz B)
        → Σ FlatState λ fs′ → FlatSteps prog (suc (Once.LinCore.Moves.ln {FS} (wsz B) + 1)) fs fs′
            × CfgW (LocState.heapMem (floc fs′)) (slot fs′) φ (es ∥ b ∷ˢ os)
            × CallOut fs fs′ cfc area (budget φ′ ∸ ws (B ∷ [])) (M ∸ wsz B) (wsz B) pc rest sv sl
            × (∀ x → budget φ ≤ x → LocState.stackMem (floc fs′) cfc x ≡ LocState.stackMem (floc fs) cfc x)
  leave prog fs φ φ′ cfc s₀ area M bb pc rest sv sl {Es} {B} {S} {es} {os} {b} wb hret bslots hsv esl ne ep pb sb ev st refl le fitM fitE fitB seg h ls rs
    = fin (call-out prog fs cfc area s₀ (budget φ′ ∸ ws (B ∷ [])) (M ∸ wsz B) (wsz B) bb pc rest sv sl hret bslots hsv ne ep
             (λ k k< → slots-def wb sb k (subst (k <_) (sym (vw-len pb)) k<))
             (λ k k< → Data.Nat.Properties.<-≤-trans
                           (area-bnd (budget φ) (ws S) M (wsz B) k k< le
                              (Data.Nat.Properties.≤-trans fitM (Data.Nat.Properties.m≤n+m (OP φ) (EP φ))))
                           esl)
             seg h ls rs)
    where
      fin : Σ FlatState (λ fs′ → FlatSteps prog (suc (Once.LinCore.Moves.ln {FS} (wsz B) + 1)) fs fs′
              × CallOut fs fs′ cfc area (budget φ′ ∸ ws (B ∷ [])) (M ∸ wsz B) (wsz B) pc rest sv sl)
          → Σ FlatState λ fs′ → FlatSteps prog (suc (Once.LinCore.Moves.ln {FS} (wsz B) + 1)) fs fs′
              × CfgW (LocState.heapMem (floc fs′)) (slot fs′) φ (es ∥ b ∷ˢ os)
              × CallOut fs fs′ cfc area (budget φ′ ∸ ws (B ∷ [])) (M ∸ wsz B) (wsz B) pc rest sv sl
              × (∀ x → budget φ ≤ x → LocState.stackMem (floc fs′) cfc x ≡ LocState.stackMem (floc fs) cfc x)
      fin (fs′ , st′ , CO) =
        fs′ , st′ ,
        subst (λ g → CfgW (LocState.heapMem (floc fs′)) (LocState.stackMem (floc fs′) g) φ (es ∥ b ∷ˢ os)) (sym (co-frame CO))
          (record { c-env  = envW-heap es (λ i k _ → hp (cellLoc i k)) (envW-frame es (λ x x< → kept x (inj₁ x<)) ev)
                  ; c-stk  = ( wb , vw-frame pb (λ i k _ → hp (cellLoc i k))
                             , subst (λ z → SlotsAt (LocState.stackMem (floc fs′) cfc) z wb)
                                 (area-gen (budget φ) (wsz B) M (ws S) le (≤-trans fitM (m≤n+m (OP φ) (EP φ))))
                                 (slots-copied wb (λ k k< → trans (cong (LocState.stackMem (floc fs′) cfc) (sym (+-assoc k (M ∸ wsz B) area)))
                                                                (co-moved CO k (subst (k <_) (vw-len pb) k<))) sb) )
                           , stkW-heap os (λ i k _ → hp (cellLoc i k))
                               (stkW-frame os fitS (λ x lo _ → kept x (inj₂ lo)) st)
                  ; c-efit = fitE ; c-sfit = fitB }) ,
        CO , (λ x le → kept x (inj₂ (≤-trans (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) le)))
        where
          import Data.Nat.Properties
          open import Data.Sum using (_⊎_; inj₁; inj₂)
          bot = budget φ ∸ ws S
          hp : ∀ hl → LocState.heapMem (floc fs′) hl ≡ LocState.heapMem (floc fs) hl
          hp hl = co-rest CO (AtDynamic hl) (λ k k< ())
          fitS : ws S ≤ budget φ
          fitS = ≤-trans (m≤n+m (ws S) M) (≤-trans fitM (m≤n+m (OP φ) (EP φ)))
          -- the area lies above the environment and below the rest of the stack
          area≥ : ws Es ≤ (budget φ ∸ ws S) ∸ M
          area≥ = ≤-trans fitE (≤-trans (env-below φ (M + ws S) fitM)
                    (≤-reflexive (trans (cong (budget φ ∸_) (+-comm M (ws S))) (sym (Data.Nat.Properties.∸-+-assoc (budget φ) (ws S) M)))))
          area-top : ((budget φ ∸ ws S) ∸ M) + M ≡ bot
          area-top = Data.Nat.Properties.m∸n+n≡m (≤∸ M (ws S) (budget φ) (≤-trans fitM (m≤n+m (OP φ) (EP φ))))
          moved< : ∀ k → k < wsz B → (k + (M ∸ wsz B)) + ((budget φ ∸ ws S) ∸ M) < bot
          moved< k k< = <-≤-trans (Data.Nat.Properties.+-monoˡ-< _ (<-≤-trans (Data.Nat.Properties.+-monoˡ-< (M ∸ wsz B) k<)
                                    (≤-reflexive (Data.Nat.Properties.m+[n∸m]≡n le))))
                          (≤-reflexive (trans (+-comm M _) area-top))
          kept : ∀ x → (x < ws Es) ⊎ (bot ≤ x) → LocState.stackMem (floc fs′) cfc x ≡ LocState.stackMem (floc fs) cfc x
          kept x side = co-rest CO (AtStack cfc x) (λ k k< e′ → off-area k k< (slot-eq e′) side)
            where
              off-area : ∀ k → k < wsz B → x ≡ (k + (M ∸ wsz B)) + ((budget φ ∸ ws S) ∸ M) → (x < ws Es) ⊎ (bot ≤ x) → ⊥
              off-area k k< e (inj₁ x<) = Data.Nat.Properties.<-irrefl e
                                         (<-≤-trans x< (≤-trans area≥ (m≤n+m _ (k + (M ∸ wsz B)))))
              off-area k k< e (inj₂ ge) = Data.Nat.Properties.<-irrefl (sym e) (<-≤-trans (moved< k k<) ge)

  ----------------------------------------------------------------------
  -- ★ A CELL'S WORDS, read into the frame (moved from LowerSimH; shared by
  -- the trampolines' cell parts and a heap-sourced view's entry, D444).
  ----------------------------------------------------------------------

  -- words of a cell, from an offset, at the destination
  cell-slots-at : ∀ {fs fs′ : FlatState} {i o b} (w : List W)
                → MovedP fs fs′ (AtDynamic (cellLoc i 0)) o b (length w)
                → At (LocState.heapMem (floc fs)) i o w → SlotsAt (slot fs′) b w
  cell-slots-at {fs} {fs′} {i} {o} {b} w P a = go w 0 a (λ k k< → p-moved P k k<)
    where
      import Data.Nat.Properties
      at′ : ∀ k → MemOps.readLoc {FS} (floc fs) (offsetLoc (AtDynamic (cellLoc i 0)) (k + o)) ≡ LocState.heapMem (floc fs) (cellLoc i (k + o))
      at′ k = cong (λ z → LocState.heapMem (floc fs) (heap-loc (mkHeapRef (serial i)) z)) (Data.Nat.Properties.+-identityʳ (k + o))
      go : ∀ (v : List W) j → At (LocState.heapMem (floc fs)) i (j + o) v
         → (∀ k → k < j + length v → slot fs′ (k + b) ≡ MemOps.readLoc {FS} (floc fs) (offsetLoc (AtDynamic (cellLoc i 0)) (k + o)))
         → SlotsAt (slot fs′) (j + b) v
      go []      j a h = tt
      go (x ∷ v) j (e , a) h =
        trans (h j (subst (j <_) (sym (+-suc j (length v))) (s≤s (m≤m+n j (length v))))) (trans (at′ j) e) ,
        go v (suc j) a (λ k k< → h k (subst (k <_) (sym (+-suc j (length v))) k<))

  -- a cell's words are defined from an offset
  at-def-o : ∀ {rd i o} (w : List W) → At rd i o w → ∀ k → k < length w → Σ W λ x → rd (cellLoc i (k + o)) ≡ just x
  at-def-o (x ∷ w) (e , a) zero    _        = x , e
  at-def-o {rd} {i} {o} (x ∷ w) (e , a) (suc k) (s≤s k<) = shift (at-def-o {rd} {i} {suc o} w a k k<)
    where
      shift : Σ W (λ y → rd (cellLoc i (k + suc o)) ≡ just y) → Σ W λ y → rd (cellLoc i (suc k + o)) ≡ just y
      shift (y , ey) = y , trans (cong (λ z → rd (cellLoc i z)) (sym (+-suc k o))) ey

  -- a run through a pointer into a cell, as a run from the cell's start
  moved-rebase : ∀ {fs fs′ : FlatState} {i o₀ b n} → MovedP fs fs′ (AtDynamic (cellLoc i o₀)) 0 b n
               → MovedP fs fs′ (AtDynamic (cellLoc i 0)) o₀ b n
  moved-rebase {fs} {i = i} {o₀} M = record
    { p-pc = p-pc M ; p-alloc = p-alloc M ; p-ret = p-ret M ; p-clo = p-clo M ; p-link = p-link M ; p-heap = p-heap M
    ; p-halt = p-halt M ; p-log = p-log M ; p-in = p-in M ; p-io = p-io M
    ; p-moved = λ k k< → trans (p-moved M k k<)
                  (cong (λ z → LocState.heapMem (floc fs) (heap-loc (mkHeapRef (serial i)) z))
                        (trans (cong (_+ o₀) (Data.Nat.Properties.+-identityʳ k)) (sym (Data.Nat.Properties.+-identityʳ (k + o₀)))))
    ; p-rest = p-rest M ; p-frame = p-frame M }
    where import Data.Nat.Properties

  -- ★ A BLOCK'S ENTRY WITH A HEAP-SOURCED VIEW (D444): the argument from the
  -- caller's area, the environment's words from a cell's contents (through
  -- the pointer in the second save slot, at offset `o₀`: a cell's contents start at word 4,
  -- `Lower.hdr`; an empty environment's pointer is the cell's own, offset 0)
  enter-jh : ∀ prog (fs : FlatState) (φ′ : Frame) (cf : FrameSemantics.Frame FS) (area o sv : ℕ) {E A} {e : MV E} {a : MV A}
               (i : Id) (o₀ : ℕ) (we wa : List W)
           → ¬ AllocState.current-frame (falloc fs) ≡ cf
           → readReg (LocState.regs (floc fs)) Input1 ≡ SV-Ptr (AtStack cf area)
           → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
           → slot fs sv ≡ just (SV-Ptr (AtDynamic (cellLoc i o₀))) → budget φ′ ≤ sv
           → VW (LocState.heapMem (floc fs)) a wa → SlotsAt (LocState.stackMem (floc fs) cf) (o + area) wa
           → VW (LocState.heapMem (floc fs)) e we → At (LocState.heapMem (floc fs)) i o₀ we
           → (∀ k → k < wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) cf ((k + o) + area) ≡ true)
           → Seg prog (fpc fs) (mvPS o (budget φ′ ∸ ws (A ∷ [])) (wsz A) ++ restore-input sv ∷ mvPS 0 0 (wsz E))
           → LocState.halted (floc fs) ≡ false → budget φ′ ≤ Fr fs → sv < Fr fs
           → ws (E ∷ []) ≤ EP φ′ → ws (A ∷ []) ≤ OP φ′
           → Σ FlatState λ fs′ → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz A) + suc (Once.LinCore.Moves.ln {FS} (wsz E))) fs fs′
               × CfgW (LocState.heapMem (floc fs′)) (slot fs′) φ′ (vw e []ᵉ ∥ a ∷ˢ []ˢ)
               × Ran (Once.LinCore.Moves.ln {FS} (wsz A) + suc (Once.LinCore.Moves.ln {FS} (wsz E))) [] [] (AllocState.next-heap-ref (falloc fs)) (budget φ′) fs fs′
               × (∀ x → budget φ′ ≤ x → slot fs′ x ≡ slot fs x)
  enter-jh prog fs φ′ cf area o sv {E} {A} {e} {a} i o₀ we wa ne inp io ev sv≥ pa sa pe ae win seg h B′ lsv fitE fitA =
    after₁ (arg-in prog fs φ′ cf area o wa ne inp io pa sa win (Seg-++ˡ prog (fpc fs) (mvPS o dst (wsz A)) _ seg) h (infr B′ (bnd-arg φ′ A fitA)))
    where
      import Data.Nat.Properties
      dst = budget φ′ ∸ ws (A ∷ [])
      B≤ : ws (A ∷ []) ≤ budget φ′
      B≤ = ≤-trans fitA (m≤n+m (OP φ′) (EP φ′))
      wE≤dst : wsz E ≤ dst
      wE≤dst = ≤-trans (≤-trans (≤-reflexive (sym (Data.Nat.Properties.+-identityʳ (wsz E)))) fitE) (env-below φ′ (ws (A ∷ [])) fitA)
      dst≤B : dst ≤ budget φ′
      dst≤B = Data.Nat.Properties.m∸n≤m (budget φ′) (ws (A ∷ []))
      lt-env : ∀ k′ → k′ < wsz E → k′ + 0 < dst
      lt-env k′ k′< = <-≤-trans (subst (_< wsz E) (sym (Data.Nat.Properties.+-identityʳ k′)) k′<) wE≤dst
      past-env : ∀ k k′ → k′ < wsz E → ¬ k + dst ≡ k′ + 0
      past-env k k′ k′< e′ = Data.Nat.Properties.<-irrefl (sym e′) (<-≤-trans (lt-env k′ k′<) (m≤n+m dst k))
      after₁ : Σ FlatState (λ fs₁ → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz A)) fs fs₁
                 × VW (LocState.heapMem (floc fs₁)) a wa × SlotsAt (slot fs₁) dst wa
                 × MovedP fs fs₁ (AtStack cf area) o dst (wsz A)) → _
      after₁ (fs₁ , st₁ , pa₁ , sa₁ , M₁) =
        fin (mvPS-run prog fs₂ (AtDynamic (cellLoc i o₀)) 0 0 (wsz E) seg₃ h₁ refl refl def₃ (λ k _ → refl) (λ k k′ _ _ ())
               (infr {fs = fs₂} (subst (budget φ′ ≤_) (sym (cong AllocState.frame-slots (Once.LinCore.Moves.MovedP.p-alloc M₁))) B′)
                  (≤-trans (≤-reflexive (sym (Data.Nat.Properties.+-identityʳ (wsz E)))) (≤-trans fitE (m≤m+n (EP φ′) (OP φ′))))))
        where
          lsv₁ : sv < Fr fs₁
          lsv₁ = subst (sv <_) (sym (cong AllocState.frame-slots (Once.LinCore.Moves.MovedP.p-alloc M₁))) lsv
          top₁ : ∀ x → budget φ′ ≤ x → slot fs₁ x ≡ slot fs x
          top₁ x B≤x = p-rest M₁ x (λ k k< → under-top (budget φ′) (ws (A ∷ [])) k x B≤ (lt0 k<) B≤x)
          h₁ : LocState.halted (floc fs₁) ≡ false
          h₁ = trans (p-halt M₁) h
          fs₂ = record fs₁ { floc = record (floc fs₁) { regs = writeReg (LocState.regs (floc fs₁)) Input1 (SV-Ptr (AtDynamic (cellLoc i o₀))) }
                           ; fpc = suc (fpc fs₁) }
          rest₁ : Seg prog (fpc fs₁) (restore-input sv ∷ mvPS 0 0 (wsz E))
          rest₁ = subst (λ z → Seg prog z (restore-input sv ∷ mvPS 0 0 (wsz E)))
                    (trans (cong (fpc fs +_) (len-mvPS o dst (wsz A))) (trans (Data.Nat.Properties.+-comm (fpc fs) _) (sym (p-pc M₁))))
                    (Seg-++ʳ prog (fpc fs) (mvPS o dst (wsz A)) _ seg)
          seg₃ : Seg prog (fpc fs₂) (mvPS 0 0 (wsz E))
          seg₃ = proj₂ rest₁
          ae₂ : At (LocState.heapMem (floc fs₂)) i o₀ we
          ae₂ = subst (λ r → At r i o₀ we) (sym (p-heap M₁)) ae
          def₃ : ∀ k → k < wsz E → Σ W λ x → MemOps.readLoc {FS} (floc fs₂) (offsetLoc (AtDynamic (cellLoc i o₀)) (k + 0)) ≡ just x
          def₃ k k< = rd (at-def-o we ae₂ k (subst (k <_) (sym (vw-len pe)) k<))
            where
              rd : Σ W (λ v → LocState.heapMem (floc fs₂) (cellLoc i (k + o₀)) ≡ just v)
                 → Σ W λ v → MemOps.readLoc {FS} (floc fs₂) (offsetLoc (AtDynamic (cellLoc i o₀)) (k + 0)) ≡ just v
              rd (v , e′) = v , trans (cong (λ z → LocState.heapMem (floc fs₂) (heap-loc (mkHeapRef (serial i)) (z + o₀)))
                                            (Data.Nat.Properties.+-identityʳ k)) e′
          fin : Σ FlatState (λ fs₃ → FlatSteps prog (Once.LinCore.Moves.ln {FS} (wsz E)) fs₂ fs₃
                  × MovedP fs₂ fs₃ (AtDynamic (cellLoc i o₀)) 0 0 (wsz E)) → _
          fin (fs₃ , st₃ , M₃) =
            fs₃ ,
            FlatSteps-++ st₁ (step-at fs₂ (h₁ , proj₁ rest₁) (restore-step fs₁ sv lsv₁ (trans (top₁ sv sv≥) ev)) st₃) ,
            record { c-env = ((we , subst (λ r → VW r e we) (sym hp) pe
                             , cell-slots-at {fs₂} {fs₃} {i} {o₀} {0} we (moved-rebase {fs₂} {fs₃} {i} {o₀} (subst (MovedP fs₂ fs₃ (AtDynamic (cellLoc i o₀)) 0 0) (sym (vw-len pe)) M₃)) ae₂) , tt)
                   ; c-stk = ((wa , subst (λ r → VW r a wa) (sym (p-heap M₃)) pa₁
                             , slots-frame {slot fs₁} {slot fs₃} wa (λ k k< → p-rest M₃ (k + dst) (λ k′ k′< e′ → past-env k k′ k′< e′)) sa₁) , tt)
                   ; c-efit = fitE ; c-sfit = fitA } ,
            ran-trans (ranP M₁ (bnd-arg φ′ A fitA))
              (ran-trans (ran-regs _) (ranP M₃ (≤-trans (≤-trans (≤-reflexive (sym (Data.Nat.Properties.+-identityʳ (wsz E)))) fitE) (m≤m+n (EP φ′) (OP φ′))))) ,
            (λ x B≤x → trans (p-rest M₃ x (λ k′ k′< e′ → Data.Nat.Properties.<-irrefl (sym e′) (<-≤-trans (lt-env k′ k′<) (≤-trans dst≤B B≤x))))
                             (top₁ x B≤x))
            where
              hp : LocState.heapMem (floc fs₃) ≡ LocState.heapMem (floc fs)
              hp = trans (p-heap M₃) (p-heap M₁)
