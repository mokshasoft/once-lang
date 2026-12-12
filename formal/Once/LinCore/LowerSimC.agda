-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.LowerSimC — plan 0.146 B1.4b, `LowerSim` layer (4),
-- continued: a closure's or a ν's cell built (`llam`, `llamω`, `lunf`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (+-assoc; +-comm; +-suc; ≤-trans; ≤-reflexive; m≤n+m; m≤m+n; +-monoˡ-<; <-≤-trans)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
  using ( StoredValue; SV-Ptr; SV-Code; offsetLoc; readReg; writeReg; Input1; Output; size-with; mov-to-output; store-at-slot
        ; module AllocState; module LocState; module MemOps; module ExecFinal )
open import Once.CCC.Machine.Locations using (AtDynamic; AtStack)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef; module HeapLocation)
open import Once.CCC.Label using (LabelId)
open import Data.Bool using (false; true)

module Once.LinCore.LowerSimC
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open Sg using (env)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Core.Values fmt bw using (Id; serial; hdr; wsz)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Layout fmt bw
open Frame using (EP; OP)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.LowerSim fmt ans bw
open import Once.LinCore.LowerSimB fmt ans bw
open import Once.LinCore.MoveCode using (mvSP)

module SimC {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf
  open Sim {FS} U wordOf
  open SimB {FS} U wordOf
  open Header using (h-pc; h-in; h-io; h-alloc; h-halt; h-stack; h-words; h-other)
  open import Once.LinCore.Moves {FS} using (Seg; slot; Fr; infr; Seg-++ˡ; Seg-++ʳ; mvSP-run; MovedW; module MovedW; mov-out-step; store-step; store-same; store-other
                                           ; Ran; ran-trans; ranW; ran-regs; ran-store; fresh-block; ran-hi; pred<; inb-write)
    renaming (ln to nsteps)
  open MovedW using (w-pc; w-alloc; w-in; w-moved; w-rest) renaming (w-halt to wm-halt)
  open import Once.CCC.Machine.Flat using (module FlatMachine)
  open FlatMachine {FS} using (FlatState; fetch; module FlatState)
  open FlatState using (floc; falloc; fpc)
  open LocState using (heapMem) renaming (halted to fhalted)
  open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
  open FlatStepsAPI {FS} using (FlatSteps; step-at; FlatSteps-++) renaming ([] to done)

  -- what a cell's build leaves
  record Built (fs fs′ : FlatState) (bot : ℕ) (sz : ℕ) (w : List W) (lb lc lf lo : LabelId) : Set where
    field
      b-cell  : At (heapMem (floc fs′)) (sz , AllocState.next-heap-ref (falloc fs)) 0
                  (cellPtr (sz , AllocState.next-heap-ref (falloc fs)) ∷ SV-Code lb ∷ SV-Code lc ∷ SV-Code lf ∷ SV-Code lo ∷ w)
      b-top   : slot fs′ (bot ∸ 1) ≡ just (cellPtr (sz , AllocState.next-heap-ref (falloc fs)))
      b-slots : ∀ x → ¬ x ≡ bot ∸ 1 → slot fs′ x ≡ slot fs x
      b-heap  : ∀ (hl : HeapLocation) → ¬ HeapLocation.heap-ref hl ≡ mkHeapRef (AllocState.next-heap-ref (falloc fs))
              → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl
      b-next  : AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs))
      b-halt  : fhalted (floc fs′) ≡ fhalted (floc fs)
      b-ran   : Ran (12 + (nsteps (length w) + 2)) ((hdr + length w) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) bot fs fs′
  open Built

  -- ★ a closure's or a ν's cell: the header, the contents (from the stack's
  -- top) after it, the cell's pointer in the contents' place
  cell-build : ∀ prog (fs : FlatState) (bot wc : ℕ) (w : List W) (sz : ℕ) (lb lc lf lo : LabelId)
             → length w ≡ wc → SlotsAt (slot fs) (bot ∸ wc) w → 1 ≤ bot
             → Seg prog (fpc fs) (headerTr wc lb lc lf lo ++ mvSP (bot ∸ wc) hdr wc ++ mov-to-output ∷ store-at-slot (bot ∸ 1) ∷ [])
             → fhalted (floc fs) ≡ false → bot ≤ Fr fs → wc ≤ bot
             → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
             → Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps wc + 2)) fs fs′ × Built fs fs′ bot sz w lb lc lf lo
  cell-build prog fs bot wc w sz lb lc lf lo lw sw one≤ s h Bb wcb fz = go (header-run prog fs wc lb lc lf lo (Seg-++ˡ prog (fpc fs) (headerTr wc lb lc lf lo) _ s) h fz)
    where
      r = AllocState.next-heap-ref (falloc fs)
      src = bot ∸ wc
      P = AtDynamic {FS} (heap-loc (mkHeapRef r) 0)
      rest₁ = Seg-++ʳ prog (fpc fs) (headerTr wc lb lc lf lo) _ s
      go : Σ FlatState (λ fs₁ → FlatSteps prog 12 fs fs₁ × Header fs fs₁ wc lb lc lf lo)
         → Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps wc + 2)) fs fs′ × Built fs fs′ bot sz w lb lc lf lo
      go (fs₁ , st₁ , H) = go₂ (mvSP-run prog fs₁ P src hdr wc seg₂ h₁ (h-in H) (h-io H) def (λ k _ → refl) ib (trans (cong (λ al → AllocState.freed al r) (h-alloc H)) fz) (λ k k′ _ _ ())
                                  (infr B₁ (Data.Nat.Properties.≤-reflexive (Data.Nat.Properties.m∸n+n≡m wcb))))
        where
          import Data.Nat.Properties
          B₁ : bot ≤ Fr fs₁
          B₁ = subst (bot ≤_) (sym (cong AllocState.frame-slots (h-alloc H))) Bb
          h₁ : fhalted (floc fs₁) ≡ false
          h₁ = trans (h-halt H) h
          seg₂ : Seg prog (fpc fs₁) (mvSP src hdr wc)
          seg₂ = subst (λ z → Seg prog z (mvSP src hdr wc)) (trans (+-comm (fpc fs) 12) (sym (h-pc H)))
                   (Seg-++ˡ prog (fpc fs + 12) (mvSP src hdr wc) _ rest₁)
          cfEq : AllocState.current-frame (falloc fs₁) ≡ AllocState.current-frame (falloc fs)
          cfEq = cong AllocState.current-frame (h-alloc H)
          slot₁ : ∀ x → slot fs₁ x ≡ slot fs x
          slot₁ x = trans (cong (λ m → m (AllocState.current-frame (falloc fs₁)) x) (h-stack H))
                          (cong (λ f → LocState.stackMem (floc fs) f x) cfEq)
          def : ∀ k → k < wc → Σ W λ v → slot fs₁ (k + src) ≡ just v
          def k k< = let (v , e) = slots-def {slot fs} {src} w sw k (subst (k <_) (sym lw) k<) in v , trans (slot₁ (k + src)) e
          ib : ∀ k → k < wc → ExecFinal.in-block? {FS} (AllocState.block-size (falloc fs₁)) (offsetLoc P (k + hdr)) ≡ true
          ib k k< = trans (cong (λ bs → ((k + hdr) + 0) Data.Nat.<ᵇ AllocState.block-size bs r) (h-alloc H))
                      (trans (cong (((k + hdr) + 0) Data.Nat.<ᵇ_) (size-with-same (hdr + wc) r (AllocState.block-size (falloc fs))))
                        (<ᵇ-true (subst (_< hdr + wc) (sym (trans (Data.Nat.Properties.+-identityʳ (k + hdr)) (+-comm k hdr)))
                                    (Data.Nat.Properties.+-monoʳ-< hdr k<))))
          -- the fresh block below the counter, its words inside it (D443)
          lt₁ : r < AllocState.next-heap-ref (falloc fs₁)
          lt₁ = subst (r <_) (sym (cong AllocState.next-heap-ref (h-alloc H))) (Data.Nat.Properties.n<1+n r)
          bnd₁ : ∀ k → k < wc → (k + hdr) < AllocState.block-size (falloc fs₁) r
          bnd₁ k k< = subst (k + hdr <_)
                        (sym (trans (cong (λ bs → AllocState.block-size bs r) (h-alloc H)) (size-with-same (hdr + wc) r (AllocState.block-size (falloc fs)))))
                        (subst (_< hdr + wc) (+-comm hdr k) (Data.Nat.Properties.+-monoʳ-< hdr k<))
          go₂ : Σ FlatState (λ fs₂ → FlatSteps prog (nsteps wc) fs₁ fs₂ × MovedW fs₁ fs₂ P src hdr wc)
              → Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps wc + 2)) fs fs′ × Built fs fs′ bot sz w lb lc lf lo
          go₂ (fs₂ , st₂ , M) =
            fs₄ ,
            FlatSteps-++ st₁ (FlatSteps-++ st₂ (step-at fs₃ (h₂ , f₃) (mov-out-step fs₂ (trans (MovedW.w-io M) (h-io H))) (step-at fs₄ (h₂ , f₄)
                   (store-step fs₃ (bot ∸ 1) (<-≤-trans (pred< one≤) (subst (bot ≤_) (sym (cong AllocState.frame-slots (w-alloc M))) B₁)) refl) done))) ,
            record { b-cell = cell ; b-top = top ; b-slots = slots ; b-heap = heap ; b-next = next ; b-halt = trans (wm-halt M) (h-halt H)
                   ; b-ran = subst (λ z → Ran (12 + (nsteps z + 2)) ((hdr + z) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) bot fs fs₄) (sym lw)
                               (ran-trans (ranH H) (ran-trans (ranW M (λ f x ne k k< ()) (λ x k k< ()) (λ hl lt k k< → fresh-block (AllocState.next-heap-ref (falloc fs)) hl (k + hdr) lt) (inb-write r M lt₁ bnd₁)) (ran-trans (ran-regs _) (ran-store fs₃ (bot ∸ 1) _ (pred< one≤))))) }
            where
              fs₃ = record fs₂ { floc = record (floc fs₂) { regs = writeReg (LocState.regs (floc fs₂)) Output (readReg (LocState.regs (floc fs₂)) Input1) }
                               ; fpc = suc (fpc fs₂) }
              cf₃ = AllocState.current-frame (falloc fs₃)
              fs₄ = record fs₃ { floc = MemOps.writeLoc {FS} (floc fs₃) (AtStack cf₃ (bot ∸ 1)) (readReg (LocState.regs (floc fs₃)) Output)
                               ; fpc = suc (fpc fs₃) }
              h₂ : fhalted (floc fs₂) ≡ false
              h₂ = trans (wm-halt M) h₁
              rest₂ = Seg-++ʳ prog (fpc fs + 12) (mvSP src hdr wc) _ (Seg-++ʳ prog (fpc fs) (headerTr wc lb lc lf lo) _ s)
              pcEq : (fpc fs + 12) + length (mvSP src hdr wc) ≡ fpc fs₂
              pcEq = trans (cong ((fpc fs + 12) +_) (len-mvSP src hdr wc))
                       (trans (+-comm (fpc fs + 12) (nsteps wc))
                         (trans (cong (nsteps wc +_) (trans (+-comm (fpc fs) 12) (sym (h-pc H)))) (sym (w-pc M))))
              f₃ : fetch prog (fpc fs₂) ≡ just mov-to-output
              f₃ = subst (λ z → fetch prog z ≡ just mov-to-output) pcEq (proj₁ rest₂)
              f₄ : fetch prog (fpc fs₃) ≡ just (store-at-slot (bot ∸ 1))
              f₄ = subst (λ z → fetch prog (suc z) ≡ just (store-at-slot (bot ∸ 1))) pcEq (proj₁ (proj₂ rest₂))
              ptr : readReg (LocState.regs (floc fs₂)) Input1 ≡ cellPtr (sz , r)
              ptr = trans (w-in M) (h-in H)
              top : slot fs₄ (bot ∸ 1) ≡ just (cellPtr (sz , r))
              top = trans (store-same (floc fs₃) cf₃ (bot ∸ 1) _) (cong just ptr)
              cfEq₂ : AllocState.current-frame (falloc fs₂) ≡ AllocState.current-frame (falloc fs₁)
              cfEq₂ = cong AllocState.current-frame (w-alloc M)
              slots : ∀ x → ¬ x ≡ bot ∸ 1 → slot fs₄ x ≡ slot fs x
              slots x ne =
                trans (store-other (floc fs₃) cf₃ (bot ∸ 1) _ x (λ e → ne (sym e)))
                  (trans (w-rest M (AtStack cf₃ x) (λ _ _ ()))
                    (trans (cong (λ f → LocState.stackMem (floc fs₁) f x) cfEq₂) (slot₁ x)))
              ref-of : _ → _
              ref-of (AtDynamic hl) = HeapLocation.heap-ref hl
              ref-of (AtStack _ _)  = mkHeapRef 0
              heap : ∀ (hl : HeapLocation) → ¬ HeapLocation.heap-ref hl ≡ mkHeapRef r → heapMem (floc fs₄) hl ≡ heapMem (floc fs) hl
              heap hl ne = trans (w-rest M (AtDynamic hl) (λ k _ e → ne (cong ref-of e))) (h-other H hl ne)
              next : AllocState.next-heap-ref (falloc fs₄) ≡ suc r
              next = trans (cong AllocState.next-heap-ref (w-alloc M)) (cong AllocState.next-heap-ref (h-alloc H))
              -- the header's words: not the contents' offsets
              off-of : _ → ℕ
              off-of (AtDynamic (heap-loc _ o)) = o
              off-of (AtStack _ _)              = 0
              in-hdr : ∀ k → k < hdr → ∀ j → ¬ AtDynamic {FS} (heap-loc (mkHeapRef r) k) ≡ offsetLoc P (j + hdr)
              in-hdr k k< j e = Data.Nat.Properties.<-irrefl (cong off-of e)
                                  (<-≤-trans k< (≤-trans (m≤n+m hdr j) (≤-reflexive (sym (Data.Nat.Properties.+-identityʳ (j + hdr))))))
              hw : ∀ k → k < hdr → heapMem (floc fs₄) (heap-loc (mkHeapRef r) k) ≡ heapMem (floc fs₁) (heap-loc (mkHeapRef r) k)
              hw k k< = w-rest M (AtDynamic (heap-loc (mkHeapRef r) k)) (λ j _ → in-hdr k k< j)
              hd = h-words H
              cell : At (heapMem (floc fs₄)) (sz , r) 0 (cellPtr (sz , r) ∷ SV-Code lb ∷ SV-Code lc ∷ SV-Code lf ∷ SV-Code lo ∷ w)
              cell = trans (hw 0 (s≤s z≤n)) (proj₁ hd)
                   , trans (hw 1 (s≤s (s≤s z≤n))) (proj₁ (proj₂ hd))
                   , trans (hw 2 (s≤s (s≤s (s≤s z≤n)))) (proj₁ (proj₂ (proj₂ hd)))
                   , trans (hw 3 (s≤s (s≤s (s≤s (s≤s z≤n))))) (proj₁ (proj₂ (proj₂ (proj₂ hd))))
                   , trans (hw 4 (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))) (proj₂ (proj₂ (proj₂ (proj₂ hd))))
                   , slots-at {heapMem (floc fs₄)} {slot fs} {sz , r} w hdr src
                       (λ k k< → trans (cong (λ z → heapMem (floc fs₂) (heap-loc (mkHeapRef r) z)) (sym (Data.Nat.Properties.+-identityʳ (k + hdr))))
                                   (trans (w-moved M k (subst (k <_) lw k<)) (slot₁ (k + src))))
                       sw

  ----------------------------------------------------------------------
  -- ★ After a cell's build: the environment and the rest of the stack kept
  -- (every held cell is older than the fresh block), the pointer the top.
  ----------------------------------------------------------------------

  open import Once.LinCore.Image.Configurations fmt bw using (Stk; _∷ˢ_; Slots; _∥_)
  open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
  open import Once.LinCore.Core.Values fmt bw using (MV)
  open CfgW
  open import Data.Sum using (inj₁; inj₂)

  -- the stack's new top, just below it (as `LowerSim`'s)
  new-top : ∀ B a s → (B ∸ s) ∸ a ≡ B ∸ (a + s)
  new-top B a s = trans (Data.Nat.Properties.∸-+-assoc B s a) (cong (B ∸_) (+-comm s a))
    where import Data.Nat.Properties

  after-cell : ∀ {fs fs′ : FlatState} (φ : Frame) {Es A S} {es : Slots Es} {os : Stk S} {v : MV A} {sz w lb lc lf lo}
             → Built fs fs′ (budget φ ∸ ws S) sz w lb lc lf lo
             → CfgW (heapMem (floc fs)) (slot fs) φ (es ∥ v ∷ˢ os)
             → (∀ j → AllocState.next-heap-ref (falloc fs) ≤ serial j → cntE es j ≡ 0 × cntS (v ∷ˢ os) j ≡ 0)
             → 1 + ws S ≤ OP φ
             → EnvW (heapMem (floc fs′)) (slot fs′) es × StkW (heapMem (floc fs′)) (slot fs′) φ os
               × slot fs′ (budget φ ∸ (1 + ws S)) ≡ just (cellPtr (sz , AllocState.next-heap-ref (falloc fs)))
               × (∀ j k → 1 ≤ cnt v j → heapMem (floc fs′) (cellLoc j k) ≡ heapMem (floc fs) (cellLoc j k))
  after-cell {fs} {fs′} φ {Es} {A} {S} {es} {os} {v} Bd C fresh fit =
    envW-heap es (λ j k c → b-heap Bd (cellLoc j k) (ne-of j (≤-trans c (m≤m+n (cntE es j) _))))
      (envW-frame es (λ x x< → b-slots Bd x (λ e → Data.Nat.Properties.<-irrefl e (<-≤-trans x< env≤))) (c-env C)) ,
    stkW-heap os (λ j k c → b-heap Bd (cellLoc j k) (ne-of j (≤-trans c (≤-trans (m≤n+m (cntS os j) (cnt v j)) (m≤n+m _ (cntE es j))))))
      (stkW-frame os fitS (λ x lo _ → b-slots Bd x (λ e → Data.Nat.Properties.<-irrefl (sym e) (<-≤-trans b1<b lo))) (proj₂ (c-stk C))) ,
    trans (cong (slot fs′) (sym (new-top (budget φ) 1 (ws S)))) (b-top Bd) ,
    (λ j k c → b-heap Bd (cellLoc j k) (ne-of j (≤-trans c (≤-trans (m≤m+n (cnt v j) (cntS os j)) (m≤n+m _ (cntE es j))))))
    where
      import Data.Nat.Properties
      r = AllocState.next-heap-ref (falloc fs)
      bot = budget φ ∸ ws S
      ne-of : ∀ j → 1 ≤ cntE es j + cntS (v ∷ˢ os) j → ¬ mkHeapRef (serial j) ≡ mkHeapRef r
      ne-of j c e =
        let (z₁ , z₂) = fresh j (≤-reflexive (sym (cong HeapRef.ref-id e)))
        in Data.Nat.Properties.<-irrefl refl (subst (λ q → 0 < q) (zero₂ z₁ z₂) c)
        where open import Once.Memory.HeapAddress using (module HeapRef)
              zero₂ : cntE es j ≡ 0 → cntS (v ∷ˢ os) j ≡ 0 → cntE es j + cntS (v ∷ˢ os) j ≡ 0
              zero₂ a b = cong₂ _+_ a b
      fitB : 1 + ws S ≤ budget φ
      fitB = ≤-trans fit (m≤n+m (OP φ) (EP φ))
      fitS : ws S ≤ budget φ
      fitS = ≤-trans (m≤n+m (ws S) 1) fitB
      env≤ : ws Es ≤ bot ∸ 1
      env≤ = ≤-trans (c-efit C) (subst (EP φ ≤_) (sym (new-top (budget φ) 1 (ws S))) (env-below φ (1 + ws S) fit))
      b1<b : bot ∸ 1 < bot
      b1<b = Data.Nat.Properties.∸-monoʳ-< {o = 0} (s≤s z≤n) (≤∸ 1 (ws S) (budget φ) fitB)

  ----------------------------------------------------------------------
  -- ★ `llam`, `llamω`, `lunf`: a closure's or a ν's cell, its pointer on
  -- the stack in its contents' place.
  ----------------------------------------------------------------------

  open import Once.LinCore.Image.Universe fmt bw using (module In; allK; kc; kf; cty; DS)
  open Univ using (tys; nus; obs; cts; lct)
  open In U using (inCc; inFc; inO)
  open import Once.LinCore.Lower fmt bw using (tl; idx; lentW; lentW-eq)
  open import Once.LinCore.Image.Machine fmt bw using (kbody1; kbodyω; kobs; key-of; bsig)
  open import Once.LinCore.Core.Values fmt bw using (mfn; mnu; c1; cω; cωᶜ; szc; szν)
  open import Data.List.Membership.Propositional using (_∈_)

  llam-sim : ∀ prog (fs : FlatState) (φ : Frame) {Γ} {ds : Defs Γ} {g X A B Es S} {b : Tm Γ One (X ⊗t A) B} {γ : Gd g b}
               {es : Slots Es} {os : Stk S} {x : MV X}
           → (kb : (_ , kbody1 ds b γ) ∈ allK U) (xt : X ∈ cts U)
           → (∀ j → AllocState.next-heap-ref (falloc fs) ≤ serial j → cntE es j ≡ 0 × cntS (x ∷ˢ os) j ≡ 0)
           → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
           → Seg prog (fpc fs) (headerTr (wsz X) (tl (idx kb)) (tl (idx (inCc xt))) (tl (idx (inFc xt))) (tl (idx kb))
                                ++ mvSP ((budget φ ∸ ws S) ∸ wsz X) hdr (wsz X)
                                ++ mov-to-output ∷ store-at-slot ((budget φ ∸ ws S) ∸ 1) ∷ [])
           → fhalted (floc fs) ≡ false → budget φ ≤ Fr fs
           → CfgW (heapMem (floc fs)) (slot fs) φ (es ∥ x ∷ˢ os)
           → ws (Fn once g A B ∷ S) ≤ OP φ
           → Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′
               × CfgW (heapMem (floc fs′)) (slot fs′) φ (es ∥ mfn (szc X , AllocState.next-heap-ref (falloc fs)) (c1 ds b γ) x ∷ˢ os)
               × AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs)) × Ran (12 + (nsteps (wsz X) + 2)) ((hdr + wsz X) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′
  llam-sim prog fs φ {ds = ds} {g} {X} {A} {B} {Es} {S} {b} {γ} {es} {os} {x} kb xt fresh fz s h Bf C fit = fin (c-stk C)
    where
      import Data.Nat.Properties
      bot = budget φ ∸ ws S
      lb = tl (idx kb) ; lc = tl (idx (inCc xt)) ; lf = tl (idx (inFc xt)) ; lo = tl (idx kb)
      Res = Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′
              × CfgW (heapMem (floc fs′)) (slot fs′) φ (es ∥ mfn (szc X , AllocState.next-heap-ref (falloc fs)) (c1 ds b γ) x ∷ˢ os)
              × AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs)) × Ran (12 + (nsteps (wsz X) + 2)) ((hdr + wsz X) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′
      one≤ : 1 ≤ bot
      one≤ = ≤∸ 1 (ws S) (budget φ) (≤-trans fit (m≤n+m (OP φ) (EP φ)))
      fin : StkW (heapMem (floc fs)) (slot fs) φ (x ∷ˢ os) → Res
      fin ((wx , px , sx) , rest) =
        built (cell-build prog fs bot (wsz X) wx (szc X) lb lc lf lo (vw-len px)
                 (subst (λ z → SlotsAt (slot fs) z wx) (sym (new-top (budget φ) (wsz X) (ws S))) sx) one≤ s h
                 (≤-trans (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) Bf)
                 (≤∸ (wsz X) (ws S) (budget φ) (≤-trans (c-sfit C) (m≤n+m (OP φ) (EP φ)))) fz)
        where
          built : Σ FlatState (λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′ × Built fs fs′ bot (szc X) wx lb lc lf lo) → Res
          built (fs′ , st , Bd) = after (after-cell φ Bd C fresh fit)
            where
              after : EnvW (heapMem (floc fs′)) (slot fs′) es × StkW (heapMem (floc fs′)) (slot fs′) φ os
                      × slot fs′ (budget φ ∸ (1 + ws S)) ≡ just (cellPtr (szc X , AllocState.next-heap-ref (falloc fs)))
                      × (∀ j k → 1 ≤ cnt x j → heapMem (floc fs′) (cellLoc j k) ≡ heapMem (floc fs) (cellLoc j k))
                    → Res
              after (ev , st′ , top , cells) =
                fs′ , st ,
                record { c-env  = ev
                       ; c-stk  = ( cellPtr (szc X , AllocState.next-heap-ref (falloc fs)) ∷ []
                                  , vfn tt (xt , refl) (xt , refl) (kb , refl) (vw-frame px (λ j k c → cells j k c)) (b-cell Bd)
                                  , (top , tt) )
                                , st′
                       ; c-efit = c-efit C ; c-sfit = fit } ,
                b-next Bd , ran-hi (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) (subst (λ z → Ran (12 + (nsteps z + 2)) ((hdr + z) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) bot fs fs′) (vw-len px) (b-ran Bd))

  -- ★ `llamω`
  llamω-sim : ∀ prog (fs : FlatState) (φ : Frame) {Γ} {ds : Defs Γ} {g X A B Es S} {b : Tm Γ X A B} {γ : Gd g b}
               {es : Slots Es} {os : Stk S} {x : MV X}
           → (kb : lct U (Fn many g A B) ≡ true → (_ , kbodyω ds b γ) ∈ allK U) (xt : X ∈ cts U) (ko : (_ , kbody1 ds (ownω b) (own-gdb b γ)) ∈ allK U)
           → (∀ j → AllocState.next-heap-ref (falloc fs) ≤ serial j → cntE es j ≡ 0 × cntS (x ∷ˢ os) j ≡ 0)
           → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
           → Seg prog (fpc fs) (headerTr (wsz X) (tl (lentW (lct U (Fn many g A B)) kb (idx ko))) (tl (idx (inCc xt))) (tl (idx (inFc xt))) (tl (idx ko))
                                ++ mvSP ((budget φ ∸ ws S) ∸ wsz X) hdr (wsz X)
                                ++ mov-to-output ∷ store-at-slot ((budget φ ∸ ws S) ∸ 1) ∷ [])
           → fhalted (floc fs) ≡ false → budget φ ≤ Fr fs
           → CfgW (heapMem (floc fs)) (slot fs) φ (es ∥ x ∷ˢ os)
           → ws (Fn many g A B ∷ S) ≤ OP φ
           → Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′
               × CfgW (heapMem (floc fs′)) (slot fs′) φ (es ∥ mfn (szc X , AllocState.next-heap-ref (falloc fs)) (cω ds b γ) x ∷ˢ os)
               × AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs)) × Ran (12 + (nsteps (wsz X) + 2)) ((hdr + wsz X) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′
  llamω-sim prog fs φ {ds = ds} {g} {X} {A} {B} {Es} {S} {b} {γ} {es} {os} {x} kb xt ko fresh fz s h Bf C fit = fin (c-stk C)
    where
      import Data.Nat.Properties
      bot = budget φ ∸ ws S
      lb = tl (lentW (lct U (Fn many g A B)) kb (idx ko)) ; lc = tl (idx (inCc xt)) ; lf = tl (idx (inFc xt)) ; lo = tl (idx ko)
      Res = Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′
              × CfgW (heapMem (floc fs′)) (slot fs′) φ (es ∥ mfn (szc X , AllocState.next-heap-ref (falloc fs)) (cω ds b γ) x ∷ˢ os)
              × AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs)) × Ran (12 + (nsteps (wsz X) + 2)) ((hdr + wsz X) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′
      one≤ : 1 ≤ bot
      one≤ = ≤∸ 1 (ws S) (budget φ) (≤-trans fit (m≤n+m (OP φ) (EP φ)))
      fin : StkW (heapMem (floc fs)) (slot fs) φ (x ∷ˢ os) → Res
      fin ((wx , px , sx) , rest) =
        built (cell-build prog fs bot (wsz X) wx (szc X) lb lc lf lo (vw-len px)
                 (subst (λ z → SlotsAt (slot fs) z wx) (sym (new-top (budget φ) (wsz X) (ws S))) sx) one≤ s h
                 (≤-trans (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) Bf)
                 (≤∸ (wsz X) (ws S) (budget φ) (≤-trans (c-sfit C) (m≤n+m (OP φ) (EP φ)))) fz)
        where
          built : Σ FlatState (λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′ × Built fs fs′ bot (szc X) wx lb lc lf lo) → Res
          built (fs′ , st , Bd) = after (after-cell φ Bd C fresh fit)
            where
              after : EnvW (heapMem (floc fs′)) (slot fs′) es × StkW (heapMem (floc fs′)) (slot fs′) φ os
                      × slot fs′ (budget φ ∸ (1 + ws S)) ≡ just (cellPtr (szc X , AllocState.next-heap-ref (falloc fs)))
                      × (∀ j k → 1 ≤ cnt x j → heapMem (floc fs′) (cellLoc j k) ≡ heapMem (floc fs) (cellLoc j k))
                    → Res
              after (ev , st′ , top , cells) =
                fs′ , st ,
                record { c-env  = ev
                       ; c-stk  = ( cellPtr (szc X , AllocState.next-heap-ref (falloc fs)) ∷ []
                                  , vfn (λ e → kb e , cong (λ j → SV-Code (tl j)) (lentW-eq (lct U (Fn many g A B)) kb (idx ko) e)) (xt , refl) (xt , refl) (ko , refl) (vw-frame px (λ j k c → cells j k c)) (b-cell Bd)
                                  , (top , tt) )
                                , st′
                       ; c-efit = c-efit C ; c-sfit = fit } ,
                b-next Bd , ran-hi (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) (subst (λ z → Ran (12 + (nsteps z + 2)) ((hdr + z) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) bot fs fs′) (vw-len px) (b-ran Bd))

  -- ★ D480: `llamωᶜ` (a closure that keeps its owned body)
  llamωᶜ-sim : ∀ prog (fs : FlatState) (φ : Frame) {Γ} {ds : Defs Γ} {g X A B Es S} {b₀ : Tm Γ One (X ⊗t A) B} {γ : Gd g b₀}
               {es : Slots Es} {os : Stk S} {x : MV X}
           → (kb : lct U (Fn many g A B) ≡ true → (_ , kbodyω ds (cin b₀) (cin-gd b₀ γ)) ∈ allK U) (xt : X ∈ cts U) (ko : (_ , kbody1 ds b₀ γ) ∈ allK U)
           → (∀ j → AllocState.next-heap-ref (falloc fs) ≤ serial j → cntE es j ≡ 0 × cntS (x ∷ˢ os) j ≡ 0)
           → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
           → Seg prog (fpc fs) (headerTr (wsz X) (tl (lentW (lct U (Fn many g A B)) kb (idx ko))) (tl (idx (inCc xt))) (tl (idx (inFc xt))) (tl (idx ko))
                                ++ mvSP ((budget φ ∸ ws S) ∸ wsz X) hdr (wsz X)
                                ++ mov-to-output ∷ store-at-slot ((budget φ ∸ ws S) ∸ 1) ∷ [])
           → fhalted (floc fs) ≡ false → budget φ ≤ Fr fs
           → CfgW (heapMem (floc fs)) (slot fs) φ (es ∥ x ∷ˢ os)
           → ws (Fn many g A B ∷ S) ≤ OP φ
           → Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′
               × CfgW (heapMem (floc fs′)) (slot fs′) φ (es ∥ mfn (szc X , AllocState.next-heap-ref (falloc fs)) (cωᶜ ds b₀ γ) x ∷ˢ os)
               × AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs)) × Ran (12 + (nsteps (wsz X) + 2)) ((hdr + wsz X) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′
  llamωᶜ-sim prog fs φ {ds = ds} {g} {X} {A} {B} {Es} {S} {b₀} {γ} {es} {os} {x} kb xt ko fresh fz s h Bf C fit = fin (c-stk C)
    where
      import Data.Nat.Properties
      bot = budget φ ∸ ws S
      lb = tl (lentW (lct U (Fn many g A B)) kb (idx ko)) ; lc = tl (idx (inCc xt)) ; lf = tl (idx (inFc xt)) ; lo = tl (idx ko)
      Res = Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′
              × CfgW (heapMem (floc fs′)) (slot fs′) φ (es ∥ mfn (szc X , AllocState.next-heap-ref (falloc fs)) (cωᶜ ds b₀ γ) x ∷ˢ os)
              × AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs)) × Ran (12 + (nsteps (wsz X) + 2)) ((hdr + wsz X) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′
      one≤ : 1 ≤ bot
      one≤ = ≤∸ 1 (ws S) (budget φ) (≤-trans fit (m≤n+m (OP φ) (EP φ)))
      fin : StkW (heapMem (floc fs)) (slot fs) φ (x ∷ˢ os) → Res
      fin ((wx , px , sx) , rest) =
        built (cell-build prog fs bot (wsz X) wx (szc X) lb lc lf lo (vw-len px)
                 (subst (λ z → SlotsAt (slot fs) z wx) (sym (new-top (budget φ) (wsz X) (ws S))) sx) one≤ s h
                 (≤-trans (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) Bf)
                 (≤∸ (wsz X) (ws S) (budget φ) (≤-trans (c-sfit C) (m≤n+m (OP φ) (EP φ)))) fz)
        where
          built : Σ FlatState (λ fs′ → FlatSteps prog (12 + (nsteps (wsz X) + 2)) fs fs′ × Built fs fs′ bot (szc X) wx lb lc lf lo) → Res
          built (fs′ , st , Bd) = after (after-cell φ Bd C fresh fit)
            where
              after : EnvW (heapMem (floc fs′)) (slot fs′) es × StkW (heapMem (floc fs′)) (slot fs′) φ os
                      × slot fs′ (budget φ ∸ (1 + ws S)) ≡ just (cellPtr (szc X , AllocState.next-heap-ref (falloc fs)))
                      × (∀ j k → 1 ≤ cnt x j → heapMem (floc fs′) (cellLoc j k) ≡ heapMem (floc fs) (cellLoc j k))
                    → Res
              after (ev , st′ , top , cells) =
                fs′ , st ,
                record { c-env  = ev
                       ; c-stk  = ( cellPtr (szc X , AllocState.next-heap-ref (falloc fs)) ∷ []
                                  , vfn (λ e → kb e , cong (λ j → SV-Code (tl j)) (lentW-eq (lct U (Fn many g A B)) kb (idx ko) e)) (xt , refl) (xt , refl) (ko , refl) (vw-frame px (λ j k c → cells j k c)) (b-cell Bd)
                                  , (top , tt) )
                                , st′
                       ; c-efit = c-efit C ; c-sfit = fit } ,
                b-next Bd , ran-hi (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) (subst (λ z → Ran (12 + (nsteps z + 2)) ((hdr + z) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) bot fs fs′) (vw-len px) (b-ran Bd))

  -- ★ `lunf`: a ν's cell, its code word its observation block at the empty
  -- table (D442), its copy and free its cell type's
  lunf-sim : ∀ prog (fs : FlatState) (φ : Frame) {F S₀ Es S}
               {es : Slots Es} {os : Stk S} {p : MV (Coalg F S₀ ⊗t S₀)}
           → (n : (F , S₀) ∈ nus U) (o : (_ , ε) ∈ obs U) (ct : cty (F , S₀) ∈ cts U)
           → (∀ j → AllocState.next-heap-ref (falloc fs) ≤ serial j → cntE es j ≡ 0 × cntS (p ∷ˢ os) j ≡ 0)
           → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
           → Seg prog (fpc fs) (headerTr (wsz (cty (F , S₀))) (tl (idx (inO o n))) (tl (idx (inCc ct))) (tl (idx (inFc ct))) (tl (idx (inO o n)))
                                ++ mvSP ((budget φ ∸ ws S) ∸ wsz (cty (F , S₀))) hdr (wsz (cty (F , S₀)))
                                ++ mov-to-output ∷ store-at-slot ((budget φ ∸ ws S) ∸ 1) ∷ [])
           → fhalted (floc fs) ≡ false → budget φ ≤ Fr fs
           → CfgW (heapMem (floc fs)) (slot fs) φ (es ∥ p ∷ˢ os)
           → ws (Nu F ∷ S) ≤ OP φ
           → Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps (wsz (cty (F , S₀))) + 2)) fs fs′
               × CfgW (heapMem (floc fs′)) (slot fs′) φ (es ∥ mnu (szν F S₀ , AllocState.next-heap-ref (falloc fs)) p ∷ˢ os)
               × AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs)) × Ran (12 + (nsteps (wsz (cty (F , S₀))) + 2)) ((hdr + wsz (cty (F , S₀))) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′
  lunf-sim prog fs φ {F} {S₀} {Es} {S} {es} {os} {p} n o ct fresh fz s h Bf C fit = fin (c-stk C)
    where
      import Data.Nat.Properties
      bot = budget φ ∸ ws S
      wP = wsz (cty (F , S₀))
      lb = tl (idx (inO o n)) ; lc = tl (idx (inCc ct)) ; lf = tl (idx (inFc ct)) ; lo = tl (idx (inO o n))
      Res = Σ FlatState λ fs′ → FlatSteps prog (12 + (nsteps wP + 2)) fs fs′
              × CfgW (heapMem (floc fs′)) (slot fs′) φ (es ∥ mnu (szν F S₀ , AllocState.next-heap-ref (falloc fs)) p ∷ˢ os)
              × AllocState.next-heap-ref (falloc fs′) ≡ suc (AllocState.next-heap-ref (falloc fs)) × Ran (12 + (nsteps wP + 2)) ((hdr + wP) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) (budget φ) fs fs′
      one≤ : 1 ≤ bot
      one≤ = ≤∸ 1 (ws S) (budget φ) (≤-trans fit (m≤n+m (OP φ) (EP φ)))
      fin : StkW (heapMem (floc fs)) (slot fs) φ (p ∷ˢ os) → Res
      fin ((wp , pp , sp) , rest) =
        built (cell-build prog fs bot wP wp (szν F S₀) lb lc lf lo (vw-len pp)
                 (subst (λ z → SlotsAt (slot fs) z wp) (sym (new-top (budget φ) wP (ws S))) sp) one≤ s h
                 (≤-trans (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) Bf)
                 (≤∸ (wP) (ws S) (budget φ) (≤-trans (c-sfit C) (m≤n+m (OP φ) (EP φ)))) fz)
        where
          built : Σ FlatState (λ fs′ → FlatSteps prog (12 + (nsteps wP + 2)) fs fs′ × Built fs fs′ bot (szν F S₀) wp lb lc lf lo) → Res
          built (fs′ , st , Bd) = after (after-cell φ Bd C fresh fit)
            where
              after : EnvW (heapMem (floc fs′)) (slot fs′) es × StkW (heapMem (floc fs′)) (slot fs′) φ os
                      × slot fs′ (budget φ ∸ (1 + ws S)) ≡ just (cellPtr (szν F S₀ , AllocState.next-heap-ref (falloc fs)))
                      × (∀ j k → 1 ≤ cnt p j → heapMem (floc fs′) (cellLoc j k) ≡ heapMem (floc fs) (cellLoc j k))
                    → Res
              after (ev , st′ , top , cells) =
                fs′ , st ,
                record { c-env  = ev
                       ; c-stk  = ( cellPtr (szν F S₀ , AllocState.next-heap-ref (falloc fs)) ∷ []
                                  , vnu (inO o n , refl) (ct , refl) (ct , refl) (inO o n , refl) (vw-frame pp (λ j k c → cells j k c)) (b-cell Bd)
                                  , (top , tt) )
                                , st′
                       ; c-efit = c-efit C ; c-sfit = fit } ,
                b-next Bd , ran-hi (Data.Nat.Properties.m∸n≤m (budget φ) (ws S)) (subst (λ z → Ran (12 + (nsteps z + 2)) ((hdr + z) ∷ []) [] (AllocState.next-heap-ref (falloc fs)) bot fs fs′) (vw-len pp) (b-ran Bd))
