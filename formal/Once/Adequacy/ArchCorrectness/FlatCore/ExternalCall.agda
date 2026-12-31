-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalCall (plan 0.111 S4 (c))
--
-- AN EXTERNAL CALL THAT RETURNED, arch-free. `PreservesCaller s s′` is what
-- Once's generated code needs of it (`FlatCore.PreservesCaller`): its role registers kept (all but the two
-- the call uses), and every word of its memory that it may read again — the
-- heap below the frontier, the stack from the stack pointer up to the loader's.
-- An arch has it from the contract (`Spec.ABI.Call.Frame`). With it, and the
-- answer in the out register, the compiled correspondence carries over.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Bool using (Bool)
import Data.Bool
import Data.List
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-hd; above-block)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (Label)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalCall
  (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  ⦃ slot-size-nz : NonZero slot-size ⦄
  (word-eq : frame-word FS ≡ slot-size)
  (Reg : Set)
  (roles : RegRoles Reg)
  (State : Set)
  (rreg : State → Reg → ℕ)
  (memory : State → (ℕ → Maybe ℕ))
  (xhalted : State → Bool)
  (heap-base : ℕ)            -- D472: the allocator record's address
  (link-claim : State → ℕ → ℕ → Set)
  (xpc : State → ℕ)
  (Program : Set)
  (compile-trace : AbstractTrace → Program)
  (find-label : Program → Label → Maybe ℕ)
  (blk-off : AbstractTrace → ℕ → ℕ)
  (blk-len : AbstractInstr → ℕ)
  (exec : ℕ → Program → State → Maybe State)
  (modulus : ℕ)
  where

open import Data.Nat.Base using (suc; _+_; _∸_; _≤_; _<_)
import Data.Nat.Base
import Data.Nat.Properties
open import Data.Nat.Base using (_*_; z≤n; zero)
open import Data.Nat.Properties using (≤-trans; <-≤-trans; ≤-<-trans; <-irrefl; <⇒≤; m≤m+n; ≤-reflexive; ≤-refl; +-monoʳ-≤; *-monoˡ-≤; *-distribʳ-+; +-identityʳ; +-cancelʳ-≡; +-comm)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; subst; cong)
open import Once.SigOp.Info using (SigOpInfo)
import Data.Bool.Properties
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; flat-exec-instr; fetch; module FlatState)
open FlatState using (flink; floc; fpc; falloc; fret)
open AbstractExec {FS} using (exec-sigop-output; exec-sigop-halts; decode-at; sigop-gate)
open AllocState using (current-frame; frame-slots; saved-frames)
open LocState using (regs; halted; heapMem; stackMem)
open FrameSemantics FS using (Frame; frame-base; _≟F_)
open ExecFinal {FS} using (in-window)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open RegRoles roles using (reg-of; sp-reg; out-reg; Realised)

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence as CC
import Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds as FB
open import Once.SigOp.Info using (External; SigOpSem; sigop-owner; ext-ffi; ext-calls; ext-emits; ext-halts)
open import Once.Spec.Type using (Type)
open SigOpInfo using (sem)
open Registers using (in1-ok)
open import Data.Bool using (false; true)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
private
  module CFC = FC FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
    using (AddrMap; enc-sv-at; Window; GapNext; window-floor; HeapView; Memory; RetAddrs; RowAt; mhd; mtl; StackWindows; amap; enc-sv; frames-of; readMem; slots; windows-lower; windows-reanchor; RecDef; rec-cell-addr; Slotted; slotted-+; module FlatCorr; module HeapView)
  module CCC = CC o FS slot-size word-eq Reg roles State rreg memory xhalted heap-base link-claim
                 xpc Program compile-trace find-label blk-off blk-len exec modulus
    using (CompiledCorr; module CompiledCorr)
  module FBo = FB o FS slot-size word-eq using (In; FramesIn)
open CFC using (HeapView; Memory; readMem; StackWindows; RetAddrs; frames-of; amap; enc-sv; slots; Slotted; slotted-+
               ; windows-reanchor; windows-lower)
open CFC.HeapView using (hfront; haddr; lo; dom-below; base-front; front-pos; front-lo; rec-dom; rec-addr; dom-slotted)
open CCC using (CompiledCorr)
open CCC.CompiledCorr using (ret-eq; code-eq; dataCorr)
open FBo using (In; FramesIn)

open import Once.Adequacy.ArchCorrectness.FlatCore.PreservesCaller slot-size Reg roles State rreg memory xhalted (FrameSemantics.fs-sclob FS)
  using (PreservesCaller; module PreservesCaller; CallerWord)
open PreservesCaller

------------------------------------------------------------------------
-- The stack's words, kept
------------------------------------------------------------------------
module Kept {mem mem′ : Memory} (sp top : ℕ) (spos : 0 < sp)
            (ag : ∀ a → Slotted a → sp ≤ a → a ≤ top → readMem mem′ a ≡ readMem mem a) where

  -- a live frame is above 0, so it ends at or below the top
  ends : ∀ f b → In top (f , b) → sp ≤ frame-base f → frame-base f + slots b ≤ top
  ends f b (_ , inj₁ z) le = ⊥-elim (<-irrefl refl (<-≤-trans spos (subst (sp ≤_) z le)))
  ends f b (_ , inj₂ e) _ = e

  windows-kept : ∀ {am : CFC.AddrMap} (stk : StackMem FS) (fl : ℕ) (fr : List (Frame × ℕ)) → sp ≤ fl → All (In top) fr
               → StackWindows am mem stk fl fr → StackWindows am mem′ stk fl fr
  windows-kept stk fl []             le _        w                = _
  windows-kept stk fl ((f , b) ∷ fr) le (i ∷ is) (bd , win , rest) =
    bd
    , (λ k k<b v ev → trans (ag (frame-base f + k * slot-size) (slotted-+ k (proj₁ i)) (≤-trans at (m≤m+n (frame-base f) (k * slot-size)))
                               (≤-trans (+-monoʳ-≤ (frame-base f) (*-monoˡ-≤ slot-size (<⇒≤ k<b))) (ends f b i at)))
                            (win k k<b v ev))
    , windows-kept stk (frame-base f + slots b) fr (≤-trans at (m≤m+n (frame-base f) (slots b))) is rest
    where at = ≤-trans le bd

  rets-kept : ∀ (xoff : ℕ → ℕ) {am : CFC.AddrMap} (LK LK′ : ℕ → ℕ → Set) (stk : StackMem FS)
                (fl : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ) → sp ≤ fl → All (In top) fr
            → StackWindows am mem stk fl fr
            → RetAddrs xoff mem LK nothing fr ms rs → RetAddrs xoff mem′ LK′ nothing fr ms rs
  rets-kept xoff LK LK′ stk fl fr             ms []       le is sw r = _
  rets-kept xoff LK LK′ stk fl []             ms (x ∷ rs) le is sw ()
  rets-kept xoff LK LK′ stk fl ((f , b) ∷ fr) ms (x ∷ rs) le (i ∷ is) (bd , win , rest) p = row (CFC.mhd ms) p
    where at = ≤-trans le bd
          up = ≤-trans at (m≤m+n (frame-base f) (slots b))
          row : ∀ c → CFC.RowAt c xoff mem LK nothing f b fr (CFC.mtl ms) x rs → CFC.RowAt c xoff mem′ LK′ nothing f b fr (CFC.mtl ms) x rs
          row false p′ = rets-kept xoff LK LK′ stk (frame-base f + slots b) fr (CFC.mtl ms) (x ∷ rs) up is rest p′
          row true (h , g , t) =
            trans (ag (frame-base f + slots b) (slotted-+ b (proj₁ i)) up (ends f b i at)) h
            , g
            , rets-kept xoff LK LK′ stk (frame-base f + slots b) fr (CFC.mtl ms) rs up is rest t

------------------------------------------------------------------------
-- THE STACK AROUND AN ANSWER IN MEMORY: the callee wrote `n` words of a live
-- frame's window, from slot `j` of frame `g` (`D`), and the abstract machine
-- the same slots; every other word of the caller's is kept.
------------------------------------------------------------------------
module Answered {mem mem′ : Memory} {am : CFC.AddrMap} (sp top : ℕ) (spos : 0 < sp) (g : Frame) (j n : ℕ) (stk stk′ : StackMem FS) where

  buf-lo buf-hi : ℕ
  buf-lo = frame-base g + j * slot-size
  buf-hi = buf-lo + n * slot-size

  D : ℕ → Set
  D a = (buf-lo ≤ a) × (a < buf-hi)

  module _ (ag  : ∀ a → Slotted a → sp ≤ a → a ≤ top → ¬ D a → readMem mem′ a ≡ readMem mem a)
           (far : ∀ f k → ¬ (f ≡ g) → stk′ f k ≡ stk f k)
           (low : ∀ k → k < j → stk′ g k ≡ stk g k)
           (high : ∀ k → n + j ≤ k → stk′ g k ≡ stk g k)
           (new : ∀ k {v} → j ≤ k → k < n + j → stk′ g k ≡ just v → readMem mem′ (frame-base g + k * slot-size) ≡ just (CFC.enc-sv-at am v)) where

    private
      ends : ∀ f b → In top (f , b) → sp ≤ frame-base f → frame-base f + slots b ≤ top
      ends f b (_ , inj₁ z) le = ⊥-elim (<-irrefl refl (<-≤-trans spos (subst (sp ≤_) z le)))
      ends f b (_ , inj₂ e) _ = e

      buf-end : ∀ k → n + j ≤ k → buf-hi ≤ frame-base g + k * slot-size
      buf-end k le = ≤-trans (≤-reflexive (trans (Data.Nat.Properties.+-assoc (frame-base g) (j * slot-size) (n * slot-size))
                                             (cong (frame-base g +_) (trans (+-comm (j * slot-size) (n * slot-size)) (sym (*-distribʳ-+ slot-size n j))))))
                             (+-monoʳ-≤ (frame-base g) (*-monoˡ-≤ slot-size le))

      -- a word of a live frame, the buffer's or not
      cell : ∀ f b k {v} → In top (f , b) → sp ≤ frame-base f → k < b → (¬ (f ≡ g) → ¬ D (frame-base f + k * slot-size))
           → CFC.Window am mem stk f b → stk′ f k ≡ just v → readMem mem′ (frame-base f + k * slot-size) ≡ just (CFC.enc-sv-at am v)
      cell f b k {v} i at k<b apart win ev = go (f ≟F g)
        where
          kept : ¬ D (frame-base f + k * slot-size) → stk′ f k ≡ stk f k → readMem mem′ (frame-base f + k * slot-size) ≡ just (CFC.enc-sv-at am v)
          kept nd e = trans (ag (frame-base f + k * slot-size) (slotted-+ k (proj₁ i)) (≤-trans at (m≤m+n (frame-base f) (k * slot-size)))
                                (≤-trans (+-monoʳ-≤ (frame-base f) (*-monoˡ-≤ slot-size (<⇒≤ k<b))) (ends f b i at)) nd)
                            (win k k<b v (trans (sym e) ev))
          own : f ≡ g → Dec (k < j) → Dec (k < n + j) → readMem mem′ (frame-base f + k * slot-size) ≡ just (CFC.enc-sv-at am v)
          own refl (yes l) _       = kept (λ d → <-irrefl refl (<-≤-trans (Data.Nat.Properties.+-monoʳ-< (frame-base f) (Data.Nat.Properties.*-monoˡ-< slot-size l)) (proj₁ d))) (low k l)
          own refl (no ¬l) (yes h) = new k (Data.Nat.Properties.≮⇒≥ ¬l) h ev
          own refl (no ¬l) (no ¬h) = kept (λ d → <-irrefl refl (<-≤-trans (proj₂ d) (buf-end k (Data.Nat.Properties.≮⇒≥ ¬h)))) (high k (Data.Nat.Properties.≮⇒≥ ¬h))
          go : Dec (f ≡ g) → readMem mem′ (frame-base f + k * slot-size) ≡ just (CFC.enc-sv-at am v)
          go (yes e) = own e (k Data.Nat.Properties.<? j) (k Data.Nat.Properties.<? (n + j))
          go (no ne) = kept (apart ne) (far f k ne)

      -- the frames above the buffer
      past : ∀ (fl : ℕ) (fr : List (Frame × ℕ)) → buf-hi ≤ fl → sp ≤ fl → All (In top) fr → StackWindows am mem stk fl fr → StackWindows am mem′ stk′ fl fr
      past fl []             hi le _        w                = _
      past fl ((f , b) ∷ fr) hi le (i ∷ is) (bd , win , rest) =
        bd
        , (λ k k<b v ev → cell f b k i at k<b
             (λ _ d → <-irrefl refl (<-≤-trans (proj₂ d) (≤-trans (≤-trans hi bd) (m≤m+n (frame-base f) (k * slot-size))))) win ev)
        , past (frame-base f + slots b) fr (≤-trans hi up) (≤-trans le up) is rest
        where at = ≤-trans le bd
              up = ≤-trans bd (m≤m+n (frame-base f) (slots b))

      past-rets : ∀ (xoff : ℕ → ℕ) (LK LK′ : ℕ → ℕ → Set) (fl : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ) → buf-hi ≤ fl → sp ≤ fl → All (In top) fr
                → StackWindows am mem stk fl fr → RetAddrs xoff mem LK nothing fr ms rs → RetAddrs xoff mem′ LK′ nothing fr ms rs
      past-rets xoff LK LK′ fl fr             ms []       hi le is sw r = _
      past-rets xoff LK LK′ fl []             ms (x ∷ rs) hi le is sw ()
      past-rets xoff LK LK′ fl ((f , b) ∷ fr) ms (x ∷ rs) hi le (i ∷ is) (bd , win , rest) p = row (CFC.mhd ms) p
        where up = ≤-trans bd (m≤m+n (frame-base f) (slots b))
              row : ∀ c → CFC.RowAt c xoff mem LK nothing f b fr (CFC.mtl ms) x rs → CFC.RowAt c xoff mem′ LK′ nothing f b fr (CFC.mtl ms) x rs
              row false p′ = past-rets xoff LK LK′ (frame-base f + slots b) fr (CFC.mtl ms) (x ∷ rs) (≤-trans hi up) (≤-trans le up) is rest p′
              row true (h , gn , t) =
                trans (ag (frame-base f + slots b) (slotted-+ b (proj₁ i)) (≤-trans le up) (ends f b i (≤-trans le bd))
                          (λ d → <-irrefl refl (<-≤-trans (proj₂ d) (≤-trans hi up)))) h
                , gn
                , past-rets xoff LK LK′ (frame-base f + slots b) fr (CFC.mtl ms) rs (≤-trans hi up) (≤-trans le up) is rest t

      -- a frame whose window holds the buffer's last word ends above it
      holds : ∀ f b m → n ≡ suc m → f ≡ g → ((m + j) Data.Nat.Base.<ᵇ b) ≡ true → buf-hi ≤ frame-base f + slots b
      holds f b m refl refl lt = buf-end b (Data.Nat.Properties.<ᵇ⇒< (m + j) b (subst Data.Bool.T (sym lt) _))

      -- a frame below the buffer's
      under : ∀ f b fr m → in-window fr g (m + j) ≡ true → StackWindows am mem stk (frame-base f + slots b) fr → frame-base f + slots b ≤ buf-lo
      under f b fr m w rest = ≤-trans (CFC.window-floor (frame-base f + slots b) fr g (m + j) w rest) (m≤m+n (frame-base g) (j * slot-size))

      -- …and its return address is too (the next frame starts a word above it)
      under-ret : ∀ f b fr m → in-window fr g (m + j) ≡ true → StackWindows am mem stk (frame-base f + slots b) fr
                → CFC.GapNext (frame-base f + slots b) fr → frame-base f + slots b < buf-lo
      under-ret f b []               m () rest gn
      under-ret f b ((f′ , b′) ∷ fr) m w (_ , win , rest) gn =
        <-≤-trans (subst (frame-base f + slots b <_) gn (subst (_< frame-base f + slots b + slot-size) (+-identityʳ _) (Data.Nat.Properties.+-monoʳ-< (frame-base f + slots b) (Data.Nat.Base.>-nonZero⁻¹ slot-size))))
          (≤-trans (CFC.window-floor {am} {mem} {stk} (frame-base f′) ((f′ , b′) ∷ fr) g (m + j) w (≤-refl , win , rest)) (m≤m+n (frame-base g) (j * slot-size)))

      either : ∀ (a b : Bool) → (a Data.Bool.∨ b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
      either true  b _ = inj₁ refl
      either false b e = inj₂ e

    -- all the live frames
    windows : ∀ m → n ≡ suc m → ∀ (fl : ℕ) (fr : List (Frame × ℕ)) → in-window fr g (m + j) ≡ true → sp ≤ fl → All (In top) fr
            → StackWindows am mem stk fl fr → StackWindows am mem′ stk′ fl fr
    windows m en fl []             () le is w
    windows m en fl ((f , b) ∷ fr) w le (i ∷ is) (bd , win , rest) = go (f ≟F g) w
      where
        at = ≤-trans le bd
        up = ≤-trans at (m≤m+n (frame-base f) (slots b))
        head : (¬ (f ≡ g) → ∀ k → k < b → ¬ D (frame-base f + k * slot-size)) → CFC.Window am mem′ stk′ f b
        head apart k k<b v ev = cell f b k i at k<b (λ ne → apart ne k k<b) win ev
        inner : in-window fr g (m + j) ≡ true → StackWindows am mem′ stk′ fl ((f , b) ∷ fr)
        inner w′ = bd
          , head (λ _ k k<b d → <-irrefl refl (<-≤-trans (Data.Nat.Properties.+-monoʳ-< (frame-base f) (Data.Nat.Properties.*-monoˡ-< slot-size k<b)) (≤-trans (under f b fr m w′ rest) (proj₁ d))))
          , windows m en (frame-base f + slots b) fr w′ up is rest
        go : (d : Dec (f ≡ g)) → win-pick d ((m + j) Data.Nat.Base.<ᵇ b) (in-window fr g (m + j)) ≡ true → StackWindows am mem′ stk′ fl ((f , b) ∷ fr)
        go (no _)  w′ = inner w′
        go (yes e) w′ = here (either _ _ w′)
          where here : _ → StackWindows am mem′ stk′ fl ((f , b) ∷ fr)
                here (inj₁ lt) = bd , head (λ ne → ⊥-elim (ne e)) , past (frame-base f + slots b) fr (holds f b m en e lt) up is rest
                here (inj₂ w″) = inner w″

    rets : ∀ (xoff : ℕ → ℕ) (LK LK′ : ℕ → ℕ → Set) m → n ≡ suc m → ∀ (fl : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ) → in-window fr g (m + j) ≡ true → sp ≤ fl → All (In top) fr
         → StackWindows am mem stk fl fr → RetAddrs xoff mem LK nothing fr ms rs → RetAddrs xoff mem′ LK′ nothing fr ms rs
    rets xoff LK LK′ m en fl fr             ms []       w le is sw r = _
    rets xoff LK LK′ m en fl []             ms (x ∷ rs) () le is sw r
    rets xoff LK LK′ m en fl ((f , b) ∷ fr) ms (x ∷ rs) w le (i ∷ is) (bd , win , rest) p = row (CFC.mhd ms) p
      where
        at = ≤-trans le bd
        up = ≤-trans at (m≤m+n (frame-base f) (slots b))
        ms′ = CFC.mtl ms
        row : ∀ c → CFC.RowAt c xoff mem LK nothing f b fr ms′ x rs → CFC.RowAt c xoff mem′ LK′ nothing f b fr ms′ x rs
        -- a pushed frame: no return of its own; the buffer in its window, or below it
        row false p′ = goP (f ≟F g) w
          where
            goP : (d : Dec (f ≡ g)) → win-pick d ((m + j) Data.Nat.Base.<ᵇ b) (in-window fr g (m + j)) ≡ true → RetAddrs xoff mem′ LK′ nothing fr ms′ (x ∷ rs)
            goP (no _)  w′ = rets xoff LK LK′ m en (frame-base f + slots b) fr ms′ (x ∷ rs) w′ up is rest p′
            goP (yes e) w′ = hereP (either _ _ w′)
              where hereP : _ → RetAddrs xoff mem′ LK′ nothing fr ms′ (x ∷ rs)
                    hereP (inj₁ lt) = past-rets xoff LK LK′ (frame-base f + slots b) fr ms′ (x ∷ rs) (holds f b m en e lt) up is rest p′
                    hereP (inj₂ w″) = rets xoff LK LK′ m en (frame-base f + slots b) fr ms′ (x ∷ rs) w″ up is rest p′
        row true (h , gn , t) = go (f ≟F g) w
          where
            head : ¬ D (frame-base f + slots b) → readMem mem′ (frame-base f + slots b) ≡ just (xoff x)
            head nd = trans (ag (frame-base f + slots b) (slotted-+ b (proj₁ i)) up (ends f b i at) nd) h
            inner : in-window fr g (m + j) ≡ true → CFC.RowAt true xoff mem′ LK′ nothing f b fr ms′ x rs
            inner w′ = head (λ d → <-irrefl refl (<-≤-trans (under-ret f b fr m w′ rest gn) (proj₁ d))) , gn
              , rets xoff LK LK′ m en (frame-base f + slots b) fr ms′ rs w′ up is rest t
            go : (d : Dec (f ≡ g)) → win-pick d ((m + j) Data.Nat.Base.<ᵇ b) (in-window fr g (m + j)) ≡ true → CFC.RowAt true xoff mem′ LK′ nothing f b fr ms′ x rs
            go (no _)  w′ = inner w′
            go (yes e) w′ = here (either _ _ w′)
              where here : _ → CFC.RowAt true xoff mem′ LK′ nothing f b fr ms′ x rs
                    here (inj₁ lt) = head (λ d → <-irrefl refl (<-≤-trans (proj₂ d) hi)) , gn
                        , past-rets xoff LK LK′ (frame-base f + slots b) fr ms′ rs hi up is rest t
                      where hi = holds f b m en e lt
                    here (inj₂ w″) = inner w″
------------------------------------------------------------------------
-- THE LEMMA, for an answer that is not in memory: the machine's registers
-- after the call are `R`, the write of the answer with `Input1` unreadable
-- and `Output` readable when the answer has a word.
------------------------------------------------------------------------
private
  after : FlatState → Registers FS → StackMem FS → Bool → Bool → List _ → FlatState
  after fs R stk hb fb lg = record fs
    { floc = record (floc fs) { regs = R ; stackMem = stk ; halted = hb ; faulted = fb ; ev-log = lg } ; fpc = suc (fpc fs) }

  ext-regs : Registers FS → StoredValue FS → Bool → Registers FS
  ext-regs r v ob = record (writeReg r Output v) { in1-ok = false ; out-ok = ob ; gp-ok = sclob-ok {FS} (Registers.gp-ok r) }

carried-corr : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State) (v : StoredValue FS) (stk′ : StackMem FS) (ob hb fb : Bool) lg
                 {top : Frame} {D : ℕ → Set}
              → CompiledCorr hv prog fs s
              → flink fs ≡ nothing
              → PreservesCaller (hfront hv) (frame-base top) D s s′
              → (∀ a → a < hfront hv → ¬ D a)
              → StackWindows (amap hv) (memory s′) stk′ (rreg s sp-reg) (frames-of (falloc fs))
              → RetAddrs (blk-off prog) (memory s′) (link-claim s′) nothing (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
              → (ob ≡ true → rreg s′ out-reg ≡ enc-sv hv v)
              → xhalted s′ ≡ hb
              → xpc s′ ≡ blk-off prog (suc (fpc fs))
              → CompiledCorr hv prog (after fs (ext-regs (regs (floc fs)) v ob) stk′ hb fb lg) s′
carried-corr {hv} prog fs s s′ v stk′ ob hb fb lg {top} cc lk pv off sw′ ra′ val hl pc′ = record
  { dataCorr = record
      { in1-eq      = λ ()
      ; gp-eq       = λ i re ok → trans (pv-role pv (role-gp i) {re} (λ ()) (λ ()) (above-block {FS} (Registers.gp-ok (regs (floc fs))) i ok))
                                        (CFC.FlatCorr.gp-eq corr i re (sclob-le {FS} (Registers.gp-ok (regs (floc fs))) i ok))
      ; out-eq      = val
      ; clos-eq     = λ on → trans (pv-role pv role-clos {on} (λ ()) (λ ()) (λ ())) (CFC.FlatCorr.clos-eq corr on)
      ; halt-eq     = hl
      ; sp-eq       = trans spk (CFC.FlatCorr.sp-eq corr)
      ; frontier-eq = trans (pv-role pv role-heap (λ ()) (λ ()) (λ ())) (CFC.FlatCorr.frontier-eq corr)
      ; dom-fresh   = CFC.FlatCorr.dom-fresh corr
      ; dom-written = CFC.FlatCorr.dom-written corr
      ; dom-sized   = CFC.FlatCorr.dom-sized corr
      ; heap-eq     = λ hl′ im d → trans (cell (dom-slotted hv (wr hl′ d)) (dom-below hv (wr hl′ d))) (CFC.FlatCorr.heap-eq corr hl′ im d)
      ; head-eq     = λ on e → trans (pv-role pv role-hd {on} (λ ()) (λ ()) (λ ())) (CFC.FlatCorr.head-eq corr on e)
      ; lo-le       = subst (lo hv ≤_) (sym spk) (CFC.FlatCorr.lo-le corr)
      ; stack-eq    = windows-lower sp (lo hv) (frames-of (falloc fs)) (CFC.FlatCorr.lo-le corr)
                        sw′
      ; lim-eq      = λ e → trans (cell base-slotted (base-front hv)) (CFC.FlatCorr.lim-eq corr e)
      ; rdead-def   = λ k im e → rec-keep k (CFC.FlatCorr.rdead-def corr k im e)
      }
  ; pc-off  = pc′
  ; ret-eq  = subst (λ l → RetAddrs (blk-off prog) (memory s′) (link-claim s′) l (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)) (sym lk)
                ra′
  ; code-eq = code-eq cc
  }
  where
    corr = dataCorr cc
    sp   = rreg s sp-reg
    spk  = pv-role pv role-sp (λ ()) (λ ()) (λ ())
    wr : ∀ hl′ {w} → heapMem (floc fs) hl′ ≡ just w → _
    wr hl′ d = CFC.FlatCorr.dom-written corr hl′ d
    cell : ∀ {a} → Slotted a → a < hfront hv → readMem (memory s′) a ≡ readMem (memory s) a
    cell {a} sl lt = pv-mem pv a (sl , inj₁ lt) (off a lt)
    -- the record's base: one word below its word 1, a mapped cell
    base-slotted : Slotted heap-base
    base-slotted = pred (subst Slotted (rec-addr hv) (dom-slotted hv (rec-dom hv 1 (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s z≤n)))))
      where
        pred : Slotted (heap-base + slot-size) → Slotted heap-base
        pred (zero , e)  = ⊥-elim (<-irrefl refl (<-≤-trans (Data.Nat.Base.>-nonZero⁻¹ slot-size)
                              (subst (slot-size ≤_) e (Data.Nat.Properties.m≤n+m slot-size heap-base))))
        pred (suc k , e) = k , +-cancelʳ-≡ slot-size heap-base (k * slot-size) (trans e (+-comm slot-size (k * slot-size)))
    rec-keep : ∀ k → CFC.RecDef (memory s) k → CFC.RecDef (memory s′) k
    rec-keep k (rw , w , d) =
      rw , w , trans (cell (subst Slotted (CFC.rec-cell-addr hv k (rec-dom hv k rw)) (dom-slotted hv (rec-dom hv k rw)))
                           (subst (_< hfront hv) (CFC.rec-cell-addr hv k (rec-dom hv k rw)) (dom-below hv (rec-dom hv k rw)))) d

-- the live frames, from the stack pointer
at-sp : ∀ {hv prog fs s} → CompiledCorr hv prog fs s → StackWindows (amap hv) (memory s) (stackMem (floc fs)) (rreg s sp-reg) (frames-of (falloc fs))
at-sp {hv} {fs = fs} {s} cc = windows-reanchor (lo hv) (rreg s sp-reg) (current-frame (falloc fs)) (frame-slots (falloc fs))
  (saved-frames (falloc fs)) (≤-reflexive (CFC.FlatCorr.sp-eq (dataCorr cc))) (CFC.FlatCorr.stack-eq (dataCorr cc))

sp-pos : ∀ {hv prog fs s} → CompiledCorr hv prog fs s → 0 < rreg s sp-reg
sp-pos {hv} cc = <-≤-trans (front-pos hv) (≤-trans (front-lo hv) (CFC.FlatCorr.lo-le (dataCorr cc)))

rets-nothing : ∀ {hv prog fs s} → CompiledCorr hv prog fs s → flink fs ≡ nothing
             → RetAddrs (blk-off prog) (memory s) (link-claim s) nothing (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
rets-nothing {prog = prog} {fs} {s} cc lk = subst (λ l → RetAddrs (blk-off prog) (memory s) (link-claim s) l (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)) lk (ret-eq cc)

returned-corr : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State) (v : StoredValue FS) (ob hb fb : Bool) lg
                {top : Frame}
              → CompiledCorr hv prog fs s
              → All (In (frame-base top)) (frames-of (falloc fs))
              → flink fs ≡ nothing
              → PreservesCaller (hfront hv) (frame-base top) (λ _ → ⊥) s s′
              → (ob ≡ true → rreg s′ out-reg ≡ enc-sv hv v)
              → xhalted s′ ≡ hb
              → xpc s′ ≡ blk-off prog (suc (fpc fs))
              → CompiledCorr hv prog (after fs (ext-regs (regs (floc fs)) v ob) (stackMem (floc fs)) hb fb lg) s′
returned-corr prog fs s s′ v ob hb fb lg {top} cc ins lk pv val hl pc′ =
  carried-corr prog fs s s′ v (stackMem (floc fs)) ob hb fb lg {top} cc lk pv (λ _ _ ())
    (K.windows-kept (stackMem (floc fs)) (rreg s sp-reg) (frames-of (falloc fs)) ≤-refl ins (at-sp cc))
    (K.rets-kept (blk-off prog) (link-claim s) (link-claim s′) (stackMem (floc fs)) (rreg s sp-reg) (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs) ≤-refl ins (at-sp cc) (rets-nothing cc lk))
    val hl pc′
  where module K = Kept {memory s} {memory s′} (rreg s sp-reg) (frame-base top) (sp-pos cc) (λ a sl l u → pv-mem pv a (sl , inj₂ (l , u)) (λ ()))

-- …for an answer in memory: `suc m` words of a live frame's window, from slot `j` of frame `g`
answered-corr : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State) (v : StoredValue FS) (stk′ : StackMem FS) (ob hb fb : Bool) lg
                  {top : Frame} (g : Frame) (j m : ℕ)
              → CompiledCorr hv prog fs s
              → All (In (frame-base top)) (frames-of (falloc fs))
              → flink fs ≡ nothing
              → in-window (frames-of (falloc fs)) g (m + j) ≡ true
              → PreservesCaller (hfront hv) (frame-base top)
                  (λ a → (frame-base g + j * slot-size ≤ a) × (a < frame-base g + j * slot-size + suc m * slot-size)) s s′
              → (∀ f k → ¬ (f ≡ g) → stk′ f k ≡ stackMem (floc fs) f k)
              → (∀ k → k < j → stk′ g k ≡ stackMem (floc fs) g k)
              → (∀ k → suc m + j ≤ k → stk′ g k ≡ stackMem (floc fs) g k)
              → (∀ k {w} → j ≤ k → k < suc m + j → stk′ g k ≡ just w → readMem (memory s′) (frame-base g + k * slot-size) ≡ just (enc-sv hv w))
              → (ob ≡ true → rreg s′ out-reg ≡ enc-sv hv v)
              → xhalted s′ ≡ hb
              → xpc s′ ≡ blk-off prog (suc (fpc fs))
              → CompiledCorr hv prog (after fs (ext-regs (regs (floc fs)) v ob) stk′ hb fb lg) s′
answered-corr {hv} prog fs s s′ v stk′ ob hb fb lg {top} g j m cc ins lk win pv far low high new val hl pc′ =
  carried-corr prog fs s s′ v stk′ ob hb fb lg {top} cc lk pv
    (λ a lt d → <-irrefl refl (<-≤-trans lt (≤-trans front-buf (proj₁ d))))
    (A.windows ag far low high new m refl sp (frames-of (falloc fs)) win ≤-refl ins (at-sp cc))
    (A.rets ag far low high new (blk-off prog) (link-claim s) (link-claim s′) m refl sp (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs) win ≤-refl ins (at-sp cc) (rets-nothing cc lk))
    val hl pc′
  where
    sp = rreg s sp-reg
    module A = Answered {memory s} {memory s′} {amap hv} sp (frame-base top) (sp-pos cc) g j (suc m) (stackMem (floc fs)) stk′
    ag : ∀ a → Slotted a → sp ≤ a → a ≤ frame-base top → ¬ A.D a → readMem (memory s′) a ≡ readMem (memory s) a
    ag a sl l u nd = pv-mem pv a (sl , inj₂ (l , u)) nd
    front-buf : hfront hv ≤ frame-base g + j * slot-size
    front-buf = ≤-trans (≤-trans (front-lo hv) (CFC.FlatCorr.lo-le (dataCorr cc)))
                  (≤-trans (CFC.window-floor sp (frames-of (falloc fs)) g (m + j) win (at-sp cc)) (m≤m+n (frame-base g) (j * slot-size)))

-- an external SigOp's registers: its answer in `Output`, `Input1` unreadable, the caller-saved block's bits
-- cleared (D788)
sigop-regs-ext : ∀ {A B : Type} (si : SigOpInfo A B) → External (sem si) → ∀ b₀ (r : Registers FS) (v : StoredValue FS)
               → sigop-regs si b₀ (writeReg r Output v) ≡ ext-regs r v (ans-word B)
sigop-regs-ext {B = B} si x b₀ r v = go (sem si) x
  where go : ∀ (c : SigOpSem _ B) → External c
           → record (writeReg r Output v) { in1-ok = bit-after (sigop-owner c) (in1-ok (writeReg r Output v)) false
                                          ; out-ok = bit-after (sigop-owner c) (ans-word B Data.Bool.∨ b₀) (ans-word B)
                                          ; gp-ok = sclob-ok {FS} (Registers.gp-ok r) }
             ≡ ext-regs r v (ans-word B)
        go _ ext-ffi   = refl
        go _ ext-calls = refl
        go _ ext-emits = refl
        go _ ext-halts = refl

-- AT THE SIGOP, its answer not in memory
external-returned : ∀ {hv : HeapView} (prog : AbstractTrace) (fs : FlatState) (s s′ : State) {A B} (si : SigOpInfo A B) {top : Frame}
                  → External (sem si) → AbstractExec.sigop-store {FS} si (floc fs) ≡ floc fs
                  → CompiledCorr hv prog fs s
                  → All (In (frame-base top)) (frames-of (falloc fs))
                  → flink fs ≡ nothing
                  → PreservesCaller (hfront hv) (frame-base top) (λ _ → ⊥) s s′
                  → (ans-word B ≡ true → rreg s′ out-reg ≡ enc-sv hv (exec-sigop-output si (floc fs)))
                  → xhalted s′ ≡ (exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs)))
                  → xpc s′ ≡ blk-off prog (suc (fpc fs))
                  → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) s′
external-returned {hv} prog fs s s′ {B = B} si {top} x unwritten cc ins lk pv val hl pc′ =
  subst (λ r → CompiledCorr hv prog (stepped r (AbstractExec.sigop-store {FS} si (floc fs))) s′)
        (sym (sigop-regs-ext si x (Registers.out-ok (regs (floc fs))) (regs (floc fs)) (exec-sigop-output si (floc fs))))
    (subst (λ m → CompiledCorr hv prog (stepped (ext-regs (regs (floc fs)) (exec-sigop-output si (floc fs)) (ans-word B)) m) s′)
           (sym unwritten)
      (returned-corr prog fs s s′ (exec-sigop-output si (floc fs)) (ans-word B) _ _ _ {top} cc ins lk pv val hl pc′))
  where
    stepped : Registers FS → LocState FS → FlatState
    stepped r m = record fs
      { floc = record (floc fs)
          { regs = r ; stackMem = stackMem m ; heapMem = heapMem m
          ; halted = exec-sigop-halts si (floc fs) Data.Bool.∨ Data.Bool.not (sigop-gate (falloc fs) si (floc fs))
          ; faulted = AbstractExec.exec-sigop-faults {FS} si (floc fs) Data.Bool.∨ (Data.Bool.not (sigop-gate (falloc fs) si (floc fs)) Data.Bool.∨ LocState.faulted (floc fs))
          ; ev-log = LocState.ev-log (floc fs) Data.List.++ AbstractExec.sigop-events {FS} si (floc fs) }
      ; fpc = suc (fpc fs) }
