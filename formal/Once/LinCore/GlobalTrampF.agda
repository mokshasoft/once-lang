-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.GlobalTrampF — plan 0.146 B1.4b (D436, D443): A FREE'S TRAMPOLINE (ktrf), step by step
-- (beside `GlobalTrampO`; over `Global.Relate` and `GlobalTramp.TrampR`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}


open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≤_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Data.Bool using (false)
open import Function using (case_of_)
open import Relation.Nullary using (¬_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-thunk)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.Memory.HeapAddress
import Once.LinCore.Moves
import Data.Nat.Properties


module Once.LinCore.GlobalTrampF
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.IR.Semantics.Trace using (T)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Live fmt bw using (LiveB)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; see; Cfg; _∥_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ; frm; _∷ⁱ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Layout fmt bw using (Frame; frame; frameOf; budget; ws; module Frame)
open Frame using (EP; OP)
open import Once.LinCore.Lower fmt bw
open import Once.LinCore.MoveCode using (mvPS)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.Image.ProgramPoints fmt ans bw using (Sub; Pt; at; disp; next; body; whole)
open import Once.LinCore.LowAt fmt ans bw using (module At)
open import Once.LinCore.Labels fmt ans bw using (module NoLabels)
open import Once.LinCore.PointAt fmt ans bw using (module Ctl)
open import Once.LinCore.StepLocal fmt ans bw using (module Loc)
open import Once.LinCore.LoopStep fmt ans bw using (module Loops)
open import Once.LinCore.CallStep fmt ans bw using (module Calls; module Frames)
open import Once.LinCore.Image.UniverseRun fmt ans bw using (module ProgramRun)
open import Once.LinCore.TrampAt fmt ans bw using (under; module TrImg; module Tr)

open import Once.LinCore.Global fmt ans bw using (module Relate)
open import Once.LinCore.GlobalTramp fmt ans bw using (module TrampR)

module TrampF {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr)
           (ld-nl : ∀ {b} (v : Lit b) → NoLabels.mark {FS} (ldConst v) ≡ nothing)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Relate {FS} ds f ldConst ld-nl wordOf
  open TrampR {FS} ds f ldConst ld-nl wordOf
  open Ctl {FS} ds f ldConst ld-nl using (main; L₀ˢ; L₀ᵇ; start-root; blockFin; Pnt; p-start; p-block; p-tramp; p-halt; ptFin)
  open Program ds f using (U)
  open Program ds f using (ncty)
  open Program′ ds f ldConst using (image; j₀)
  open Lowering U ncty ldConst
  open In U using (inFc)
  open Calls {FS} ds f ldConst ld-nl wordOf using (blockR; module K; module From; call-core)
  open Rel {FS} U wordOf using (EnvW; StkW)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc; falloc; fret; fpc)
  open FrameSemantics FS using (_≺_)
  open TrImg {FS} ds f ldConst ld-nl using (image-tr)
  open Tr U ncty ldConst using (trAt; trAtF; tr-inF; if-in-pre)
  open import Data.Bool using (true; false; if_then_else_)
  open Rel {FS} U wordOf using (CfgW; VW; vpair; vfn; vnu; SlotsAt; cellPtr)
  open import Once.LinCore.Moves {FS} using (slot; InBlk)
  open import Once.LinCore.LowerSim fmt ans bw using (module Sim)
  open Sim {FS} U wordOf using (envW-heap; stkW-heap; envW-frame; slots-frame; cntE; cntS)
  open Rel {FS} U wordOf using (cellLoc)
  open import Once.LinCore.FreshI fmt ans bw using (module Cells)
  open Cells {FS} U wordOf using (FreshR)
  open import Once.LinCore.Moves {FS} using (Old)
  open FrameSemantics FS using (≺-trans; ≺-irrefl)
  open import Once.LinCore.Image.Run fmt ans bw using (StepI)
  open import Once.LinCore.LocalStep fmt ans bw using (module Steps)
  open import Once.LinCore.StepKinds fmt ans bw using (Local; LocalC; StraightC; straight-local; CoveredC; covered-elim)
  open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI)
  open import Once.LinCore.LabelsI fmt ans bw using (module Img)
  open import Once.LinCore.LowAt fmt ans bw using (Inside)
  open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
  open FlatStepsAPI {FS} using (FlatSteps)
  open import Once.LinCore.Moves {FS} using (Keep; module Keep)
  open Keep using (k-frame; k-saved; k-ret; k-other)
  open Cells {FS} U wordOf using (fresh-cfg; fresh-ret)
  open Img {FS} ds f ldConst ld-nl using (image-label)

  ----------------------------------------------------------------------
  -- 7. ★ A CALL: the callee's frame opened, the caller's saved.
  ----------------------------------------------------------------------

  open Frames {FS} using (Called)
  open Called
  open import Once.LinCore.LowerSimE {FS} using (callee-frame; callee-below; callee-≢; CallOut; module CallOutA)
  open CallOutA using (co-frame; co-saved; co-ret; co-rest; co-next)
  ----------------------------------------------------------------------
  -- 9. ★ A ONE-SHOT TRAMPOLINE (D440), step by step.
  ----------------------------------------------------------------------

  open import Once.LinCore.LowerSimH fmt ans bw using (module SimH)
  open SimH {FS} U wordOf using (fopen-sim)
  open import Once.LinCore.LowAt fmt ans bw using (in-trans; in-r)
  open import Once.LinCore.EntriesI fmt ans bw using (module ImgE)
  open ImgE {FS} ds f ldConst ld-nl using (image-at)
  open Program ds f using (blocks-in)
  open import Data.List.Properties using (length-++; ++-assoc)
  open Sim {FS} U wordOf using (len-mvPS)
  open import Once.LinCore.PointAt fmt ans bw using (module Fetch)
  open Fetch {FS} using (in-seg)
  open import Once.LinCore.Moves {FS} using (Seg; Seg-++ˡ; Ran; inb-pt; module Ran)
  open Ran using (r-keep; r-pc)
  open Keep using (k-slots; k-halt)
  open import Once.LinCore.LowerSimF fmt ans bw using (module SimF)
  open SimF {FS} U wordOf using (leave; area-gen)
  open import Once.LinCore.LowerSimE {FS} using (ret-out)
  open CallOutA using (co-pc; co-halt)
  open import Once.LinCore.LowerSimG {FS} using (ClosIn; closure-in; FreeIn; free-in)
  open FreeIn
  open ClosIn
  open ImgE {FS} ds f ldConst ld-nl using (image-tramp)

  private
    pre-len : ∀ (Q P C : AbstractTrace) → length (Q ++ (P ++ C)) ≡ length (Q ++ P) + length C
    pre-len Q P C = trans (cong length (sym (++-assoc Q P C))) (length-++ (Q ++ P))

    four+ : ∀ q → q + 4 ≡ suc (suc (suc (suc q)))
    four+ q = Data.Nat.Properties.+-comm q 4
      where import Data.Nat.Properties

  -- ★ a free's trampoline's code, by its parts (D436)
  private
    tFCELL : LTy → AbstractTrace
    tFCELL X = restore-input (wsz X) ∷ mvPS hdr 0 (wsz X) ++ instr-free-heap (hdr + wsz X) ∷ []

    tFN : LTy → ℕ
    tFN X = 1 + (Once.LinCore.Moves.ln {FS} (wsz X) + 1)

    tF-cell-len : ∀ X → length (tFCELL X) ≡ tFN X
    tF-cell-len X = cong suc (trans (length-++ (mvPS hdr 0 (wsz X))) (cong (_+ 1) (len-mvPS hdr 0 (wsz X))))

    tFP0 : ∀ {X C} → under (ktrf X C) ∈ allK U → AbstractTrace
    tFP0 {X} p = instr-ctrl (c-entry (e-thunk (tl (idx p))) (suc (wsz X))) ∷ store-at-slot (wsz X) ∷ []

    tFQ : ∀ {X C} → under (ktrf X C) ∈ allK U → AbstractTrace
    tFQ {X} p = proj₁ (in-trans (image-at p) (in-r (lowBlock (idx p) (kfree X) (blocks-in p)) (tramp (idx p) (kfree X))))

    tFL3 : ∀ {X C} → under (ktrf X C) ∈ allK U → AbstractTrace
    tFL3 {X} {C} p = lea-slot 0 ∷ mov-to-input ∷ instr-ctrl (c-call-fn (nameOf (idx p))) ∷ []

    -- a code with a tail of one, as the code then the tail
    tail-split1 : ∀ (A : AbstractTrace) c (K : AbstractTrace) → A ++ (c ∷ K) ≡ (A ++ (c ∷ [])) ++ K
    tail-split1 A c K = sym (++-assoc A (c ∷ []) K)

  -- (D486: a live trampoline's point is at its own code's place)
  tF-at : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → ∀ d
        → trPos (ktrf X C) p d ≡ length (tFQ {X} {C} p ++ proj₁ (tr-inF (idx p) X d))
  tF-at {X} {C} p l d = cong (λ z → length (tFQ {X} {C} p ++ z)) (if-in-pre (liveT (idx p)) l (tr-inF (idx p) X d))

  -- the addresses after the cell part, after the inner call
  tF-pos₁ : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → trPos (ktrf X C) p 1 ≡ tFN X + trPos (ktrf X C) p 0
  tF-pos₁ {X} {C} p l =
    trans (tF-at {X} {C} p l 1) (trans (pre-len (tFQ {X} {C} p) (tFP0 {X} {C} p) (tFCELL X))
      (trans (cong (_+ length (tFCELL X)) (sym (tF-at {X} {C} p l 0)))
        (trans (cong (trPos (ktrf X C) p 0 +_) (tF-cell-len X)) (Data.Nat.Properties.+-comm (trPos (ktrf X C) p 0) (tFN X)))))

  tF-pos₂ : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → trPos (ktrf X C) p 2 ≡ suc (suc (suc (trPos (ktrf X C) p 1)))
  tF-pos₂ {X} {C} p l =
    trans (tF-at {X} {C} p l 2) (trans (pre-len (tFQ {X} {C} p) (tFP0 {X} {C} p ++ tFCELL X) (tFL3 {X} {C} p))
      (trans (cong (_+ 3) (sym (tF-at {X} {C} p l 1))) (Data.Nat.Properties.+-comm (trPos (ktrf X C) p 1) 3)))

  private
    -- the cell part's code, the inner call's, the way out's, at their addresses
    -- (D486: a live trampoline's code at a point)
    tF-live : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → ∀ d {pc}
            → Seg image pc (trAt (idx p) (ktrf X C) d) → Seg image pc (trAtF (idx p) X d)
    tF-live {X} p l d {pc} sq = subst (λ b → Seg image pc (if b then trAtF (idx p) X d else [])) l sq

    tF-seg0 : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → ∀ {pc}
            → pc ≡ trPos (ktrf X C) p 0 → Seg image pc (tFCELL X)
    tF-seg0 {X} {C} p l {pc} e =
      Seg-++ˡ image pc (tFCELL X) _
        (subst (Seg image pc) (cong (restore-input (wsz X) ∷_) (tail-split1 (mvPS hdr 0 (wsz X)) _ _))
          (tF-live {X} {C} p l 0 (subst (λ z → Seg image z (trAt (idx p) (ktrf X C) 0)) (sym e) (in-seg (image-tr (ktrf X C) p 0)))))

    tF-seg1 : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → ∀ {pc}
            → pc ≡ trPos (ktrf X C) p 1 → Seg image pc (tFL3 {X} {C} p)
    tF-seg1 {X} {C} p l {pc} e =
      Seg-++ˡ image pc (tFL3 {X} {C} p) _ (tF-live {X} {C} p l 1 (subst (λ z → Seg image z (trAt (idx p) (ktrf X C) 1)) (sym e) (in-seg (image-tr (ktrf X C) p 1))))

    tF-seg2 : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → ∀ {pc}
            → pc ≡ trPos (ktrf X C) p 2 → Seg image pc (instr-ctrl (c-ret (suc (wsz X))) ∷ [])
    tF-seg2 {X} {C} p l {pc} e = tF-live {X} {C} p l 2 (subst (λ z → Seg image z (trAt (idx p) (ktrf X C) 2)) (sym e) (in-seg (image-tr (ktrf X C) p 2)))

    tF-area : ∀ X → ((wsz X ⊔ 0) ∸ wsz X) + 0 ≡ wsz X ∸ (wsz X + 0)
    tF-area X = trans (Data.Nat.Properties.+-identityʳ ((wsz X ⊔ 0) ∸ wsz X)) (trans (cong (_∸ wsz X) (Data.Nat.Properties.⊔-identityʳ (wsz X)))
                  (cong (wsz X ∸_) (sym (Data.Nat.Properties.+-identityʳ (wsz X)))))

  -- ★ a free's cell part (`fopen`): the contents into the frame, the cell freed
  tf-open : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → ∀ {i} {x : MV X} {fs}
          → TrF0 (wsz X) (trPos (ktrf X C) p 0) i x fs
          -- D470: the cell's block live at its size, the value held not sharing it
          → LiveB (falloc fs) (hdr + wsz X) i → (∀ j → 1 ≤ cnt x j → ¬ serial j ≡ serial i)
          → Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps image N fs fs′
              × HereF (frame 0 (wsz X)) (suc (wsz X)) (trPos (ktrf X C) p 1) ([]ᵉ ∥ x ∷ˢ []ˢ) fs′
              × Ran N [] (serial i ∷ []) (AllocState.next-heap-ref (falloc fs)) (wsz X) fs fs′
  tf-open {X} {C} p l {i} {x} {fs} T lv nd =
    case fopen-sim image fs (wsz X) hdr (hdr + wsz X) i (TrF0.f0-wx T) Data.Nat.Properties.≤-refl (TrF0.f0-M T)
           (TrF0.f0-x T) (TrF0.f0-at T)
           (subst (λ z → Seg image (fpc fs) (restore-input (wsz X) ∷ mvPS hdr z (wsz X) ++ instr-free-heap (hdr + wsz X) ∷ []))
                  (sym (Data.Nat.Properties.n∸n≡0 (wsz X))) (tF-seg0 {X} {C} p l (TrF0.f0-pc T)))
           (TrF0.f0-run T) (subst (wsz X Data.Nat.<_) (sym (TrF0.f0-slots T)) (Data.Nat.Properties.n<1+n (wsz X)))
           lv (Data.Nat.s≤s Data.Nat.z≤n) nd of λ where
      (fs′ , run , C′ , Rn) →
        tFN X , fs′ , run ,
        record { f-pc = trans (r-pc Rn) (trans (cong (tFN X +_) (TrF0.f0-pc T)) (sym (tF-pos₁ {X} {C} p l)))
               ; f-run = trans (k-halt (r-keep Rn)) (TrF0.f0-run T) ; f-cfg = C′ ; f-slots = trans (k-slots (r-keep Rn)) (TrF0.f0-slots T) } ,
        Rn

  -- ★ its inner call: the contents' free, the area at the frame's bottom
  tf-call : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → ∀ {es : Slots []} {v : MV X} {os : Stk []} {fs}
          → HereF (frame 0 (wsz X)) (suc (wsz X)) (trPos (ktrf X C) p 1) (es ∥ v ∷ˢ os) fs
          → Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps image N fs fs′
              × K.Here p whole ([]ᵉ ∥ v ∷ˢ []ˢ) fs′
              × Called fs fs′ (suc (suc (suc (fpc fs)))) (fbudget (frameOf (blockᴵ (kfree X))))
                       (sv₁ (frameOf (blockᴵ (kfree X)))) 0
  tf-call {X} {C} p l H =
    call-core p (frame 0 (wsz X)) 0 (tF-seg1 {X} {C} p l (HereF.f-pc H)) (HereF.f-run H) (HereF.f-cfg H) (tF-area X)
      (subst (Data.Nat._<_ (wsz X)) (sym (HereF.f-slots H)) (Data.Nat.Properties.n<1+n (wsz X)))

  -- ★ its way out: a bare return (the result One, no words)
  tf-end : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → ∀ {fs} (cfc : FrameSemantics.Frame FS) (pc : ℕ) (rest : List ℕ)
             (sv : List (FrameSemantics.Frame FS × ℕ)) (sl : ℕ)
         → fpc fs ≡ trPos (ktrf X C) p 2 → LocState.halted (floc fs) ≡ false
         → fret fs ≡ pc ∷ rest → AllocState.frame-slots (falloc fs) ≡ suc (wsz X) → AllocState.saved-frames (falloc fs) ≡ (cfc , sl) ∷ sv
         → Σ FlatState λ fs′ → FlatSteps image 1 fs fs′ × CallOut fs fs′ cfc 0 0 0 0 pc rest sv sl
  tf-end {X} {C} p l {fs} cfc pc rest sv sl epc run hret bs hsv =
    ret-out image fs cfc (suc (wsz X)) pc rest sv sl hret (sym bs) hsv (tF-seg2 {X} {C} p l epc) run

  -- ★ a free's dispatch (D436, `cfree`/`nfree`): into the free trampoline its cell's word 3 names,
  -- at its depth 0 (TrF0); the address of word 2 is in the cell's block, the word written (D443)
  tf-disp : ∀ {X C} (c : ℕ) {i} {x : MV X} {wx : List (StoredValue FS)} {w₁ w₂ wf wo : StoredValue FS} {fs}
          → Seg image (fpc fs) (restore-input c ∷ addr-at 2 ∷ mov-to-input ∷ instr-save-closure-reg
                                ∷ restore-input c ∷ mov-to-output ∷ instr-call-closure ∷ [])
          → LocState.halted (floc fs) ≡ false → c Data.Nat.< AllocState.frame-slots (falloc fs)
          → slot fs c ≡ just (cellPtr i)
          → VW (LocState.heapMem (floc fs)) x wx
          → Rel.At {FS} U wordOf (LocState.heapMem (floc fs)) i 0 (cellPtr i ∷ w₁ ∷ w₂ ∷ wf ∷ wo ∷ wx)
          → Rel.CodeOfF {FS} U wordOf X wf
          → InBlk fs
          → Σ (under (ktrf X C) ∈ allK U) λ p → liveT (idx p) ≡ true × Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps image N fs fs′
              × TrF0 (wsz X) (trPos (ktrf X C) p 0) i x fs′
              × Σ ℕ λ q → FreeIn fs fs′ (cellPtr i) (suc (wsz X)) (wsz X) q
  tf-disp {X} {C} c {i} {x} {wx} {fs = fs} seg h lc sx px words (xc , refl) I =
    m , live-f xc , fin (free-in image fs c (cellLoc i 0) (tl (idx m)) (e-thunk (tl (idx m))) q (suc (wsz X)) (wsz X)
               sx (proj₂ (I (cellLoc i 2) (proj₁ (proj₂ (proj₂ words))))) (proj₁ (proj₂ (proj₂ (proj₂ words))))
               seg (image-tramp m (tramp-f xc)) segq h lc (Data.Nat.Properties.n<1+n (wsz X)))
    where
      m = inFc xc
      LB = lowBlock (idx m) (kfree X) (blocks-in m)
      q = length (proj₁ (image-at m)) + length LB
      Q = proj₁ (in-trans (image-at m) (in-r LB (tramp (idx m) (kfree X))))
      qQ : length Q ≡ q
      qQ = length-++ (proj₁ (image-at m))
      segq : Seg image q (instr-ctrl (c-entry (e-thunk (tl (idx m))) (suc (wsz X))) ∷ store-at-slot (wsz X) ∷ [])
      segq = Seg-++ˡ image q _ _
               (subst (Seg image q) (tramp-f xc) (subst (λ z → Seg image z (tramp (idx m) (kfree X))) qQ
                 (in-seg (in-trans (image-at m) (in-r LB (tramp (idx m) (kfree X)))))))
      fin : Σ FlatState (λ fs′ → FlatSteps image 9 fs fs′ × FreeIn fs fs′ (cellPtr i) (suc (wsz X)) (wsz X) q) → _
      fin (fs′ , run , FI) =
        9 , fs′ , run ,
        record { f0-pc = trans (fr-pc FI) (sym (trans (tF-at {X} {C} m (live-f xc) 0) (trans (length-++ Q) (trans (cong (_+ 2) qQ) (Data.Nat.Properties.+-comm q 2)))))
               ; f0-run = trans (fr-halt FI) h ; f0-slots = fr-slots FI
               ; f0-wx = wx
               ; f0-x = subst (λ r → VW r x wx) (sym (fr-heap FI)) px
               ; f0-at = subst (λ r → Rel.At {FS} U wordOf r i hdr wx) (sym (fr-heap FI)) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ words)))))
               ; f0-M = subst (λ g′ → LocState.stackMem (floc fs′) g′ (wsz X) ≡ just (cellPtr i)) (sym (fr-frame FI)) (fr-s FI) } ,
        q , FI
