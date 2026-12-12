-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Global — plan 0.146 B1.4b (D436 step 3, D439): ★ THE WORD
-- LAYER'S RELATION between the image's run and the flat run.
--
-- An image state `(c , r , m , n)` and a flat state `fs` are related by a
-- point `P : Pnt c` the flat pc is at (`HereP`: the configuration in the
-- point's frame), the flat heap counter `n`, and the return stack related
-- by the point's ROOT and WAY OUT (`RetOK`, D439): the start's `leave`; a
-- loop body's `jmp Ld`, the dispatch at `Ld` pushed; a block's way out, a
-- call site, the caller's frame saved above with its configuration's words.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool using (true)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≤_; s≤s)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Data.Bool using (false)
open import Function using (case_of_)
open import Relation.Nullary using (¬_)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.Memory.HeapAddress
import Once.LinCore.Moves
import Data.Nat.Properties

module Once.LinCore.Global
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (_⊗t_; Defs; FS; Fn; Gd; LF∙; LTm; Nu; One; Tm; lit; many; module Defs; module Tm)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.IR.Semantics.Trace using (T; call)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; ds; halted; p-halt; Γ; freesOf)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; Trace; mfn; mnu; mpair; serial; module MV; hdr; wsz; alloc; tmp)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; see; Cfg; _∥_)
open import Once.LinCore.Image.Machine fmt bw using (_⊳_; _⨾_; BSig; Codeᴵ; Insᴵ; Key; blockᴵ; bsig; call; end; epop; halted; ktr1; ktrc; ktrf; ktro; ktrω; reclose; module BSig; module Codeᴵ; module Insᴵ; module Key)
open BSig using (top)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ; frm; _∷ⁱ_)
open import Once.LinCore.Image.Universe fmt bw using (allK; cty; os; module Program)
open import Once.LinCore.Layout fmt bw using (Frame; frame; frameOf; budget; ws; module Frame)
open Frame using (EP; OP)
open import Once.LinCore.Lower fmt bw using (idx; jl; module Lowering; module Program′)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.Image.ProgramPoints fmt ans bw using (Sub; Pt; at; disp; next; body; whole)
open import Once.LinCore.LowAt fmt ans bw using (module At)
open import Once.LinCore.Labels fmt ans bw using (module NoLabels)
open import Once.LinCore.PointAt fmt ans bw using (module Ctl)
open import Once.LinCore.StepLocal fmt ans bw using (module Loc)
open import Once.LinCore.LoopStep fmt ans bw using (module Loops)
open import Once.LinCore.CallStep fmt ans bw using (module Calls; module Frames)
open import Once.LinCore.Image.UniverseRun fmt ans bw using (module ProgramRun)
open import Once.LinCore.TrampAt fmt ans bw using (under; module TrImg; module Tr)

module Relate {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr)
           (ld-nl : ∀ {b} (v : Lit b) → NoLabels.mark {FS} (ldConst v) ≡ nothing)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Ctl {FS} ds f ldConst ld-nl using (main; L₀ˢ; L₀ᵇ; start-root; blockFin; Pnt; p-start; p-block; p-tramp; p-halt; ptFin; trFin)
  open Program ds f using (U)
  open Program ds f using (ncty)
  open Program′ ds f ldConst using (image; j₀)
  open Lowering U ncty ldConst using (Tp; fbudget; sv₁; liveT)
  open Calls {FS} ds f ldConst ld-nl wordOf using (blockR; module K; module From; call-core)
  open Rel {FS} U wordOf using (EnvW; StkW)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc; falloc; fret; fpc)
  open FrameSemantics FS using (_≺_)

  -- the start's code, and a block's, with their loops
  module S  = Loc {FS} U ncty ldConst wordOf image main j₀ L₀ˢ start-root using (Here; module Here; lowAt; pos; pos-next; seg-at; shape-fits)
  module SA = At U ncty ldConst (frameOf main) j₀ using (module Low)
  module SL = Loops {FS} U ncty ldConst wordOf image main j₀ L₀ˢ start-root using (HereQ; posD; dispIn; loop-enter; end-jump; disp-exit; disp-again)
  module KA {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) = At U ncty ldConst (frameOf (blockᴵ κ)) (idx p) using (module Low)
  module KL {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) = Loops {FS} U ncty ldConst wordOf image (blockᴵ κ) (idx p) (L₀ᵇ κ p) (blockR p) using (HereQ; posD; dispIn; loop-enter; end-jump; disp-exit; disp-again)
  -- the calls from each root; a site's return address is theirs (`C.pos`),
  -- so a call's facts and a return's meet it without unfolding
  module FrS = From main j₀ L₀ˢ start-root using (callee; call-n; call-v; return; module C)
  module FrK {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) = From (blockᴵ κ) (idx p) (L₀ᵇ κ p) (blockR p) using (callee; call-n; call-v; return; module C)

  ----------------------------------------------------------------------
  -- 1. ROOTS AND POINTS.
  ----------------------------------------------------------------------

  data RootId : Set where
    rstart : RootId
    rblock : ∀ {σ} {κ : Key σ} → (σ , κ) ∈ allK U → RootId
    rtramp : ∀ {σ} {κ : Key σ} → under κ ∈ allK U → RootId

  rootOf : ∀ {sh V} {c : Codeᴵ sh V} → Pnt c → RootId
  rootOf (p-start _)   = rstart
  rootOf (p-block p _) = rblock p
  rootOf (p-tramp p _) = rtramp p
  rootOf p-halt        = rstart

  -- ★ A TRAMPOLINE (D440): its frame, the address at a depth
  open TrImg {FS} ds f ldConst ld-nl using (image-tr)
  open Tr U ncty ldConst using (trAt)
  open Rel {FS} U wordOf using (CfgW; VW; vpair; vfn; SlotsAt; cellPtr; cellLoc; vw-frame)
  open import Once.LinCore.Moves {FS} using (slot; InBlk)

  -- a frame-0 trampoline's (D440) region `M`, and the caller's area's size `Mc`
  trM trMc : ∀ {σ} → Key σ → ℕ
  trM (ktr1 {X = X} {A = A} {B = B} ds′ b γ) = (wsz X + wsz A) ⊔ wsz B
  trM (ktro ds′ F S) = wsz (cty (F , S)) ⊔ wsz (LF∙ F (Nu F))
  trM (ktrf X C) = wsz X
  trM (ktrc X C) = wsz X
  {-# CATCHALL #-}
  trM _ = 0
  trMc (ktr1 {A = A} {B = B} ds′ b γ) = suc (wsz A) ⊔ wsz B
  trMc (ktro ds′ F S) = 1 ⊔ wsz (LF∙ F (Nu F))
  {-# CATCHALL #-}
  trMc _ = 0

  -- a trampoline's reservation, as its entry sets it (`Lower.tramp`)
  trB : ∀ {σ} → Key σ → ℕ
  trB (ktr1 {X = X} {A = A} {B = B} ds′ b γ) = suc (suc ((wsz X + wsz A) ⊔ wsz B))
  trB (ktro ds′ F S) = suc (suc (wsz (cty (F , S)) ⊔ wsz (LF∙ F (Nu F))))
  trB (ktrf X C) = suc (wsz X)
  trB (ktrc X C) = suc (suc (suc (wsz X)))
  trB (ktrω ds′ b γ) = 1
  {-# CATCHALL #-}
  trB _ = 0

  trφ : ∀ {σ} → Key σ → Frame
  trφ κ = frame 0 (trM κ)

  trPos : ∀ {σ} (κ : Key σ) → under κ ∈ allK U → ℕ → ℕ
  trPos κ p d = length (proj₁ (image-tr κ p d))

  -- at an address, in a frame
  record HereF {sh} (φ : Frame) (b q : ℕ) (m : Cfg sh) (fs : FlatState) : Set where
    field
      f-pc  : fpc fs ≡ q
      f-run : LocState.halted (floc fs) ≡ false
      f-cfg : CfgW (LocState.heapMem (floc fs)) (slot fs) φ m
      -- the trampoline's reservation (D454's window)
      f-slots : AllocState.frame-slots (falloc fs) ≡ b

  -- ★ a one-shot trampoline before its cell part: the cell in `Input1` and
  -- the first save slot, its words in the heap; the caller's area in the
  -- second, the argument's words there
  record Tr0 {X A} (M Mc q : ℕ) (i : Id) (x : MV X) (a : MV A) (fs : FlatState) : Set where
    field
      t-pc   : fpc fs ≡ q
      t-run  : LocState.halted (floc fs) ≡ false
      t-slots : AllocState.frame-slots (falloc fs) ≡ suc (suc M)
      t-wx   : List (StoredValue FS)
      t-wa   : List (StoredValue FS)
      t-cfc  : FrameSemantics.Frame FS
      t-area : ℕ
      t-x    : VW (LocState.heapMem (floc fs)) x t-wx
      t-at   : Rel.At {FS} U wordOf (LocState.heapMem (floc fs)) i hdr t-wx
      t-a    : VW (LocState.heapMem (floc fs)) a t-wa
      t-in   : readReg (LocState.regs (floc fs)) Input1 ≡ cellPtr i
      t-io   : Registers.in1-ok (LocState.regs (floc fs)) ≡ true
      t-M    : slot fs M ≡ just (cellPtr i)
      t-sM   : slot fs (suc M) ≡ just (SV-Ptr (AtStack t-cfc t-area))
      t-ne   : ¬ t-cfc ≡ AllocState.current-frame (falloc fs)
      t-arg  : SlotsAt (LocState.stackMem (floc fs) t-cfc) ((Mc ∸ wsz A) + t-area) t-wa
      -- D454: the argument's words, read through the area pointer, in a live window
      t-win  : ∀ k → k Data.Nat.< wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) t-cfc ((k + (Mc ∸ wsz A)) + t-area) ≡ true

  -- ★ an observation's trampoline before its cell part (D440): as `Tr0`, no
  -- argument (the ν's coalgebra and seed are all in the cell)
  record TrO0 {X} (M q : ℕ) (i : Id) (x : MV X) (fs : FlatState) : Set where
    field
      o-pc   : fpc fs ≡ q
      o-run  : LocState.halted (floc fs) ≡ false
      o-slots : AllocState.frame-slots (falloc fs) ≡ suc (suc M)
      o-wx   : List (StoredValue FS)
      o-cfc  : FrameSemantics.Frame FS
      o-area : ℕ
      o-x    : VW (LocState.heapMem (floc fs)) x o-wx
      o-at   : Rel.At {FS} U wordOf (LocState.heapMem (floc fs)) i hdr o-wx
      o-in   : readReg (LocState.regs (floc fs)) Input1 ≡ cellPtr i
      o-io   : Registers.in1-ok (LocState.regs (floc fs)) ≡ true
      o-M    : slot fs M ≡ just (cellPtr i)
      o-sM   : slot fs (suc M) ≡ just (SV-Ptr (AtStack o-cfc o-area))
      o-ne   : ¬ o-cfc ≡ AllocState.current-frame (falloc fs)

  -- ★ a free's trampoline before its cell part (D436): the cell in its one
  -- save slot `M`, its contents' words in the heap; no area (the result is One)
  record TrF0 {X} (M q : ℕ) (i : Id) (x : MV X) (fs : FlatState) : Set where
    field
      f0-pc  : fpc fs ≡ q
      f0-run : LocState.halted (floc fs) ≡ false
      f0-slots : AllocState.frame-slots (falloc fs) ≡ suc M
      f0-wx  : List (StoredValue FS)
      f0-x   : VW (LocState.heapMem (floc fs)) x f0-wx
      f0-at  : Rel.At {FS} U wordOf (LocState.heapMem (floc fs)) i hdr f0-wx
      f0-M   : slot fs M ≡ just (cellPtr i)

  -- ★ a many-use body's trampoline (D436, D444): no copy of the argument or
  -- the result through its frame; its one save slot (0) holds the
  -- dispatcher's area (`M` its size), the cell stays in the heap
  -- before its cell part: the cell in `Input1`, the argument's words in the area
  record TrW0 {X A} (M q : ℕ) (i : Id) (x : MV X) (a : MV A) (fs : FlatState) : Set where
    field
      w0-pc   : fpc fs ≡ q
      w0-run  : LocState.halted (floc fs) ≡ false
      w0-slots : AllocState.frame-slots (falloc fs) ≡ 1
      w0-wx   : List (StoredValue FS)
      w0-wa   : List (StoredValue FS)
      w0-af   : FrameSemantics.Frame FS
      w0-area : ℕ
      w0-x    : VW (LocState.heapMem (floc fs)) x w0-wx
      w0-at   : Rel.At {FS} U wordOf (LocState.heapMem (floc fs)) i hdr w0-wx
      w0-a    : VW (LocState.heapMem (floc fs)) a w0-wa
      w0-in   : readReg (LocState.regs (floc fs)) Input1 ≡ cellPtr i
      w0-io   : Registers.in1-ok (LocState.regs (floc fs)) ≡ true
      w0-s0   : slot fs 0 ≡ just (SV-Ptr (AtStack w0-af w0-area))
      w0-ne   : ¬ w0-af ≡ AllocState.current-frame (falloc fs)
      w0-lt   : AllocState.current-frame (falloc fs) ≺ w0-af
      w0-arg  : SlotsAt (LocState.stackMem (floc fs) w0-af) ((M ∸ wsz A) + w0-area) w0-wa
      w0-win  : ∀ k → k Data.Nat.< wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) w0-af ((k + (M ∸ wsz A)) + w0-area) ≡ true

  -- the contents' offset in a cell: past its header, or (no words) the cell's own address (`contentsAddr`)
  cOff : ℕ → ℕ
  cOff zero    = 0
  cOff (suc _) = hdr

  -- after it (`openω`): the view's pointer, the contents' address, in `Output`
  record TrW1 {X A} (M q : ℕ) (i : Id) (x : MV X) (a : MV A) (fs : FlatState) : Set where
    field
      w1-pc   : fpc fs ≡ q
      w1-run  : LocState.halted (floc fs) ≡ false
      w1-slots : AllocState.frame-slots (falloc fs) ≡ 1
      w1-wx   : List (StoredValue FS)
      w1-wa   : List (StoredValue FS)
      w1-af   : FrameSemantics.Frame FS
      w1-area : ℕ
      w1-x    : VW (LocState.heapMem (floc fs)) x w1-wx
      w1-at   : Rel.At {FS} U wordOf (LocState.heapMem (floc fs)) i hdr w1-wx
      w1-a    : VW (LocState.heapMem (floc fs)) a w1-wa
      w1-out  : readReg (LocState.regs (floc fs)) Output ≡ SV-Ptr (AtDynamic (cellLoc i (cOff (wsz X))))
      w1-oo   : Registers.out-ok (LocState.regs (floc fs)) ≡ true
      w1-s0   : slot fs 0 ≡ just (SV-Ptr (AtStack w1-af w1-area))
      w1-ne   : ¬ w1-af ≡ AllocState.current-frame (falloc fs)
      w1-lt   : AllocState.current-frame (falloc fs) ≺ w1-af
      w1-arg  : SlotsAt (LocState.stackMem (floc fs) w1-af) ((M ∸ wsz A) + w1-area) w1-wa
      w1-win  : ∀ k → k Data.Nat.< wsz A → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) w1-af ((k + (M ∸ wsz A)) + w1-area) ≡ true

  -- after the inner call: the result's words in the area
  record TrW2 {B} (M q : ℕ) (v : MV B) (fs : FlatState) : Set where
    field
      w2-pc   : fpc fs ≡ q
      w2-run  : LocState.halted (floc fs) ≡ false
      w2-slots : AllocState.frame-slots (falloc fs) ≡ 1
      w2-wb   : List (StoredValue FS)
      w2-af   : FrameSemantics.Frame FS
      w2-area : ℕ
      w2-b    : VW (LocState.heapMem (floc fs)) v w2-wb
      w2-s0   : slot fs 0 ≡ just (SV-Ptr (AtStack w2-af w2-area))
      w2-res  : SlotsAt (LocState.stackMem (floc fs) w2-af) ((M ∸ wsz B) + w2-area) w2-wb

  -- ★ a copy's trampoline (D436): its frame's first `w` slots the copy, its
  -- save slots `w` the caller's destination, `suc w` the viewed cell,
  -- `suc (suc w)` the contents' address (then the new cell)
  -- before its cell part (`copen`): the cell's value `cv` its word in slot `suc w`
  record TrC0 {C} (w q : ℕ) (cv : MV C) (fs : FlatState) : Set where
    field
      c0-pc  : fpc fs ≡ q
      c0-run : LocState.halted (floc fs) ≡ false
      c0-slots : AllocState.frame-slots (falloc fs) ≡ suc (suc (suc w))
      c0-i   : Id
      c0-af  : FrameSemantics.Frame FS
      c0-d   : ℕ
      c0-lt  : AllocState.current-frame (falloc fs) ≺ c0-af
      c0-s₁  : slot fs w ≡ just (SV-Ptr (AtStack c0-af c0-d))
      c0-s₂  : slot fs (suc w) ≡ just (cellPtr c0-i)
      c0-cv  : VW (LocState.heapMem (floc fs)) cv (cellPtr c0-i ∷ [])

  -- before the inner call: the contents' address in slot `suc (suc w)`, the contents viewed
  record TrC1 {X C} (w q : ℕ) (cv : MV C) (x : MV X) (fs : FlatState) : Set where
    field
      c1-pc  : fpc fs ≡ q
      c1-run : LocState.halted (floc fs) ≡ false
      c1-slots : AllocState.frame-slots (falloc fs) ≡ suc (suc (suc w))
      c1-i   : Id
      c1-af  : FrameSemantics.Frame FS
      c1-d   : ℕ
      c1-lt  : AllocState.current-frame (falloc fs) ≺ c1-af
      c1-s₁  : slot fs w ≡ just (SV-Ptr (AtStack c1-af c1-d))
      c1-s₂  : slot fs (suc w) ≡ just (cellPtr c1-i)
      c1-cv  : VW (LocState.heapMem (floc fs)) cv (cellPtr c1-i ∷ [])
      c1-wx  : List (StoredValue FS)
      c1-x   : VW (LocState.heapMem (floc fs)) x c1-wx
      c1-at  : Rel.At {FS} U wordOf (LocState.heapMem (floc fs)) c1-i hdr c1-wx
      c1-s₃  : slot fs (suc (suc w)) ≡ just (SV-Ptr (AtDynamic (cellLoc c1-i (cOff (wsz X)))))

  -- after it (and after `epop`, one address): the copy's words in the frame's first slots
  record TrC2 {X C} (w q : ℕ) (cv : MV C) (x′ : MV X) (fs : FlatState) : Set where
    field
      c2-pc  : fpc fs ≡ q
      c2-run : LocState.halted (floc fs) ≡ false
      c2-slots : AllocState.frame-slots (falloc fs) ≡ suc (suc (suc w))
      c2-i   : Id
      c2-af  : FrameSemantics.Frame FS
      c2-d   : ℕ
      c2-lt  : AllocState.current-frame (falloc fs) ≺ c2-af
      c2-s₁  : slot fs w ≡ just (SV-Ptr (AtStack c2-af c2-d))
      c2-s₂  : slot fs (suc w) ≡ just (cellPtr c2-i)
      c2-cv  : VW (LocState.heapMem (floc fs)) cv (cellPtr c2-i ∷ [])
      c2-wx  : List (StoredValue FS)
      c2-x   : VW (LocState.heapMem (floc fs)) x′ c2-wx
      c2-res : SlotsAt (slot fs) 0 c2-wx

  -- after `reclose`: the new cell's word in slot `suc (suc w)`
  record TrC4 {C} (w q : ℕ) (nv : MV C) (fs : FlatState) : Set where
    field
      c4-pc  : fpc fs ≡ q
      c4-run : LocState.halted (floc fs) ≡ false
      c4-slots : AllocState.frame-slots (falloc fs) ≡ suc (suc (suc w))
      c4-af  : FrameSemantics.Frame FS
      c4-d   : ℕ
      c4-s₁  : slot fs w ≡ just (SV-Ptr (AtStack c4-af c4-d))
      c4-w   : StoredValue FS
      c4-nv  : VW (LocState.heapMem (floc fs)) nv (c4-w ∷ [])
      c4-s₃  : slot fs (suc (suc w)) ≡ just c4-w

  -- (D486: a copy's and a free's points at a LIVE index: their trampoline is emitted)
  -- the trampoline points related so far: a one-shot body's three, an observation's three, a free's three
  data TrPt : ∀ {σ sh V} {κ : Key σ} {c : Codeᴵ sh V} → under κ ∈ allK U → Pt (blockᴵ κ) c → Set where
    tp0 : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ One (X ⊗t A) B} {γ : Gd g b} (p : under (ktr1 ds′ b γ) ∈ allK U)
        → TrPt {κ = ktr1 ds′ b γ} p (at whole)
    tp1 : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ One (X ⊗t A) B} {γ : Gd g b} (p : under (ktr1 ds′ b γ) ∈ allK U)
        → TrPt {κ = ktr1 ds′ b γ} p (at (next whole))
    tp2 : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ One (X ⊗t A) B} {γ : Gd g b} (p : under (ktr1 ds′ b γ) ∈ allK U)
        → TrPt {κ = ktr1 ds′ b γ} p (at (next (next whole)))
    to0 : ∀ {Γ′} {ds′ : Defs Γ′} {F S} (p : under (ktro ds′ F S) ∈ allK U) → TrPt {κ = ktro ds′ F S} p (at whole)
    to1 : ∀ {Γ′} {ds′ : Defs Γ′} {F S} (p : under (ktro ds′ F S) ∈ allK U) → TrPt {κ = ktro ds′ F S} p (at (next whole))
    to2 : ∀ {Γ′} {ds′ : Defs Γ′} {F S} (p : under (ktro ds′ F S) ∈ allK U) → TrPt {κ = ktro ds′ F S} p (at (next (next whole)))
    tf0 : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → TrPt {κ = ktrf X C} p (at whole)
    tf1 : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → TrPt {κ = ktrf X C} p (at (next whole))
    tf2 : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true → TrPt {κ = ktrf X C} p (at (next (next whole)))
    tw0 : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ X A B} {γ : Gd g b} (p : under (ktrω ds′ b γ) ∈ allK U)
        → TrPt {κ = ktrω ds′ b γ} p (at whole)
    tw1 : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ X A B} {γ : Gd g b} (p : under (ktrω ds′ b γ) ∈ allK U)
        → TrPt {κ = ktrω ds′ b γ} p (at (next whole))
    tw2 : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ X A B} {γ : Gd g b} (p : under (ktrω ds′ b γ) ∈ allK U)
        → TrPt {κ = ktrω ds′ b γ} p (at (next (next whole)))
    tw3 : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ X A B} {γ : Gd g b} (p : under (ktrω ds′ b γ) ∈ allK U)
        → TrPt {κ = ktrω ds′ b γ} p (at (next (next (next whole))))
    tc0 : ∀ {X C} (p : under (ktrc X C) ∈ allK U) → liveT (idx p) ≡ true → TrPt {κ = ktrc X C} p (at whole)
    tc1 : ∀ {X C} (p : under (ktrc X C) ∈ allK U) → liveT (idx p) ≡ true → TrPt {κ = ktrc X C} p (at (next whole))
    tc2 : ∀ {X C} (p : under (ktrc X C) ∈ allK U) → liveT (idx p) ≡ true → TrPt {κ = ktrc X C} p (at (next (next whole)))
    tc3 : ∀ {X C} (p : under (ktrc X C) ∈ allK U) → liveT (idx p) ≡ true → TrPt {κ = ktrc X C} p (at (next (next (next whole))))
    tc4 : ∀ {X C} (p : under (ktrc X C) ∈ allK U) → liveT (idx p) ≡ true → TrPt {κ = ktrc X C} p (at (next (next (next (next whole)))))

  HereTr : ∀ {σ sh V} {κ : Key σ} {c : Codeᴵ sh V} {p : under κ ∈ allK U} {pt : Pt (blockᴵ κ) c} → TrPt p pt → Cfg sh → FlatState → Set
  HereTr (tp0 {X = X} {A} {B} {ds′} {b} {γ} p) (es ∥ (mpair (mfn i lam x) a ∷ˢ os)) fs =
    Tr0 ((wsz X + wsz A) ⊔ wsz B) (suc (wsz A) ⊔ wsz B) (trPos (ktr1 ds′ b γ) p 0) i x a fs
  HereTr (tp1 {ds′ = ds′} {b} {γ} p) m fs = HereF (trφ (ktr1 ds′ b γ)) (trB (ktr1 ds′ b γ)) (trPos (ktr1 ds′ b γ) p 1) m fs
  HereTr (tp2 {ds′ = ds′} {b} {γ} p) m fs = HereF (trφ (ktr1 ds′ b γ)) (trB (ktr1 ds′ b γ)) (trPos (ktr1 ds′ b γ) p 2) m fs
  HereTr (to0 {ds′ = ds′} {F} {S} p) (es ∥ (mnu i x ∷ˢ os)) fs = TrO0 (trM (ktro ds′ F S)) (trPos (ktro ds′ F S) p 0) i x fs
  HereTr (to1 {ds′ = ds′} {F} {S} p) m fs = HereF (trφ (ktro ds′ F S)) (trB (ktro ds′ F S)) (trPos (ktro ds′ F S) p 1) m fs
  HereTr (to2 {ds′ = ds′} {F} {S} p) m fs = HereF (trφ (ktro ds′ F S)) (trB (ktro ds′ F S)) (trPos (ktro ds′ F S) p 2) m fs
  -- a free's cell: a closure's (`cfree`) or a ν's (`nfree`)
  HereTr (tf0 {X = X} {C} p _) (es ∥ (mfn i lam x ∷ˢ os)) fs = TrF0 (wsz X) (trPos (ktrf X C) p 0) i x fs
  HereTr (tf0 {X = X} {C} p _) (es ∥ (mnu i x ∷ˢ os)) fs = TrF0 (wsz X) (trPos (ktrf X C) p 0) i x fs
  HereTr (tf1 {X = X} {C} p _) m fs = HereF (trφ (ktrf X C)) (trB (ktrf X C)) (trPos (ktrf X C) p 1) m fs
  HereTr (tf2 {X = X} {C} p _) m fs = HereF (trφ (ktrf X C)) (trB (ktrf X C)) (trPos (ktrf X C) p 2) m fs
  -- a many-use body's: its cell the top view, the argument in the area; then the contents viewed;
  -- the result in the area (before and after `epop`: one address)
  HereTr (tw0 {A = A} {B} {ds′} {b} {γ} p) (vw (mfn i lam x) _ ∥ a ∷ˢ _) fs = TrW0 (wsz A ⊔ wsz B) (trPos (ktrω ds′ b γ) p 0) i x a fs
  HereTr (tw1 {A = A} {B} {ds′} {b} {γ} p) (vw x (vw (mfn i lam _) _) ∥ a ∷ˢ _) fs = TrW1 (wsz A ⊔ wsz B) (trPos (ktrω ds′ b γ) p 1) i x a fs
  HereTr (tw2 {A = A} {B} {ds′} {b} {γ} p) (_ ∥ v ∷ˢ _) fs = TrW2 (wsz A ⊔ wsz B) (trPos (ktrω ds′ b γ) p 2) v fs
  HereTr (tw3 {A = A} {B} {ds′} {b} {γ} p) (_ ∥ v ∷ˢ _) fs = TrW2 (wsz A ⊔ wsz B) (trPos (ktrω ds′ b γ) p 3) v fs
  -- a copy's: the viewed cell (and its contents viewed), the copy, the new cell
  HereTr (tc0 {X = X} {C} p _) (vw cv _ ∥ _) fs = TrC0 (wsz X) (trPos (ktrc X C) p 0) cv fs
  HereTr (tc1 {X = X} {C} p _) (vw x (vw cv _) ∥ _) fs = TrC1 (wsz X) (trPos (ktrc X C) p 1) cv x fs
  HereTr (tc2 {X = X} {C} p _) (vw _ (vw cv _) ∥ x′ ∷ˢ _) fs = TrC2 (wsz X) (trPos (ktrc X C) p 2) cv x′ fs
  HereTr (tc3 {X = X} {C} p _) (vw cv _ ∥ x′ ∷ˢ _) fs = TrC2 (wsz X) (trPos (ktrc X C) p 3) cv x′ fs
  HereTr (tc4 {X = X} {C} p _) (vw cv _ ∥ nv ∷ˢ _) fs = TrC4 (wsz X) (trPos (ktrc X C) p 4) nv fs
  {-# CATCHALL #-}
  HereTr (tf0 p _) m fs = ⊥
  {-# CATCHALL #-}
  HereTr (tw1 p) m fs = ⊥
  {-# CATCHALL #-}
  HereTr (tc1 p _) m fs = ⊥
  {-# CATCHALL #-}
  HereTr (tc2 p _) m fs = ⊥

  -- ★ at a point, in its root's frame (a trampoline's point, and the stop: owed)
  HereP : ∀ {sh V} {c : Codeᴵ sh V} → Pnt c → Cfg sh → FlatState → Set
  HereP (p-start (at s))   m fs = S.Here s m fs
  HereP (p-start (disp s)) m fs = SL.HereQ (SL.posD s) m fs
  HereP (p-block p (at s))   m fs = K.Here p s m fs
  HereP (p-block p (disp s)) m fs = KL.HereQ p (KL.posD p s) m fs
  HereP (p-tramp p pt)     m fs = Σ (TrPt p pt) λ tp → HereTr tp m fs
  HereP p-halt             m fs = ⊥

  ----------------------------------------------------------------------
  -- 2. THE RETURN STACK.
  ----------------------------------------------------------------------

  -- a body's way out is the jump to this dispatch of the same root
  LoopTo : ∀ {sh V} {k : Codeᴵ sh V} → RootId → AbstractTrace → Pnt k → Set
  LoopTo R fin (p-start (disp s′)) =
    R ≡ rstart × fin ≡ instr-ctrl (c-jmp (jl j₀ (suc (SA.Low.lm (S.lowAt s′))))) ∷ []
  LoopTo R fin (p-block p (disp s′)) =
    R ≡ rblock p × fin ≡ instr-ctrl (c-jmp (jl (idx p) (suc (KA.Low.lm {p = p} (K.lowAt p s′))))) ∷ []
  {-# CATCHALL #-}
  LoopTo R fin _ = ⊥

  data Site : ∀ {t A B Es S V} → Key (bsig t A B) → Codeᴵ (t ⊳ Es ∣ B ∷ S) V → Set where
    s-start : ∀ {t A B Es S V} {κ : Key (bsig t A B)} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) V}
            → Sub main (call κ ⨾ k) → Site κ k
    s-block : ∀ {t A B Es S V} {κ : Key (bsig t A B)} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) V}
                {σ′} {κ′ : Key σ′} (p′ : (σ′ , κ′) ∈ allK U) → Sub (blockᴵ κ′) (call κ ⨾ k) → Site κ k
    -- a one-shot trampoline's inner call (D440); its callee named through `under` (one constructor copy, TrampAt's: no unfolding of the block's code and labels in conversion)
    s-tramp : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ One (X ⊗t A) B} {γ : Gd g b} (p : under (ktr1 ds′ b γ) ∈ allK U)
            → Site {t = nothing} {Es = []} {S = []} (proj₂ (under (ktr1 ds′ b γ))) (end {sh = [] ∣ B ∷ []})
    -- an observation's trampoline's inner call (D440)
    s-trampo : ∀ {Γ′} {ds′ : Defs Γ′} {F S′} (p : under (ktro ds′ F S′) ∈ allK U)
             → Site {t = nothing} {Es = []} {S = []} (proj₂ (under (ktro ds′ F S′))) (end {sh = [] ∣ LF∙ F (Nu F) ∷ []})
    -- a free's trampoline's inner call (D436): its contents' free
    s-trampf : ∀ {X C} (p : under (ktrf X C) ∈ allK U) → liveT (idx p) ≡ true
             → Site {t = nothing} {Es = []} {S = []} (proj₂ (under (ktrf X C))) (end {sh = [] ∣ One ∷ []})

  module _ {t A B Es S V} {κ : Key (bsig t A B)} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) V} where
    siteRoot : Site κ k → RootId
    siteRoot (s-start _)    = rstart
    siteRoot (s-block p′ _) = rblock p′
    siteRoot (s-tramp {ds′ = ds′} {b} {γ} p) = rtramp {κ = ktr1 ds′ b γ} p
    siteRoot (s-trampo {ds′ = ds′} {F} {S′} p) = rtramp {κ = ktro ds′ F S′} p
    siteRoot (s-trampf {X = X} {C} p _) = rtramp {κ = ktrf X C} p

    -- the block the call was lowered to reach
    siteCallee : Site κ k → (bsig t A B , κ) ∈ allK U
    siteCallee (s-start s)    = FrS.callee s
    siteCallee (s-block p′ s) = FrK.callee p′ s
    siteCallee (s-tramp p)    = p
    siteCallee (s-trampo p)   = p
    siteCallee (s-trampf p _) = p

    -- the caller's frame, the address after the call, its way out
    siteφ : Site κ k → Frame
    siteφ (s-start _)                 = frameOf main
    siteφ (s-block {κ′ = κ′} p′ _)    = frameOf (blockᴵ κ′)
    siteφ (s-tramp {ds′ = ds′} {b} {γ} p) = trφ (ktr1 ds′ b γ)
    siteφ (s-trampo {ds′ = ds′} {F} {S′} p) = trφ (ktro ds′ F S′)
    siteφ (s-trampf {X = X} {C} p _) = trφ (ktrf X C)

    -- the caller's reservation: its frame's budget, a trampoline's its own
    siteB : Site κ k → ℕ
    siteB (s-start _)                 = fbudget (frameOf main)
    siteB (s-block {κ′ = κ′} p′ _)    = fbudget (frameOf (blockᴵ κ′))
    siteB (s-tramp {ds′ = ds′} {b} {γ} p) = trB (ktr1 ds′ b γ)
    siteB (s-trampo {ds′ = ds′} {F} {S′} p) = trB (ktro ds′ F S′)
    siteB (s-trampf {X = X} {C} p _) = trB (ktrf X C)

    sitePos : Site κ k → ℕ
    sitePos (s-start s)    = FrS.C.pos (next s)
    sitePos (s-block p′ s) = FrK.C.pos p′ (next s)
    sitePos (s-tramp {ds′ = ds′} {b} {γ} p) = trPos (ktr1 ds′ b γ) p 2
    sitePos (s-trampo {ds′ = ds′} {F} {S′} p) = trPos (ktro ds′ F S′) p 2
    sitePos (s-trampf {X = X} {C} p _) = trPos (ktrf X C) p 2

    siteFin : Site κ k → AbstractTrace
    siteFin (s-start s)    = SA.Low.lfin (S.lowAt s)
    siteFin (s-block p′ s) = KA.Low.lfin {p = p′} (K.lowAt p′ s)
    siteFin (s-tramp {ds′ = ds′} {b} {γ} p) = trAt (idx p) (ktr1 ds′ b γ) 2
    siteFin (s-trampo {ds′ = ds′} {F} {S′} p) = trAt (idx p) (ktro ds′ F S′) 2
    siteFin (s-trampf {X = X} {C} p _) = trAt (idx p) (ktrf X C) 2

  -- ★ a site, by its kind: the one split on a site (its index unification
  -- costs tens of seconds in a large context), its cases in one record
  record SiteCases : Set₁ where
    field
      SP        : ∀ {t A B Es S V} {κ : Key (bsig t A B)} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) V} → Site κ k → Set
      on-start  : ∀ {t A B Es S V} {κ : Key (bsig t A B)} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) V}
                  (s : Sub main (call κ ⨾ k)) → SP (s-start s)
      on-block  : ∀ {t A B Es S V} {κ : Key (bsig t A B)} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) V} {σ′} {κ′ : Key σ′}
                  (p′ : (σ′ , κ′) ∈ allK U) (s : Sub (blockᴵ κ′) (call κ ⨾ k)) → SP (s-block p′ s)
      on-tramp  : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ One (X ⊗t A) B} {γ : Gd g b}
                  (p : under (ktr1 ds′ b γ) ∈ allK U) → SP (s-tramp p)
      on-trampo : ∀ {Γ′} {ds′ : Defs Γ′} {F S′} (p : under (ktro ds′ F S′) ∈ allK U) → SP (s-trampo p)
      on-trampf : ∀ {X C} (p : under (ktrf X C) ∈ allK U) (l : liveT (idx p) ≡ true) → SP (s-trampf {X = X} {C} p l)

  site-elim : (C : SiteCases) → ∀ {t A B Es S V} {κ : Key (bsig t A B)} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) V}
              (st : Site κ k) → SiteCases.SP C st
  site-elim C (s-start s)    = SiteCases.on-start C s
  site-elim C (s-block p′ s) = SiteCases.on-block C p′ s
  site-elim C (s-tramp p)    = SiteCases.on-tramp C p
  site-elim C (s-trampo p)   = SiteCases.on-trampo C p
  site-elim C (s-trampf {X = X} {C′} p l) = SiteCases.on-trampf C {X} {C′} p l

  -- ★ a dispatch site: a dispatch through a cell's code word (`icall`,
  -- `iobs`) in the start's code or a block's (D440)
  data DSite : ∀ {Es D B S V} → Insᴵ (Es ∣ D ∷ S) (Es ∣ B ∷ S) → Codeᴵ (Es ∣ B ∷ S) V → Set where
    d-start : ∀ {Es D B S V} {i : Insᴵ (Es ∣ D ∷ S) (Es ∣ B ∷ S)} {k : Codeᴵ (Es ∣ B ∷ S) V} → Sub main (i ⨾ k) → DSite i k
    d-block : ∀ {Es D B S V} {i : Insᴵ (Es ∣ D ∷ S) (Es ∣ B ∷ S)} {k : Codeᴵ (Es ∣ B ∷ S) V} {σ′} {κ′ : Key σ′}
              (p′ : (σ′ , κ′) ∈ allK U) → Sub (blockᴵ κ′) (i ⨾ k) → DSite i k

  module _ {Es D B S V} {i : Insᴵ (Es ∣ D ∷ S) (Es ∣ B ∷ S)} {k : Codeᴵ (Es ∣ B ∷ S) V} where
    dsiteRoot : DSite i k → RootId
    dsiteRoot (d-start _)    = rstart
    dsiteRoot (d-block p′ _) = rblock p′

    -- the caller's frame, the address after the dispatch, its way out
    dsiteφ : DSite i k → Frame
    dsiteφ (d-start _)              = frameOf main
    dsiteφ (d-block {κ′ = κ′} p′ _) = frameOf (blockᴵ κ′)

    dsitePos : DSite i k → ℕ
    dsitePos (d-start s)    = S.pos (next s)
    dsitePos (d-block p′ s) = K.pos p′ (next s)

    dsiteFin : DSite i k → AbstractTrace
    dsiteFin (d-start s)    = SA.Low.lfin (S.lowAt s)
    dsiteFin (d-block p′ s) = KA.Low.lfin {p = p′} (K.lowAt p′ s)

  -- a frame-0 trampoline with a way out through the caller's area (D440):
  -- a one-shot body's, an observation's (not a free's: its way out is bare)
  data TrM : ∀ {σ} → Key σ → Set where
    tm-1 : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ One (X ⊗t A) B} {γ : Gd g b} → TrM (ktr1 ds′ b γ)
    tm-o : ∀ {Γ′} {ds′ : Defs Γ′} {F S} → TrM (ktro ds′ F S)

  -- ★ the return stack, by the current root and way out, in the frame context
  -- (the current frame, the return pcs, the saved frames)
  data RetOK {T} : ∀ {U′} → RootId → AbstractTrace → Ret U′ T
             → FrameSemantics.Frame FS → List ℕ → List (FrameSemantics.Frame FS × ℕ) → FlatState → Set where
    ok-top  : ∀ {R fin cur rets sv fs}
            → R ≡ rstart → fin ≡ instr-ctrl c-leave ∷ []
            → RetOK R fin ([]ʳ {T = T}) cur rets sv fs
    ok-loop : ∀ {sh U′} {k : Codeᴵ sh U′} {r : Ret U′ T} {R fin cur rets sv fs} (K : Pnt k)
            → LoopTo R fin K → RetOK R (ptFin K) r cur rets sv fs
            → RetOK R fin (k ∷ⁱ r) cur rets sv fs
    ok-call : ∀ {t A B Es S V} {κ : Key (bsig t A B)} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) V} {es : Slots (t ⊳ Es)} {os : Stk S}
                {r : Ret V T} {R fin cur rets sv fs}
                (p : (bsig t A B , κ) ∈ allK U) (st : Site κ k) (cfc : FrameSemantics.Frame FS) (sl : ℕ)
                (sv′ : List (FrameSemantics.Frame FS × ℕ)) (rets′ : List ℕ)
            → R ≡ rblock p → fin ≡ blockFin κ → siteCallee st ≡ p
            → rets ≡ sitePos st ∷ rets′ → sv ≡ (cfc , sl) ∷ sv′ → sl ≡ siteB st → cur ≺ cfc
            → LocState.stackMem (floc fs) cur (sv₁ (frameOf (blockᴵ κ)))
              ≡ just (SV-Ptr (AtStack cfc (Tp (siteφ st) S ∸ (wsz A ⊔ wsz B))))
            → EnvW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) es
            → StkW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) (siteφ st) os
            → RetOK (siteRoot st) (siteFin st) r cfc rets′ sv′ fs
            → RetOK R fin (frm {t = t} {Es = Es} k es os r) cur rets sv fs
    -- ★ in a one-shot trampoline (D440): the dispatch's caller saved above,
    -- its area in the trampoline frame's second save slot (`suc M`)
    ok-tramp : ∀ {σ} {κ : Key σ} {Es D B S V} {i : Insᴵ (Es ∣ D ∷ S) (Es ∣ B ∷ S)} {k : Codeᴵ (Es ∣ B ∷ S) V}
                 {es : Slots Es} {os : Stk S} {r : Ret V T} {R fin cur rets sv fs}
                 (p : under κ ∈ allK U) (o : TrM κ) (d : DSite i k) (cfc : FrameSemantics.Frame FS) (sl : ℕ)
                 (sv′ : List (FrameSemantics.Frame FS × ℕ)) (rets′ : List ℕ)
             → R ≡ rtramp {κ = κ} p → fin ≡ trFin (idx p) κ
             → rets ≡ dsitePos d ∷ rets′ → sv ≡ (cfc , sl) ∷ sv′ → sl ≡ fbudget (dsiteφ d) → cur ≺ cfc
             → LocState.stackMem (floc fs) cur (suc (trM κ))
               ≡ just (SV-Ptr (AtStack cfc (Tp (dsiteφ d) S ∸ trMc κ)))
             → trMc κ + ws S ≤ OP (dsiteφ d)
             → EnvW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) es
             → StkW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) (dsiteφ d) os
             → RetOK (dsiteRoot d) (dsiteFin d) r cfc rets′ sv′ fs
             → RetOK R fin (frm {t = nothing} {Es = Es} k es os r) cur rets sv fs
    -- ★ in a free's trampoline (D436): the dispatch's caller saved above; no
    -- area (the result is One, no words)
    ok-trampf : ∀ {X C} {Es D S V} {i : Insᴵ (Es ∣ D ∷ S) (Es ∣ One ∷ S)} {k : Codeᴵ (Es ∣ One ∷ S) V}
                  {es : Slots Es} {os : Stk S} {r : Ret V T} {R fin cur rets sv fs}
                  (p : under (ktrf X C) ∈ allK U) (l : liveT (idx p) ≡ true) (d : DSite i k) (cfc : FrameSemantics.Frame FS) (sl : ℕ)
                  (sv′ : List (FrameSemantics.Frame FS × ℕ)) (rets′ : List ℕ)
              → R ≡ rtramp {κ = ktrf X C} p → fin ≡ trFin (idx p) (ktrf X C)
              → rets ≡ dsitePos d ∷ rets′ → sv ≡ (cfc , sl) ∷ sv′ → sl ≡ fbudget (dsiteφ d) → cur ≺ cfc
              → EnvW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) es
              → StkW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) (dsiteφ d) os
              → RetOK (dsiteRoot d) (dsiteFin d) r cfc rets′ sv′ fs
              → RetOK R fin (frm {t = nothing} {Es = Es} k es os r) cur rets sv fs
    -- ★ in a many-use body's trampoline (D444): the dispatch's caller saved
    -- above, its area in the trampoline frame's one save slot (0)
    ok-trampω : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ X A B} {γ : Gd g b} {Es S V}
                  {i : Insᴵ (Fn many g A B ∷ Es ∣ A ∷ S) (Fn many g A B ∷ Es ∣ B ∷ S)} {k : Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) V}
                  {es : Slots (Fn many g A B ∷ Es)} {os : Stk S} {r : Ret V T} {R fin cur rets sv fs}
                  (p : under (ktrω ds′ b γ) ∈ allK U) (d : DSite i k) (cfc : FrameSemantics.Frame FS) (sl : ℕ)
                  (sv′ : List (FrameSemantics.Frame FS × ℕ)) (rets′ : List ℕ)
              → R ≡ rtramp {κ = ktrω ds′ b γ} p → fin ≡ trFin (idx p) (ktrω ds′ b γ)
              → rets ≡ dsitePos d ∷ rets′ → sv ≡ (cfc , sl) ∷ sv′ → sl ≡ fbudget (dsiteφ d) → cur ≺ cfc
              → LocState.stackMem (floc fs) cur 0 ≡ just (SV-Ptr (AtStack cfc (Tp (dsiteφ d) S ∸ (wsz A ⊔ wsz B))))
              → (wsz A ⊔ wsz B) + ws S ≤ OP (dsiteφ d)
              → ws (Fn many g A B ∷ Es) ≤ EP (dsiteφ d)
              → EnvW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) es
              → StkW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) (dsiteφ d) os
              → RetOK (dsiteRoot d) (dsiteFin d) r cfc rets′ sv′ fs
              → RetOK R fin (frm {t = just (Fn many g A B)} {Es = Es} k es os r) cur rets sv fs
    -- ★ in a many-use body called by its trampoline (D444): the trampoline
    -- saved above; the body's area pointer is the trampoline's (the dispatcher's area)
    ok-callω : ∀ {Γ′ g X A B} {ds′ : Defs Γ′} {b : Tm Γ′ X A B} {γ : Gd g b}
                 {es₁ : Slots (X ∷ Fn many g A B ∷ [])} {r₁ : Ret (Fn many g A B ∷ [] ∣ B ∷ []) T} {R fin cur rets sv fs}
                 (p : under (ktrω ds′ b γ) ∈ allK U) (cfc : FrameSemantics.Frame FS) (sl : ℕ)
                 (sv′ : List (FrameSemantics.Frame FS × ℕ)) (rets′ : List ℕ)
             → R ≡ rblock p → fin ≡ blockFin (proj₂ (under (ktrω ds′ b γ)))
             → rets ≡ trPos (ktrω ds′ b γ) p 2 ∷ rets′ → sv ≡ (cfc , sl) ∷ sv′ → sl ≡ trB (ktrω ds′ b γ) → cur ≺ cfc
             → LocState.stackMem (floc fs) cur (sv₁ (frameOf (blockᴵ (proj₂ (under (ktrω ds′ b γ))))))
               ≡ LocState.stackMem (floc fs) cfc 0
             → RetOK (rtramp {κ = ktrω ds′ b γ} p) (trFin (idx p) (ktrω ds′ b γ)) r₁ cfc rets′ sv′ fs
             → RetOK R fin (frm {t = just X} {Es = Fn many g A B ∷ []} {S = []} (epop ⨾ end) es₁ []ˢ r₁) cur rets sv fs

    -- ★ in a copy's trampoline (D436): the dispatch's caller saved above, its
    -- destination (the top operand's slot) in the trampoline frame's save slot `w`
    ok-trampc : ∀ {X C} {Es S V} {i : Insᴵ (C ∷ Es ∣ One ∷ S) (C ∷ Es ∣ C ∷ S)} {k : Codeᴵ (C ∷ Es ∣ C ∷ S) V}
                  {es : Slots (C ∷ Es)} {os : Stk S} {r : Ret V T} {R fin cur rets sv fs}
                  (p : under (ktrc X C) ∈ allK U) (l : liveT (idx p) ≡ true) (d : DSite i k) (cfc : FrameSemantics.Frame FS) (sl : ℕ)
                  (sv′ : List (FrameSemantics.Frame FS × ℕ)) (rets′ : List ℕ)
              → R ≡ rtramp {κ = ktrc X C} p → fin ≡ trFin (idx p) (ktrc X C)
              → rets ≡ dsitePos d ∷ rets′ → sv ≡ (cfc , sl) ∷ sv′ → sl ≡ fbudget (dsiteφ d) → cur ≺ cfc
              → LocState.stackMem (floc fs) cur (wsz X) ≡ just (SV-Ptr (AtStack cfc (Tp (dsiteφ d) S ∸ 1)))
              → EnvW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) es
              → StkW (LocState.heapMem (floc fs)) (LocState.stackMem (floc fs) cfc) (dsiteφ d) os
              → RetOK (dsiteRoot d) (dsiteFin d) r cfc rets′ sv′ fs
              → RetOK R fin (frm {t = just C} {Es = Es} k es os r) cur rets sv fs
    -- ★ in the copy's block called by its trampoline: the trampoline saved above; the area its
    -- frame's bottom; its viewed cell (save slot `suc w`) kept
    ok-callc : ∀ {X C} {x : MV X} {cv : MV C} {r₁ : Ret (C ∷ [] ∣ C ∷ []) T} {R fin cur rets sv fs}
                 (p : under (ktrc X C) ∈ allK U) (cfc : FrameSemantics.Frame FS) (sl : ℕ)
                 (sv′ : List (FrameSemantics.Frame FS × ℕ)) (rets′ : List ℕ) (ci : Id)
             → R ≡ rblock p → fin ≡ blockFin (proj₂ (under (ktrc X C)))
             → rets ≡ trPos (ktrc X C) p 2 ∷ rets′ → sv ≡ (cfc , sl) ∷ sv′ → sl ≡ trB (ktrc X C) → cur ≺ cfc
             → LocState.stackMem (floc fs) cur (sv₁ (frameOf (blockᴵ (proj₂ (under (ktrc X C)))))) ≡ just (SV-Ptr (AtStack cfc 0))
             → LocState.stackMem (floc fs) cfc (suc (wsz X)) ≡ just (cellPtr ci)
             → VW (LocState.heapMem (floc fs)) cv (cellPtr ci ∷ [])
             → RetOK (rtramp {κ = ktrc X C} p) (trFin (idx p) (ktrc X C)) r₁ cfc rets′ sv′ fs
             → RetOK R fin (frm {t = just X} {Es = C ∷ []} {B = X} {S = []} (epop ⨾ reclose ⨾ end) (vw x (vw cv []ᵉ)) []ˢ r₁) cur rets sv fs

  ----------------------------------------------------------------------
  -- 3. ★ THE RELATION.
  ----------------------------------------------------------------------

  open import Once.LinCore.LiveRun fmt ans bw using (LiveG; FreshAl; StepFx; module StepFx; kt; AlFx; al-of; al-quiet; live-after; fresh-after; away-local; local-ownR)
  open StepFx using (keepT; kshape)

  record Related {T sh U′} (c : Codeᴵ sh U′) (r : Ret U′ T) (m : Cfg sh) (n : ℕ) (fs : FlatState) : Set where
    field
      g-pt   : Pnt c
      g-here : HereP g-pt m fs
      g-next : AllocState.next-heap-ref (falloc fs) ≡ n
      g-ret  : RetOK (rootOf g-pt) (ptFin g-pt) r (AllocState.current-frame (falloc fs)) (fret fs)
                     (AllocState.saved-frames (falloc fs)) fs
      -- D443: every written heap word in its block (for an address formed inside a cell)
      g-blk  : InBlk fs
      -- D471: every held cell's block live at its id's size; nothing at or past the counter freed
      g-live : LiveG r m fs
      g-fal  : FreshAl (falloc fs)

  ----------------------------------------------------------------------
  -- 4. ★ THE RETURN STACK STANDS while a run changes only the current
  -- frame below its budget, and the heap only past the counter.
  ----------------------------------------------------------------------

  open import Once.LinCore.LowerSim fmt ans bw using (module Sim)
  open Sim {FS} U wordOf using (envW-heap; stkW-heap; envW-frame; slots-frame; cntE; cntS)
  open import Once.LinCore.FreshI fmt ans bw using (module Cells)
  open Cells {FS} U wordOf using (FreshR; AwayR)
  open import Once.LinCore.Moves {FS} using (Old)
  open FrameSemantics FS using (≺-trans; ≺-irrefl)

  rootφ : RootId → Frame
  rootφ rstart                  = frameOf main
  rootφ (rblock {κ = κ} p)      = frameOf (blockᴵ κ)
  rootφ (rtramp {κ = κ} p)      = trφ κ

  -- shared with the call steps (GlobalCall)
  ≺-≢ : ∀ {f g} → f ≺ g → f ≡ g → ⊥
  ≺-≢ lt refl = ≺-irrefl lt

  zero-one : ∀ {a} → a ≡ 0 → 1 ≤ a → ⊥
  zero-one refl ()

  -- a cell a value holds is below the counter
  held-below : ∀ {n} {c : ℕ} → (n ≤ c → c ≡ c → ⊥) → c Data.Nat.< n
  held-below {n} {c} h = Data.Nat.Properties.≰⇒> (λ le → h le refl)
    where import Data.Nat.Properties

  env-stand : ∀ {Es} {es : Slots Es} {rd rd′ sm n fl}
            → (∀ i → n ≤ serial i → cntE es i ≡ 0) → (∀ i → serial i ∈ fl → cntE es i ≡ 0)
            → (∀ hl → Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref hl) Data.Nat.< n
               → ¬ (Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref hl) ∈ fl) → rd′ hl ≡ rd hl)
            → EnvW rd sm es → EnvW rd′ sm es
  env-stand {es = es} fr af old = envW-heap es (λ i k c → old (cellLoc i k) (held-below (λ le _ → zero-one (fr i le) c)) (λ m → zero-one (af i m) c))

  stk-stand : ∀ {S} {os : Stk S} {rd rd′ sm φ n fl}
            → (∀ i → n ≤ serial i → cntS os i ≡ 0) → (∀ i → serial i ∈ fl → cntS os i ≡ 0)
            → (∀ hl → Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref hl) Data.Nat.< n
               → ¬ (Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref hl) ∈ fl) → rd′ hl ≡ rd hl)
            → StkW rd sm φ os → StkW rd′ sm φ os
  stk-stand {os = os} fr af old = stkW-heap os (λ i k c → old (cellLoc i k) (held-below (λ le _ → zero-one (fr i le) c)) (λ m → zero-one (af i m) c))


  -- a value whose cells are all below the counter stands while only newer cells change
  vw-stand : ∀ {A} {v : MV A} {w rd rd′ n fl}
           → (∀ i → n ≤ serial i → cnt v i ≡ 0) → (∀ i → serial i ∈ fl → cnt v i ≡ 0)
           → (∀ hl → Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref hl) Data.Nat.< n
               → ¬ (Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref hl) ∈ fl) → rd′ hl ≡ rd hl)
           → VW rd v w → VW rd′ v w
  vw-stand fr af old p = vw-frame p (λ i k c → old (cellLoc i k) (held-below (λ le _ → zero-one (fr i le) c)) (λ m → zero-one (af i m) c))

  -- the second view's count, from the environment's
  cnt-snd : ∀ {X C} (x : MV X) (cv : MV C) i → cntE (vw x (vw cv []ᵉ)) i ≡ 0 → cnt cv i ≡ 0
  cnt-snd x cv i e = Data.Nat.Properties.m+n≡0⇒n≡0 (cnt x i) (trans (cong (cnt x i +_) (sym (Data.Nat.Properties.+-identityʳ (cnt cv i)))) e)

  stk-all : ∀ {rd sm sm′ φ S} (os : Stk S) → (∀ x → sm′ x ≡ sm x) → StkW rd sm φ os → StkW rd sm′ φ os
  stk-all []ˢ       h _                   = Data.Unit.tt
    where import Data.Unit
  stk-all (v ∷ˢ os) h ((w , p , s) , st) = (w , p , slots-frame w (λ k _ → h _) s) , stk-all os h st

  -- the levels whose frames are all above the one that changed
  ret-deep : ∀ {T U′ R fin} {r : Ret U′ T} {cur rets sv fs fs′ fl} (cur₀ : FrameSemantics.Frame FS) → cur₀ ≺ cur
           → (∀ f x → ¬ f ≡ cur₀ → LocState.stackMem (floc fs′) f x ≡ LocState.stackMem (floc fs) f x)
           → Old (AllocState.next-heap-ref (falloc fs)) fl fs fs′ → FreshR r (AllocState.next-heap-ref (falloc fs)) → AwayR r fl
           → RetOK R fin r cur rets sv fs → RetOK R fin r cur rets sv fs′
  ret-deep cur₀ lt oth old fr af (ok-top e₁ e₂) = ok-top e₁ e₂
  ret-deep cur₀ lt oth old fr af (ok-loop K lk rest) = ok-loop K lk (ret-deep cur₀ lt oth old fr af rest)
  ret-deep {cur = cur} cur₀ lt oth old (fes , fr) (aes , af) (ok-call {es = es} {os = os} p st cfc sl sv′ rets′ eR eF eC eRets eSv eSl abv area ev sk rest) =
    ok-call p st cfc sl sv′ rets′ eR eF eC eRets eSv eSl abv
      (trans (oth cur _ (λ e → ≺-≢ lt (sym e))) area)
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur₀ (≺-trans lt abv) oth old fr af rest)
    where
      ne : ¬ cfc ≡ cur₀
      ne e = ≺-≢ (≺-trans lt abv) (sym e)
  ret-deep {cur = cur} cur₀ lt oth old (fes , fr) (aes , af) (ok-tramp {es = es} {os = os} p o d cfc sl sv′ rets′ eR eF eRets eSv eSl abv area fit ev sk rest) =
    ok-tramp p o d cfc sl sv′ rets′ eR eF eRets eSv eSl abv
      (trans (oth cur _ (λ e → ≺-≢ lt (sym e))) area) fit
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur₀ (≺-trans lt abv) oth old fr af rest)
    where
      ne : ¬ cfc ≡ cur₀
      ne e = ≺-≢ (≺-trans lt abv) (sym e)
  ret-deep {cur = cur} cur₀ lt oth old (fes , fr) (aes , af) (ok-trampf {es = es} {os = os} p l d cfc sl sv′ rets′ eR eF eRets eSv eSl abv ev sk rest) =
    ok-trampf p l d cfc sl sv′ rets′ eR eF eRets eSv eSl abv
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur₀ (≺-trans lt abv) oth old fr af rest)
    where
      ne : ¬ cfc ≡ cur₀
      ne e = ≺-≢ (≺-trans lt abv) (sym e)
  ret-deep {cur = cur} cur₀ lt oth old (fes , fr) (aes , af) (ok-trampω {es = es} {os = os} p d cfc sl sv′ rets′ eR eF eRets eSv eSl abv area fit efit ev sk rest) =
    ok-trampω p d cfc sl sv′ rets′ eR eF eRets eSv eSl abv
      (trans (oth cur _ (λ e → ≺-≢ lt (sym e))) area) fit efit
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur₀ (≺-trans lt abv) oth old fr af rest)
    where
      ne : ¬ cfc ≡ cur₀
      ne e = ≺-≢ (≺-trans lt abv) (sym e)
  ret-deep {cur = cur} cur₀ lt oth old (fes , fr) (aes , af) (ok-trampc {es = es} {os = os} p l d cfc sl sv′ rets′ eR eF eRets eSv eSl abv area ev sk rest) =
    ok-trampc p l d cfc sl sv′ rets′ eR eF eRets eSv eSl abv
      (trans (oth cur _ (λ e → ≺-≢ lt (sym e))) area)
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur₀ (≺-trans lt abv) oth old fr af rest)
    where
      ne : ¬ cfc ≡ cur₀
      ne e = ≺-≢ (≺-trans lt abv) (sym e)
  ret-deep {cur = cur} cur₀ lt oth old fr′ af′ (ok-callc {x = x} {cv} p cfc sl sv′ rets′ ci eR eF eRets eSv eSl abv ap s₂ pc rest) =
    ok-callc p cfc sl sv′ rets′ ci eR eF eRets eSv eSl abv
      (trans (oth cur _ (λ e → ≺-≢ lt (sym e))) ap) (trans (oth cfc _ ne) s₂)
      (vw-stand {v = cv} (λ i le → cnt-snd x cv i (proj₁ (proj₁ fr′ i le))) (λ i m → cnt-snd x cv i (proj₁ (proj₁ af′ i m))) old pc)
      (ret-deep cur₀ (≺-trans lt abv) oth old (proj₂ fr′) (proj₂ af′) rest)
    where
      ne : ¬ cfc ≡ cur₀
      ne e = ≺-≢ (≺-trans lt abv) (sym e)
  ret-deep {cur = cur} cur₀ lt oth old (fes , fr) (aes , af) (ok-callω p cfc sl sv′ rets′ eR eF eRets eSv eSl abv ap rest) =
    ok-callω p cfc sl sv′ rets′ eR eF eRets eSv eSl abv
      (trans (oth cur _ (λ e → ≺-≢ lt (sym e))) (trans ap (sym (oth cfc 0 ne))))
      (ret-deep cur₀ (≺-trans lt abv) oth old fr af rest)
    where
      ne : ¬ cfc ≡ cur₀
      ne e = ≺-≢ (≺-trans lt abv) (sym e)

  -- ★ the whole return stack, over a run that changed the current frame
  -- below its budget only
  ret-top : ∀ {T U′ R fin} {r : Ret U′ T} {cur rets sv fs fs′ fl}
          → (∀ f x → ¬ f ≡ cur → LocState.stackMem (floc fs′) f x ≡ LocState.stackMem (floc fs) f x)
          → (∀ x → budget (rootφ R) ≤ x → LocState.stackMem (floc fs′) cur x ≡ LocState.stackMem (floc fs) cur x)
          → Old (AllocState.next-heap-ref (falloc fs)) fl fs fs′ → FreshR r (AllocState.next-heap-ref (falloc fs)) → AwayR r fl
          → RetOK R fin r cur rets sv fs → RetOK R fin r cur rets sv fs′
  ret-top oth top old fr af (ok-top e₁ e₂) = ok-top e₁ e₂
  ret-top oth top old fr af (ok-loop K lk rest) = ok-loop K lk (ret-top oth top old fr af rest)
  ret-top {cur = cur} oth top old (fes , fr) (aes , af) (ok-call {es = es} {os = os} p st cfc sl sv′ rets′ refl eF eC eRets eSv eSl abv area ev sk rest) =
    ok-call p st cfc sl sv′ rets′ refl eF eC eRets eSv eSl abv
      (trans (top _ Data.Nat.Properties.≤-refl) area)
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur abv oth old fr af rest)
    where
      import Data.Nat.Properties
      ne : ¬ cfc ≡ cur
      ne e = ≺-≢ abv (sym e)
  ret-top {cur = cur} oth top old (fes , fr) (aes , af) (ok-tramp {es = es} {os = os} p o d cfc sl sv′ rets′ refl eF eRets eSv eSl abv area fit ev sk rest) =
    ok-tramp p o d cfc sl sv′ rets′ refl eF eRets eSv eSl abv
      (trans (top _ (Data.Nat.Properties.n≤1+n _)) area) fit
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur abv oth old fr af rest)
    where
      import Data.Nat.Properties
      ne : ¬ cfc ≡ cur
      ne e = ≺-≢ abv (sym e)
  ret-top {cur = cur} oth top old (fes , fr) (aes , af) (ok-trampf {es = es} {os = os} p l d cfc sl sv′ rets′ refl eF eRets eSv eSl abv ev sk rest) =
    ok-trampf p l d cfc sl sv′ rets′ refl eF eRets eSv eSl abv
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur abv oth old fr af rest)
    where
      ne : ¬ cfc ≡ cur
      ne e = ≺-≢ abv (sym e)
  ret-top {cur = cur} oth top old (fes , fr) (aes , af) (ok-trampω {es = es} {os = os} p d cfc sl sv′ rets′ refl eF eRets eSv eSl abv area fit efit ev sk rest) =
    ok-trampω p d cfc sl sv′ rets′ refl eF eRets eSv eSl abv
      (trans (top 0 Data.Nat.z≤n) area) fit efit
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur abv oth old fr af rest)
    where
      ne : ¬ cfc ≡ cur
      ne e = ≺-≢ abv (sym e)
  ret-top {cur = cur} oth top old (fes , fr) (aes , af) (ok-trampc {X = X} {es = es} {os = os} p l d cfc sl sv′ rets′ refl eF eRets eSv eSl abv area ev sk rest) =
    ok-trampc p l d cfc sl sv′ rets′ refl eF eRets eSv eSl abv
      (trans (top (wsz X) Data.Nat.Properties.≤-refl) area)
      (env-stand (λ i le → proj₁ (fes i le)) (λ i m → proj₁ (aes i m)) old (envW-frame es (λ x _ → oth cfc x ne) ev))
      (stk-stand (λ i le → proj₂ (fes i le)) (λ i m → proj₂ (aes i m)) old (stk-all os (λ x → oth cfc x ne) sk))
      (ret-deep cur abv oth old fr af rest)
    where
      import Data.Nat.Properties
      ne : ¬ cfc ≡ cur
      ne e = ≺-≢ abv (sym e)
  ret-top {cur = cur} oth top old fr′ af′ (ok-callc {x = x} {cv} p cfc sl sv′ rets′ ci refl eF eRets eSv eSl abv ap s₂ pc rest) =
    ok-callc p cfc sl sv′ rets′ ci refl eF eRets eSv eSl abv
      (trans (top _ Data.Nat.Properties.≤-refl) ap) (trans (oth cfc _ ne) s₂)
      (vw-stand {v = cv} (λ i le → cnt-snd x cv i (proj₁ (proj₁ fr′ i le))) (λ i m → cnt-snd x cv i (proj₁ (proj₁ af′ i m))) old pc)
      (ret-deep cur abv oth old (proj₂ fr′) (proj₂ af′) rest)
    where
      import Data.Nat.Properties
      ne : ¬ cfc ≡ cur
      ne e = ≺-≢ abv (sym e)
  ret-top {cur = cur} oth top old (fes , fr) (aes , af) (ok-callω p cfc sl sv′ rets′ refl eF eRets eSv eSl abv ap rest) =
    ok-callω p cfc sl sv′ rets′ refl eF eRets eSv eSl abv
      (trans (top _ Data.Nat.Properties.≤-refl) (trans ap (sym (oth cfc 0 ne))))
      (ret-deep cur abv oth old fr af rest)
    where
      import Data.Nat.Properties
      ne : ¬ cfc ≡ cur
      ne e = ≺-≢ abv (sym e)

  ----------------------------------------------------------------------
  -- 5. ★ A LOCAL STEP, at a path of any root: the relation moves along.
  ----------------------------------------------------------------------

  open import Once.LinCore.Image.Run fmt ans bw using (StepI)
  open import Once.LinCore.LocalStep fmt ans bw using (module Steps)
  open import Once.LinCore.StepKinds fmt ans bw using (Local; LocalC; StraightC; straight-local; CoveredC; covered-elim)
  open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH; inv-stepI; OwnR)
  open InvI using (i-h; i-ws)
  open import Once.LinCore.Image.Holds fmt ans bw using (Owned)
  open import Once.LinCore.LabelsI fmt ans bw using (module Img)
  open import Once.LinCore.LowAt fmt ans bw using (Inside)
  open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
  open FlatStepsAPI {FS} using (FlatSteps)
  open import Once.LinCore.Moves {FS} using (Keep; module Keep)
  open Keep using (k-frame; k-saved; k-ret; k-other; k-log; k-inb)
  open Cells {FS} U wordOf using (fresh-cfg; fresh-ret; seen-owned; away-of)
  open Img {FS} ds f ldConst ld-nl using (image-label)

  -- the frame context, by equations
  ctx-to : ∀ {T U′ R fin} {r : Ret U′ T} {c c′ rs rs′ sv sv′ X} → c ≡ c′ → rs ≡ rs′ → sv ≡ sv′
         → RetOK R fin r c rs sv X → RetOK R fin r c′ rs′ sv′ X
  ctx-to refl refl refl ok = ok

  -- the frame context, kept
  ctx-keep : ∀ {T U′ R fin} {r : Ret U′ T} {fl fs fs′ X} → Keep fl fs fs′
           → RetOK R fin r (AllocState.current-frame (falloc fs)) (fret fs) (AllocState.saved-frames (falloc fs)) X
           → RetOK R fin r (AllocState.current-frame (falloc fs′)) (fret fs′) (AllocState.saved-frames (falloc fs′)) X
  ctx-keep {R = R} {fin} {r} {X = X} K ok = ctx-to (sym (k-frame K)) (sym (k-ret K)) (sym (k-saved K)) ok

  -- the current frame's slots from a bound up, by the frame's name
  top-at : ∀ {fl fs fs′ B} → Keep fl fs fs′ → (∀ x → B ≤ x → slot fs′ x ≡ slot fs x)
         → ∀ x → B ≤ x → LocState.stackMem (floc fs′) (AllocState.current-frame (falloc fs)) x
                         ≡ LocState.stackMem (floc fs) (AllocState.current-frame (falloc fs)) x
  top-at {fs′ = fs′} K tp x le = trans (cong (λ g → LocState.stackMem (floc fs′) g x) (sym (k-frame K))) (tp x le)

  -- ★ D506: a block written in place is a cell the configuration holds, so (one
  -- owner per cell) no saved frame's
  held-apart : ∀ {T sh U′} {m : Cfg sh} {r : Ret U′ T} {n h} → InvI m r n h
             → ∀ {wl} → (∀ {q} → q ∈ wl → Σ Id λ i → serial i ≡ q × 1 ≤ Owned m i)
             → ∀ j → 1 ≤ OwnR r j → ¬ (serial j ∈ wl)
  held-apart {m = m} {r} inv hd j qj w = two≰1 (Data.Nat.Properties.≤-trans two (InvH.i-le1 (i-h inv) i))
    where
      i = proj₁ (hd w)
      oi = proj₂ (proj₂ (hd w))
      hi = subst (1 ≤_) (sym (InvH.i-exact (i-h inv) i)) (Data.Nat.Properties.≤-trans oi (Data.Nat.Properties.m≤m+n (Owned m i) (OwnR r i)))
      hj = subst (1 ≤_) (sym (InvH.i-exact (i-h inv) j)) (Data.Nat.Properties.≤-trans qj (Data.Nat.Properties.m≤n+m (OwnR r j) (Owned m j)))
      ij = InvH.i-ser (i-h inv) i j hi hj (proj₁ (proj₂ (hd w)))
      two = subst (2 ≤_) (sym (InvH.i-exact (i-h inv) i))
              (Data.Nat.Properties.+-mono-≤ oi (subst (λ z → 1 ≤ OwnR r z) (sym ij) qj))
      two≰1 : 2 ≤ 1 → ⊥
      two≰1 (s≤s ())

  module AtRoot (ld : ∀ {b} (v : Lit b) (fs : FlatState)
                     → FlatMachine.flat-exec-instr {FS} (ldConst v) image fs
                       ≡ record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Output (wordOf (lit v)) } ; fpc = suc (FlatMachine.FlatState.fpc fs) })
                (R : RootId) {sh₀ U₀} (root : Codeᴵ sh₀ U₀) (j : ℕ)
                (L₀ : At.Low U ncty ldConst (frameOf root) j root)
                (Rin : Inside image (At.code U ncty ldConst (frameOf root) j L₀))
                (eφ : budget (rootφ R) ≡ budget (frameOf root)) where
    module L  = Loc {FS} U ncty ldConst wordOf image root j L₀ Rin using (Here; lowAt)
    module LS = Steps {FS} U ncty ldConst wordOf image root j L₀ Rin using (local-step; Out; succ; succ′; module Succ; LocPre)
    module RA = At U ncty ldConst (frameOf root) j using (module Low)


    -- ★ the local step, with the whole relation
    glocal : ∀ {T sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′ h fs}
             (st : StepI c r m n t c′ r′ m′ n′) (l : Local st) (s : Sub root c)
           → InvI m r n h → L.Here s m fs → AllocState.next-heap-ref (falloc fs) ≡ n
           → RetOK R (RA.Low.lfin (L.lowAt s)) r (AllocState.current-frame (falloc fs)) (fret fs) (AllocState.saved-frames (falloc fs)) fs
           → InBlk fs → LiveG r m fs → FreshAl (falloc fs)
           → Σ ℕ λ N → Σ FlatState λ fs′ → FlatSteps image N fs fs′ × L.Here (LS.succ st l s) m′ fs′
               × AllocState.next-heap-ref (falloc fs′) ≡ n′
               × RetOK R (RA.Low.lfin (L.lowAt (LS.succ st l s))) r′ (AllocState.current-frame (falloc fs′)) (fret fs′)
                       (AllocState.saved-frames (falloc fs′)) fs′
               × InBlk fs′ × LocState.ev-log (floc fs′) ≡ LocState.ev-log (floc fs)
               × LiveG r′ m′ fs′ × FreshAl (falloc fs′)
    glocal {r = r} {m = m} {t = t} {r′ = r′} {m′ = m′} {h = h} {fs = fs} st l s inv H nx ok I lv F = fin (LS.local-step ld image-label st l s H nx pre)
      where
        fr : ∀ i → AllocState.next-heap-ref (falloc fs) ≤ serial i → _
        fr i le = fresh-cfg inv i (subst (_≤ serial i) nx le)
        frR : FreshR r (AllocState.next-heap-ref (falloc fs))
        frR = subst (FreshR r) (sym nx) (fresh-ret inv)
        pre : LS.LocPre m r _ fs
        pre = record { lp-fresh = fr ; lp-heap = h ; lp-inv = inv
                     ; lp-live = λ i p → lv i (seen-owned (Cfg.envs m) (Cfg.opds m) r (InvH.i-sees (i-h inv)) i p)
                     ; lp-ws = proj₁ (i-ws inv) ; lp-fal = F }
        fin : LS.Out (LS.succ st l s) fs _ _ _ → _
        fin (N , fs′ , run , H′ , fx , nx′ , (wl , hd , old) , tp) =
          N , fs′ , run , H′ , nx′ ,
          ctx-keep K (LS.Succ.carry (LS.succ′ st l s) (λ fin r₀ → RetOK R fin r₀ _ _ _ fs′)
            (ret-top (k-other K) (λ x le → top-at K tp x (subst (_≤ x) eφ le)) old frR afw ok)) ,
          k-inb K I , k-log K , live-after st inv nx lv (al-of fx) , fresh-after F (al-of fx)
          where
            K = keepT fx
            inv′ = proj₂ (inv-stepI st inv)
            -- the saved frames' cells are held after (a local step keeps them), so none is a block it freed
            nf : ∀ j → 1 ≤ OwnR r j → ¬ (serial j ∈ freesOf t)
            nf j q = away-local {FS} {t = t} {h = h} {j = j} (proj₁ (inv-stepI st inv)) (InvH.i-ser (i-h inv)) (kshape fx)
                              (subst (1 ≤_) (sym (InvH.i-exact (i-h inv′) j))
                                 (Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (local-ownR {FS} st l j)) q)
                                    (Data.Nat.Properties.m≤n+m (OwnR r′ j) (Owned m′ j))))
            -- ★ D506: the written blocks too (held by the next configuration)
            afw : AwayR r (wl ++ freesOf t)
            afw = away-of r {fl = wl ++ freesOf t} (InvH.i-seesR (i-h inv))
                    (λ j q m → [ held-apart inv′ hd j (subst (1 ≤_) (sym (local-ownR {FS} st l j)) q) , nf j q ]′ (∈-++⁻ wl m))

  -- ★ a step with no events, its run freeing nothing and allocating nothing: liveness kept
  live-quiet : ∀ {T sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′ h fs fs′}
             → StepI c r m n [] c′ r′ m′ n′ → InvI m r n h → AllocState.next-heap-ref (falloc fs) ≡ n
             → LiveG r m fs → FreshAl (falloc fs) → Keep [] fs fs′ → LiveG r′ m′ fs′ × FreshAl (falloc fs′)
  live-quiet st inv nx lv F K = live-after st inv nx lv (al-of fx) , fresh-after F (al-of fx)
    where fx = kt [] K (λ ()) (λ ()) (inj₁ refl) (λ _ ())

  -- ★ a step whose run moved frames but no block (a call, a return, a dispatch): liveness kept
  live-moved : ∀ {T sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′ h fs fs′}
             → StepI c r m n t c′ r′ m′ n′ → (∀ i → ¬ (alloc i ∈ t)) → InvI m r n h → AllocState.next-heap-ref (falloc fs) ≡ n
             → LiveG r m fs → FreshAl (falloc fs)
             → (∀ q → AllocState.freed (falloc fs′) q ≡ AllocState.freed (falloc fs) q)
             → (∀ q → q Data.Nat.< AllocState.next-heap-ref (falloc fs) → AllocState.block-size (falloc fs′) q ≡ AllocState.block-size (falloc fs) q)
             → AllocState.next-heap-ref (falloc fs′) ≡ AllocState.next-heap-ref (falloc fs)
             → LiveG r′ m′ fs′ × FreshAl (falloc fs′)
  live-moved {t = t} {fs = fs} {fs′} st na inv nx lv F fe se ne = live-after st inv nx lv a , fresh-after F a
    where a = al-quiet {t = t} {fs = fs} {fs′} fe se ne na

  -- the trace of a frame's opening or closing: a temporary, no cell
  no-alloc-tmp : ∀ {e i} → ¬ (alloc i ∈ tmp e ∷ [])
  no-alloc-tmp (here ())
  no-alloc-tmp (there ())

  -- the return stack over a run that kept what `Keep` says, the old heap and the frame's top
  ret-step : ∀ {T U′ R fin} {r : Ret U′ T} {fl fl′ fs fs′}
           → Keep fl fs fs′ → Old (AllocState.next-heap-ref (falloc fs)) fl′ fs fs′
           → (∀ x → budget (rootφ R) ≤ x → slot fs′ x ≡ slot fs x)
           → FreshR r (AllocState.next-heap-ref (falloc fs)) → AwayR r fl′
           → RetOK R fin r (AllocState.current-frame (falloc fs)) (fret fs) (AllocState.saved-frames (falloc fs)) fs
           → RetOK R fin r (AllocState.current-frame (falloc fs′)) (fret fs′) (AllocState.saved-frames (falloc fs′)) fs′
  ret-step K old tp fr af ok = ctx-keep K (ret-top (k-other K) (top-at K tp) old fr af ok)

