-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Return (was `EmitRet`, T4b) — plan 0.159 R4 (g) (D573): ★ THE RETURN.
--
-- A `ret xs` puts the results out (in registers when they fit, else through the caller's area:
-- `VCode.Emit.ResultsOut`), leaves the frame and goes on in the caller, whose code takes them in. Here the whole
-- step: the caller's run resumed (`caller-back`), and the frames above it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
import Data.Bool
import Data.Empty
import Data.Bool.ListAction
import Once.LinCore.VCode.Emit.Stop
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Once.Spec.Name
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ˡ; ++⁻ʳ)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
import Once.LinCore.VCode.Compile.Bounds
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past; slot-above)

module Once.LinCore.VCode.Emit.Return (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (module P)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (Holds; module BufStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Other)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open ExecFinal {FS} using (in-window; live-frames; exec-load-with-value; live-size)


----------------------------------------------------------------------
-- ★★★ (D573) `ret` IN THE JOINT: the callee's frame left, the caller's `Run` and the frames above it
----------------------------------------------------------------------

open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; VCode; ret)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; unionN; none; module Walk)
open import Once.LinCore.VCode.Emit.Names fmt using (module Sets; mem-minus)
open import Once.LinCore.VCode.Emit.ResultsOut fmt {FS} using (win-saved; module RetStep)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; kp-load; kp-store; keeps-of; mem-union; pushedB; anyB; anyPush; push-any)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At; At-++ˡ; At-++ʳ; At-∷; Straight; st-load; st-store; st-sigop)
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module VopStep)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (Kept; kept-trans; kept-up; above-write; module Bounded)
import Once.LinCore.VCode.Machine.Leave
open import Once.LinCore.VCode.Emit.Frames {FS} using (KeepsCur; runS-other; runS-slot; runS-fret; Free; FreeB; free-run; freeB-run; NoPtrStore; fl-freeB)
open import Once.LinCore.VCode.Emit.RegPass fmt {FS} using (regs-hold; module RegStep; module RegForms)
open import Once.LinCore.VCode.Emit.ParamsIn fmt {FS} using (module ToBufFrames)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (fetch; flat-exec-instr; do-ret; ret-pass; leave-frame; by-call; by-push; ret-land; flat-fault)
open import Once.CCC.Machine.SavedFrames {FS} using (savedOf; callOver; leave-called; called)

-- ★ a caller's code after the call: its results in, from its buffer — the forms keep the frames above and its slot `B`
module FromBufFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (fromBuf)

  private
    ne-B : ∀ c → ¬ slot k B c ≡ B
    ne-B c e = slot-past k B c (Data.Nat.Properties.n<1+n B) (sym e)

  fromBuf-free : ∀ j ns → All Free (fromBuf j ns)
  fromBuf-free j []       = []
  fromBuf-free j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (fromBuf-free (suc j) ns)
    where
      go : ∀ b → All Free (if b then instr-load (s-word (p-slot j)) (Gp (col n)) ∷ []
                          else instr-load (s-word (p-slot j)) Output ∷ instr-store Output (p-slot (slot k B (col n))) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → tt) ∷ []

  -- (plan 0.159 arm 2) stores at slots only
  fromBuf-nps : ∀ j ns → All NoPtrStore (fromBuf j ns)
  fromBuf-nps j []       = []
  fromBuf-nps j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (fromBuf-nps (suc j) ns)
    where
      go : ∀ b → All NoPtrStore (if b then instr-load (s-word (p-slot j)) (Gp (col n)) ∷ []
                          else instr-load (s-word (p-slot j)) Output ∷ instr-store Output (p-slot (slot k B (col n))) ∷ [])
      go true  = tt ∷ []
      go false = tt ∷ tt ∷ []

  fromBuf-freeB : ∀ j ns → All (FreeB B) (fromBuf j ns)
  fromBuf-freeB j []       = []
  fromBuf-freeB j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (fromBuf-freeB (suc j) ns)
    where
      go : ∀ b → All (FreeB B) (if b then instr-load (s-word (p-slot j)) (Gp (col n)) ∷ []
                               else instr-load (s-word (p-slot j)) Output ∷ instr-store Output (p-slot (slot k B (col n))) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → ne-B (col n)) ∷ []

-- Keeps, as the frames' module asks it
keeps-cur : ∀ {t} → All Keeps t → All KeepsCur t
keeps-cur []       = []
keeps-cur (K ∷ Ks) = Keeps.k-cur K ∷ keeps-cur Ks

module JointRet (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ)
                -- the returning function's bound (plan 0.159 C12.4)
                (h₀ : ℕ)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                (bufit : ∀ {i} → Bounded.Fl H k h₀ FR i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; sets; faultM)
  open Once.LinCore.VCode.Emit.Stop.Stopped fmt {FS} ldConst using (Stop)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; retS; Susp; module Susp; leaveM)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR (Bounded.Fl H k h₀ FR) gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; flat-++; step-eq; vm-runs; slots-ᵇ; slots-keep; slots-al; SlotsOK; module SlotsOK; own-call; own-np)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open RetStep ldConst k ro B owner fb col us using (RetW; module RetW; retOut-core; retOut-all; restore-core; restore-keeps)
  open OpStep ldConst k ro B owner fb col us using (LSQ; gets-rd; gets-len)
  open VopStep ldConst k ro B owner fb col us using (gets-ns)
  open BufStep ldConst k ro B owner fb col us using (Rd; rd-same)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN)
  open InFun owner B fb col us using (retOut; namesToRegs)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; SavedAt; module SavedAt; Chain; Frames; keepsA; Top; module Top; chain-inv; PushedTop; chain-keep; rdIn; rdIn-keep; module SlotsSaved; PushedIn; pushed-up; pushed-in-any)
  open FrameSemantics FS using (_≺_; ≺-irrefl; ≺-trans)
  open FlatStepsAPI {FS} using ([]; _∷_)
  open FlatState using (fret)

  LS : LSQ Straight
  LS = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LK : LSQ Keeps
  LK = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  -- the caller's side, under its own parameters
  module CJ (P : FunP) = Joint ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P)
  private
    module CO (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CN (P : FunP) = Names k (FunP.B P)
    module CF (P : FunP) = FromBufFrames ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CS (P : FunP) = Sets {FlatState} {StoredValue FS} (CN.rdC P) (FunP.col P)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  private
    module CW (P : FunP) = Walk none (FunP.LI P) (FunP.Pm P)

  private
    bt : ∀ m n → (m <ᵇ n) ≡ true → m < n
    bt m n e = Data.Nat.Properties.<ᵇ⇒< m n (subst Data.Bool.T (sym e) tt)

  -- the state the VCode machine returns to
  back : Susp → List (StoredValue FS) → Mem → List Susp → VState
  back sp ws m st = vstate (Susp.sframe sp) (Susp.sblocks sp) (Susp.scode sp) (sets (Susp.senv sp) (Susp.sres sp) ws)
                           (mem (Mem.loc m) (leave-frame (Mem.alloc m))) st

  ----------------------------------------------------------------------
  -- ★ (D778) the results in registers: the callee's `namesToRegs`, `c-ret`, the caller's `regsToNames`
  ----------------------------------------------------------------------

  private
    module TB = ToBufFrames ldConst k ro B owner fb col us

  -- ★ the VCode step of a return
  ret-veq : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) → gets e xs ≡ just ws → frm ≡ FR
          → by-call (AllocState.marks (falloc fs)) ≡ true
          → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
  ret-veq xs frm bl e m sp st fs {ws} Rn g fq mk =
    trans (step-eq {vstate frm bl (ret xs) e m (sp ∷ st)} {retS (vstate frm bl (ret xs) e m (sp ∷ st)) (sp ∷ st) (gets e xs)} refl (vm-runs Rn))
      (trans (cong (retS (vstate frm bl (ret xs) e m (sp ∷ st)) (sp ∷ st)) g)
        (cong (λ m′ → vstate (Susp.sframe sp) (Susp.sblocks sp) (Susp.scode sp) (sets (Susp.senv sp) (Susp.sres sp) ws) m′ st)
          (leaveM-ok frm m (trans (cong (λ a → by-call (AllocState.marks a)) (MemRel.al-eq (Run.rel Rn))) mk)
                     (sym (trans fq (sym (trans (cong AllocState.frame-slots (MemRel.al-eq (Run.rel Rn))) (own-call (Run.slots Rn) mk))))))))

  -- the frame left on both sides: the memory as it was
  leave-rel : ∀ {B₁ m fs rpc rs} → MemRel B m fs
            → MemRel B₁ (mem (Mem.loc m) (leave-frame (Mem.alloc m))) (record fs { falloc = leave-frame (falloc fs) ; fpc = rpc ; fret = rs })
  leave-rel R = record { al-eq = cong leave-frame (MemRel.al-eq R) ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                       ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = MemRel.pub R }

  -- the caller's definedness after the results bound
  dfn-go : ∀ (P : FunP) (e′ : Env) rs ws n → length rs ≤ length ws → Σ (StoredValue FS) (λ w → e′ n ≡ just w)
         → ∀ x → memN n rs ≡ x → Σ (StoredValue FS) λ w → sets e′ rs ws n ≡ just w
  dfn-go P e′ rs ws n lpw d true  p = CO.sets-def P e′ rs ws n lpw p
  dfn-go P e′ rs ws n lpw d false p = proj₁ d , trans (CO.sets-other P e′ rs ws n p) (proj₂ d)

  dfn-by : ∀ (P : FunP) (e′ : Env) rs ws D n → length rs ≤ length ws → (∀ n → memN n D ≡ true → Σ (StoredValue FS) λ w → e′ n ≡ just w)
         → (memN n rs ≡ true) ⊎ (memN n D ≡ true) → Σ (StoredValue FS) λ w → sets e′ rs ws n ≡ just w
  dfn-by P e′ rs ws D n lpw dD (inj₁ p) = CO.sets-def P e′ rs ws n lpw p
  dfn-by P e′ rs ws D n lpw dD (inj₂ q) = dfn-go P e′ rs ws n lpw (dD n q) (memN n rs) refl

  -- (the top call) the caller's pushed frames: the callee's, their slot 0 as it was
  PKept : FlatState → FlatState → Set
  PKept fs fs′ = ∀ g → PushedIn (cur (falloc fs′)) (proj₁ (savedOf (falloc fs′))) (proj₂ (savedOf (falloc fs′))) g
                 → PushedIn (cur (falloc fs)) (proj₁ (savedOf (falloc fs))) (proj₂ (savedOf (falloc fs))) g
                   × LocState.stackMem (floc fs′) g 0 ≡ LocState.stackMem (floc fs) g 0

  -- a bare function's straight code, storing through no pointer: slot 0 of its frame kept
  slot0-kept : ∀ (P : FunP) t fs → FunP.FR P ≡ 0 → All (FunP.Bl P) t → All NoPtrStore t → All KeepsCur t
             → LocState.stackMem (floc (runS t fs)) (cur (falloc fs)) 0 ≡ LocState.stackMem (floc fs) (cur (falloc fs)) 0
  slot0-kept P t fs fr0 bl np K = runS-slot 0 t fs K (freeB-run 0 t (zipB t np bl) fs)
    where
      zipB : ∀ u → All NoPtrStore u → All (FunP.Bl P) u → All (FreeB 0) u
      zipB []      []       []       = []
      zipB (i ∷ u) (n ∷ ns) (b ∷ bs) = fl-freeB 0 i (proj₂ b fr0) n ∷ zipB u ns bs

  -- ★ the caller resumed after its results' code `t₄`: its run, and the frames from it
  caller-back : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs)
                {a : Bool} (T : Top (cur (falloc fs)) B a h₀ sp st (savedOf (falloc fs)) (fret fs) fs)
              → gets e xs ≡ just ws → length (Susp.sres sp) ≡ length ws
              → ∀ (t₄ : AbstractTrace) fs₃ fs₄ → fpc fs₃ ≡ Top.rpc T
              → At image (Top.rpc T) (t₄ ++ proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp)))
              → CJ.FallAt (Top.P T) (Top.rpc T) (SavedAt.nx (Top.saved T))
                          (t₄ ++ proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp)))
              → All (FunP.Bl (Top.P T)) (t₄ ++ proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp)))
              → Kept k h₀ (LocState.regs (floc fs)) (LocState.regs (floc fs₃)) → fs₄ ≡ runS t₄ fs₃
              → (F₄ : CJ.Flat (Top.P T) fs₃ fs₄ (length t₄))
              → MemRel (FunP.B (Top.P T)) (mem (Mem.loc m) (leave-frame (Mem.alloc m))) fs₄ → LocState.halted (floc fs₄) ≡ false
              → cur (falloc fs₄) ≡ Top.f T → savedOf (falloc fs₄) ≡ Top.sv′ T
              → CJ.SlotsOK (Top.P T) fs₄ → fret fs₄ ≡ Top.rets′ T
              → (∀ n → memN n (proj₁ (CW.walk (Top.P T) (Susp.scode sp))) ≡ true → ∀ w → CS.setsE (Top.P T) (Susp.senv sp) (Susp.sres sp) ws n ≡ just w
                 → CN.rdC (Top.P T) fs₄ (FunP.col (Top.P T) n) ≡ just w)
              → LocState.stackMem (floc fs₄) (Top.f T) (FunP.B (Top.P T)) ≡ LocState.stackMem (floc fs) (Top.f T) (FunP.B (Top.P T))
              → (∀ g′ j → Top.f T ≺ g′ → LocState.stackMem (floc fs₄) g′ j ≡ LocState.stackMem (floc fs) g′ j)
              → (anyPush (proj₁ (Top.sv′ T)) (proj₂ (Top.sv′ T)) ≡ true → LocState.stackMem (floc fs₄) (Top.f T) 0 ≡ LocState.stackMem (floc fs) (Top.f T) 0)
              → CJ.Run (Top.P T) (back sp ws m st) fs₄ × Frames (FunP.B (Top.P T)) (keepsA (Top.P T)) (FunP.h (Top.P T)) st fs₄
                × PKept fs fs₄
  caller-back xs frm bl e m sp st fs {ws} Rn T g lr t₄ fs₃ fs₄ pc₃ at₃ fall₃ bl₃ ab₃ q₄ F₄ R₄ h₄ cur₄ sv₄ slt₄ rt₄ NE eb ea e0 =
    record
      { rel    = R₄
      ; runs   = h₄
      ; slots  = slt₄
      ; names  = λ n mn w en → NE n mn w (trans (sym (cong (λ z → z n) (CO.sets-eq (Top.P T) (Susp.senv sp) (Susp.sres sp) ws))) en)
      ; apartC = SavedAt.apartC (Top.saved T)
      ; D      = unionN (Susp.sres sp) (SavedAt.D (Top.saved T))
      ; defd   = SavedAt.defd (Top.saved T)
      ; dfn    = λ n mn → dfn-by (Top.P T) (Susp.senv sp) (Susp.sres sp) ws (SavedAt.D (Top.saved T)) n (Data.Nat.Properties.≤-reflexive lr)
                                 (SavedAt.dfn (Top.saved T)) (mem-union n (Susp.sres sp) (SavedAt.D (Top.saved T)) mn)
      ; ns     = CO.sets-ns (Top.P T) (Susp.senv sp) (Susp.sres sp) ws (SavedAt.ns (Top.saved T)) (gets-ns e xs g (Run.ns Rn))
      ; hns    = Run.hns Rn
      ; nx     = SavedAt.nx (Top.saved T)
      ; lab    = SavedAt.lab (Top.saved T)
      ; at     = subst (λ p → At image p (proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp))))
                       (sym (trans (CJ.Flat.e-pc {Top.P T} F₄ h₄) (cong (_+ length t₄) pc₃)))
                       (At-++ʳ image (Top.rpc T) t₄ _ at₃)
      ; bel    = ++⁻ʳ t₄ bl₃
      ; fall   = subst (λ p → CJ.FallAt (Top.P T) p (SavedAt.nx (Top.saved T))
                                (proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp))))
                       (sym (trans (CJ.Flat.e-pc {Top.P T} F₄ h₄) (cong (_+ length t₄) pc₃)))
                       (CJ.fall-++ (Top.P T) (Top.rpc T) (SavedAt.nx (Top.saved T)) t₄ _ fall₃) }
    , subst (λ q → Chain q (FunP.B (Top.P T)) (keepsA (Top.P T)) (FunP.h (Top.P T)) st (savedOf (falloc fs₄)) (fret fs₄) fs₄) (sym cur₄)
        (subst (λ sv → Chain (Top.f T) (FunP.B (Top.P T)) (keepsA (Top.P T)) (FunP.h (Top.P T)) st sv (fret fs₄) fs₄) (sym sv₄)
          (subst (λ rr → Chain (Top.f T) (FunP.B (Top.P T)) (keepsA (Top.P T)) (FunP.h (Top.P T)) st (Top.sv′ T) rr fs₄) (sym rt₄)
            (chain-keep ab₄ eb ea (Top.rest T))))
    , pk
    where
      pk : PKept fs fs₄
      pk g′ p = subst (λ v → PushedIn (cur (falloc fs)) (proj₁ v) (proj₂ v) g′) (sym (Top.sv-eq T)) p₀ , go (pushed-up (Top.rest T) p₀)
        where
          p₀ : PushedIn (Top.f T) (proj₁ (Top.sv′ T)) (proj₂ (Top.sv′ T)) g′
          p₀ = subst (λ q → PushedIn q (proj₁ (Top.sv′ T)) (proj₂ (Top.sv′ T)) g′) cur₄
                 (subst (λ v → PushedIn (cur (falloc fs₄)) (proj₁ v) (proj₂ v) g′) sv₄ p)
          go : g′ ≡ Top.f T ⊎ Top.f T ≺ g′ → LocState.stackMem (floc fs₄) g′ 0 ≡ LocState.stackMem (floc fs) g′ 0
          go (inj₁ refl) = e0 (pushed-in-any (Top.f T) (proj₁ (Top.sv′ T)) (proj₂ (Top.sv′ T)) g′ p₀)
          go (inj₂ lt′)  = ea g′ 0 lt′
      -- ★ the callee wrote below its bound, the caller's code after the call below its own, the larger
      ab₄ : Kept k (FunP.h (Top.P T)) (LocState.regs (floc fs)) (LocState.regs (floc fs₄))
      ab₄ = kept-trans (LocState.regs (floc fs)) (LocState.regs (floc fs₃)) (LocState.regs (floc fs₄))
              (kept-up (LocState.regs (floc fs)) (LocState.regs (floc fs₃)) (Top.hle T) ab₃)
              (subst (λ z → Kept k (FunP.h (Top.P T)) (LocState.regs (floc fs₃)) (LocState.regs (floc z))) (sym q₄)
                (Bounded.kept-run H k t₄ fs₃ (++⁻ˡ t₄ bl₃)))

  -- ★ the caller's names live after the call, at the return: above the callee's bound or in slots the results
  -- are not in
  names-back : ∀ {a sp st fs} (T : Top (cur (falloc fs)) B a h₀ sp st (savedOf (falloc fs)) (fret fs) fs) fs₃
             → cur (falloc fs₃) ≡ Top.f T → Kept k h₀ (LocState.regs (floc fs)) (LocState.regs (floc fs₃))
             → (∀ c → LocState.stackMem (floc fs₃) (Top.f T) (slot k (FunP.B (Top.P T)) c) ≡ LocState.stackMem (floc fs) (Top.f T) (slot k (FunP.B (Top.P T)) c))
             → ∀ n → memN n (minusN (proj₁ (CW.walk (Top.P T) (Susp.scode sp))) (Susp.sres sp)) ≡ true → ∀ w → Susp.senv sp n ≡ just w
             → CN.rdC (Top.P T) fs₃ (FunP.col (Top.P T) n) ≡ just w
  names-back {fs = fs} T fs₃ cq ab e n mn w en =
    trans (cong (λ q → rdIn (FunP.B (Top.P T)) q (FunP.col (Top.P T) n) fs₃) cq)
      (trans (rdIn-keep {h₀} (FunP.B (Top.P T)) (Top.f T) (FunP.col (Top.P T) n) {fs} {fs₃} (SavedAt.cross (Top.saved T) n mn) ab (e _))
             (SavedAt.names (Top.saved T) n mn w en))

  -- the caller's code after the call, of its results' count
  callBack-eq : ∀ (P : FunP) rs b → inRegsN (length rs) ≡ b
              → CE.callBack P rs ≡ (if b then CE.regsToNames P 0 rs else CE.fromBuf P 0 rs)
  callBack-eq P rs b q = cong (λ c → if c then CE.regsToNames P 0 rs else CE.fromBuf P 0 rs) q

  ≤ᵇ-≤ : ∀ a b → (a Data.Nat.≤ᵇ b) ≡ true → a ≤ b
  ≤ᵇ-≤ a b q = Data.Nat.Properties.≤ᵇ⇒≤ a b (subst Data.Bool.T (sym q) tt)

  -- ★★ a return in registers
  joint-ret-reg : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) {a : Bool} (Fr : Frames B a h₀ (sp ∷ st) fs) (np : PushedTop (savedOf (falloc fs)) → Data.Empty.⊥)
            → gets e xs ≡ just ws → frm ≡ FR → fb ≡ FR
            → length (Susp.sres sp) ≡ length ws → length ws ≤ FunP.B (Top.P (chain-inv Fr np))
            → length xs ≤ B → 0 < FunP.B (Top.P (chain-inv Fr np)) → inRegsN (length xs) ≡ true
            → At image (fpc fs) (namesToRegs 0 xs ++ instr-ctrl (c-ret fb) ∷ [])
            → All (Bounded.Fl H k h₀ FR) (namesToRegs 0 xs ++ instr-ctrl (c-ret fb) ∷ [])
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
                × CJ.Run (Top.P (chain-inv Fr np)) (back sp ws m st) fs′ × Frames (FunP.B (Top.P (chain-inv Fr np))) (keepsA (Top.P (chain-inv Fr np))) (FunP.h (Top.P (chain-inv Fr np))) st fs′
                × PKept fs fs′ × 1 ≤ chain-ctrls ch
  joint-ret-reg xs frm bl e m sp st fs {ws} Rn Fr np g fq fbq lr lB lxB bpP rq at₀ bl₀ =
    Flat.e-M F₂ + (1 + CJ.Flat.e-M {P} F₄) , fs₄ , chain , ret-veq xs frm bl e m sp st fs Rn g fq (called (falloc fs) f sl sv′ (Top.sv-eq T)) , proj₁ CB , proj₁ (proj₂ CB) , proj₂ (proj₂ CB) , ctl
    where
      T = chain-inv Fr np
      open Top T using (P; f; sl; sv′; rpc; rets′)
      S = Top.saved T
      rs = Susp.sres sp
      c = Susp.scode sp
      e′ = Susp.senv sp
      BP = FunP.B P
      al = falloc fs
      cr = instr-ctrl (c-ret fb)
      t₂ = namesToRegs 0 xs
      lw : length xs ≡ length ws
      lw = gets-len e xs g
      -- (D812) the results through the buffer: the pass's code reaches the frame
      bf : Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless t₂ ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots al) ≡ true
      bf fr j′ lt = slots-ᵇ (Run.slots Rn) j′
                      (Once.LinCore.VCode.Compile.Bounds.framed-in bufit t₂ (Data.List.Relation.Unary.All.Properties.++⁻ˡ t₂ bl₀) fr j′ lt)
      TR = RegStep.toRegs-core ldConst k ro B owner fb col us 0 xs ws m fs (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn)) bf lxB (≤ᵇ-≤ (length xs) k rq) (FunP.kgp P)
                          (gets-rd e xs {ws} {fs} {xs} g (λ n mn → mn) (Run.names Rn))
      fs₂ = runS t₂ fs
      F₂ : Flat fs fs₂ (length t₂)
      F₂ = straight-flat t₂ fs (λ _ → At-++ˡ image (fpc fs) t₂ (cr ∷ []) at₀) (RegForms.toRegs-all ldConst k ro B owner fb col us LS 0 xs) (RegForms.toRegs-all ldConst k ro B owner fb col us LK 0 xs)
      h₂ = RegStep.ToRegs.runs TR
      al₂ : falloc fs₂ ≡ al
      al₂ = RegStep.ToRegs.alloc TR
      ne′ : ¬ cur al ≡ f
      ne′ q = ≺-irrefl (subst (cur al ≺_) (sym q) (Top.lt T))
      oth₂ : Other (cur al) (floc fs) (floc fs₂)
      oth₂ = runS-other t₂ fs (keeps-cur (RegForms.toRegs-all ldConst k ro B owner fb col us LK 0 xs)) (free-run t₂ (RegStep.toRegs-free ldConst k ro B owner fb col us (TB.toBuf-free 0) 0 xs) fs)
      -- ★ the return
      fetch-ret : fetch image (fpc fs₂) ≡ just cr
      fetch-ret = subst (λ p → fetch image p ≡ just cr) (trans (Data.Nat.Properties.+-identityʳ _) (sym (Flat.e-pc F₂ h₂)))
                        (At-++ʳ image (fpc fs) t₂ (cr ∷ []) at₀ 0 cr refl)
      fr₂ : fret fs₂ ≡ rpc ∷ rets′
      fr₂ = trans (runS-fret t₂ fs) (Top.rt-eq T)
      sv₂ : savedOf (falloc fs₂) ≡ callOver f sl sv′
      sv₂ = trans (cong savedOf al₂) (Top.sv-eq T)
      fb₂ : fb ≡ AllocState.frame-slots (falloc fs₂)
      fb₂ = trans fbq (sym (trans (cong AllocState.frame-slots al₂) (own-np (Run.slots Rn) np)))
      fs₃ : FlatState
      fs₃ = record fs₂ { falloc = leave-frame (falloc fs₂) ; fpc = rpc ; fret = rets′ }
      ch₃ : FlatSteps image 1 fs₂ fs₃
      ch₃ = (h₂ , fetch-ret) ∷ subst (λ z → FlatSteps image 0 z fs₃) (sym (ret-pass fb fs₂ rpc rets′ fr₂ (called (falloc fs₂) f sl sv′ sv₂) fb₂)) []
      lf : leave-frame (falloc fs₂) ≡ record (falloc fs₂) { current-frame = f ; frame-slots = sl ; saved-frames = proj₁ sv′ ; marks = proj₂ sv′ }
      lf = leave-called (falloc fs₂) f sl sv′ sv₂
      cur₃ : cur (falloc fs₃) ≡ f
      cur₃ = cong AllocState.current-frame lf
      -- (plan 0.159 arm 2) the caller's reservation, by the mark under it (`Top.rsl`)
      lfB : pushedB fs₃ ≡ by-push (proj₁ sv′) (proj₂ sv′)
      lfB = cong (λ a → by-push (AllocState.saved-frames a) (AllocState.marks a)) lf
      slt₃ : CJ.SlotsOK P fs₃
      lfA : anyB fs₃ ≡ anyPush (proj₁ sv′) (proj₂ sv′)
      lfA = cong (λ a → anyPush (AllocState.saved-frames a) (AllocState.marks a)) lf
      slt₃ = CJ.slotsOK {P} (λ q → trans (cong AllocState.frame-slots lf) (SlotsSaved.own (Top.rsl T) (trans (sym lfB) q)))
                          (λ q → SlotsSaved.bareS (Top.rsl T) (push-any (proj₁ sv′) (proj₂ sv′) (trans (sym lfB) q)))
                          (λ q → trans (cong AllocState.frame-slots lf) (SlotsSaved.one (Top.rsl T) (trans (sym lfB) q)))
                          (λ q → SlotsSaved.bareS (Top.rsl T) (trans (sym lfA) q))
      -- ★ the caller: the results in from the registers
      m″ = mem (Mem.loc m) (leave-frame (Mem.alloc m))
      R₂ = RegStep.ToRegs.rel TR
      R₃ : MemRel BP m″ fs₃
      R₃ = leave-rel {BP} {m} {fs₂} {rpc} {rets′} R₂
      lrw : length rs ≡ length xs
      lrw = trans lr (sym lw)
      rq′ : inRegsN (length rs) ≡ true
      rq′ = trans (cong inRegsN lrw) rq
      lrB : length rs ≤ BP
      lrB = subst (_≤ BP) (sym lr) lB
      -- the caller's frame: untouched by the callee's moves
      wkf : ∀ j → LocState.stackMem (floc fs₃) f j ≡ LocState.stackMem (floc fs) f j
      wkf j = oth₂ f j ne′
      ab₃ : Kept k h₀ (LocState.regs (floc fs)) (LocState.regs (floc fs₃))
      ab₃ = Bounded.kept-run H k t₂ fs (++⁻ˡ t₂ bl₀)
      nmC = names-back {fs = fs} T fs₃ cur₃ ab₃ (λ c₁ → wkf _)
      t₄ = CE.regsToNames P 0 rs
      bl₃ : All (FunP.Bl P) (t₄ ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))
      bl₃ = subst (λ t → All (FunP.Bl P) (t ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))) (callBack-eq P rs true rq′) (SavedAt.bel S)
      -- (D812) the results through the caller's buffer: its code reaches its frame
      bf₃ : Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless t₄ ≡ false → ∀ j′ → j′ < suc BP → (j′ <ᵇ AllocState.frame-slots (falloc fs₃)) ≡ true
      bf₃ fr j′ lt = CJ.slots-ᵇ P slt₃ j′
                       (Once.LinCore.VCode.Compile.Bounds.framed-in (FunP.bufit P) t₄ (Data.List.Relation.Unary.All.Properties.++⁻ˡ t₄ bl₃) fr j′ lt)
      FR′ = RegStep.fromRegs-core ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) 0 rs ws m″ fs₃ e′ (minusN (proj₁ (CW.walk P c)) rs) (proj₁ (CW.walk P c)) R₃ h₂ (CJ.fits P fs₃ slt₃) bf₃
              lrB (subst (_≤ k) (sym lrw) (≤ᵇ-≤ (length xs) k rq)) (FunP.kgp P) lr (regs-hold fs₂ fs₃ refl 0 ws (RegStep.ToRegs.held TR)) nmC
              (λ n m₁ nd → mem-minus n (proj₁ (CW.walk P c)) rs m₁ nd) (SavedAt.rsep S) (SavedAt.rdist S)
      fs₄ = runS t₄ fs₃
      code = proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c)
      at₃ : At image rpc (t₄ ++ code)
      at₃ = subst (λ t → At image rpc (t ++ code)) (callBack-eq P rs true rq′) (SavedAt.at S)
      fall₃ : CJ.FallAt P rpc (SavedAt.nx S) (t₄ ++ code)
      fall₃ = subst (λ t → CJ.FallAt P rpc (SavedAt.nx S) (t ++ code)) (callBack-eq P rs true rq′) (SavedAt.fall S)
      LSP : CO.LSQ P Straight
      LSP = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }
      LKP : CO.LSQ P Keeps
      LKP = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }
      F₄ : CJ.Flat P fs₃ fs₄ (length t₄)
      F₄ = CJ.straight-flat P t₄ fs₃ (λ _ → At-++ˡ image rpc t₄ _ at₃) (RegForms.fromRegs-all ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) LSP 0 rs) (RegForms.fromRegs-all ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) LKP 0 rs)
      h₄ = RegStep.FromRegs.runs FR′
      al₄ : falloc fs₄ ≡ falloc fs₃
      al₄ = RegStep.FromRegs.alloc FR′
      Kc = keeps-cur (RegForms.fromRegs-all ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) LKP 0 rs)
      eb : LocState.stackMem (floc fs₄) f BP ≡ LocState.stackMem (floc fs) f BP
      eb = trans (subst (λ q → LocState.stackMem (floc fs₄) q BP ≡ LocState.stackMem (floc fs₃) q BP) cur₃
                        (runS-slot BP t₄ fs₃ Kc (freeB-run BP t₄ (RegStep.fromRegs-freeB ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) bpP 0 rs lrB (CF.fromBuf-freeB P 0 rs)) fs₃)))
                 (wkf BP)
      ea : ∀ g′ j → f ≺ g′ → LocState.stackMem (floc fs₄) g′ j ≡ LocState.stackMem (floc fs) g′ j
      ea g′ j lt = trans (runS-other t₄ fs₃ Kc (free-run t₄ (RegStep.fromRegs-free ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (CF.fromBuf-free P 0) 0 rs) fs₃) g′ j
                                     (λ q → ≺-irrefl (subst (_≺ g′) (trans (sym cur₃) q) lt)))
                         (oth₂ g′ j (λ q → ≺-irrefl (subst (_≺ g′) q (≺-trans (Top.lt T) lt))))
      -- (the top call) a pushed caller is bare: its results' moves keep its slot 0
      e0 : anyPush (proj₁ sv′) (proj₂ sv′) ≡ true → LocState.stackMem (floc fs₄) f 0 ≡ LocState.stackMem (floc fs) f 0
      e0 a = trans (subst (λ q → LocState.stackMem (floc fs₄) q 0 ≡ LocState.stackMem (floc fs₃) q 0) cur₃
                      (slot0-kept P t₄ fs₃ (SlotsSaved.bareS (Top.rsl T) a) (++⁻ˡ t₄ bl₃)
                         (RegStep.fromRegs-nps ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) 0 rs (CF.fromBuf-nps P 0 rs)) Kc))
                   (wkf 0)
      CB = caller-back xs frm bl e m sp st fs Rn T g lr t₄ fs₃ fs₄ refl at₃ fall₃ bl₃ ab₃ refl F₄ (RegStep.FromRegs.rel FR′) h₄
             (trans (cong cur al₄) cur₃) (trans (cong savedOf al₄) (cong savedOf lf))
             (CJ.slots-al P al₄ slt₃) (runS-fret t₄ fs₃) (RegStep.FromRegs.names FR′) eb ea e0
      chain = FlatSteps-++ (Flat.e-chain F₂) (FlatSteps-++ ch₃ (CJ.Flat.e-chain {P} F₄))
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (Flat.e-chain F₂) (FlatSteps-++ ch₃ (CJ.Flat.e-chain {P} F₄))))
              (Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (chain-ctrls-++ ch₃ (CJ.Flat.e-chain {P} F₄))) (Data.Nat.s≤s Data.Nat.z≤n))
                                           (Data.Nat.Properties.m≤n+m _ (chain-ctrls (Flat.e-chain F₂))))

  -- ★★ a return through the caller's buffer (the results more than the registers)
  joint-ret-area : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) {a : Bool} (Fr : Frames B a h₀ (sp ∷ st) fs) (np : PushedTop (savedOf (falloc fs)) → Data.Empty.⊥)
            → gets e xs ≡ just ws → frm ≡ FR → fb ≡ FR
            → length (Susp.sres sp) ≡ length ws → length ws ≤ FunP.B (Top.P (chain-inv Fr np))
            → inRegsN (length xs) ≡ false → a ≡ false → At image (fpc fs) (instr-load (s-word (p-slot B)) Input1 ∷ retOut 0 xs ++ instr-ctrl (c-ret fb) ∷ [])
            → All (Bounded.Fl H k h₀ FR) (instr-load (s-word (p-slot B)) Input1 ∷ retOut 0 xs ++ instr-ctrl (c-ret fb) ∷ [])
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
                × CJ.Run (Top.P (chain-inv Fr np)) (back sp ws m st) fs′ × Frames (FunP.B (Top.P (chain-inv Fr np))) (keepsA (Top.P (chain-inv Fr np))) (FunP.h (Top.P (chain-inv Fr np))) st fs′
                × PKept fs fs′ × 1 ≤ chain-ctrls ch
  joint-ret-area xs frm bl e m sp st fs {ws} Rn Fr np g fq fbq lr lB rq ka at₀ bl₀ =
    Flat.e-M F₁₂ + (1 + CJ.Flat.e-M {P} F₄) , fs₄ , chain , ret-veq xs frm bl e m sp st fs Rn g fq (called (falloc fs) f sl sv′ (Top.sv-eq T)) , proj₁ CB , proj₁ (proj₂ CB) , proj₂ (proj₂ CB) , ctl
    where
      σ = vstate frm bl (ret xs) e m (sp ∷ st)
      T = chain-inv Fr np
      open Top T using (P; f; sl; sv′; rpc; rets′)
      S = Top.saved T
      rs = Susp.sres sp
      c = Susp.scode sp
      e′ = Susp.senv sp
      BP = FunP.B P
      R = Run.rel Rn
      h = Run.runs Rn
      s₀ = floc fs
      al = falloc fs
      iR = instr-load (s-word (p-slot B)) Input1
      cr = instr-ctrl (c-ret fb)
      -- ★ `restore-input B`: the caller's buffer address
      gB : (B <ᵇ AllocState.frame-slots al) ≡ true
      gB = slots-ᵇ (Run.slots Rn) B (bufit {iR} (Data.List.Relation.Unary.All.head bl₀) refl B (Data.Nat.Properties.n<1+n B))
      v₁ = SV-Ptr (AtStack f 0)
      fs₁ : FlatState
      fs₁ = record fs { floc = record s₀ { regs = writeReg (LocState.regs s₀) Input1 v₁ } ; fpc = suc (fpc fs) }
      F₁ : Flat fs fs₁ 1
      F₁ = subst (λ z → Flat fs z 1) (restore-core m fs v₁ R h gB (Top.slot T ka (subst (λ z → inRegsN z ≡ false) (trans (gets-len e xs g) (sym lr)) rq)))
                 (straight-flat (iR ∷ []) fs (λ _ → At-++ˡ image (fpc fs) (iR ∷ []) (retOut 0 xs ++ cr ∷ []) at₀) (LSQ.q-ld LS _ _ ∷ []) (LSQ.q-ld LK _ _ ∷ []))
      RK = restore-keeps m fs v₁ R h
      -- ★ the results out, into the caller's buffer
      ne′ : ¬ cur al ≡ f
      ne′ q = ≺-irrefl (subst (cur al ≺_) (sym q) (Top.lt T))
      ne : ¬ f ≡ cur al
      ne q = ne′ (sym q)
      t₄ = CE.fromBuf P 0 rs
      bl₃ : All (FunP.Bl P) (t₄ ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))
      bl₃ = subst (λ t → All (FunP.Bl P) (t ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))) (callBack-eq P rs false (trans (cong inRegsN (trans lr (sym (gets-len e xs g)))) rq)) (SavedAt.bel S)
      -- (D812) the results through the area: the caller reads its buffer (a result at least: none would fit the
      -- registers), so its frame is there
      tf : true ≡ false → Data.Empty.⊥
      tf ()
      frC : Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless t₄ ≡ false
      frC = go rs lr
        where
          go : ∀ rs′ → length rs′ ≡ length ws → Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (CE.fromBuf P 0 rs′) ≡ false
          go []        e₀ = Data.Empty.⊥-elim (tf (trans (sym (cong inRegsN (trans (gets-len e xs g) (sym e₀)))) rq))
          go (r ∷ rs′) e₀ = Once.LinCore.VCode.Compile.Bounds.fr-++ˡ (CE.fromSlot P 0 r) (CE.fromBuf P 1 rs′)
                              (Once.LinCore.VCode.Compile.Bounds.fr-if (CE.inReg P r) refl refl)
      bufC : ∀ j′ → j′ < suc BP → (j′ <ᵇ FunP.FR P) ≡ true
      bufC = Once.LinCore.VCode.Compile.Bounds.framed-in (FunP.bufit P) t₄ (Data.List.Relation.Unary.All.Properties.++⁻ˡ t₄ bl₃) frC
      BP<FRP : BP < FunP.FR P
      BP<FRP = bt BP (FunP.FR P) (bufC BP (Data.Nat.Properties.n<1+n BP))
      lw : length xs ≡ length ws
      lw = gets-len e xs g
      lsl : length ws ≤ sl
      lsl = go (by-push (proj₁ sv′) (proj₂ sv′)) refl
        where
          go : ∀ b → by-push (proj₁ sv′) (proj₂ sv′) ≡ b → length ws ≤ sl
          go false q = subst (length ws ≤_) (sym (SlotsSaved.own (Top.rsl T) q)) (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.<⇒≤ BP<FRP))
          go true  q = Data.Empty.⊥-elim (Data.Nat.Properties.n≮0 (subst (BP <_) (SlotsSaved.bareS (Top.rsl T) (push-any (proj₁ sv′) (proj₂ sv′) q)) BP<FRP))
      win : ∀ j′ → j′ < sl → in-window (live-frames (falloc fs₁)) f (j′ + 0) ≡ true
      win j′ lt = win-saved al f sl (proj₁ sv′) (j′ + 0) (cong proj₁ (Top.sv-eq T)) ne′ (subst (_< sl) (sym (Data.Nat.Properties.+-identityʳ j′)) lt)
      rd₁ : Rd fs₁ xs ws
      rd₁ = rd-same xs ws (proj₂ RK) (gets-rd e xs {ws} {fs} {xs} g (λ n mn → mn) (Run.names Rn))
      RW : RetW m fs₁ (runS (retOut 0 xs) fs₁) f 0 ws
      RW = retOut-core 0 xs ws m fs₁ f sl (proj₁ RK) h (fits fs₁ (slots-keep {fs} {fs₁} refl refl (Run.slots Rn))) refl refl win (subst (_≤ sl) (sym lw) lsl) ne rd₁
      fs₂ = runS (retOut 0 xs) fs₁
      F₂ : Flat fs₁ fs₂ (length (retOut 0 xs))
      F₂ = straight-flat (retOut 0 xs) fs₁ (λ _ → At-++ˡ image (suc (fpc fs)) (retOut 0 xs) (cr ∷ []) (At-∷ image (fpc fs) iR _ at₀))
                         (retOut-all LS 0 xs) (retOut-all LK 0 xs)
      F₁₂ = flat-++ F₁ F₂
      h₂ = RetW.runs RW
      -- ★ the return
      fetch-ret : fetch image (fpc fs₂) ≡ just cr
      fetch-ret = subst (λ p → fetch image p ≡ just cr) (trans (Data.Nat.Properties.+-identityʳ _) (sym (Flat.e-pc F₂ h₂)))
                        (At-++ʳ image (suc (fpc fs)) (retOut 0 xs) (cr ∷ []) (At-∷ image (fpc fs) iR _ at₀) 0 cr refl)
      al₂ : falloc fs₂ ≡ al
      al₂ = RetW.alloc RW
      fr₂ : fret fs₂ ≡ rpc ∷ rets′
      fr₂ = trans (runS-fret (retOut 0 xs) fs₁) (Top.rt-eq T)
      sv₂ : savedOf (falloc fs₂) ≡ callOver f sl sv′
      sv₂ = trans (cong savedOf al₂) (Top.sv-eq T)
      fb₂ : fb ≡ AllocState.frame-slots (falloc fs₂)
      fb₂ = trans fbq (sym (trans (cong AllocState.frame-slots al₂) (own-np (Run.slots Rn) np)))
      fs₃ : FlatState
      fs₃ = record fs₂ { falloc = leave-frame (falloc fs₂) ; fpc = rpc ; fret = rets′ }
      ch₃ : FlatSteps image 1 fs₂ fs₃
      ch₃ = (h₂ , fetch-ret) ∷ subst (λ z → FlatSteps image 0 z fs₃) (sym (ret-pass fb fs₂ rpc rets′ fr₂ (called (falloc fs₂) f sl sv′ sv₂) fb₂)) []
      lf : leave-frame (falloc fs₂) ≡ record (falloc fs₂) { current-frame = f ; frame-slots = sl ; saved-frames = proj₁ sv′ ; marks = proj₂ sv′ }
      lf = leave-called (falloc fs₂) f sl sv′ sv₂
      cur₃ : cur (falloc fs₃) ≡ f
      cur₃ = cong AllocState.current-frame lf
      -- (plan 0.159 arm 2) the caller's reservation, by the mark under it (`Top.rsl`)
      lfB : pushedB fs₃ ≡ by-push (proj₁ sv′) (proj₂ sv′)
      lfB = cong (λ a → by-push (AllocState.saved-frames a) (AllocState.marks a)) lf
      slt₃ : CJ.SlotsOK P fs₃
      lfA : anyB fs₃ ≡ anyPush (proj₁ sv′) (proj₂ sv′)
      lfA = cong (λ a → anyPush (AllocState.saved-frames a) (AllocState.marks a)) lf
      slt₃ = CJ.slotsOK {P} (λ q → trans (cong AllocState.frame-slots lf) (SlotsSaved.own (Top.rsl T) (trans (sym lfB) q)))
                          (λ q → SlotsSaved.bareS (Top.rsl T) (push-any (proj₁ sv′) (proj₂ sv′) (trans (sym lfB) q)))
                          (λ q → trans (cong AllocState.frame-slots lf) (SlotsSaved.one (Top.rsl T) (trans (sym lfB) q)))
                          (λ q → SlotsSaved.bareS (Top.rsl T) (trans (sym lfA) q))
      -- ★ the caller: the results in from its buffer
      m″ = mem (Mem.loc m) (leave-frame (Mem.alloc m))
      R₂ = RetW.rel RW
      R₃ : MemRel BP m″ fs₃
      R₃ = leave-rel {BP} {m} {fs₂} {rpc} {rets′} R₂
      bf₃ : ∀ j′ → j′ < 0 + length ws → (j′ <ᵇ AllocState.frame-slots (falloc fs₃)) ≡ true
      bf₃ j′ lt = CJ.slots-ᵇ P slt₃ j′ (bufC j′ (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.n≤1+n BP))))
      H₃ : Holds (floc fs₃) (cur (falloc fs₃)) 0 ws
      H₃ = subst (λ q → Holds (floc fs₂) q 0 ws) (sym cur₃) (RetW.holds RW)
      FB = CO.fromBuf-core P rs ws 0 m″ fs₃ lr R₃ h₂ (CJ.fits P fs₃ slt₃) bf₃
                           (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.n≤1+n BP)) H₃
      fs₄ = runS t₄ fs₃
      at₃ : At image rpc (t₄ ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))
      at₃ = subst (λ t → At image rpc (t ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c)))
                  (callBack-eq P rs false (trans (cong inRegsN (trans lr (sym lw))) rq)) (SavedAt.at S)
      LSP : CO.LSQ P Straight
      LSP = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }
      LKP : CO.LSQ P Keeps
      LKP = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }
      F₄ : CJ.Flat P fs₃ fs₄ (length t₄)
      F₄ = CJ.straight-flat P t₄ fs₃ (λ _ → At-++ˡ image rpc t₄ _ at₃) (CO.fromBuf-all P LSP 0 rs) (CO.fromBuf-all P LKP 0 rs)
      h₄ : LocState.halted (floc fs₄) ≡ false
      h₄ = proj₁ (proj₂ (proj₂ FB))
      al₄ : falloc fs₄ ≡ falloc fs₃
      al₄ = proj₂ (proj₂ (proj₂ FB))
      chain = FlatSteps-++ (Flat.e-chain F₁₂) (FlatSteps-++ ch₃ (CJ.Flat.e-chain {P} F₄))
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (Flat.e-chain F₁₂) (FlatSteps-++ ch₃ (CJ.Flat.e-chain {P} F₄))))
              (Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (chain-ctrls-++ ch₃ (CJ.Flat.e-chain {P} F₄))) (Data.Nat.s≤s Data.Nat.z≤n))
                                           (Data.Nat.Properties.m≤n+m _ (chain-ctrls (Flat.e-chain F₁₂))))
      -- the caller's names live after the call: in its frame's slots, kept since the call
      wk : ∀ j → length ws ≤ j → readLoc (floc fs₃) (AtStack f j) ≡ readLoc (floc fs) (AtStack f j)
      wk j le = RetW.keep RW j (inj₂ le)
      ab₃ : Kept k h₀ (LocState.regs (floc fs)) (LocState.regs (floc fs₃))
      ab₃ = kept-trans (LocState.regs (floc fs)) (LocState.regs (floc fs₁)) (LocState.regs (floc fs₃)) (λ _ → above-write (LocState.regs (floc fs)) Input1 v₁ tt)
              (Bounded.kept-run H k (retOut 0 xs) fs₁ (++⁻ˡ (retOut 0 xs) (Data.List.Relation.Unary.All.tail bl₀)))
      nmC = names-back {fs = fs} T fs₃ cur₃ ab₃
              (λ c₁ → wk (slot k BP c₁) (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n BP) (slot-above k BP c₁))))
      NE = CS.sets-step P rs ws {e′} {fs₃} {fs₄} {minusN (proj₁ (CW.walk P c)) rs} {proj₁ (CW.walk P c)} (proj₁ FB) nmC
             (λ n m₁ nd → mem-minus n (proj₁ (CW.walk P c)) rs m₁ nd) (SavedAt.rsep S) (SavedAt.rdist S)
      -- ★ the frames above the caller, kept: its slot `B` and every frame further
      Kc = keeps-cur (CO.fromBuf-all P LKP 0 rs)
      eb : LocState.stackMem (floc fs₄) f BP ≡ LocState.stackMem (floc fs) f BP
      eb = trans (subst (λ q → LocState.stackMem (floc fs₄) q BP ≡ LocState.stackMem (floc fs₃) q BP) cur₃
                        (runS-slot BP t₄ fs₃ Kc (freeB-run BP t₄ (CF.fromBuf-freeB P 0 rs) fs₃)))
                 (wk BP lB)
      ea : ∀ g′ j → f ≺ g′ → LocState.stackMem (floc fs₄) g′ j ≡ LocState.stackMem (floc fs) g′ j
      ea g′ j lt = trans (runS-other t₄ fs₃ Kc (free-run t₄ (CF.fromBuf-free P 0 rs) fs₃) g′ j
                                     (λ q → ≺-irrefl (subst (_≺ g′) (trans (sym cur₃) q) lt)))
                         (RetW.other RW g′ j (λ q → ≺-irrefl (subst (_≺ g′) q lt)))
      fall₃ : CJ.FallAt P rpc (SavedAt.nx S) (t₄ ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))
      fall₃ = subst (λ t → CJ.FallAt P rpc (SavedAt.nx S) (t ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c)))
                    (callBack-eq P rs false (trans (cong inRegsN (trans lr (sym lw))) rq)) (SavedAt.fall S)
      CB = caller-back xs frm bl e m sp st fs Rn T g lr t₄ fs₃ fs₄ refl at₃ fall₃ bl₃ ab₃ refl F₄ (proj₁ (proj₂ FB)) h₄
             (trans (cong cur al₄) cur₃) (trans (cong savedOf al₄) (cong savedOf lf))
             (CJ.slots-al P al₄ slt₃) (runS-fret t₄ fs₃) NE eb ea
             (λ a → Data.Empty.⊥-elim (Data.Nat.Properties.n≮0 (subst (BP <_) (SlotsSaved.bareS (Top.rsl T) a) BP<FRP)))

  ret-case : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) {a : Bool} (Fr : Frames B a h₀ (sp ∷ st) fs) (np : PushedTop (savedOf (falloc fs)) → Data.Empty.⊥)
           → gets e xs ≡ just ws → frm ≡ FR → fb ≡ FR
           → length (Susp.sres sp) ≡ length ws → length ws ≤ FunP.B (Top.P (chain-inv Fr np))
           → length xs ≤ B → 0 < FunP.B (Top.P (chain-inv Fr np)) → (inRegsN (length xs) ≡ false → a ≡ false)
           → ∀ b → inRegsN (length xs) ≡ b
           → At image (fpc fs) ((if b then namesToRegs 0 xs else instr-load (s-word (p-slot B)) Input1 ∷ retOut 0 xs) ++ instr-ctrl (c-ret fb) ∷ [])
           → All (Bounded.Fl H k h₀ FR) ((if b then namesToRegs 0 xs else instr-load (s-word (p-slot B)) Input1 ∷ retOut 0 xs) ++ instr-ctrl (c-ret fb) ∷ [])
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
                × CJ.Run (Top.P (chain-inv Fr np)) (back sp ws m st) fs′ × Frames (FunP.B (Top.P (chain-inv Fr np))) (keepsA (Top.P (chain-inv Fr np))) (FunP.h (Top.P (chain-inv Fr np))) st fs′
                × PKept fs fs′ × 1 ≤ chain-ctrls ch
  ret-case xs frm bl e m sp st fs Rn Fr np g fq fbq lr lB lxB bpP ka true  q at bl₀ = joint-ret-reg xs frm bl e m sp st fs Rn Fr np g fq fbq lr lB lxB bpP q at bl₀
  ret-case xs frm bl e m sp st fs Rn Fr np g fq fbq lr lB lxB bpP ka false q at bl₀ = joint-ret-area xs frm bl e m sp st fs Rn Fr np g fq fbq lr lB q (ka q) at bl₀

  -- ★★ A RETURN: the results in registers when they fit (D778), else through the caller's buffer
  joint-ret : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) {a : Bool} (Fr : Frames B a h₀ (sp ∷ st) fs) (np : PushedTop (savedOf (falloc fs)) → Data.Empty.⊥)
            → gets e xs ≡ just ws → frm ≡ FR → fb ≡ FR
            → length (Susp.sres sp) ≡ length ws → length ws ≤ FunP.B (Top.P (chain-inv Fr np))
            → length xs ≤ B → 0 < FunP.B (Top.P (chain-inv Fr np)) → (inRegsN (length xs) ≡ false → a ≡ false)
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
                × CJ.Run (Top.P (chain-inv Fr np)) (back sp ws m st) fs′ × Frames (FunP.B (Top.P (chain-inv Fr np))) (keepsA (Top.P (chain-inv Fr np))) (FunP.h (Top.P (chain-inv Fr np))) st fs′
                × PKept fs fs′ × 1 ≤ chain-ctrls ch
  joint-ret xs frm bl e m sp st fs Rn Fr np g fq fbq lr lB lxB bpP ka =
    ret-case xs frm bl e m sp st fs Rn Fr np g fq fbq lr lB lxB bpP ka (inRegsN (length xs)) refl (Run.at Rn) (Run.bel Rn)

  -- ★★ (plan 0.159 arm 2) A RETURN OVER A PUSHED FRAME: the function is bare (`SlotsOK.bare`), so its results go in
  -- registers (the buffer's load would reach the frame, which a bare function's code does not); its moves run, then
  -- both machines fault: the top mark is a push's, not a call's (VCode `leaveM`, flat `do-ret`)
  private
    push-nc : ∀ svs ms → by-push svs ms ≡ true → by-call ms ≡ false
    push-nc (_ ∷ _) (false ∷ _) q = refl
    push-nc (_ ∷ _) (true ∷ _)  ()
    push-nc (_ ∷ _) []          ()
    push-nc []      ms          ()

    ret-nc : ∀ b rl fs → by-call (AllocState.marks (falloc fs)) ≡ false → do-ret b rl fs ≡ flat-fault fs
    ret-nc b []       fs q = refl
    ret-nc b (p ∷ ps) fs q = cong (λ c → ret-land (c ∧ (b ≡ᵇ AllocState.frame-slots (falloc fs))) p ps fs) q

    f≢t′ : false ≡ true → Data.Empty.⊥
    f≢t′ ()

  joint-ret-pushed : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs)
                   → pushedB fs ≡ true → gets e xs ≡ just ws → length xs ≤ B → k ≤ FrameSemantics.fs-gp FS
                   → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                     → Stop (VState.vmem (stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)))) fs′ × 1 ≤ chain-ctrls ch
  joint-ret-pushed xs frm bl e m sp st fs {ws} Rn pb g lxB kg = go (inRegsN (length xs)) refl (Run.at Rn) (Run.bel Rn)
    where
      σ₀ = vstate frm bl (ret xs) e m (sp ∷ st)
      cr = instr-ctrl (c-ret fb)
      al = falloc fs
      fr0 : FR ≡ 0
      fr0 = SlotsOK.bare (Run.slots Rn) pb
      mk : by-call (AllocState.marks al) ≡ false
      mk = push-nc (AllocState.saved-frames al) (AllocState.marks al) pb
      -- the VCode return: its frame left on a push's mark, a fault
      vm-eq : VState.vmem (stepS VP σ₀) ≡ faultM m
      vm-eq = trans (cong VState.vmem (step-eq {σ₀} {retS σ₀ (sp ∷ st) (gets e xs)} refl (vm-runs Rn)))
                (trans (cong (λ g′ → VState.vmem (retS σ₀ (sp ∷ st) g′)) g)
                  (cong (λ c → if c ∧ (frm ≡ᵇ AllocState.frame-slots (Mem.alloc m)) then mem (Mem.loc m) (leave-frame (Mem.alloc m)) else faultM m)
                        (trans (cong (λ a → by-call (AllocState.marks a)) (MemRel.al-eq (Run.rel Rn))) mk)))
      go : ∀ b → inRegsN (length xs) ≡ b
         → At image (fpc fs) ((if b then namesToRegs 0 xs else instr-load (s-word (p-slot B)) Input1 ∷ retOut 0 xs) ++ cr ∷ [])
         → All (Bounded.Fl H k h₀ FR) ((if b then namesToRegs 0 xs else instr-load (s-word (p-slot B)) Input1 ∷ retOut 0 xs) ++ cr ∷ [])
         → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
           → Stop (VState.vmem (stepS VP σ₀)) fs′ × 1 ≤ chain-ctrls ch
      go false q at₀ bl₀ = Data.Empty.⊥-elim (f≢t′ (proj₂ (Data.List.Relation.Unary.All.head bl₀) fr0))
      go true  rq at₀ bl₀ = Flat.e-M F₂ + 1 , fs₃ , chain , subst (λ M → Stop M fs₃) (sym vm-eq) S , ctl
        where
          t₂ = namesToRegs 0 xs
          -- no slot reached: a bare function's code is frameless
          bf : Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless t₂ ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots al) ≡ true
          bf fr j′ lt = Data.Empty.⊥-elim (f≢t′ (subst (λ x → (j′ <ᵇ x) ≡ true) fr0
                          (Once.LinCore.VCode.Compile.Bounds.framed-in bufit t₂ (Data.List.Relation.Unary.All.Properties.++⁻ˡ t₂ bl₀) fr j′ lt)))
          TR = RegStep.toRegs-core ldConst k ro B owner fb col us 0 xs ws m fs (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn)) bf lxB (≤ᵇ-≤ (length xs) k rq) kg
                              (gets-rd e xs {ws} {fs} {xs} g (λ n mn → mn) (Run.names Rn))
          fs₂ = runS t₂ fs
          F₂ : Flat fs fs₂ (length t₂)
          F₂ = straight-flat t₂ fs (λ _ → At-++ˡ image (fpc fs) t₂ (cr ∷ []) at₀) (RegForms.toRegs-all ldConst k ro B owner fb col us LS 0 xs) (RegForms.toRegs-all ldConst k ro B owner fb col us LK 0 xs)
          h₂ = RegStep.ToRegs.runs TR
          R₂ = RegStep.ToRegs.rel TR
          fetch-ret : fetch image (fpc fs₂) ≡ just cr
          fetch-ret = subst (λ p → fetch image p ≡ just cr) (trans (Data.Nat.Properties.+-identityʳ _) (sym (Flat.e-pc F₂ h₂)))
                            (At-++ʳ image (fpc fs) t₂ (cr ∷ []) at₀ 0 cr refl)
          mk₂ : by-call (AllocState.marks (falloc fs₂)) ≡ false
          mk₂ = trans (cong (λ a → by-call (AllocState.marks a)) (RegStep.ToRegs.alloc TR)) mk
          fs₃ = flat-fault fs₂
          ch₃ : FlatSteps image 1 fs₂ fs₃
          ch₃ = (h₂ , fetch-ret) ∷ subst (λ z → FlatSteps image 0 z fs₃) (sym (ret-nc fb (fret fs₂) fs₂ mk₂)) []
          chain = FlatSteps-++ (Flat.e-chain F₂) ch₃
          ctl : 1 ≤ chain-ctrls chain
          ctl = subst (1 ≤_) (sym (chain-ctrls-++ (Flat.e-chain F₂) ch₃))
                  (Data.Nat.Properties.≤-trans (Data.Nat.s≤s Data.Nat.z≤n) (Data.Nat.Properties.m≤n+m _ (chain-ctrls (Flat.e-chain F₂))))
          S : Stop (faultM m) fs₃
          S = record { v-halted = refl ; f-halted = refl ; end-eq = cong (λ b → b , true) (MemRel.lft-eq R₂) ; log-eq = MemRel.log-eq R₂ }
