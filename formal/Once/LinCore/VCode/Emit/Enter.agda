-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Enter (was `EmitEnter`, T4b) — plan 0.159 R4 (g) (D574): ★ A CALL'S ENTRY,
-- against the flat machine — the callee's parameters in.
--
-- A call writes its arguments into the caller's buffer (`toBuf 0 as`), puts
-- the buffer's address in `Input1` and calls. The callee's entry keeps that
-- address (`mov-to-output`, `store-at-slot B`) and loads each parameter's word
-- through `Input1` (`paramsIn 0 ps`): a load of the caller's frame — the saved
-- frame on top, inside the window (`VCode.Emit.Return.win-saved`) — into the
-- parameter's colour (a register, or a slot of the callee's frame through
-- `Output`). `param1-core` is one such load, `paramsIn-core` all of them: the
-- names' chain (`Sets.Chain`, as `fromBuf-core` gives it), the relation, the
-- allocator and `Input1` kept, and every frame but the callee's kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.Enter (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Jump
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.Machine.LabelCount
import Once.LinCore.VCode.Emit.Vop
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel; stack-same)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (∧-t; module P)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (Holds)
open import Once.LinCore.VCode.Emit.Names fmt using (module Sets)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Other; Free; FreeB)
open import Once.LinCore.Moves {FS} using (store-frame)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open ExecFinal {FS} using (in-window; live-frames; exec-load-with-value; exec-load-at-resolved; frame-gate; stack-gate)
open AbstractExec {FS} using (load-src; reg-guard)
open FrameSemantics FS using (Frame)

module EnterStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs; module At; Post)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (paramsIn)
  open Sets {FlatState} {StoredValue FS} rdC col using (Chain)

  W = StoredValue FS

  -- ★ one parameter in: its word, from the caller's frame `f` through `Input1`
  record ParW (m : Mem) (fs fs′ : FlatState) (n : ℕ) (x : W) : Set where
    field
      post  : Post m fs fs′ n x
      in1   : Registers.input1 (LocState.regs (floc fs′)) ≡ Registers.input1 (LocState.regs (floc fs))
      other : Other (cur (falloc fs)) (floc fs) (floc fs′)
      alloc : falloc fs′ ≡ falloc fs

  -- the load through `Input1` (its word the area's address): the word at `f`'s `j`
  thru-ld : ∀ (s : LocState FS) al f j r → Registers.input1 (LocState.regs s) ≡ SV-Ptr (AtStack f 0)
          → in-window (live-frames al) f (j + 0) ≡ true
          → load-src (s-word (p-at Input1 j)) r s al ≡ exec-load-with-value r (readLoc s (AtStack f (j + 0))) s
  thru-ld s al f j r ip win =
    trans (cong (λ w → exec-load-at-resolved j r (frame-gate al j (sv-as-loc w)) s) ip)
          (cong (λ G → exec-load-at-resolved j r (stack-gate G (AtStack f 0)) s) win)

  param1-core : ∀ n j x m fs (f : Frame) → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col n) fs
              → Registers.input1 (LocState.regs (floc fs)) ≡ SV-Ptr (AtStack f 0)
              → in-window (live-frames (falloc fs)) f (j + 0) ≡ true
              → readLoc (floc fs) (AtStack f j) ≡ just x
              → ParW m fs (runS (InFun.into owner B fb col us n (s-word (p-at Input1 j))) fs) n x
  param1-core n j x m fs f R h Fn ip win rx = go (col n <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cn = col n
      jn = suc (B + cn)
      open At m fs R h n x using (postGp; postSl)
      rx′ : readLoc s₀ (AtStack f (j + 0)) ≡ just x
      rx′ = subst (λ q → readLoc s₀ (AtStack f q) ≡ just x) (sym (Data.Nat.Properties.+-identityʳ j)) rx
      iR : AbstractInstr
      iR = instr-load (s-word (p-at Input1 j)) (Gp cn)
      iL : AbstractInstr
      iL = instr-load (s-word (p-at Input1 j)) Output
      iO : AbstractInstr
      iO = instr-store Output (p-slot jn)
      go : ∀ b → (cn <ᵇ k) ≡ b → ParW m fs (runS (if b then iR ∷ [] else iL ∷ iO ∷ []) fs) n x
      go true en =
        subst (λ b′ → ParW m fs (if b′ then fs else flat-step-straight iR fs) n x) (sym h)
          (subst (λ Y → ParW m fs (record fs { floc = reg-guard Y s₀ (load-src (s-word (p-at Input1 j)) (Gp cn) s₀ al) ; fpc = suc (fpc fs) }) n x)
                 (sym (∧-t refl (proj₁ Fn en)))
            (subst (λ z → ParW m fs (record fs { floc = z ; fpc = suc (fpc fs) }) n x) (sym (thru-ld s₀ al f j (Gp cn) ip win))
              (subst (λ mv → ParW m fs (record fs { floc = exec-load-with-value (Gp cn) mv s₀ ; fpc = suc (fpc fs) }) n x) (sym rx′)
                     (record { post = postGp x refl en (suc (fpc fs))
                             ; in1 = refl
                             ; other = λ g j′ _ → refl
                             ; alloc = refl }))))
      go false en =
        subst (λ b′ → ParW m fs (if b′ then fs else runS (iO ∷ []) (flat-step-straight iL fs)) n x) (sym h)
          (subst (λ z → ParW m fs (runS (iO ∷ []) (record fs { floc = z ; fpc = suc (fpc fs) })) n x) (sym (thru-ld s₀ al f j Output ip win))
            (subst (λ mv → ParW m fs (runS (iO ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) n x) (sym rx′)
              (subst (λ b′ → ParW m fs (if b′ then fs₁ else flat-step-straight iO fs₁) n x) (sym h)
                (subst (λ G → ParW m fs (straight-at G iO fs₁) n x) (sym (proj₂ Fn en))
                  (record { post = postSl (writeReg rg Output x) refl refl x refl en (suc (suc (fpc fs)))
                          ; in1 = refl
                          ; other = λ g j′ ng → store-frame sB (cur al) jn x g j′ ng
                          ; alloc = refl })))))
        where
          sB = record s₀ { regs = writeReg rg Output x }
          fs₁ : FlatState
          fs₁ = record fs { floc = sB ; fpc = suc (fpc fs) }

  -- what holds at another frame is kept by what keeps it
  holds-other : ∀ {s₁ s₂ : LocState FS} {g f} j ws → Other g s₁ s₂ → ¬ g ≡ f → Holds s₁ f j ws → Holds s₂ f j ws
  holds-other j []       O ne H        = tt
  holds-other j (w ∷ ws) O ne (h₁ , H) = trans (O _ j ne) h₁ , holds-other (suc j) ws O ne H

  -- ★ the parameters in, from word `j` of the caller's frame `f`
  paramsIn-core : ∀ ps xs j m fs (f : Frame) → length ps ≡ length xs → MemRel B m fs → LocState.halted (floc fs) ≡ false
                → (∀ n → FitsC (col n) fs)
                → Registers.input1 (LocState.regs (floc fs)) ≡ SV-Ptr (AtStack f 0)
                → (∀ j′ → j′ < j + length xs → in-window (live-frames (falloc fs)) f (j′ + 0) ≡ true)
                → ¬ cur (falloc fs) ≡ f
                → Holds (floc fs) f j xs
                → Chain fs ps xs (runS (paramsIn j ps) fs) × MemRel B m (runS (paramsIn j ps) fs)
                  × LocState.halted (floc (runS (paramsIn j ps) fs)) ≡ false × falloc (runS (paramsIn j ps) fs) ≡ falloc fs
                  × Registers.input1 (LocState.regs (floc (runS (paramsIn j ps) fs))) ≡ Registers.input1 (LocState.regs (floc fs))
  paramsIn-core []       []       j m fs f ln R h F ip win ne H = (λ c → refl) , R , h , refl , refl
  paramsIn-core (p ∷ ps) (x ∷ xs) j m fs f ln R h F ip win ne (hx , H) =
    subst (λ z → Chain fs (p ∷ ps) (x ∷ xs) z × MemRel B m z × LocState.halted (floc z) ≡ false × falloc z ≡ falloc fs
                 × Registers.input1 (LocState.regs (floc z)) ≡ Registers.input1 (LocState.regs (floc fs)))
          (sym (runS-++ (InFun.into owner B fb col us p (s-word (p-at Input1 j))) (paramsIn (suc j) ps) fs))
          ((fs₁ , (Post.at-d (ParW.post Wp) , Post.others (ParW.post Wp)) , proj₁ IH)
           , proj₁ (proj₂ IH) , proj₁ (proj₂ (proj₂ IH)) , trans (proj₁ (proj₂ (proj₂ (proj₂ IH)))) ea
           , trans (proj₂ (proj₂ (proj₂ (proj₂ IH)))) (ParW.in1 Wp))
    where
      lt₀ : j < j + length (x ∷ xs)
      lt₀ = subst (j <_) (sym (Data.Nat.Properties.+-suc j (length xs))) (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length xs)))
      Wp = param1-core p j x m fs f R h (F p) ip (win j lt₀) hx
      fs₁ = runS (InFun.into owner B fb col us p (s-word (p-at Input1 j))) fs
      ea : falloc fs₁ ≡ falloc fs
      ea = ParW.alloc Wp
      F₁ : ∀ n → FitsC (col n) fs₁
      F₁ n = subst (λ q → FitsC (col n) (record fs₁ { falloc = q })) (sym ea) (F n)
      IH = paramsIn-core ps xs (suc j) m fs₁ f (Data.Nat.Properties.suc-injective ln) (Post.rel (ParW.post Wp)) (Post.runs (ParW.post Wp)) F₁
             (trans (ParW.in1 Wp) ip)
             (λ j′ lt → subst (λ q → in-window (live-frames q) f (j′ + 0) ≡ true) (sym ea)
                              (win j′ (subst (j′ <_) (sym (Data.Nat.Properties.+-suc j (length xs))) lt)))
             (λ q → ne (trans (cong cur (sym ea)) q))
             (holds-other {floc fs} {floc fs₁} (suc j) xs (ParW.other Wp) ne H)

  -- the entry's loads and stores: their forms, the frames they keep
  module _ {Q : AbstractInstr → Set} (q-ld : ∀ src r → Q (instr-load src r)) (q-st : ∀ r p → Q (instr-store r p)) where
    paramsIn-all : ∀ j ns → All Q (paramsIn j ns)
    paramsIn-all j []       = []
    paramsIn-all j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (paramsIn-all (suc j) ns)
      where
        go : ∀ b → All Q (if b then instr-load (s-word (p-at Input1 j)) (Gp (col n)) ∷ []
                          else instr-load (s-word (p-at Input1 j)) Output ∷ instr-store Output (p-slot (suc (B + col n))) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-ld _ _ ∷ q-st _ _ ∷ []

  paramsIn-free : ∀ j ns → All Free (paramsIn j ns)
  paramsIn-free j []       = []
  paramsIn-free j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (paramsIn-free (suc j) ns)
    where
      go : ∀ b → All Free (if b then instr-load (s-word (p-at Input1 j)) (Gp (col n)) ∷ []
                           else instr-load (s-word (p-at Input1 j)) Output ∷ instr-store Output (p-slot (suc (B + col n))) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → tt) ∷ []

  paramsIn-freeB : ∀ j ns → All (FreeB B) (paramsIn j ns)
  paramsIn-freeB j []       = []
  paramsIn-freeB j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (paramsIn-freeB (suc j) ns)
    where
      ne-B : ¬ suc (B + col n) ≡ B
      ne-B e = Data.Nat.Properties.<-irrefl (sym e) (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n B (col n)))
      go : ∀ b → All (FreeB B) (if b then instr-load (s-word (p-at Input1 j)) (Gp (col n)) ∷ []
                                else instr-load (s-word (p-at Input1 j)) Output ∷ instr-store Output (p-slot (suc (B + col n))) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → ne-B) ∷ []

-- ★ a caller's arguments out, into its buffer below its slot `B`: the frames above it and its slot `B` kept
module ToBufFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (toBuf)

  toBuf-free : ∀ j ns → All Free (toBuf j ns)
  toBuf-free j []       = []
  toBuf-free j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (toBuf-free (suc j) ns)
    where
      go : ∀ b → All Free (if b then instr-store (Gp (col n)) (p-slot j) ∷ []
                           else instr-load (s-word (p-slot (suc (B + col n)))) Output ∷ instr-store Output (p-slot j) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → tt) ∷ []

  toBuf-freeB : ∀ j ns → j + length ns ≤ B → All (FreeB B) (toBuf j ns)
  toBuf-freeB j []       le = []
  toBuf-freeB j (n ∷ ns) le = ++⁺ (go (col n <ᵇ k)) (toBuf-freeB (suc j) ns le′)
    where
      le′ : suc j + length ns ≤ B
      le′ = subst (_≤ B) (Data.Nat.Properties.+-suc j (length ns)) le
      ne-B : ¬ j ≡ B
      ne-B e = Data.Nat.Properties.<-irrefl e (Data.Nat.Properties.<-≤-trans (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length ns))) le′)
      go : ∀ b → All (FreeB B) (if b then instr-store (Gp (col n)) (p-slot j) ∷ []
                                else instr-load (s-word (p-slot (suc (B + col n)))) Output ∷ instr-store Output (p-slot j) ∷ [])
      go true  = (λ _ _ → ne-B) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → ne-B) ∷ []

-- clearing a frame keeps the others
clear-other : ∀ (sm : StackMem FS) f b f′ j → ¬ f ≡ f′ → MemOps.clear-frame {FS} sm f b f′ j ≡ sm f′ j
clear-other sm f b f′ j ne = at (FrameSemantics._≟F_ FS f f′) (Data.Nat.Properties._<?_ j b)
  where
    at : (d : Relation.Nullary.Dec (f ≡ f′)) (d′ : Relation.Nullary.Dec (j < b)) → MemOps.clear-frame-aux {FS} d d′ (sm f′ j) ≡ sm f′ j
    at (Relation.Nullary.yes e) _ = ⊥-elim (ne e)
    at (Relation.Nullary.no _)  _ = refl

-- ★ a straight step through its gate
run-cons : ∀ i t (fs : FlatState) → LocState.halted (floc fs) ≡ false → FlatMachine.gate-ok {FS} i (floc fs) (falloc fs) ≡ true
         → runS (i ∷ t) fs ≡ runS t (FlatMachine.straight-go {FS} i fs)
run-cons i t fs h g =
  trans (cong (λ b → if b then fs else runS t (flat-step-straight i fs)) h) (cong (λ G → runS t (straight-at G i fs)) g)

----------------------------------------------------------------------
-- ★★★ (D574) `vcall` IN THE JOINT: the caller suspended, the callee's `Run` and the frames above it
----------------------------------------------------------------------

open import Once.CCC.Label using (e-fn; e-thunk)
open import Data.Maybe.Base using (maybe′)
open import Once.Memory.HeapAddress using (heap-loc; sucHL; offsetHL)
open ExecFinal {FS} using (in-block?; heap-gate; exec-addr-at-resolved; exec-addr-in-block)
open import Data.Nat using (_∸_)
open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; module VFun; VBlock; module VBlock; VCode; VIns; vcall; vcallc; _⨾_)
open import Once.LinCore.VCode.Emit.Placed fmt using (Pos)
import Data.List.Properties
import Data.Bool
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; unionN; module Walk; defI; useI; copyOf)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; module Defd)
open import Once.LinCore.VCode.Emit.Names fmt using (module OnWalk; mem-unionˡ; mem-unionʳ; ∧-r; refl-ᵇ; ∨-l)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; module FuseCheck; Keeps; kp-load; kp-store; keeps-of)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At; At-++ˡ; At-++ʳ; At-∷; Straight; st-load; st-store; st-sigop)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module BufStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module VopStep)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (win-saved; keeps-cur)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; HeapNS)
open import Once.LinCore.VCode.Emit.Frames {FS} using (runS-other; runS-slot; runS-fret; free-run; freeB-run)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (fetch; flat-exec-instr; do-call-at; find-fn; enter-call; grow-frame; do-thunk; straight-go; do-save-closure)

module JointCall (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                 (image : AbstractTrace) (FR : ℕ)
                 (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                 (slfit : ∀ n → (col n <ᵇ k) ≡ false → (suc (B + col n) <ᵇ FR) ≡ true)
                 (bufit : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) (fbfr : fb ≡ FR)
                 (fnc : VFun ℕ) (fnbuf : Once.LinCore.VCode.Compile.Emit.Emit.bufOf fmt ldConst k ro fnc ≤ B)
                 (blk : ∀ l {b} → Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr (VFun.blocks fnc) l ≡ just b
                      → Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro B owner fb col us LI Pm ps nb image l b)
                 (tgts : Once.LinCore.VCode.Check.Soundness.targetsF fmt fnc ≡ true)
                 (labU : ∀ j → Once.LinCore.Machine.LabelCount.cnt {FS} (Once.LinCore.VCode.Compile.Emit.labOf fmt owner j) image ≤ 1)
                 (crossC : ∀ {g as rs c} → Pos fnc (vcall g as rs ⨾ c) → ∀ n → memN n (minusN (proj₁ (Walk.walk LI Pm c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
                 (callT : ∀ {g as rs c} → Pos fnc (vcall g as rs ⨾ c)
               → Σ (VFun ℕ) λ F → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr VP (e-fn g) ≡ just F × length as ≡ length (VFun.params F)
                                × Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true)
                 (vopT : Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) fnc ≡ true)
                 (crossCc : ∀ {x w as rs c} → Pos fnc (vcallc x w as rs ⨾ c) → ∀ n → memN n (minusN (proj₁ (Walk.walk LI Pm c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
                 (fzT : Once.LinCore.VCode.Check.Soundness.allSF fmt (FuseCheck.fzDeadI ldConst k ro owner B fb col us LI Pm) fnc ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; callS; faultS; findFn; Susp; susp; enterM; ∅)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; step-eq; vm-runs)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open OpStep ldConst k ro B owner fb col us using (LSQ; toBuf-all; gets-rd; gets-len; Mid; module Mid; get-in)
  open VopStep ldConst k ro B owner fb col us using (gets-ns)
  open BufStep ldConst k ro B owner fb col us using (Rd; BufW; module BufW; toBuf-core; rd-same)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (callArea; fromBuf; codeC; toBuf; get; lab)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; SavedAt; Chain; above; Frames; chain-keep; RetOK)
  open Walk LI Pm using (walk)
  open OnWalk LI Pm col using (defs-sep)
  open FrameSemantics FS using (_≺_; ≺-irrefl; ≺-trans; shift-frame; shift-≺; shift-below)
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
  open FlatState using (fret)
  open FlatStepsAPI {FS} using ([]; _∷_)

  LS : LSQ Straight
  LS = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LK : LSQ Keeps
  LK = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  -- the callee's side, under its own parameters
  module CJ (P : FunP) = Joint ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P)
  module CO (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CN (P : FunP) = Names k (FunP.B P)
  module CS (P : FunP) = Sets {FlatState} {StoredValue FS} (CN.rdC P) (FunP.col P)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CW (P : FunP) = Walk (FunP.LI P) (FunP.Pm P)
  module CD (P : FunP) = Defd (FunP.LI P) (FunP.Pm P)
  module EP (P : FunP) = EnterStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- the caller's own parameters
  Pc : FunP
  Pc = record { B = B ; fb = fb ; FR = FR ; owner = owner ; col = col ; LI = LI ; Pm = Pm ; ps = ps
              ; gpfit = gpfit ; slfit = slfit ; bufit = bufit ; fbfr = fbfr ; fn = fnc ; fnbuf = fnbuf ; blk = blk ; tgts = tgts ; labU = labU ; crossC = crossC ; callT = callT ; vopT = vopT ; crossCc = crossCc ; fzT = fzT }

  -- (D587) a call's place: the caller's blocks its function's, its continuation in it, its results within its buffer
  CallPl : List (VBlock ℕ) → VCode ℕ → List ℕ → Set
  CallPl bl c rs = bl ≡ VFun.blocks fnc × Pos fnc c × length rs ≤ B

  -- ★ the function called (for review: what the program's layout and the checker give)
  record Callee (q : EntryId) (ws : List (StoredValue FS)) (rs : List ℕ) : Set where
    field
      F     : VFun ℕ
      P     : FunP
      j     : ℕ
      o     : EntryId
      labE  : ℕ
      found : findFn VP q ≡ just F
      entry : FlatMachine.find-entry {FS} image q ≡ just j
      frF   : fr F ≡ FunP.FR P
      fnF   : FunP.fn P ≡ F
      code  : At image j (instr-ctrl (c-entry o (FunP.FR P)) ∷ mov-to-output ∷ store-at-slot (FunP.B P)
                          ∷ CE.paramsIn P 0 (VFun.params F) ++ proj₁ (CE.codeC P (FunP.ps P) 0 labE (VFun.entry F)))
      -- (D627) the entry falls into block 0
      fallE : 0 < FunP.nb P → fetch image (suc j + length (mov-to-output ∷ store-at-slot (FunP.B P)
                          ∷ CE.paramsIn P 0 (VFun.params F) ++ proj₁ (CE.codeC P (FunP.ps P) 0 labE (VFun.entry F))))
                          ≡ just (instr-ctrl (c-label (CE.lab P 0)))
      arity : length (VFun.params F) ≡ length ws
      pdist : ∀ d d′ → memN d (VFun.params F) ≡ true → memN d′ (VFun.params F) ≡ true → d′ ≢ d → FunP.col P d′ ≢ FunP.col P d
      apE   : apart (FunP.col P) (proj₂ (CW.walk P (VFun.entry F))) ≡ true
      dfE   : CD.codeD P (VFun.params F) (VFun.entry F) ≡ true
      -- (D606) its returns of the call's result count
      rets  : Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true

  -- the state the VCode machine calls into: the callee's entry, the caller suspended
  called : ∀ {q ws rs} → Callee q ws rs → ℕ → List (VBlock ℕ) → Env → VCode ℕ → List ℕ → Mem → List Susp → VState
  called {q} {ws} Ce frm bl e c rs m st =
    vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m) (susp frm bl e c rs ∷ st)
    where open Callee Ce using (F)

  -- the callee's frame, below the caller's `f`
  calleeF : ∀ {q ws rs} → Callee q ws rs → Frame → Frame
  calleeF Ce f = shift-frame (shift-frame f 1) (FunP.FR (Callee.P Ce))

  callee-≺ : ∀ {q ws rs} (Ce : Callee q ws rs) f → calleeF Ce f ≺ f
  callee-≺ Ce f = shift-below (FunP.FR (Callee.P Ce)) (shift-≺ f 1 (Data.Nat.s≤s Data.Nat.z≤n))

  -- ★ what the callee's entry leaves of the caller's side
  record EnterKeep {q ws rs} (Ce : Callee q ws rs) (fsB fsP : FlatState) : Set where
    field
      alloc : falloc fsP ≡ grow-frame (FunP.FR (Callee.P Ce)) (enter-call (falloc fsB))
      rets  : fret fsP ≡ suc (fpc fsB) ∷ fret fsB
      other : Other (calleeF Ce (cur (falloc fsB))) (floc fsB) (floc fsP)
      slot  : LocState.stackMem (floc fsP) (calleeF Ce (cur (falloc fsB))) (FunP.B (Callee.P Ce)) ≡ just (SV-Ptr (AtStack (cur (falloc fsB)) 0))

  -- a chain moved to an equal start counts its control steps alike
  ctrls-subst : ∀ {n x y z} (eq : x ≡ y) (c : FlatSteps image n x z) → chain-ctrls (subst (λ w → FlatSteps image n w z) eq c) ≡ chain-ctrls c
  ctrls-subst refl c = refl

  -- ★★ THE CALL'S WAY IN, from the call instruction on: the arguments in the caller's buffer, its address in
  -- `Input1`, the call entering the callee's code — its entry, its parameters in, its `Run`
  enter-core : ∀ {q ws rs} (Ce : Callee q ws rs) m fsB (callI : AbstractInstr) (stk : List Susp)
             → LocState.halted (floc fsB) ≡ false
             → fetch image (fpc fsB) ≡ just callI
             → flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB
             → MemRel B m fsB
             → Registers.input1 (LocState.regs (floc fsB)) ≡ SV-Ptr (AtStack (cur (falloc fsB)) 0)
             → Holds (floc fsB) (cur (falloc fsB)) 0 ws
             → length ws ≤ AllocState.frame-slots (falloc fsB)
             → All NS ws → HeapNS (Mem.loc m)
             → Σ ℕ λ M → Σ FlatState λ fsP → Σ (FlatSteps image M fsB fsP) λ ch
               → 1 ≤ chain-ctrls ch
                 × CJ.Run (Callee.P Ce) (vstate (fr (Callee.F Ce)) (VFun.blocks (Callee.F Ce)) (VFun.entry (Callee.F Ce))
                                                 (sets ∅ (VFun.params (Callee.F Ce)) ws) (enterM (fr (Callee.F Ce)) m) stk) fsP
                 × EnterKeep Ce fsB fsP
  enter-core {q} {ws} Ce m fsB callI stk hB fetch-cf exec-cf RB ip HB wl nsW hnsM =
    2 + CJ.Flat.e-M {P′} FE , fsP , ch₂′ , ctl , run′ , keep
    where
      open Callee Ce using (F; j; o; labE)
      open Data.Nat using (s≤s; z≤n)
      P′ = Callee.P Ce
      B′ = FunP.B P′
      FR′ = FunP.FR P′
      col′ = FunP.col P′
      prs = VFun.params F
      codeE = proj₁ (CE.codeC P′ (FunP.ps P′) 0 labE (VFun.entry F))
      ce = instr-ctrl (c-entry o FR′)
      mvo = mov-to-output
      sto = store-at-slot B′
      pIn = CE.paramsIn P′ 0 prs
      tE = mvo ∷ sto ∷ pIn
      t≢f : true ≡ false → ⊥
      t≢f ()
      alB = falloc fsB
      fB = cur alB
      fsC : FlatState
      fsC = record fsB { falloc = enter-call alB ; fret = suc (fpc fsB) ∷ fret fsB ; flink = just (suc (fpc fsB)) ; fpc = j }
      fsD = do-thunk FR′ fsC
      fetch-ce : fetch image j ≡ just ce
      fetch-ce = subst (λ p → fetch image p ≡ just ce) (Data.Nat.Properties.+-identityʳ j) (Callee.code Ce 0 ce refl)
      -- the callee keeps the address (its slot `B′`) and takes its parameters in
      at₂ : At image (suc j) (tE ++ codeE)
      at₂ = At-∷ image j ce _ (Callee.code Ce)
      gB′ : (B′ <ᵇ FR′) ≡ true
      gB′ = FunP.bufit P′ B′ (Data.Nat.Properties.n<1+n B′)
      fsE = straight-go sto (straight-go mvo fsD)
      eqE : runS (mvo ∷ sto ∷ []) fsD ≡ fsE
      eqE = trans (run-cons mvo (sto ∷ []) fsD hB refl) (run-cons sto [] (straight-go mvo fsD) hB gB′)
      fsP = runS tE fsD
      fsP′ = runS pIn fsE
      eqP : fsP ≡ fsP′
      eqP = trans (runS-++ (mvo ∷ sto ∷ []) pIn fsD) (cong (runS pIn) eqE)
      FE : CJ.Flat P′ fsD fsP (length tE)
      FE = CJ.straight-flat P′ tE fsD (λ _ → At-++ˡ image (suc j) tE codeE at₂)
             (st-load _ _ ∷ st-store _ _ ∷ EP.paramsIn-all P′ st-load st-store 0 prs)
             (kp-load _ _ ∷ kp-store _ _ ∷ EP.paramsIn-all P′ kp-load kp-store 0 prs)
      ch₂′ : FlatSteps image (2 + CJ.Flat.e-M {P′} FE) fsB fsP
      ch₂′ = (hB , fetch-cf) ∷ subst (λ z → FlatSteps image (1 + CJ.Flat.e-M {P′} FE) z fsP) (sym exec-cf)
                                     ((hB , fetch-ce) ∷ CJ.Flat.e-chain {P′} FE)
      tail₂ : FlatSteps image (1 + CJ.Flat.e-M {P′} FE) fsC fsP
      tail₂ = (hB , fetch-ce) ∷ CJ.Flat.e-chain {P′} FE
      ctl : 1 ≤ chain-ctrls ch₂′
      ctl = Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (ctrls-subst (sym exec-cf) tail₂)) (s≤s z≤n))
                                        (Data.Nat.Properties.m≤n+m _ (FlatEventTrace.ctrl-of {FS} callI))
      g′ = calleeF Ce fB
      neP : ¬ g′ ≡ fB
      neP q′ = ≺-irrefl (subst (_≺ fB) q′ (callee-≺ Ce fB))
      sX = floc (straight-go mvo fsD)
      oth : Other g′ (floc fsB) (floc fsE)
      oth g₁ j₁ ne = trans (store-frame sX g′ B′ _ g₁ j₁ ne) (clear-other (LocState.stackMem (floc fsB)) g′ FR′ g₁ j₁ ne)
      slotE : LocState.stackMem (floc fsE) g′ B′ ≡ just (SV-Ptr (AtStack fB 0))
      slotE = trans (stack-same sX g′ B′ _) (cong just ip)
      -- the relation, into the callee's frame
      m′ = enterM FR′ m
      pubE : ∀ l → Pub l → readLoc (Mem.loc m′) l ≡ readLoc (floc fsE) l
      pubE (AtStack _ _) ()
      pubE (AtDynamic hl) pl = MemRel.pub RB (AtDynamic hl) pl
      RE : MemRel B′ m′ fsE
      RE = record { al-eq = cong (λ q′ → grow-frame FR′ (enter-call q′)) (MemRel.al-eq RB)
                  ; hlt-eq = MemRel.hlt-eq RB ; flt-eq = MemRel.flt-eq RB ; lft-eq = MemRel.lft-eq RB ; log-eq = MemRel.log-eq RB
                  ; pub = pubE }
      HE : Holds (floc fsE) fB 0 ws
      HE = EP.holds-other P′ {floc fsB} {floc fsE} 0 ws oth neP HB
      winP : ∀ j′ → j′ < 0 + length ws → in-window (live-frames (falloc fsE)) fB (j′ + 0) ≡ true
      winP j′ lt = win-saved (falloc fsE) fB (AllocState.frame-slots alB) (AllocState.saved-frames alB) (j′ + 0) refl neP
                     (subst (_< AllocState.frame-slots alB) (sym (Data.Nat.Properties.+-identityʳ j′)) (Data.Nat.Properties.<-≤-trans lt wl))
      PI = EP.paramsIn-core P′ prs ws 0 m′ fsE fB (Callee.arity Ce) RE hB (CJ.fits P′ fsE refl) ip winP neP HE
      aP : falloc fsP′ ≡ falloc fsE
      aP = proj₁ (proj₂ (proj₂ (proj₂ PI)))
      hP′ : LocState.halted (floc fsP′) ≡ false
      hP′ = proj₁ (proj₂ (proj₂ PI))
      hP : LocState.halted (floc fsP) ≡ false
      hP = trans (cong (λ z → LocState.halted (floc z)) eqP) hP′
      Kc = keeps-cur (EP.paramsIn-all P′ kp-load kp-store 0 prs)
      othP : Other g′ (floc fsE) (floc fsP′)
      othP = runS-other pIn fsE Kc (free-run pIn (EP.paramsIn-free P′ 0 prs) fsE)
      -- the callee's names: its parameters
      NP = CS.sets-step P′ prs ws {∅} {fsE} {fsP′} {[]} {prs} (proj₁ PI) (λ n ())
             (λ n mn nd → ⊥-elim (t≢f (trans (sym mn) nd))) (λ n mn nd → ⊥-elim (t≢f (trans (sym mn) nd))) (Callee.pdist Ce)
      namesE : ∀ n → memN n (proj₁ (CW.walk P′ (VFun.entry F))) ≡ true → ∀ w → sets ∅ prs ws n ≡ just w → CN.rdC P′ fsP′ (col′ n) ≡ just w
      namesE n _ w en = by (memN n prs) refl
        where
          by : ∀ b → memN n prs ≡ b → CN.rdC P′ fsP′ (col′ n) ≡ just w
          by true  p = NP n p w (trans (sym (cong (λ z → z n) (CO.sets-eq P′ ∅ prs ws))) en)
          by false p = ⊥-elim (nj (trans (sym (CO.sets-other P′ ∅ prs ws n p)) en))
            where
              nj : nothing ≡ just w → ⊥
              nj ()
      run″ : CJ.Run P′ (vstate FR′ (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM FR′ m) stk) fsP′
      run″ = record
        { rel    = proj₁ (proj₂ PI)
        ; runs   = hP′
        ; slots  = cong AllocState.frame-slots aP
        ; names  = namesE
        ; apartC = Callee.apE Ce
        ; D      = prs
        ; defd   = Callee.dfE Ce
        ; dfn    = λ n mn → CO.sets-def P′ ∅ prs ws n (Data.Nat.Properties.≤-reflexive (Callee.arity Ce)) mn
        ; ns     = CO.sets-ns P′ ∅ prs ws (λ n w ()) nsW
        ; hns    = hnsM
        ; nx     = 0
        ; lab    = labE
        ; at     = subst (λ z → At image (fpc z) codeE) eqP
                         (subst (λ p → At image p codeE) (sym (CJ.Flat.e-pc {P′} FE hP)) (At-++ʳ image (suc j) tE codeE at₂))
        ; fall   = λ lt → subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (CE.lab P′ 0))))
                                (trans (cong (suc j +_) (Data.List.Properties.length-++ tE))
                                       (trans (sym (Data.Nat.Properties.+-assoc (suc j) (length tE) (length codeE)))
                                              (cong (_+ length codeE) (trans (sym (CJ.Flat.e-pc {P′} FE hP)) (cong fpc eqP)))))
                                (Callee.fallE Ce lt) }
      run′ : CJ.Run P′ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM (fr F) m) stk) fsP
      run′ = subst (λ z → CJ.Run P′ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM (fr F) m) stk) z) (sym eqP)
               (subst (λ b → CJ.Run P′ (vstate b (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM b m) stk) fsP′) (sym (Callee.frF Ce)) run″)
      keep : EnterKeep Ce fsB fsP
      keep = record
        { alloc = trans (cong falloc eqP) aP
        ; rets  = trans (cong fret eqP) (runS-fret pIn fsE)
        ; other = λ g₁ j₁ ne → trans (cong (λ z → LocState.stackMem (floc z) g₁ j₁) eqP) (trans (othP g₁ j₁ ne) (oth g₁ j₁ ne))
        ; slot  = trans (cong (λ z → LocState.stackMem (floc z) g′ B′) eqP)
                        (trans (runS-slot B′ pIn fsE Kc (freeB-run B′ pIn (EP.paramsIn-freeB P′ 0 prs) fsE)) slotE) }

  -- ★ the frames one deeper, from what the entry kept: the caller suspended at `fsB`
  frames-in : ∀ {q ws rs} (Ce : Callee q ws rs) {fsB fsP sp st} → EnterKeep Ce fsB fsP
            → SavedAt Pc sp (cur (falloc fsB)) (AllocState.frame-slots (falloc fsB)) (suc (fpc fsB)) fsP
            → RetOK fnc st
            → Chain (cur (falloc fsB)) B st (AllocState.saved-frames (falloc fsB)) (fret fsB) fsP
            → Frames (FunP.B (Callee.P Ce)) (sp ∷ st) fsP
  frames-in Ce {fsB} {fsP} {sp} {st} K S rk rest =
    subst (λ q′ → Chain (AllocState.current-frame q′) B′ (sp ∷ st) (AllocState.saved-frames q′) (fret fsP) fsP) (sym (EnterKeep.alloc K))
      (subst (λ rr → Chain g′ B′ (sp ∷ st) ((fB , AllocState.frame-slots alB) ∷ AllocState.saved-frames alB) rr fsP) (sym (EnterKeep.rets K))
        (above Pc (callee-≺ Ce fB) (EnterKeep.slot K) S rk rest))
    where
      B′ = FunP.B (Callee.P Ce)
      alB = falloc fsB
      fB = cur alB
      g′ = calleeF Ce fB

  -- what a run keeps of the closure register
  runS-fcl : ∀ t fs → FlatState.fclosure (runS t fs) ≡ FlatState.fclosure fs
  runS-fcl []      fs = refl
  runS-fcl (i ∷ t) fs = go (LocState.halted (floc fs))
    where
      st : ∀ G → FlatState.fclosure (straight-at G i fs) ≡ FlatState.fclosure fs
      st true  = refl
      st false = refl
      go : ∀ b → FlatState.fclosure (if b then fs else runS t (flat-step-straight i fs)) ≡ FlatState.fclosure fs
      go true  = refl
      go false = trans (runS-fcl t (flat-step-straight i fs)) (st (FlatMachine.gate-ok {FS} i (floc fs) (falloc fs)))

  ----------------------------------------------------------------------
  -- ★★★ A CALL FROM ITS AREA ON: the arguments out, the address in `Input1`, the call instruction, the callee's
  -- entry; the caller suspended. `fs₀` is where the area starts (the call's own setup before it — a closure's
  -- — changes only registers); `fs` the caller's state at the call.
  ----------------------------------------------------------------------

  call-tail : ∀ (i : VIns ℕ) as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (i ⨾ c) e m st) fs) (Fr : Frames B st fs)
            → defI i ≡ rs → copyOf i ≡ [] → (∀ n → memN n as ≡ true → memN n (useI i) ≡ true)
            → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
            → (∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
            → RetOK fnc st
            → ∀ {q} (Ce : Callee q ws rs) mX fs₀ (callI : AbstractInstr)
            → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false → HeapNS (Mem.loc mX)
            → falloc fs₀ ≡ falloc fs → fret fs₀ ≡ fret fs
            → (∀ f₁ j₁ → LocState.stackMem (floc fs₀) f₁ j₁ ≡ LocState.stackMem (floc fs) f₁ j₁) → (∀ c′ → rdC fs₀ c′ ≡ rdC fs c′)
            → At image (fpc fs₀) (callArea as ++ (callI ∷ (fromBuf 0 rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c))))
            → (Run.nx Rn < nb → fetch image (fpc fs₀ + length (callArea as ++ (callI ∷ (fromBuf 0 rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)))))
                                ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
            → (∀ fsB → FlatState.fclosure fsB ≡ FlatState.fclosure fs₀ → (∀ hl → LocState.heapMem (floc fsB) hl ≡ LocState.heapMem (floc fs₀) hl)
               → flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB)
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs₀ fs′) λ ch
              → CJ.Run (Callee.P Ce) (called Ce frm bl e c rs mX st) fs′ × Frames (FunP.B (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                × 1 ≤ chain-ctrls ch
  call-tail i as rs c frm bl e m st fs {ws} Rn Fr dI cp ua g fq la pl xc rk Ce mX fs₀ callI R₀ h₀ hnsX alE fretE stE rdE at₁ fall₁ exe =
    Flat.e-M FA + proj₁ EC , fsP , chain , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ EC)))) , frames′ , ctl
    where
      sp = susp frm bl e c rs
      al = falloc fs
      al₀ = falloc fs₀
      R₀′ = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      lea = lea-slot 0
      mvi = mov-to-input
      sl₀ : AllocState.frame-slots al₀ ≡ FR
      sl₀ = trans (cong AllocState.frame-slots alE) (Run.slots Rn)
      -- ★ the arguments out, into the buffer
      lw : length as ≡ length ws
      lw = gets-len e as g
      bf : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots al₀) ≡ true
      bf j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym sl₀) (bufit j′ lt)
      rd₀ : Rd fs₀ as ws
      rd₀ = rd-same as ws rdE (gets-rd e as {ws} {fs} {proj₁ (walk (i ⨾ c))} g (λ n mn → mem-unionˡ n (useI i) _ (ua n mn)) (Run.names Rn))
      BW = toBuf-core 0 as ws mX fs₀ R₀ h₀ (fits fs₀ sl₀) bf (Data.Nat.Properties.≤-trans la (Data.Nat.Properties.n≤1+n B)) rd₀
      fsA = runS (toBuf 0 as) fs₀
      alA : falloc fsA ≡ al₀
      alA = BufW.alloc BW
      hA = BufW.runs BW
      g0 : (0 <ᵇ AllocState.frame-slots (falloc fsA)) ≡ true
      g0 = subst (λ q′ → (0 <ᵇ AllocState.frame-slots q′) ≡ true) (sym alA) (bf 0 (Data.Nat.s≤s Data.Nat.z≤n))
      -- ★ the area's address into `Input1`
      fsB = runS (callArea as) fs₀
      eqB : fsB ≡ straight-go mvi (straight-go lea fsA)
      eqB = trans (runS-++ (toBuf 0 as) (lea ∷ mvi ∷ []) fs₀)
                  (trans (run-cons lea (mvi ∷ []) fsA hA g0) (run-cons mvi [] (straight-go lea fsA) hA refl))
      FA : Flat fs₀ fsB (length (callArea as))
      FA = straight-flat (callArea as) fs₀ (λ _ → At-++ˡ image (fpc fs₀) (callArea as) _ at₁)
                         (++⁺ (toBuf-all LS 0 as) (st-load _ _ ∷ st-load _ _ ∷ [])) (++⁺ (toBuf-all LK 0 as) (kp-load _ _ ∷ kp-load _ _ ∷ []))
      hB : LocState.halted (floc fsB) ≡ false
      hB = trans (cong (λ z → LocState.halted (floc z)) eqB) hA
      alB = falloc fsB
      eAB : alB ≡ falloc fsA
      eAB = cong falloc eqB
      eBal : alB ≡ al₀
      eBal = trans eAB alA
      fB = cur alB
      ip : Registers.input1 (LocState.regs (floc fsB)) ≡ SV-Ptr (AtStack fB 0)
      ip = trans (cong (λ z → Registers.input1 (LocState.regs (floc z))) eqB) (cong (λ q′ → SV-Ptr (AtStack (cur q′) 0)) (sym eAB))
      pB : fpc fsB ≡ fpc fs₀ + length (callArea as)
      pB = Flat.e-pc FA hB
      fetch-cf : fetch image (fpc fsB) ≡ just callI
      fetch-cf = subst (λ p → fetch image p ≡ just callI) (trans (Data.Nat.Properties.+-identityʳ _) (sym pB))
                       (At-++ʳ image (fpc fs₀) (callArea as) _ at₁ 0 callI refl)
      RA = BufW.rel BW
      pubB : ∀ l → Pub l → readLoc (Mem.loc mX) l ≡ readLoc (floc fsB) l
      pubB (AtStack _ _) ()
      pubB (AtDynamic hl) pl = trans (MemRel.pub RA (AtDynamic hl) pl) (sym (cong (λ z → readLoc (floc z) (AtDynamic hl)) eqB))
      RB : MemRel B mX fsB
      RB = record { al-eq = trans (MemRel.al-eq RA) (sym eAB)
                  ; hlt-eq = trans (MemRel.hlt-eq RA) (sym (cong (λ z → LocState.halted (floc z)) eqB))
                  ; flt-eq = trans (MemRel.flt-eq RA) (sym (cong (λ z → LocState.faulted (floc z)) eqB))
                  ; lft-eq = trans (MemRel.lft-eq RA) (sym (cong (λ z → LocState.left (floc z)) eqB))
                  ; log-eq = trans (MemRel.log-eq RA) (sym (cong (λ z → LocState.ev-log (floc z)) eqB))
                  ; pub = pubB }
      -- the call instruction: the closure register and the heap as at the area's start
      exec-cf : flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB
      exec-cf = exe fsB (runS-fcl (callArea as) fs₀) (λ hl → trans (sym (pubB (AtDynamic hl) tt)) (MemRel.pub R₀ (AtDynamic hl) tt))
      -- the arguments where the callee reads them
      HB : Holds (floc fsB) fB 0 ws
      HB = subst (λ q′ → Holds (floc fsB) (cur q′) 0 ws) (sym eBal)
             (subst (λ z → Holds (floc z) (cur al₀) 0 ws) (sym eqB)
               (EP.holds-other Pc {floc fsA} {floc (straight-go mvi (straight-go lea fsA))} {calleeF Ce fB} 0 ws (λ _ _ _ → refl)
                               (λ q′ → ≺-irrefl (subst (_≺ fB) (trans q′ (sym (cong cur eBal))) (callee-≺ Ce fB))) (BufW.holds BW)))
      sl-al : AllocState.frame-slots alB ≡ FR
      sl-al = trans (cong AllocState.frame-slots eBal) sl₀
      wl : length ws ≤ AllocState.frame-slots alB
      wl = subst (length ws ≤_) (sym sl-al)
             (Data.Nat.Properties.≤-trans (subst (_≤ B) lw la)
               (Data.Nat.Properties.<⇒≤ (Data.Nat.Properties.<ᵇ⇒< B FR (subst Data.Bool.T (sym (bufit B (Data.Nat.Properties.n<1+n B))) tt))))
      -- ★ the call, the callee's entry
      EC = enter-core Ce mX fsB callI (sp ∷ st) hB fetch-cf exec-cf RB ip HB wl (gets-ns e as g (Run.ns Rn)) hnsX
      fsP = proj₁ (proj₂ EC)
      chP = proj₁ (proj₂ (proj₂ EC))
      K : EnterKeep Ce fsB fsP
      K = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ EC))))
      -- ★ the caller, suspended
      DS = defs-sep i c rs dI cp (Run.apartC Rn)
      KcA = keeps-cur (toBuf-all LK 0 as)
      g′ = calleeF Ce fB
      neB : ∀ f₁ → fB ≡ f₁ ⊎ fB ≺ f₁ → ¬ g′ ≡ f₁
      neB f₁ (inj₁ e₁) q′ = ≺-irrefl (subst (_≺ fB) (trans q′ (sym e₁)) (callee-≺ Ce fB))
      neB f₁ (inj₂ lt) q′ = ≺-irrefl (subst (_≺ f₁) q′ (≺-trans (callee-≺ Ce fB) lt))
      keepP : ∀ f₁ j₁ → ¬ g′ ≡ f₁ → LocState.stackMem (floc fsP) f₁ j₁ ≡ LocState.stackMem (floc fsA) f₁ j₁
      keepP f₁ j₁ ne = trans (EnterKeep.other K f₁ j₁ ne) (cong (λ z → LocState.stackMem (floc z) f₁ j₁) eqB)
      live : ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → memN n (proj₁ (walk (i ⨾ c))) ≡ true
      live n mn = mem-unionʳ n (useI i) (minusN (proj₁ (walk c)) (defI i)) (subst (λ d → memN n (minusN (proj₁ (walk c)) d) ≡ true) (sym dI) mn)
      nmS : ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → ∀ w → e n ≡ just w
          → LocState.stackMem (floc fsP) fB (suc (B + col n)) ≡ just w
      nmS n mn w en =
        trans (keepP fB (suc (B + col n)) (neB fB (inj₁ refl)))
              (subst (λ q′ → readLoc (floc fsA) (AtStack (cur q′) (suc (B + col n))) ≡ just w) (sym eAB)
                (trans (sym (cong (λ b′ → if b′ then (if reg-ok (LocState.regs (floc fsA)) (Gp (col n)) then just (readReg (LocState.regs (floc fsA)) (Gp (col n))) else nothing)
                                           else readLoc (floc fsA) (AtStack (cur (falloc fsA)) (suc (B + col n)))) (xc n mn)))
                       (trans (BufW.others BW (col n)) (trans (rdE (col n)) (Run.names Rn n (live n mn) w en)))))
      saved : SavedAt Pc sp fB (AllocState.frame-slots alB) (suc (fpc fsB)) fsP
      saved = record
        { fr-eq = fq ; sl-eq = sl-al ; nx = Run.nx Rn ; lab = Run.lab Rn
        ; fall = λ lt → subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                              (trans (cong (fpc fs₀ +_) (Data.List.Properties.length-++ (callArea as)))
                                (trans (sym (Data.Nat.Properties.+-assoc (fpc fs₀) (length (callArea as)) (suc (length (fromBuf 0 rs ++ R₀′)))))
                                  (trans (Data.Nat.Properties.+-suc (fpc fs₀ + length (callArea as)) (length (fromBuf 0 rs ++ R₀′)))
                                    (cong (λ p → suc p + length (fromBuf 0 rs ++ R₀′)) (sym pB)))))
                              (fall₁ lt)
        ; at = subst (λ p → At image (suc p) (fromBuf 0 rs ++ R₀′)) (sym pB)
                     (At-∷ image (fpc fs₀ + length (callArea as)) callI _ (At-++ʳ image (fpc fs₀) (callArea as) _ at₁))
        ; cross = xc ; names = nmS
        ; apartC = proj₂ (proj₂ DS) ; rsep = proj₁ DS ; rdist = proj₁ (proj₂ DS)
        ; D = Run.D Rn ; defd = subst (λ d → CD.codeD Pc (unionN d (Run.D Rn)) c ≡ true) dI (∧-r _ (Run.defd Rn))
        ; dfn = Run.dfn Rn ; ns = Run.ns Rn
        ; sblk = proj₁ pl ; spos = proj₁ (proj₂ pl) ; rbuf = proj₂ (proj₂ pl) }
      eqC : cur al ≡ fB
      eqC = sym (cong cur (trans eBal alE))
      eb : LocState.stackMem (floc fsP) (cur al) B ≡ LocState.stackMem (floc fs) (cur al) B
      eb = trans (keepP (cur al) B (neB (cur al) (inj₁ (sym eqC))))
                 (trans (subst (λ q′ → LocState.stackMem (floc fsA) q′ B ≡ LocState.stackMem (floc fs₀) q′ B) (cong cur alE)
                               (runS-slot B (toBuf 0 as) fs₀ KcA (freeB-run B (toBuf 0 as) (toBuf-freeB 0 as la) fs₀)))
                        (stE (cur al) B))
      ea : ∀ f₁ j₁ → cur al ≺ f₁ → LocState.stackMem (floc fsP) f₁ j₁ ≡ LocState.stackMem (floc fs) f₁ j₁
      ea f₁ j₁ lt = trans (keepP f₁ j₁ (neB f₁ (inj₂ (subst (_≺ f₁) eqC lt))))
                          (trans (runS-other (toBuf 0 as) fs₀ KcA (free-run (toBuf 0 as) (toBuf-free 0 as) fs₀) f₁ j₁
                                             (λ q′ → ≺-irrefl (subst (_≺ f₁) (trans (cong cur (sym alE)) q′) lt)))
                                 (stE f₁ j₁))
      rest : Chain fB B st (AllocState.saved-frames alB) (fret fsB) fsP
      rest = subst (λ q′ → Chain (cur q′) B st (AllocState.saved-frames q′) (fret fsB) fsP) (sym (trans eBal alE))
               (subst (λ rr → Chain (cur al) B st (AllocState.saved-frames al) rr fsP) (sym (trans (runS-fret (callArea as) fs₀) fretE))
                 (chain-keep eb ea Fr))
      frames′ : Frames (FunP.B (Callee.P Ce)) (sp ∷ st) fsP
      frames′ = frames-in Ce K saved rk rest
      chain = FlatSteps-++ (Flat.e-chain FA) chP
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (Flat.e-chain FA) chP))
              (Data.Nat.Properties.≤-trans (proj₁ (proj₂ (proj₂ (proj₂ EC)))) (Data.Nat.Properties.m≤n+m _ (chain-ctrls (Flat.e-chain FA))))

  ----------------------------------------------------------------------
  -- ★★★ `vcall`
  ----------------------------------------------------------------------

  joint-call : ∀ fn as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (vcall fn as rs ⨾ c) e m st) fs) (Fr : Frames B st fs)
             → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
             → (∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
             → RetOK fnc st
             → (Ce : Callee (e-fn fn) ws rs)
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → stepS VP (vstate frm bl (vcall fn as rs ⨾ c) e m st) ≡ called Ce frm bl e c rs m st
                 × CJ.Run (Callee.P Ce) (called Ce frm bl e c rs m st) fs′ × Frames (FunP.B (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                 × 1 ≤ chain-ctrls ch
  joint-call fn as rs c frm bl e m st fs {ws} Rn Fr g fq la pl xc rk Ce =
    proj₁ T , proj₁ (proj₂ T) , proj₁ (proj₂ (proj₂ T)) , v-eq , proj₂ (proj₂ (proj₂ T))
    where
      σ = vstate frm bl (vcall fn as rs ⨾ c) e m st
      R₀ = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      cf = instr-ctrl (c-call-fn fn)
      v-eq : stepS VP σ ≡ called Ce frm bl e c rs m st
      v-eq = trans (step-eq {σ} {maybe′ (λ ws′ → callS σ (findFn VP (e-fn fn)) ws′ c rs) (faultS σ) (gets e as)} refl (vm-runs Rn))
                   (trans (cong (maybe′ (λ ws′ → callS σ (findFn VP (e-fn fn)) ws′ c rs) (faultS σ)) g)
                          (cong (λ q′ → callS σ q′ ws c rs) (Callee.found Ce)))
      at₁ : At image (fpc fs) (callArea as ++ (cf ∷ (fromBuf 0 rs ++ R₀)))
      at₁ = subst (At image (fpc fs)) (Data.List.Properties.++-assoc (callArea as) (cf ∷ fromBuf 0 rs) R₀) (Run.at Rn)
      T = call-tail (vcall fn as rs) as rs c frm bl e m st fs Rn Fr refl refl (λ n mn → mn) g fq la pl xc rk Ce m fs cf
                    (Run.rel Rn) (Run.runs Rn) (Run.hns Rn) refl refl (λ _ _ → refl) (λ _ → refl) at₁
                    (λ lt → subst (λ t → fetch image (fpc fs + length t) ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                                  (Data.List.Properties.++-assoc (callArea as) (cf ∷ fromBuf 0 rs) R₀) (Run.fall Rn lt))
                    (λ fsB _ _ → cong (λ z → do-call-at z fsB) (Callee.entry Ce))

  ----------------------------------------------------------------------
  -- ★★★ `vcallc`: a closure's call — its code word read through the closure (both machines read the heap
  -- word `w` of the closure, the flat one through the closure register `fclosure` and `sucHL`), then a call
  ----------------------------------------------------------------------

  private
    -- the code word's address, as the flat machine forms it
    suc-off : ∀ hl w → 1 ≤ w → sucHL (offsetHL hl (w ∸ 1)) ≡ offsetHL hl w
    suc-off (heap-loc r o) (suc w′) _ = refl

    elwv-st : ∀ r mv (s : LocState FS) f j → LocState.stackMem (exec-load-with-value r mv s) f j ≡ LocState.stackMem s f j
    elwv-st r (just v) s f j = refl
    elwv-st r nothing  s f j = refl

    guard-st : ∀ b (s x : LocState FS) f j → LocState.stackMem x f j ≡ LocState.stackMem s f j
             → LocState.stackMem (reg-guard b s x) f j ≡ LocState.stackMem s f j
    guard-st true  s x f j e = e
    guard-st false s x f j e = refl

  -- `get Input1 x` keeps the stack
  get-stack : ∀ x fs f j → LocState.stackMem (floc (runS (get Input1 x ∷ []) fs)) f j ≡ LocState.stackMem (floc fs) f j
  get-stack x fs f j = go (LocState.halted (floc fs))
    where
      s = floc fs
      al = falloc fs
      ld : ∀ src → (∀ s′ → LocState.stackMem (load-src src Input1 s′ al) f j ≡ LocState.stackMem s′ f j)
         → LocState.stackMem (floc (flat-step-straight (instr-load src Input1) fs)) f j ≡ LocState.stackMem s f j
      ld src e = at (FlatMachine.gate-ok {FS} (instr-load src Input1) s al)
        where
          at : ∀ G → LocState.stackMem (floc (straight-at G (instr-load src Input1) fs)) f j ≡ LocState.stackMem s f j
          at true  = guard-st (AbstractExec.load-ok? {FS} src Input1 s) s (load-src src Input1 s al) f j (e s)
          at false = refl
      gt : ∀ b → LocState.stackMem (floc (flat-step-straight (if b then instr-load (s-reg (Gp (col x))) Input1
                                                               else instr-load (s-word (p-slot (suc (B + col x)))) Input1) fs)) f j
                 ≡ LocState.stackMem s f j
      gt true  = ld (s-reg (Gp (col x))) (λ _ → refl)
      gt false = ld (s-word (p-slot (suc (B + col x)))) (λ s′ → elwv-st Input1 (LocState.stackMem s′ (AllocState.current-frame al) (suc (B + col x))) s′ f j)
      go : ∀ b → LocState.stackMem (floc (if b then fs else flat-step-straight (get Input1 x) fs)) f j ≡ LocState.stackMem s f j
      go true  = refl
      go false = gt (col x <ᵇ k)

  -- a `get` is a load, whichever its form
  getQ : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ r n → Q (get r n)
  getQ {Q} q r n = go (col n <ᵇ k)
    where
      go : ∀ b → Q (if b then instr-load (s-reg (Gp (col n))) r else instr-load (s-word (p-slot (suc (B + col n)))) r)
      go true  = q _ _
      go false = q _ _

  joint-callc : ∀ x w as rs c frm bl e m st fs {ws} {hl ℓ}
                  (Rn : Run (vstate frm bl (vcallc x w as rs ⨾ c) e m st) fs) (Fr : Frames B st fs)
              → e x ≡ just (SV-Ptr (AtDynamic hl)) → 1 ≤ w
              → LocState.heapMem (floc fs) (offsetHL hl w) ≡ just (SV-Code ℓ)
              → in-block? (AllocState.block-size (falloc fs)) (AtDynamic (offsetHL hl (w ∸ 1))) ≡ true
              → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
              → (∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
              → RetOK fnc st
              → (Ce : Callee (e-thunk ℓ) ws rs)
              → let p = SV-Ptr (AtDynamic hl)
                    m₁ = mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Input1 p) Output (SV-Code ℓ) }) (Mem.alloc m) in
                Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → stepS VP (vstate frm bl (vcallc x w as rs ⨾ c) e m st) ≡ called Ce frm bl e c rs m₁ st
                  × CJ.Run (Callee.P Ce) (called Ce frm bl e c rs m₁ st) fs′ × Frames (FunP.B (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                  × 1 ≤ chain-ctrls ch
  joint-callc x w as rs c frm bl e m st fs {ws} {hl} {ℓ} Rn Fr ex w1 cw ib g fq la pl xc rk Ce =
    Flat.e-M F₀ + (1 + proj₁ T) , proj₁ (proj₂ T) , chain , v-eq , proj₁ (proj₂ (proj₂ (proj₂ T))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T))))
    , ctl
    where
      p = SV-Ptr (AtDynamic hl)
      rgm = LocState.regs (Mem.loc m)
      m₁ = mem (record (Mem.loc m) { regs = writeReg (writeReg rgm Input1 p) Output (SV-Code ℓ) }) (Mem.alloc m)
      σ = vstate frm bl (vcallc x w as rs ⨾ c) e m st
      R = Run.rel Rn
      h = Run.runs Rn
      R₀ = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      cc = instr-call-closure
      sv = instr-save-closure-reg
      kk = w ∸ 1
      ptr = SV-Ptr (AtDynamic (offsetHL hl kk))
      gI = get Input1 x
      aI = addr-at kk
      mvi = mov-to-input
      t₀ = gI ∷ aI ∷ mvi ∷ []
      -- ★ the VCode step: the code word through the closure, the callee found
      hwV : LocState.heapMem (Mem.loc m) (offsetHL hl w) ≡ just (SV-Code ℓ)
      hwV = trans (MemRel.pub R (AtDynamic (offsetHL hl w)) tt) cw
      sI = record (Mem.loc m) { regs = writeReg rgm Input1 p }
      m₁eq : Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (load-at w) (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p m) ≡ m₁
      m₁eq = cong (λ mv → mem (exec-load-with-value Output mv sI) (Mem.alloc m)) hwV
      K₁ : Mem → VState
      K₁ mm = maybe′ (λ ws′ → maybe′ (λ q′ → callS (record σ { vmem = mm }) (findFn VP q′) ws′ c rs) (faultS σ) (Machine.codeEntry {FS} {ℕ} Data.Nat._≟_ ldConst fr mm))
                     (faultS σ) (gets e as)
      Kp : StoredValue FS → VState
      Kp p′ = K₁ (Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (load-at w) (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p′ m))
      v-eq : stepS VP σ ≡ called Ce frm bl e c rs m₁ st
      v-eq = trans (step-eq {σ} {Step.use {FS} {ℕ} Data.Nat._≟_ ldConst e x m Kp (λ m′ → record σ { vmem = m′ })} refl (vm-runs Rn))
               (trans (cong (maybe′ Kp (record σ { vmem = Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m })) ex)
                 (trans (cong K₁ m₁eq)
                   (trans (cong (maybe′ (λ ws′ → callS (record σ { vmem = m₁ }) (findFn VP (e-thunk ℓ)) ws′ c rs) (faultS σ)) g)
                          (cong (λ q′ → callS (record σ { vmem = m₁ }) q′ ws c rs) (Callee.found Ce)))))
      -- ★ the flat machine: the closure into `Input1`, the code word's address, into `Input1`
      at₀ : At image (fpc fs) (t₀ ++ (sv ∷ ((callArea as ++ (cc ∷ fromBuf 0 rs)) ++ R₀)))
      at₀ = Run.at Rn
      mx : memN x (proj₁ (walk (vcallc x w as rs ⨾ c))) ≡ true
      mx = mem-unionˡ x (x ∷ as) _ (cong (Data.Bool._∨ memN x as) (refl-ᵇ x))
      M₀ : Mid m fs fs 0
      M₀ = record { rel = R ; win = λ i () ; others = λ _ → refl ; alloc = refl ; runs = h }
      GI = get-in x p M₀ (fits fs (Run.slots Rn) x) (Run.names Rn x mx p ex)
      fs₁ = runS (gI ∷ []) fs
      M₁ = proj₁ GI
      s₁ = floc fs₁
      rg₁ = LocState.regs s₁
      al₁ = falloc fs₁
      aM : al₁ ≡ falloc fs
      aM = Mid.alloc M₁
      h₁ : LocState.halted s₁ ≡ false
      h₁ = Mid.runs M₁
      ip₁ : readReg rg₁ Input1 ≡ p
      ip₁ = sym (proj₂ GI)
      ib₁ : in-block? (AllocState.block-size al₁) (AtDynamic (offsetHL hl kk)) ≡ true
      ib₁ = subst (λ q′ → in-block? (AllocState.block-size q′) (AtDynamic (offsetHL hl kk)) ≡ true) (sym aM) ib
      fs₂ : FlatState
      fs₂ = record fs₁ { floc = record s₁ { regs = writeReg rg₁ Output ptr } ; fpc = suc (fpc fs₁) }
      eqA : straight-go aI fs₁ ≡ fs₂
      eqA = trans (cong (λ v → record fs₁ { floc = exec-addr-at-resolved Output (AllocState.block-size al₁) kk (heap-gate (sv-as-loc v)) s₁ ; fpc = suc (fpc fs₁) }) ip₁)
                  (cong (λ b → record fs₁ { floc = exec-addr-in-block Output b (AtDynamic (offsetHL hl kk)) s₁ ; fpc = suc (fpc fs₁) }) ib₁)
      fs₃ = straight-go mvi fs₂
      eqT : runS t₀ fs ≡ fs₃
      eqT = trans (runS-++ (gI ∷ []) (aI ∷ mvi ∷ []) fs)
                  (trans (run-cons aI (mvi ∷ []) fs₁ h₁ refl) (trans (cong (runS (mvi ∷ [])) eqA) (run-cons mvi [] fs₂ h₁ refl)))
      F₀ : Flat fs (runS t₀ fs) 3
      F₀ = straight-flat t₀ fs (λ _ → At-++ˡ image (fpc fs) t₀ _ at₀)
                         (getQ {Straight} st-load Input1 x ∷ st-load _ _ ∷ st-load _ _ ∷ []) (getQ {Keeps} kp-load Input1 x ∷ kp-load _ _ ∷ kp-load _ _ ∷ [])
      pc₃ : fpc fs₃ ≡ fpc fs + 3
      pc₃ = trans (sym (cong fpc eqT)) (Flat.e-pc F₀ (trans (cong (λ z → LocState.halted (floc z)) eqT) h₁))
      -- ★ the closure register: the code word's address
      fs₄ = do-save-closure fs₃
      fetch-sv : fetch image (fpc fs₃) ≡ just sv
      fetch-sv = subst (λ q′ → fetch image q′ ≡ just sv) (trans (Data.Nat.Properties.+-identityʳ _) (sym pc₃))
                       (At-++ʳ image (fpc fs) t₀ _ at₀ 0 sv refl)
      ch₄ : FlatSteps image 1 fs₃ fs₄
      ch₄ = (h₁ , fetch-sv) ∷ []
      -- ★ from the area on, as a function's call
      -- the label after the code: past the closure's own setup
      Y₀ = (callArea as ++ (cc ∷ fromBuf 0 rs)) ++ R₀
      fall₄ : Run.nx Rn < nb → fetch image (fpc fs₄ + length (callArea as ++ (cc ∷ (fromBuf 0 rs ++ R₀))))
                               ≡ just (instr-ctrl (c-label (lab (Run.nx Rn))))
      fall₄ lt = subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                       (trans (sym (Data.Nat.Properties.+-assoc (fpc fs) 4 (length Y₀)))
                         (trans (cong (_+ length Y₀) (Data.Nat.Properties.+-suc (fpc fs) 3))
                           (trans (cong (λ q′ → suc q′ + length Y₀) (sym pc₃))
                             (cong (λ t → suc (fpc fs₃) + length t) (Data.List.Properties.++-assoc (callArea as) (cc ∷ fromBuf 0 rs) R₀)))))
                       (Run.fall Rn lt)
      at₄ : At image (fpc fs₄) (callArea as ++ (cc ∷ (fromBuf 0 rs ++ R₀)))
      at₄ = subst (λ q′ → At image (suc q′) (callArea as ++ (cc ∷ (fromBuf 0 rs ++ R₀)))) (sym pc₃)
              (subst (At image (suc (fpc fs + 3))) (Data.List.Properties.++-assoc (callArea as) (cc ∷ fromBuf 0 rs) R₀)
                (At-∷ image (fpc fs + 3) sv _ (At-++ʳ image (fpc fs) t₀ _ at₀)))
      R₁ = Mid.rel M₁
      rgF = writeReg (writeReg rg₁ Output ptr) Input1 ptr
      R₄′ : MemRel B (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p m) fs₄
      R₄′ = P.At.rel-keep ldConst k ro B col (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p m) fs₁ R₁ h₁ 0 p fs₄ refl refl refl refl refl
                        (λ l _ → P.rd-regs ldConst k ro B col s₁ rgF l)
      R₄ : MemRel B m₁ fs₄
      R₄ = P.rel-regs ldConst k ro B col (writeReg (writeReg rgm Input1 p) Output (SV-Code ℓ)) R₄′
      hw₁ : LocState.heapMem s₁ (offsetHL hl w) ≡ just (SV-Code ℓ)
      hw₁ = trans (sym (MemRel.pub R₁ (AtDynamic (offsetHL hl w)) tt)) hwV
      exe : ∀ fsB → FlatState.fclosure fsB ≡ FlatState.fclosure fs₄ → (∀ hl′ → LocState.heapMem (floc fsB) hl′ ≡ LocState.heapMem (floc fs₄) hl′)
          → flat-exec-instr cc image fsB ≡ do-call-at (just (Callee.j Ce)) fsB
      exe fsB fcl hp =
        trans (cong (λ v → FlatMachine.do-call-sv {FS} image v fsB) fcl)
              (trans (cong (λ mv → FlatMachine.do-call-code {FS} image mv fsB)
                           (trans (hp (sucHL (offsetHL hl kk))) (trans (cong (LocState.heapMem s₁) (suc-off hl w w1)) hw₁)))
                     (cong (λ z → do-call-at z fsB) (Callee.entry Ce)))
      T = call-tail (vcallc x w as rs) as rs c frm bl e m st fs Rn Fr refl refl (λ n mn → ∨-l (n Data.Nat.≡ᵇ x) mn) g fq la pl xc rk Ce
                    m₁ fs₄ cc R₄ h₁ (Run.hns Rn) aM (runS-fret (gI ∷ []) fs) (λ f₁ j₁ → get-stack x fs f₁ j₁)
                    (λ c′ → Mid.others M₁ c′) at₄ fall₄ exe
      chain = FlatSteps-++ (subst (λ z → FlatSteps image (Flat.e-M F₀) fs z) eqT (Flat.e-chain F₀))
                           (FlatSteps-++ ch₄ (proj₁ (proj₂ (proj₂ T))))
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (subst (λ z → FlatSteps image (Flat.e-M F₀) fs z) eqT (Flat.e-chain F₀)) (FlatSteps-++ ch₄ (proj₁ (proj₂ (proj₂ T))))))
              (Data.Nat.Properties.≤-trans
                (subst (1 ≤_) (sym (chain-ctrls-++ ch₄ (proj₁ (proj₂ (proj₂ T))))) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T))))))
                (Data.Nat.Properties.m≤n+m _ _))
