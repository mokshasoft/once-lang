-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitEnter — plan 0.159 R4 (g) (D574): ★ A CALL'S ENTRY,
-- against the flat machine — the callee's parameters in.
--
-- A call writes its arguments into the caller's buffer (`toBuf 0 as`), puts
-- the buffer's address in `Input1` and calls. The callee's entry keeps that
-- address (`mov-to-output`, `store-at-slot B`) and loads each parameter's word
-- through `Input1` (`paramsIn 0 ps`): a load of the caller's frame — the saved
-- frame on top, inside the window (`EmitRet.win-saved`) — into the
-- parameter's colour (a register, or a slot of the callee's frame through
-- `Output`). `param1-core` is one such load, `paramsIn-core` all of them: the
-- names' chain (`Sets.Chain`, as `fromBuf-core` gives it), the relation, the
-- allocator and `Input1` kept, and every frame but the callee's kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.EmitEnter (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode fmt using (module Step)
import Once.LinCore.VEmit
open import Once.LinCore.EmitFlat {FS} using (runS; runS-++)
open import Once.LinCore.EmitLit fmt {FS} using (Pub; module Rel; stack-same; stack-other)
open import Once.LinCore.EmitPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.EmitBuf fmt {FS} using (Holds)
open import Once.LinCore.EmitNames fmt using (module Sets)
open import Once.LinCore.EmitFrames {FS} using (Other; Free; FreeB)
open import Once.LinCore.Moves {FS} using (store-frame)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open ExecFinal {FS} using (in-window; live-frames; exec-load-with-value; exec-load-at-resolved; frame-gate; stack-gate)
open AbstractExec {FS} using (load-src; reg-guard)
open FrameSemantics FS using (Frame)

module EnterStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k B col using (FitsC; rd-regs; module At; Post)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (paramsIn)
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
              → ParW m fs (runS (InFun.into owner B fb col n (s-word (p-at Input1 j))) fs) n x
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
          (sym (runS-++ (InFun.into owner B fb col p (s-word (p-at Input1 j))) (paramsIn (suc j) ps) fs))
          ((fs₁ , (Post.at-d (ParW.post Wp) , Post.others (ParW.post Wp)) , proj₁ IH)
           , proj₁ (proj₂ IH) , proj₁ (proj₂ (proj₂ IH)) , trans (proj₁ (proj₂ (proj₂ (proj₂ IH)))) ea
           , trans (proj₂ (proj₂ (proj₂ (proj₂ IH)))) (ParW.in1 Wp))
    where
      lt₀ : j < j + length (x ∷ xs)
      lt₀ = subst (j <_) (sym (Data.Nat.Properties.+-suc j (length xs))) (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length xs)))
      Wp = param1-core p j x m fs f R h (F p) ip (win j lt₀) hx
      fs₁ = runS (InFun.into owner B fb col p (s-word (p-at Input1 j))) fs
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
module ToBufFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (toBuf)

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

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Data.Maybe using (maybe′)
open import Once.LinCore.VCode fmt using (module Machine; VFun; module VFun; VBlock; VCode; vcall; _⨾_)
import Data.List.Properties
import Data.Bool
import Data.Bool.ListAction
open import Once.LinCore.VAlloc fmt using (memN; minusN; unionN; module Walk)
open import Once.LinCore.VCheck fmt using (apart; module Defd)
open import Once.LinCore.EmitNames fmt using (module OnWalk; mem-unionˡ; mem-unionʳ; ∧-r)
open import Once.LinCore.EmitJoint fmt {FS} using (module Joint; Keeps; kp-load; kp-store; keeps-of)
open import Once.LinCore.EmitFlat {FS} using (At; At-++ˡ; At-++ʳ; At-∷; Straight; st-load; st-store; st-sigop)
open import Once.LinCore.EmitBuf fmt {FS} using (module BufStep)
open import Once.LinCore.EmitOp fmt {FS} using (module OpStep)
open import Once.LinCore.EmitVop fmt {FS} using (module VopStep)
open import Once.LinCore.EmitCall fmt {FS} using (module Calls)
open import Once.LinCore.EmitRet fmt {FS} using (win-saved; keeps-cur)
open import Once.LinCore.EmitFrames {FS} using (KeepsCur; runS-other; runS-slot; runS-fret; free-run; freeB-run)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (fetch; flat-exec-instr; do-call-at; find-fn; enter-call; grow-frame; do-thunk; straight-go)

module JointCall (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (LI Pm ps : ℕ → List ℕ)
                 (image : AbstractTrace) (FR : ℕ)
                 (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                 (slfit : ∀ n → (col n <ᵇ k) ≡ false → (suc (B + col n) <ᵇ FR) ≡ true)
                 (bufit : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; callS; faultS; findFn; Susp; susp; enterM; ∅)
  open Joint ldConst fr VP k B owner fb col LI Pm ps image FR gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; step-eq; vm-runs)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open OpStep ldConst k B owner fb col using (LSQ; toBuf-all; gets-rd; gets-len)
  open VopStep ldConst k B owner fb col using (gets-ns)
  open BufStep ldConst k B owner fb col using (Rd; BufW; module BufW; toBuf-core)
  open ToBufFrames ldConst k B owner fb col using (toBuf-free; toBuf-freeB)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (callArea; fromBuf; codeC; toBuf)
  open Calls ldConst fr k image using (FunP; module FunP; SavedAt; Chain; above; Frames; chain-keep)
  open Walk LI Pm using (walk)
  open OnWalk LI Pm col using (defs-sep)
  open FrameSemantics FS using (_≺_; ≺-irrefl; ≺-trans; shift-frame; shift-≺; shift-below)
  open FlatState using (fret)
  open FlatStepsAPI {FS} using ([]; _∷_)

  LS : LSQ Straight
  LS = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LK : LSQ Keeps
  LK = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  -- the callee's side, under its own parameters
  module CJ (P : FunP) = Joint ldConst fr VP k (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P)
  module CO (P : FunP) = OpStep ldConst k (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P)
  module CN (P : FunP) = Names k (FunP.B P)
  module CS (P : FunP) = Sets {FlatState} {StoredValue FS} (CN.rdC P) (FunP.col P)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P)
  module CW (P : FunP) = Walk (FunP.LI P) (FunP.Pm P)
  module CD (P : FunP) = Defd (FunP.LI P) (FunP.Pm P)
  module EP (P : FunP) = EnterStep ldConst k (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P)

  -- the caller's own parameters
  Pc : FunP
  Pc = record { B = B ; fb = fb ; FR = FR ; owner = owner ; col = col ; LI = LI ; Pm = Pm ; ps = ps
              ; gpfit = gpfit ; slfit = slfit ; bufit = bufit }

  -- ★ the function called (for review: what the program's layout and the checker give)
  record Callee (fn : CanonicalName) (ws : List (StoredValue FS)) : Set where
    field
      F     : VFun ℕ
      P     : FunP
      j     : ℕ
      o     : EntryId
      labE  : ℕ
      found : findFn VP (e-fn fn) ≡ just F
      entry : find-fn image fn ≡ just j
      frF   : fr F ≡ FunP.FR P
      code  : At image j (instr-ctrl (c-entry o (FunP.FR P)) ∷ mov-to-output ∷ store-at-slot (FunP.B P)
                          ∷ CE.paramsIn P 0 (VFun.params F) ++ proj₁ (CE.codeC P (FunP.ps P) labE (VFun.entry F)))
      arity : length (VFun.params F) ≡ length ws
      pdist : ∀ d d′ → memN d (VFun.params F) ≡ true → memN d′ (VFun.params F) ≡ true → d′ ≢ d → FunP.col P d′ ≢ FunP.col P d
      apE   : apart (FunP.col P) (proj₂ (CW.walk P (VFun.entry F))) ≡ true
      dfE   : CD.codeD P (VFun.params F) (VFun.entry F) ≡ true

  -- the state the VCode machine calls into: the callee's entry, the caller suspended
  called : ∀ {fn ws} → Callee fn ws → ℕ → List (VBlock ℕ) → Env → VCode ℕ → List ℕ → Mem → List Susp → VState
  called {fn} {ws} Ce frm bl e c rs m st =
    vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m) (susp frm bl e c rs ∷ st)
    where open Callee Ce using (F)

  joint-call : ∀ fn as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (vcall fn as rs ⨾ c) e m st) fs) (Fr : Frames B st fs)
             → gets e as ≡ just ws → frm ≡ FR → length as ≤ B
             → (∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
             → (Ce : Callee fn ws)
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → stepS VP (vstate frm bl (vcall fn as rs ⨾ c) e m st) ≡ called Ce frm bl e c rs m st
                 × CJ.Run (Callee.P Ce) (called Ce frm bl e c rs m st) fs′ × Frames (FunP.B (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                 × 1 ≤ chain-ctrls ch
  joint-call fn as rs c frm bl e m st fs {ws} Rn Fr g fq la xc Ce =
    Flat.e-M FA + (2 + CJ.Flat.e-M {P′} FE) , fsP , chain , v-eq , run′ , frames′ , ctl
    where
      open Callee Ce using (F; j; o; labE)
      P′ = Callee.P Ce
      B′ = FunP.B P′
      FR′ = FunP.FR P′
      col′ = FunP.col P′
      prs = VFun.params F
      codeE = proj₁ (CE.codeC P′ (FunP.ps P′) labE (VFun.entry F))
      σ = vstate frm bl (vcall fn as rs ⨾ c) e m st
      sp = susp frm bl e c rs
      R = Run.rel Rn
      h = Run.runs Rn
      al = falloc fs
      R₀ = proj₁ (codeC ps (Run.lab Rn) c)
      cf = instr-ctrl (c-call-fn fn)
      ce = instr-ctrl (c-entry o FR′)
      lea = lea-slot 0
      mvi = mov-to-input
      mvo = mov-to-output
      sto = store-at-slot B′
      pIn = CE.paramsIn P′ 0 prs
      tE = mvo ∷ sto ∷ pIn
      t≢f : true ≡ false → ⊥
      t≢f ()
      -- ★ the VCode step
      v-eq : stepS VP σ ≡ called Ce frm bl e c rs m st
      v-eq = trans (step-eq {σ} {maybe′ (λ ws′ → callS σ (findFn VP (e-fn fn)) ws′ c rs) (faultS σ) (gets e as)} refl (vm-runs Rn))
                   (trans (cong (maybe′ (λ ws′ → callS σ (findFn VP (e-fn fn)) ws′ c rs) (faultS σ)) g)
                          (cong (λ q → callS σ q ws c rs) (Callee.found Ce)))
      -- the caller's code: the area, the call, its tail
      at₁ : At image (fpc fs) (callArea as ++ (cf ∷ (fromBuf 0 rs ++ R₀)))
      at₁ = subst (At image (fpc fs)) (Data.List.Properties.++-assoc (callArea as) (cf ∷ fromBuf 0 rs) R₀) (Run.at Rn)
      -- ★ the arguments out, into the buffer
      lw : length as ≡ length ws
      lw = gets-len e as g
      bf : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots al) ≡ true
      bf j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym (Run.slots Rn)) (bufit j′ lt)
      rd₀ : Rd fs as ws
      rd₀ = gets-rd e as {ws} {fs} {proj₁ (walk (vcall fn as rs ⨾ c))} g (λ n mn → mem-unionˡ n as _ mn) (Run.names Rn)
      BW = toBuf-core 0 as ws m fs R h (fits fs (Run.slots Rn)) bf (Data.Nat.Properties.≤-trans la (Data.Nat.Properties.n≤1+n B)) rd₀
      fsA = runS (toBuf 0 as) fs
      alA : falloc fsA ≡ al
      alA = BufW.alloc BW
      hA = BufW.runs BW
      g0 : (0 <ᵇ AllocState.frame-slots (falloc fsA)) ≡ true
      g0 = subst (λ q → (0 <ᵇ AllocState.frame-slots q) ≡ true) (sym alA) (bf 0 (Data.Nat.s≤s Data.Nat.z≤n))
      -- ★ the area's address into `Input1`
      fsB = runS (callArea as) fs
      eqB : fsB ≡ straight-go mvi (straight-go lea fsA)
      eqB = trans (runS-++ (toBuf 0 as) (lea ∷ mvi ∷ []) fs)
                  (trans (run-cons lea (mvi ∷ []) fsA hA g0) (run-cons mvi [] (straight-go lea fsA) hA refl))
      FA : Flat fs fsB (length (callArea as))
      FA = straight-flat (callArea as) fs (λ _ → At-++ˡ image (fpc fs) (callArea as) _ at₁)
                         (++⁺ (toBuf-all LS 0 as) (st-load _ _ ∷ st-load _ _ ∷ [])) (++⁺ (toBuf-all LK 0 as) (kp-load _ _ ∷ kp-load _ _ ∷ []))
      hB : LocState.halted (floc fsB) ≡ false
      hB = trans (cong (λ z → LocState.halted (floc z)) eqB) hA
      alB = falloc fsB
      eAB : alB ≡ falloc fsA
      eAB = cong falloc eqB
      eBal : alB ≡ al
      eBal = trans eAB alA
      fB = cur alB
      ip : Registers.input1 (LocState.regs (floc fsB)) ≡ SV-Ptr (AtStack fB 0)
      ip = trans (cong (λ z → Registers.input1 (LocState.regs (floc z))) eqB) (cong (λ q → SV-Ptr (AtStack (cur q) 0)) (sym eAB))
      pB : fpc fsB ≡ fpc fs + length (callArea as)
      pB = Flat.e-pc FA hB
      -- ★ the call, then the callee's entry
      fetch-cf : fetch image (fpc fsB) ≡ just cf
      fetch-cf = subst (λ p → fetch image p ≡ just cf) (trans (Data.Nat.Properties.+-identityʳ _) (sym pB))
                       (At-++ʳ image (fpc fs) (callArea as) _ at₁ 0 cf refl)
      fsC : FlatState
      fsC = record fsB { falloc = enter-call alB ; fret = suc (fpc fsB) ∷ fret fsB ; flink = just (suc (fpc fsB)) ; fpc = j }
      exec-cf : flat-exec-instr cf image fsB ≡ fsC
      exec-cf = cong (λ z → do-call-at z fsB) (Callee.entry Ce)
      fsD = do-thunk FR′ fsC
      fetch-ce : fetch image j ≡ just ce
      fetch-ce = subst (λ p → fetch image p ≡ just ce) (Data.Nat.Properties.+-identityʳ j) (Callee.code Ce 0 ce refl)
      ch₂ : FlatSteps image 2 fsB fsD
      ch₂ = (hB , fetch-cf) ∷ subst (λ z → FlatSteps image 1 z fsD) (sym exec-cf) ((hB , fetch-ce) ∷ [])
      -- ★ the callee keeps the address (its slot `B′`) and takes its parameters in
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
      g′ = shift-frame (shift-frame fB 1) FR′
      lt′ : g′ ≺ fB
      lt′ = shift-below FR′ (shift-≺ fB 1 (Data.Nat.s≤s Data.Nat.z≤n))
      neP : ¬ g′ ≡ fB
      neP q = ≺-irrefl (subst (_≺ fB) q lt′)
      sX = floc (straight-go mvo fsD)
      oth : Other g′ (floc fsB) (floc fsE)
      oth g₁ j₁ ne = trans (store-frame sX g′ B′ _ g₁ j₁ ne) (clear-other (LocState.stackMem (floc fsB)) g′ FR′ g₁ j₁ ne)
      slotE : LocState.stackMem (floc fsE) g′ B′ ≡ just (SV-Ptr (AtStack fB 0))
      slotE = trans (stack-same sX g′ B′ _) (cong just ip)
      -- the relation, into the callee's frame
      m′ = enterM FR′ m
      RA = BufW.rel BW
      hl-eq : LocState.halted (floc fsB) ≡ LocState.halted (floc fsA)
      hl-eq = cong (λ z → LocState.halted (floc z)) eqB
      pubE : ∀ l → Pub l → readLoc (Mem.loc m′) l ≡ readLoc (floc fsE) l
      pubE (AtStack _ _) ()
      pubE (AtDynamic hl) pl = trans (MemRel.pub RA (AtDynamic hl) pl) (sym (cong (λ z → readLoc (floc z) (AtDynamic hl)) eqB))
      RE : MemRel B′ m′ fsE
      RE = record { al-eq = cong (λ q → grow-frame FR′ (enter-call q)) (trans (MemRel.al-eq RA) (sym eAB))
                  ; hlt-eq = trans (MemRel.hlt-eq RA) (sym hl-eq)
                  ; flt-eq = trans (MemRel.flt-eq RA) (sym (cong (λ z → LocState.faulted (floc z)) eqB))
                  ; lft-eq = trans (MemRel.lft-eq RA) (sym (cong (λ z → LocState.left (floc z)) eqB))
                  ; log-eq = trans (MemRel.log-eq RA) (sym (cong (λ z → LocState.ev-log (floc z)) eqB))
                  ; pub = pubE }
      -- the arguments where the callee reads them
      HB : Holds (floc fsB) fB 0 ws
      HB = subst (λ q → Holds (floc fsB) (cur q) 0 ws) (sym eBal)
             (subst (λ z → Holds (floc z) (cur al) 0 ws) (sym eqB)
               (EP.holds-other Pc {floc fsA} {floc (straight-go mvi (straight-go lea fsA))} {g′} 0 ws (λ _ _ _ → refl) (λ q → neP (trans q (sym (cong cur eBal)))) (BufW.holds BW)))
      HE : Holds (floc fsE) fB 0 ws
      HE = EP.holds-other P′ {floc fsB} {floc fsE} 0 ws oth neP HB
      sl-al : AllocState.frame-slots alB ≡ FR
      sl-al = trans (cong AllocState.frame-slots eBal) (Run.slots Rn)
      winP : ∀ j′ → j′ < 0 + length ws → in-window (live-frames (falloc fsE)) fB (j′ + 0) ≡ true
      winP j′ lt = win-saved (falloc fsE) fB (AllocState.frame-slots alB) (AllocState.saved-frames alB) (j′ + 0) refl neP
                     (subst (_< AllocState.frame-slots alB) (sym (Data.Nat.Properties.+-identityʳ j′))
                       (subst (j′ <_) (sym sl-al)
                         (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans (subst (_≤ B) lw la)
                           (Data.Nat.Properties.<⇒≤ (Data.Nat.Properties.<ᵇ⇒< B FR (subst Data.Bool.T (sym (bufit B (Data.Nat.Properties.n<1+n B))) tt)))))))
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
      -- ★ the callee's names: its parameters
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
      run″ : CJ.Run P′ (vstate FR′ (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM FR′ m) (sp ∷ st)) fsP′
      run″ = record
        { rel    = proj₁ (proj₂ PI)
        ; runs   = hP′
        ; slots  = cong AllocState.frame-slots aP
        ; names  = namesE
        ; apartC = Callee.apE Ce
        ; D      = prs
        ; defd   = Callee.dfE Ce
        ; dfn    = λ n mn → CO.sets-def P′ ∅ prs ws n (Data.Nat.Properties.≤-reflexive (Callee.arity Ce)) mn
        ; ns     = CO.sets-ns P′ ∅ prs ws (λ n w ()) (gets-ns e as g (Run.ns Rn))
        ; hns    = Run.hns Rn
        ; lab    = labE
        ; at     = subst (λ z → At image (fpc z) codeE) eqP
                         (subst (λ p → At image p codeE) (sym (CJ.Flat.e-pc {P′} FE hP)) (At-++ʳ image (suc j) tE codeE at₂)) }
      -- ★ the caller, suspended
      DS = defs-sep (vcall fn as rs) c rs refl refl (Run.apartC Rn)
      neA : ¬ g′ ≡ cur al
      neA q = neP (trans q (sym (cong cur eBal)))
      KcA = keeps-cur (toBuf-all LK 0 as)
      stB : ∀ f₁ j₁ → LocState.stackMem (floc fsB) f₁ j₁ ≡ LocState.stackMem (floc fsA) f₁ j₁
      stB f₁ j₁ = cong (λ z → LocState.stackMem (floc z) f₁ j₁) eqB
      -- a cell of a frame but the callee's, as at the call
      keepP : ∀ f₁ j₁ → ¬ g′ ≡ f₁ → LocState.stackMem (floc fsP′) f₁ j₁ ≡ LocState.stackMem (floc fsA) f₁ j₁
      keepP f₁ j₁ ne = trans (othP f₁ j₁ ne) (trans (oth f₁ j₁ ne) (stB f₁ j₁))
      nmS : ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → ∀ w → e n ≡ just w
          → LocState.stackMem (floc fsP′) fB (suc (B + col n)) ≡ just w
      nmS n mn w en =
        trans (keepP fB (suc (B + col n)) neP)
              (subst (λ q → readLoc (floc fsA) (AtStack (cur q) (suc (B + col n))) ≡ just w) (sym eAB)
                (trans (sym (cong (λ b′ → if b′ then (if reg-ok (LocState.regs (floc fsA)) (Gp (col n)) then just (readReg (LocState.regs (floc fsA)) (Gp (col n))) else nothing)
                                           else readLoc (floc fsA) (AtStack (cur (falloc fsA)) (suc (B + col n)))) (xc n mn)))
                       (trans (BufW.others BW (col n)) (Run.names Rn n (mem-unionʳ n as (minusN (proj₁ (walk c)) rs) mn) w en))))
      saved : SavedAt Pc sp fB (AllocState.frame-slots alB) (suc (fpc fsB)) fsP′
      saved = record
        { fr-eq = fq ; sl-eq = sl-al ; lab = Run.lab Rn
        ; at = subst (λ p → At image (suc p) (fromBuf 0 rs ++ R₀)) (sym pB)
                     (At-∷ image (fpc fs + length (callArea as)) cf _ (At-++ʳ image (fpc fs) (callArea as) _ at₁))
        ; cross = xc ; names = nmS
        ; apartC = proj₂ (proj₂ DS) ; rsep = proj₁ DS ; rdist = proj₁ (proj₂ DS)
        ; D = Run.D Rn ; defd = ∧-r (Data.Bool.ListAction.all (λ x → memN x (Run.D Rn)) as) (Run.defd Rn)
        ; dfn = Run.dfn Rn ; ns = Run.ns Rn }
      eb : LocState.stackMem (floc fsP′) (cur al) B ≡ LocState.stackMem (floc fs) (cur al) B
      eb = trans (keepP (cur al) B neA) (runS-slot B (toBuf 0 as) fs KcA (freeB-run B (toBuf 0 as) (toBuf-freeB 0 as la) fs))
      ea : ∀ f₁ j₁ → cur al ≺ f₁ → LocState.stackMem (floc fsP′) f₁ j₁ ≡ LocState.stackMem (floc fs) f₁ j₁
      ea f₁ j₁ lt = trans (keepP f₁ j₁ (λ q → ≺-irrefl (subst (_≺ f₁) q (≺-trans (subst (g′ ≺_) (cong cur eBal) lt′) lt))))
                          (runS-other (toBuf 0 as) fs KcA (free-run (toBuf 0 as) (toBuf-free 0 as) fs) f₁ j₁
                                      (λ q → ≺-irrefl (subst (cur al ≺_) (sym q) lt)))
      rest : Chain fB B st (AllocState.saved-frames alB) (fret fsB) fsP′
      rest = subst (λ q → Chain (cur q) B st (AllocState.saved-frames q) (fret fsB) fsP′) (sym eBal)
               (subst (λ rr → Chain (cur al) B st (AllocState.saved-frames al) rr fsP′) (sym (runS-fret (callArea as) fs))
                 (chain-keep eb ea Fr))
      slotP : LocState.stackMem (floc fsP′) g′ B′ ≡ just (SV-Ptr (AtStack fB 0))
      slotP = trans (runS-slot B′ pIn fsE Kc (freeB-run B′ pIn (EP.paramsIn-freeB P′ 0 prs) fsE)) slotE
      chainE : Chain g′ B′ (sp ∷ st) ((fB , AllocState.frame-slots alB) ∷ AllocState.saved-frames alB) (suc (fpc fsB) ∷ fret fsB) fsP′
      chainE = above Pc lt′ slotP saved rest
      frames″ : Frames B′ (sp ∷ st) fsP′
      frames″ = subst (λ q → Chain (AllocState.current-frame q) B′ (sp ∷ st) (AllocState.saved-frames q) (fret fsP′) fsP′) (sym aP)
                  (subst (λ rr → Chain g′ B′ (sp ∷ st) ((fB , AllocState.frame-slots alB) ∷ AllocState.saved-frames alB) rr fsP′)
                         (sym (runS-fret pIn fsE)) chainE)
      -- ★ at the end of the chain
      run′ : CJ.Run P′ (called Ce frm bl e c rs m st) fsP
      run′ = subst (λ z → CJ.Run P′ (called Ce frm bl e c rs m st) z) (sym eqP)
               (subst (λ b → CJ.Run P′ (vstate b (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM b m) (sp ∷ st)) fsP′) (sym (Callee.frF Ce)) run″)
      frames′ : Frames B′ (sp ∷ st) fsP
      frames′ = subst (Frames B′ (sp ∷ st)) (sym eqP) frames″
      chain = FlatSteps-++ (Flat.e-chain FA) (FlatSteps-++ ch₂ (CJ.Flat.e-chain {P′} FE))
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (Flat.e-chain FA) (FlatSteps-++ ch₂ (CJ.Flat.e-chain {P′} FE))))
              (Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (chain-ctrls-++ ch₂ (CJ.Flat.e-chain {P′} FE))) (Data.Nat.s≤s Data.Nat.z≤n))
                                           (Data.Nat.Properties.m≤n+m _ (chain-ctrls (Flat.e-chain FA))))
