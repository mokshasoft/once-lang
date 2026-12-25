-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssembleWords — plan 0.159 R4 (g): THE JOINTS ASSEMBLED, the straight steps whose
-- stores go where a register's word says: a store through a pointer (`vst`, D578) and a SigOp (`vop`, D579;
-- on registers D650, fused with a load D652). The rest: `VCode.Emit.Assemble`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_; _≤_; _<_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Once.LinCore.VCode.Emit.View
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Compile.Check
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Empty using (⊥-elim)
open import Once.Type using (FitsInReg; fits-int; fits-float)
open import Once.Semantics.Machine using (LitPayload)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)

module Once.LinCore.VCode.Emit.AssembleWords (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Jump
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; runS-keeps)
open import Once.LinCore.VCode.Emit.Frames {FS} using (OkRun; OkBRun; Free; FreeB; runS-other; runS-slot; runS-saved; runS-fret; NoPtrStore)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (keeps-cur)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (kept-refl; module Bounded)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Relation.Binary.PropositionalEquality.Core using (trans; cong)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VCode; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; defI; unionN)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (subN-mem)
open import Once.LinCore.VCode.Emit.Names fmt using (∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped)
open import Once.LinCore.VCode.Emit.Frames {FS} using (free-run; freeB-run; other-refl)
import Once.LinCore.VCode.Emit.Nz
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight; st-load; st-store)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; kp-load; kp-store; keeps-of; kp-chain)
open import Once.CCC.Machine.Flat using (module FlatMachine; litsOf)
open FlatMachine {FS} using (FlatState)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
import Data.Bool
import Data.Bool.Properties
import Once.LinCore.VCode.Emit.Names
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (gets-total; module Assemble; module RunFrames)

----------------------------------------------------------------------
-- ★★ (D578) a store through a name's word keeps the other frames and slot `B`
----------------------------------------------------------------------

open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap)
open import Once.LinCore.VCode.Emit.Frames {FS} using (InF; Away; stack-kept-run)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; module P)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open MemOps {FS} using (readLoc)
open FlatMachine {FS} using (straight-at; flat-step-straight)
open ExecFinal {FS} using (exec-load-with-value)
open import Once.LinCore.VCode.Syntax fmt using (vst)
import Once.LinCore.VCode.Compile.Alloc
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ)

-- a name's word: not into a frame
ns-in : ∀ f {w} → NS w → InF f (sv-as-loc w)
ns-in f ns-lit  = tt
ns-in f ns-tag  = tt
ns-in f ns-code = tt
ns-in f ns-heap = tt

ns-away : ∀ f b n j {w} → NS w → ∀ loc → sv-as-loc w ≡ just loc → Away f b n (just (offsetLoc loc j))
ns-away f b n j ns-heap _ refl = tt

-- both: the other frames, the slot `b`
Both : ℕ → AbstractTrace → FlatState → Set
Both b t fs = OkRun t fs × OkBRun b t fs

-- the store through a register holding a name's word
store-both : ∀ b r r′ j fs {x} → NS x → readReg (LocState.regs (FlatMachine.FlatState.floc fs)) r′ ≡ x
           → Both b (instr-store r (p-at r′ j) ∷ []) fs
store-both b r r′ j fs {x} ns q =
  (subst (λ w → InF _ (sv-as-loc w)) (sym q) (ns-in _ ns) , tt)
  , ((λ loc e → ns-away _ b 1 j ns loc (trans (cong sv-as-loc (sym q)) e)) , tt)

module StoreOk (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Rel ldConst using (cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC)
  open MemOps {FS} using ()

  Ts : ℕ → ℕ → AbstractReg → AbstractTrace
  Ts s j r = if col s <ᵇ k then instr-store (Gp (col s)) (p-at r j) ∷ []
             else load-from-slot (slot k B (col s)) ∷ instr-store Output (p-at r j) ∷ []

  -- from a state whose register `r` (not `Output`) holds the pointer
  ts-both : ∀ b₀ x y j s r fsB → NS x → FitsC (col s) fsB → ¬ r ≡ Output
          → readReg (LocState.regs (FlatMachine.FlatState.floc fsB)) r ≡ x → rdC fsB (col s) ≡ just y → Both b₀ (Ts s j r) fsB
  ts-both b₀ x y j s r fsB ns Fs nO Hx rs = go (col s <ᵇ k) refl
    where
      sB  = FlatMachine.FlatState.floc fsB
      rgB = LocState.regs sB
      al  = FlatMachine.FlatState.falloc fsB
      cs  = col s
      js  = slot k B cs
      T = instr-store Output (p-at r j) ∷ []
      rd : ∀ b → (cs <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rgB cs then just (Registers.gp rgB cs) else nothing)
                                    else readLoc sB (AtStack (cur al) js)) ≡ just y
      rd b es = subst (λ b′ → (if b′ then (if Registers.gp-ok rgB cs then just (Registers.gp rgB cs) else nothing)
                                 else readLoc sB (AtStack (cur al) js)) ≡ just y) es rs
      fsC = record fsB { floc = record sB { regs = writeReg rgB Output y } ; fpc = suc (FlatMachine.FlatState.fpc fsB) }
      go : ∀ b → (cs <ᵇ k) ≡ b → Both b₀ (if b then instr-store (Gp cs) (p-at r j) ∷ [] else load-from-slot js ∷ T) fsB
      go true es = store-both b₀ (Gp cs) r j fsB ns Hx
      go false es =
        let tl = subst (λ G → Both b₀ T (straight-at G (load-from-slot js) fsB)) (sym (proj₂ Fs es))
                   (subst (λ mv → Both b₀ T (record fsB { floc = exec-load-with-value Output mv sB ; fpc = suc (FlatMachine.FlatState.fpc fsB) }))
                          (sym (rd false es))
                          (store-both b₀ Output r j fsC ns (trans (writeReg-preserves rgB Output r y nO) Hx)))
        in (tt , proj₁ tl) , (tt , proj₂ tl)

  -- ★ `vst p j s`'s code: the other frames and slot `B` kept
  vst-both : ∀ b₀ p j s x y fs → NS x → FitsC (col p) fs → FitsC (col s) fs
           → rdC fs (col p) ≡ just x → rdC fs (col s) ≡ just y → Both b₀ (insC (vst p j s)) fs
  vst-both b₀ p j s x y fs ns Fp Fs rp rs = go (col p <ᵇ k) refl
    where
      s₀ = FlatMachine.FlatState.floc fs
      rg = LocState.regs s₀
      al = FlatMachine.FlatState.falloc fs
      cp = col p
      jp = slot k B cp
      bse : Bool → AbstractTrace × AbstractReg
      bse b = if b then ([] , Gp cp) else (restore-input jp ∷ [] , Input1)
      rd : ∀ b → (cp <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                    else readLoc s₀ (AtStack (cur al) jp)) ≡ just x
      rd b ep = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jp)) ≡ just x) ep rp
      fsB = record fs { floc = record s₀ { regs = writeReg rg Input1 x } ; fpc = suc (FlatMachine.FlatState.fpc fs) }
      go : ∀ b → (cp <ᵇ k) ≡ b → Both b₀ (proj₁ (bse b) ++ Ts s j (proj₂ (bse b))) fs
      go true ep =
        let ov = okval (Registers.gp-ok rg cp) (Registers.gp rg cp) x (rd true ep)
        in ts-both b₀ x y j s (Gp cp) fs ns Fs (λ ()) (proj₂ ov) rs
      go false ep =
        let tl = subst (λ G → Both b₀ (Ts s j Input1) (straight-at G (restore-input jp) fs)) (sym (proj₂ Fp ep))
                   (subst (λ mv → Both b₀ (Ts s j Input1) (record fs { floc = exec-load-with-value Input1 mv s₀ ; fpc = suc (FlatMachine.FlatState.fpc fs) }))
                          (sym (rd false ep))
                          (ts-both b₀ x y j s Input1 fsB ns Fs (λ ()) refl rs))
        in (tt , proj₁ tl) , (tt , proj₂ tl)

-- ★ `vst p j s` in the relation
module AssembleSt (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image
  open VStack ldConst using (Keep0; run-k0-at)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; susp)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; RetOK)
  open RunFrames ldConst fr VP k ro H image using (frames-run)
  module CT (P : FunP) = StoreOk ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CW (P : FunP) = Once.LinCore.VCode.Compile.Alloc.Walk fmt (Once.LinCore.VCode.Compile.Alloc.none fmt) (FunP.LI P) (FunP.Pm P)

  -- (plan 0.159 arm 2) the VCode store: through a name's word (NS), off the stack
  vst-k0 : ∀ p j s e m → (∀ n w → e n ≡ just w → NS w) → Keep0 m (proj₂ (Step.stepI {FS} {ℕ} Data.Nat._≟_ ldConst (vst p j s) e m))
  vst-k0 p j s e (Step.mem s₀ al) ns = go (e p) refl
    where
      inner : ∀ x → NS x → ∀ my → Keep0 (Step.mem s₀ al) (proj₂ (maybe′ (λ y → e , Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (store-at j) (Step.withO {FS} {ℕ} Data.Nat._≟_ ldConst y (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst x (Step.mem s₀ al))))
                                                        (e , Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst (Step.mem s₀ al)) my))
      inner x nx (just y) = run-k0-at (store-at j) (record s₀ { regs = writeReg (writeReg (LocState.regs s₀) Input1 x) Output y }) al (ns-in _ nx) (ns-away _ 0 1 j nx)
      inner x nx nothing  = λ g → refl
      go : ∀ mx → e p ≡ mx → Keep0 (Step.mem s₀ al) (proj₂ (maybe′ (λ x → maybe′ (λ y → e , Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (store-at j) (Step.withO {FS} {ℕ} Data.Nat._≟_ ldConst y (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst x (Step.mem s₀ al))))
                                                                    (e , Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst (Step.mem s₀ al)) (e s))
                                                      (e , Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst (Step.mem s₀ al)) mx))
      go (just x) q = inner x (ns p x q) (e s)
      go nothing  q = λ g → refl

  step-vst : LitC → ∀ {p j s c frm bl e m st fs} (L : Live (vstate frm bl (vst p j s ⨾ c) e m st) fs)
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vst p j s)) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vst p j s ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vst p j s)) fs)
  step-vst lc {p} {j} {s} {c} {frm} {bl} {e} {m} {st} {fs} L =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (step-frame P refl (CJ.vm-runs P Rn)) (stays L tt (after P (just (vst p j s)) (λ _ _ _ → refl) c))
           (λ _ → kept0 (fk (proj₂ (runS-keeps t K fs)) (runS-saved t fs)
                           (stack-kept-run 0 t fs (Data.List.Relation.Unary.All.map (λ k′ → Keeps.k-cur k′) K) (proj₁ BT0) (proj₂ BT0)))
                        (step-k0 {vstate frm bl (vst p j s ⨾ c) e m st} refl (vst-k0 p j s e m (CJ.Run.ns {P} Rn))))
    where
      P = Live.P L
      Rn = Live.run L
      i = vst p j s
      t = CE.insC P i
      xp = def-use P i Rn p (CJ.first-mem P p s)
      ys = def-use P i Rn s (CJ.second-mem P p s)
      J = CJ.joint-vst P p j s c frm bl e m st fs (proj₂ xp) (proj₂ ys) Rn
      lv : ∀ n → memN n (useI i) ≡ true → memN n (proj₁ (CW.walk P (i ⨾ c))) ≡ true
      lv n mn = mem-unionˡ n (useI i) (Once.LinCore.VCode.Compile.Alloc.minusN fmt (proj₁ (CW.walk P c)) (defI i)) mn
      rp = CJ.Run.names {P} Rn p (lv p (CJ.first-mem P p s)) (proj₁ xp) (proj₂ xp)
      rs = CJ.Run.names {P} Rn s (lv s (CJ.second-mem P p s)) (proj₁ ys) (proj₂ ys)
      BT = CT.vst-both P (FunP.B P) p j s (proj₁ xp) (proj₁ ys) fs (CJ.Run.ns {P} Rn p (proj₁ xp) (proj₂ xp))
                        (CJ.fits P fs (CJ.Run.slots {P} Rn) p) (CJ.fits P fs (CJ.Run.slots {P} Rn) s) rp rs
      -- (plan 0.159 arm 2) and slot 0, the pushed word's
      BT0 = CT.vst-both P 0 p j s (proj₁ xp) (proj₁ ys) fs (CJ.Run.ns {P} Rn p (proj₁ xp) (proj₂ xp))
                        (CJ.fits P fs (CJ.Run.slots {P} Rn) p) (CJ.fits P fs (CJ.Run.slots {P} Rn) s) rp rs
      K : All Keeps t
      K = CF.base-r P kp-load (λ r c′ → kp-store r _) (λ r j′ → keeps-of (instr-alloc-heap r j′) (λ _ _ → refl) (λ _ _ → refl)) (λ r j′ → keeps-of (instr-list (l-bumpt r j′)) (λ _ _ → refl) (λ _ _ → refl))
                   (λ j′ → keeps-of (instr-free-heap j′) (λ _ _ → refl) (λ _ _ → refl)) (λ o → keeps-of (instr-reg-op o) (λ _ _ → refl) (λ _ _ → refl))
                   (lit-src lc) p _ (λ r → ks r (CE.inReg P s))
        where
          ks : ∀ r b → All Keeps (if b then instr-store (CE.gp P s) (p-at r j) ∷ [] else load-from-slot (CE.sl P s) ∷ instr-store Output (p-at r j) ∷ [])
          ks r true  = kp-store _ _ ∷ []
          ks r false = kp-load _ _ ∷ kp-store _ _ ∷ []
      sq : VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st)) ≡ st
      sq = step-stack P refl (CJ.vm-runs P Rn)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (runS t fs)) (sym sq) (frames-run t K (bl-own L refl) (proj₁ BT) (proj₂ BT) (Live.frames L))

----------------------------------------------------------------------
-- ★★ (D579) a sigop's code keeps the other frames and slot `B`: the arguments
-- into the buffer below `B`, the answer (in memory) at the buffer's slot `a`
-- with `a + tsize ≤ B` (the layout's `bufI`), a register answer writes none
----------------------------------------------------------------------

import Once.Spec.Type
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect)
open AbstractExec {FS} using (tsize)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Keeps)
open import Once.LinCore.VCode.Emit.ParamsIn fmt {FS} using (module ToBufFrames)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (module FromBufFrames)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.List using (length)

-- the flat steps through a trace, halted or not (what `OkRun` reads)
goS : AbstractTrace → FlatState → FlatState
goS []      fs = fs
goS (i ∷ t) fs = goS t (flat-step-straight i fs)

both-++ : ∀ b t u fs → Both b t fs → Both b u (goS t fs) → Both b (t ++ u) fs
both-++ b []      u fs _ U = U
both-++ b (i ∷ t) u fs ((o , os) , (ob , obs)) U = let r = both-++ b t u _ (os , obs) U in (o , proj₁ r) , (ob , proj₂ r)

both-all : ∀ b t fs → All Free t → All (FreeB b) t → Both b t fs
both-all b t fs F FB = free-run t F fs , freeB-run b t FB fs

goS-keeps : ∀ t → All Keeps t → ∀ fs → (AllocState.frame-slots (FlatMachine.FlatState.falloc (goS t fs)) ≡ AllocState.frame-slots (FlatMachine.FlatState.falloc fs))
                                     × (AllocState.current-frame (FlatMachine.FlatState.falloc (goS t fs)) ≡ AllocState.current-frame (FlatMachine.FlatState.falloc fs))
goS-keeps []      []       fs = refl , refl
goS-keeps (i ∷ t) (K ∷ Ks) fs = let r = goS-keeps t Ks (flat-step-straight i fs) in trans (proj₁ r) (Keeps.k-slots K fs) , trans (proj₂ r) (Keeps.k-cur K fs)

module VopOk (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; Kind; k-reg; k-mem; k-none; kind)
  open InFun owner B fb col us using (insC; toBuf; fromBuf; argC; ansC; outC; get; put; inReg; gp; sl)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB)
  open FromBufFrames ldConst k ro B owner fb col us using (fromBuf-free; fromBuf-freeB)

  private
    ne-B : ∀ c → ¬ slot k B c ≡ B
    ne-B c e = slot-past k B c (Data.Nat.Properties.n<1+n B) (sym e)

  get-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ r n → Q (get r n)
  get-all {Q} ql r n = go (inReg n)
    where
      go : ∀ b → Q (if b then instr-load (s-reg (gp n)) r else instr-load (s-word (p-slot (sl n))) r)
      go true  = ql _ _
      go false = ql _ _

  put-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ c → Q (store-at-slot (slot k B c))) → ∀ n → All Q (put n)
  put-all {Q} ql qs n = go (inReg n)
    where
      go : ∀ b → All Q (if b then instr-load (s-reg Output) (gp n) ∷ [] else store-at-slot (sl n) ∷ [])
      go true  = ql _ _ ∷ []
      go false = qs _ ∷ []

  argC-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ kA as → All Q (argC kA as)
  argC-all {Q} ql k-reg  (a ∷ _) = get-all {Q} ql Input1 a ∷ []
  argC-all ql k-reg  []      = ql _ _ ∷ ql _ _ ∷ []
  argC-all ql k-mem  as      = ql _ _ ∷ ql _ _ ∷ []
  argC-all ql k-none as      = ql _ _ ∷ ql _ _ ∷ []

  -- the register answer's code (`put`): its slot is a name's
  outR-both : ∀ a rs fs → Both B (outC k-reg a rs) fs
  outR-both a []      fs = tt , tt
  outR-both a (r ∷ _) fs = both-all B (put r) fs (put-all {Free} (λ _ _ _ _ → tt) (λ _ _ _ → tt) r) (put-all {FreeB B} (λ _ _ _ _ → tt) (λ c _ _ → ne-B c) r)

  -- ★ the sigop's code, over its answer's base
  core : ∀ {A₀ Bt : Once.Spec.Type.Ty 0} (si : SigOpInfo A₀ Bt) (kA : Kind) (cb : Once.Spec.Type.Base Once.Spec.Type.∅ₖ Bt) as rs fs
       → All Keeps (toBuf 0 as ++ argC kA as ++ ansC (kind cb) (length as) ++ instr-sigop si ∷ outC (kind cb) (length as) rs)
       → length as + length rs ≤ B → (in-memory? Bt ≡ true → tsize Bt ≤ length rs)
       → (length as <ᵇ AllocState.frame-slots (FlatMachine.FlatState.falloc fs)) ≡ true
       → Both B (toBuf 0 as ++ argC kA as ++ ansC (kind cb) (length as) ++ instr-sigop si ∷ outC (kind cb) (length as) rs) fs
  core {A₀} {Bt} si kA cb as rs fs K lb ts gt =
    both-++ B (toBuf 0 as) _ fs (both-all B _ fs (toBuf-free 0 as) (toBuf-freeB 0 as (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) (length rs)) lb)))
      (both-++ B (argC kA as) _ fs₁ (both-all B _ fs₁ (argC-all {Free} (λ _ _ _ _ → tt) kA as) (argC-all {FreeB B} (λ _ _ _ _ → tt) kA as)) (go cb))
    where
      a = length as
      fs₁ = goS (toBuf 0 as) fs
      fs₂ = goS (argC kA as) fs₁
      Kt = ++⁻ˡ (toBuf 0 as) K
      Ka = ++⁻ˡ (argC kA as) (++⁻ʳ (toBuf 0 as) K)
      gt₂ : (a <ᵇ AllocState.frame-slots (FlatMachine.FlatState.falloc fs₂)) ≡ true
      gt₂ = trans (cong (a <ᵇ_) (trans (proj₁ (goS-keeps (argC kA as) Ka fs₁)) (proj₁ (goS-keeps (toBuf 0 as) Kt fs)))) gt
      cur₂ = AllocState.current-frame (FlatMachine.FlatState.falloc fs₂)
      -- the answer in memory: at the buffer's slot `a`, below `B`
      mem-both : (in-memory? Bt ≡ true) → Both B (lea-slot a ∷ instr-sigop si ∷ fromBuf a rs) fs₂
      mem-both im =
        let tl = subst (λ G → Both B (instr-sigop si ∷ fromBuf a rs) (straight-at G (lea-slot a) fs₂)) (sym gt₂)
                   (((λ _ → refl) , free-run (fromBuf a rs) (fromBuf-free a rs) _)
                   , ((λ _ loc e → away loc e) , freeB-run B (fromBuf a rs) (fromBuf-freeB a rs) _))
        in (tt , proj₁ tl) , (tt , proj₂ tl)
        where
          away : ∀ loc → just (AtStack cur₂ a) ≡ just loc → Away cur₂ B (tsize Bt) (just loc)
          away _ refl _ = inj₁ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ a (ts im)) lb)
      -- no answer in memory: the sigop writes none
      reg-both : ∀ kB → in-memory? Bt ≡ false → (∀ fs′ → Both B (outC kB a rs) fs′) → Both B (instr-sigop si ∷ outC kB a rs) fs₂
      reg-both kB nm O = ((λ im → ⊥-elim (f≢t (trans (sym nm) im))) , proj₁ (O _)) , ((λ im → ⊥-elim (f≢t (trans (sym nm) im))) , proj₂ (O _))
        where
          f≢t : ¬ false ≡ true
          f≢t ()
      go : ∀ (cb′ : Once.Spec.Type.Base Once.Spec.Type.∅ₖ Bt) → Both B (ansC (kind cb′) a ++ instr-sigop si ∷ outC (kind cb′) a rs) fs₂
      go (Once.Spec.Type.b-var {i = ()} _)
      go Once.Spec.Type.b-Unit    = reg-both k-none refl (λ _ → tt , tt)
      go Once.Spec.Type.b-Void    = reg-both k-none refl (λ _ → tt , tt)
      go Once.Spec.Type.b-Int     = reg-both k-reg refl (outR-both a rs)
      go Once.Spec.Type.b-Float   = reg-both k-reg refl (outR-both a rs)
      go (Once.Spec.Type.b-* _ _) = mem-both refl
      go (Once.Spec.Type.b-+ _ _) = mem-both refl

-- ★ `vop s as rs` in the relation
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module JointVop; module VopStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep; module Kinds)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (vop)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module JointRSig; module RSigStep; module RegAns; kp-rsig)
open import Once.LinCore.VCode.Emit.FusedLoad fmt {FS} using (module JointFuse)
open import Once.LinCore.VCode.Emit.Load fmt {FS} using (module LoadStep)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (module RegExOf; Inst; module Inst)

module AssembleOp (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image
  open VStack ldConst using (Keep0; vop-k0; keep0-trans; withI-k0; run-k0)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; susp)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; RetOK)
  open RunFrames ldConst fr VP k ro H image using (frames-run)
  private
    module CV (P : FunP) = JointVop ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CVS (P : FunP) = VopStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CRX (P : FunP) = RegExOf ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  private
    module COp (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CVo (P : FunP) = VopOk ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- an answer in memory: its words, the results
  ts-of : ∀ P {Bt} (cb : Once.Spec.Type.Base Once.Spec.Type.∅ₖ Bt) a rs → CVS.AnsOK P Bt (kind cb) a rs → in-memory? Bt ≡ true → tsize Bt ≤ length rs
  ts-of P (Once.Spec.Type.b-var {i = ()} _)
  ts-of P Once.Spec.Type.b-Unit    a rs ok ()
  ts-of P Once.Spec.Type.b-Void    a rs ok ()
  ts-of P Once.Spec.Type.b-Int     a rs ok ()
  ts-of P Once.Spec.Type.b-Float   a rs ok ()
  ts-of P (Once.Spec.Type.b-* _ _) a rs ok _ = Data.Nat.Properties.≤-reflexive (sym (proj₁ ok))
  ts-of P (Once.Spec.Type.b-+ _ _) a rs ok _ = Data.Nat.Properties.≤-reflexive (sym (proj₁ ok))

  -- ★ the vop: its joint (hypotheses: the checker's shape, the answer's existence, the buffer's size), the frames kept
  step-vop : ∀ {s as rs c frm bl e m st fs} (L : Live (vstate frm bl (vop s as rs ⨾ c) e m st) fs)
           → CE.insC (Live.P L) (vop s as rs) ≡ CE.vopBuf (Live.P L) s as rs
           → length as + length rs ≤ FunP.B (Live.P L)
           → CVS.ArgOK (Live.P L) (Sig.sA s) (kind (SigOpInfo.baseA (Sig.info s))) as
           → CVS.AnsOK (Live.P L) (Sig.sB s) (kind (SigOpInfo.conB (Sig.info s))) (length as) rs
           → (∀ {ws} → gets e as ≡ just ws → CVS.AnsEx (Live.P L) s ws m)
           -- (D816) the words decode at the register shape (a word SigOp's, through the buffer)
           → (Step.pureW {FS} {ℕ} Data.Nat._≟_ ldConst s ≡ true → ∀ {ws} → gets e as ≡ just ws → CRX.RegIn (Live.P L) s ws)
           → CFu.seqI (Live.P L) (vop s as rs) c ≡ true
           → Once.LinCore.VCode.Compile.Emit.Emit.quiet fmt ldConst k ro (FunP.us (Live.P L)) (λ n → FunP.col (Live.P L) n <ᵇ k) nothing (vop s as rs ⨾ c) ≡ false
           → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vop s as rs)) fs)) λ ch
             → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vop s as rs ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vop s as rs)) fs)
  step-vop {s} {as} {rs} {c} {frm} {bl} {e} {m} {st} {fs} L bv vb aok nok ex rx sqi nq =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (step-frame P refl (CJ.vm-runs P Rn)) (stays L tt (after P (just (vop s as rs)) (λ _ _ _ → refl) c))
           -- (plan 0.159 arm 2) never under a pushed top: the buffer is framed, a bare function has no frame
           (λ p → Data.Empty.⊥-elim (nb (subst (λ z → (0 <ᵇ z) ≡ true) (fr0-of L (runS t fs) (runS-saved t fs) p)
                                                (CV.vop-bf P s as rs c frm bl e m st fs bv Rn sqi 0 (Data.Nat.s≤s Data.Nat.z≤n)))))
    where
      nb : (0 <ᵇ 0) ≡ true → Data.Empty.⊥
      nb ()
      P = Live.P L
      Rn = Live.run L
      i = vop s as rs
      t = CE.insC P i
      G = gets-total e as (λ n mn → def-use P i Rn n mn)
      ws = proj₁ G
      ln : length as ≡ length ws
      ln = COp.gets-len P e as (proj₂ G)
      la : length as ≤ FunP.B P
      la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) (length rs)) vb
      -- (D816) a word SigOp through the buffer: the register residue at the buffer its code reaches
      bfm : ∀ j′ → j′ < suc (FunP.B P) → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true
      bfm j′ lt = subst (λ q → (j′ <ᵇ AllocState.frame-slots q) ≡ true) (sym (Rel.MemRel.al-eq (CJ.Run.rel {P} Rn)))
                    (CJ.slots-ᵇ P (CJ.Run.slots {P} Rn) (j′) (CV.vop-bf P s as rs c frm bl e m st fs bv Rn sqi j′ lt))
      wd : Step.pureW {FS} {ℕ} Data.Nat._≟_ ldConst s ≡ true → CVS.WordOK P s ws 1 m
      wd q = record { w-words = RegAns.RegEx.r-word X ; w-dec = RegAns.RegEx.r-dec X
                    ; w-alike = record { a-al = RegAns.RegEx.r-al X ; a-hlt = RegAns.RegEx.r-hlt X ; a-flt = RegAns.RegEx.r-flt X
                                       ; a-lft = RegAns.RegEx.r-lft X ; a-log = RegAns.RegEx.r-log X ; a-pub = RegAns.RegEx.r-pub X } }
        where
          sh = trans (Kinds.shape-eq ldConst k ro s) q
          X = CRX.regEx-by P s ws m sh (rx q (proj₂ G)) (CJ.vm-runs P Rn) bfm
                (subst (_≤ suc (FunP.B P)) ln (Data.Nat.Properties.m≤n⇒m≤1+n la))
      J = CV.joint-vop P s as rs c frm bl e m st fs bv (proj₂ G) Rn sqi
            (subst (_≤ suc (FunP.B P)) ln (Data.Nat.Properties.m≤n⇒m≤1+n la)) aok
            (subst (λ a → CVS.AnsOK P (Sig.sB s) (kind (SigOpInfo.conB (Sig.info s))) a rs) ln nok) (ex (proj₂ G)) wd
            (FunP.crossS P (proj₂ (Live.place L)) nq (Live.own L))
      K : All Keeps t
      K = CV.vop-all P (CV.LK P) s as rs bv
      gt : (length as <ᵇ AllocState.frame-slots (FlatMachine.FlatState.falloc fs)) ≡ true
      gt = CJ.slots-ᵇ P (CJ.Run.slots {P} Rn) (length as) (CV.vop-bf P s as rs c frm bl e m st fs bv Rn sqi (length as) (Data.Nat.s≤s la))
      eqT : t ≡ CE.vopBuf P s as rs
      eqT = bv
      KB : All Keeps (CE.vopBuf P s as rs)
      KB = subst (All Keeps) eqT K
      BT = CVo.core P (Sig.info s) (Once.LinCore.VCode.Compile.Emit.Emit.kind fmt ldConst k ro (SigOpInfo.baseA (Sig.info s))) (SigOpInfo.conB (Sig.info s)) as rs fs KB vb (ts-of P (SigOpInfo.conB (Sig.info s)) (length as) rs nok) gt
      sq : VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st)) ≡ st
      sq = step-stack P refl (CJ.vm-runs P Rn)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (runS t fs)) (sym sq)
                  (subst (λ t′ → Frames (FunP.B P) (keepsA P) (FunP.h P) st (runS t′ fs)) (sym eqT) (frames-run _ KB (subst (All (FunP.Bl P)) eqT (bl-own L sqi)) (proj₁ BT) (proj₂ BT) (Live.frames L)))

  -- ★ (D650) the register SigOp: its joint, the frames kept (loads, the `r-sigop`, a store to the result's slot)
  private
    module CR (P : FunP) = JointRSig ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P)
  module CRS (P : FunP) = RSigStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- (plan 0.159, the x86 divide) the machine's kill at the emitted operands is the emission's (`Emit.spillFor`'s)
  -- at the literals it saw: pointwise the same literals where the target takes immediates, read by neither where not
  rk-imm : ∀ (I : Inst ro) {A Bt} (si : SigOpInfo A Bt) P mf fl as {c₀ ars} → CE.opRegs P mf fl as ≡ just (c₀ , ars)
         → ∀ b → RegOps.imm-opnd ro ≡ b → RegOps.rkill ro si (litsOf ars) ≡ RegOps.rkill ro si (CE.litsM P mf as)
  rk-imm I si P mf fl as {ars = ars} oe true  im = Inst.rkill-ext I si (litsOf ars) (CE.litsM P mf as) (CRS.lits-agree P im mf fl as oe)
  rk-imm I si P mf fl as {ars = ars} oe false im = Inst.rkill-noimm I im si (litsOf ars) (CE.litsM P mf as)

  rk-by : ∀ (I : Inst ro) {A Bt} (si : SigOpInfo A Bt) P mf fl as {c₀ ars} → CE.opRegs P mf fl as ≡ just (c₀ , ars)
        → FrameSemantics.fs-rkill FS si (litsOf ars) ≡ RegOps.rkill ro si (CE.litsM P mf as)
  rk-by I si P mf fl as {ars = ars} oe = trans (Inst.rkill-eq I si (litsOf ars)) (rk-imm I si P mf fl as oe (RegOps.imm-opnd ro) refl)

  private
    ne-B : ∀ b c → ¬ slot k b c ≡ b
    ne-B b c e = slot-past k b c (Data.Nat.Properties.n<1+n b) (sym e)

  step-vopR : ∀ (I : Inst ro) {s as r c₀ ars c frm bl e m st fs} (L : Live (vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st) fs)
            → CRS.E.regSig (Live.P L) s ≡ true → CE.opRegs (Live.P L) (CE.noMem (Live.P L)) (CE.spillFor (Live.P L) s (CE.litsM (Live.P L) (CE.noMem (Live.P L)) as)) as ≡ just (c₀ , ars)
            → (∀ {ws} → gets e as ≡ just ws → RegAns.RegD ldConst s ws)
            → CFu.seqI (Live.P L) (vop s as (r ∷ [])) c ≡ true
            → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (CE.insC (Live.P L) (vop s as (r ∷ []))) fs)) λ ch
              → chain-ctrls ch ≡ 0 × Rel (stepS VP (vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st)) (runS (CE.insC (Live.P L) (vop s as (r ∷ []))) fs)
  step-vopR I {s} {as} {r} {c₀} {ars} {c} {frm} {bl} {e} {m} {st} {fs} L rg oe ex sqi =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₂ (proj₂ (proj₂ J))) frames′ (step-frame P refl (CJ.vm-runs P Rn)) (stays L tt (after P (just (vop s as (r ∷ []))) (λ _ _ _ → refl) c))
           (kept0-run {σ′ = stepS VP (vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st)} L t K
              (CRS.vopR-all P {NoPtrStore} (λ _ _ → tt) (λ _ _ _ → tt) s as r c₀ ars tt rg oe) (bl-own L sqi)
              (step-k0 {vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st} refl (vop-k0 s as (r ∷ []) e m (Kinds.reg-word ldConst k ro s rg))))
    where
      P  = Live.P L
      Rn = Live.run L
      i  = vop s as (r ∷ [])
      t  = CE.insC P i
      G  = gets-total e as (λ n mn → def-use P i Rn n mn)
      J  = CR.joint-vopR P s as r c₀ ars c frm bl e m st fs rg oe (proj₂ G) (ex (proj₂ G)) (CRX.rsig-inl P I s rg) (rk-by I (Sig.info s) P (CE.noMem P) _ as oe) Rn sqi
      K : All Keeps t
      K = CRS.vopR-all P kp-load kp-rsig s as r c₀ ars (kp-store Output _) rg oe
      Fr : All Free t
      Fr = CRS.vopR-all P {Free} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) s as r c₀ ars (λ _ _ → tt) rg oe
      FB : All (FreeB (FunP.B P)) t
      FB = CRS.vopR-all P {FreeB (FunP.B P)} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) s as r c₀ ars (λ _ _ → ne-B (FunP.B P) (FunP.col P r)) rg oe
      sq : VState.stack (stepS VP (vstate frm bl (i ⨾ c) e m st)) ≡ st
      sq = step-stack P refl (CJ.vm-runs P Rn)
      frames′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (runS t fs)) (sym sq)
                  (frames-run t K (bl-own L sqi) (free-run t Fr fs) (freeB-run (FunP.B P) t FB fs) (Live.frames L))

  -- ★ (D652) the fused load and register SigOp: the two VCode steps, one flat stretch (the SigOp's code, `h`
  -- read from memory), the frames kept
  module CFz (P : FunP) = JointFuse ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P)

  module CL (P : FunP) = LoadStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  step-fused : ∀ (I : Inst ro) {h p j s as r c′ c₀ ars frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
             → CE.fuse? (Live.P L) h p s as ≡ true
             → CE.opRegs (Live.P L) (CE.atH (Live.P L) h (ro-at (CE.gp (Live.P L) p) j)) (CE.spillFor (Live.P L) s (CE.litsM (Live.P L) (CE.atH (Live.P L) h (ro-at (CE.gp (Live.P L) p) j)) as)) as ≡ just (c₀ , ars)
             → CFz.Folded (Live.P L) (vld h p j) s as r c′ c₀ ars
             → memN h (proj₁ (Once.LinCore.VCode.Compile.Alloc.Walk.walk fmt (Once.LinCore.VCode.Compile.Alloc.none fmt) (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) c′)) ≡ false
             → CFz.FzEx (Live.P L) e m h p j (vop s as (r ∷ []) ⨾ c′)
             → length as ≤ FunP.B (Live.P L)
             → Σ (StoredValue FS) λ x → Σ (StoredValue FS) λ w → Σ (List (StoredValue FS)) λ ws
               → RegAns.RegD ldConst s ws
               × stepS VP (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st)
                 ≡ vstate frm bl (vop s as (r ∷ []) ⨾ c′) (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) (CL.vldM (Live.P L) x j m) st
               × stepS VP (vstate frm bl (vop s as (r ∷ []) ⨾ c′) (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) (CL.vldM (Live.P L) x j m) st)
                 ≡ vstate frm bl c′ (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) r (RegAns.rAns ldConst s ws))
                                    (CL.vldM (Live.P L) x j m) st
               × Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → chain-ctrls ch ≡ 0
                 × Rel (vstate frm bl c′ (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) r (RegAns.rAns ldConst s ws))
                               (CL.vldM (Live.P L) x j m) st) fs′
  step-fused I {h} {p} {j} {s} {as} {r} {c′} {c₀} {ars} {frm} {bl} {e} {m} {st} {fs} L fq oe E dead Z la =
    x , w , ws , X , proj₁ C , proj₁ (proj₂ C) , proj₁ (proj₂ (proj₂ C)) , runS t fs , proj₁ (proj₂ (proj₂ (proj₂ C)))
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ C))))
    , lift L (inj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C)))))) frames′ refl (past₂ P {bl} {vld h p j} {vop s as (r ∷ [])} {frm = frm} {e} {m} (proj₁ (Live.place L)) (proj₂ (Live.place L)) (after P (just (vop s as (r ∷ []))) (λ _ _ _ → refl) c′))
           (kept0-run {σ′ = vstate frm bl c′ (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w) r (RegAns.rAns ldConst s ws)) (CL.vldM P x j m) st}
              L t K (CRS.vopR-allM P {NoPtrStore} (λ _ _ → tt) (λ _ _ _ → tt) mf s as r c₀ ars tt oe) blT
              (keep0-trans {m} {Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst x m} {CL.vldM P x j m} (withI-k0 x m) (run-k0 (load-at j) (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst x m) (λ _ _ → tt) (λ _ _ → tt))))
    where
      P  = Live.P L
      Rn = Live.run L
      i₀ = vld h p j
      ep = def-use P i₀ Rn p (cong (Data.Bool._∨ false) (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt p))
      x  = proj₁ ep
      Zx = Z (proj₂ ep)
      w  = proj₁ Zx
      e₁ = Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e h w
      -- the SigOp's operands defined at the loaded state: `h` just set, the rest before (the code's definedness)
      dfA : ∀ n → memN n as ≡ true → Σ (StoredValue FS) λ w′ → e₁ n ≡ just w′
      dfA n mn = CFz.def-set P e h w (CJ.Run.D {P} Rn) (CJ.Run.dfn {P} Rn) n
                   (subN-mem n as (unionN (h ∷ []) (CJ.Run.D {P} Rn))
                     (∧-l _ (∧-r (Once.LinCore.VCode.Compile.Check.subN fmt (p ∷ []) (CJ.Run.D {P} Rn)) (CJ.Run.defd {P} Rn))) mn)
      G  = gets-total e₁ as dfA
      ws = proj₁ G
      -- (D816) the SigOp's residue at the loaded state: its words decode
      X  = proj₂ (proj₂ Zx) (proj₂ G)
      t  = c₀ ++ CRS.tailR P s ars r
      C  = CFz.fused-core P h p j s as r c′ c₀ ars frm bl e m st fs Rn fq oe E dead (proj₂ ep) (proj₁ (proj₂ Zx)) (Inst.memop I) (proj₂ G) X
             (CRX.rsig-inl P I s (∧-l _ fq) (Once.CCC.Machine.Flat.litsOf ars)) (rk-by I (Sig.info s) P (CE.atH P h (ro-at (CE.gp P p) j)) _ as oe)
      mf = CE.atH P h (ro-at (CE.gp P p) j)
      K : All Keeps t
      K = CRS.vopR-allM P kp-load kp-rsig mf s as r c₀ ars (kp-store Output _) oe
      Fr : All Free t
      Fr = CRS.vopR-allM P {Free} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) mf s as r c₀ ars (λ _ _ → tt) oe
      FB : All (FreeB (FunP.B P)) t
      FB = CRS.vopR-allM P {FreeB (FunP.B P)} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) mf s as r c₀ ars (λ _ _ → ne-B (FunP.B P) (FunP.col P r)) oe
      blT : All (FunP.Bl P) t
      blT = ++⁻ˡ t (subst (All (FunP.Bl P)) (cong proj₁ (E (FunP.ps P) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn))) (CJ.Run.bel {P} Rn))
      frames′ = frames-run t K blT (free-run t Fr fs) (freeB-run (FunP.B P) t FB fs) (Live.frames L)
