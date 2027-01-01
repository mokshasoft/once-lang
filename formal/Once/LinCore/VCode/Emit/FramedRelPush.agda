-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedRelPush — plan 0.159 step 4a (3e): ★ A FRAMED FUNCTION'S PUSH, IN ITS RELATION. `FramedRel.FLive` from
-- before a push to after it: one frame more on (`over`), the plain pair past the instruction with the word below its frame
-- (`FramedLive.push-live`), the word among the cells. The emitted program pushes the name's register, or loads its slot through
-- the frame register and pushes that (`step-push`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _<ᵇ_; z≤n)
open import Data.List.Base using (List; []; _∷_; length; _++_)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Bool.Base using (true; false; _∨_; _∧_; if_then_else_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Emit.FramedChain
import Once.LinCore.VCode.Emit.FramedTwin

module Once.LinCore.VCode.Emit.FramedRelPush (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C R : AbstractTrace) (owner : EntryId)
  -- the framed function that runs: itself, its frame, its body's pcs in both programs
  (F : Once.LinCore.VCode.Syntax.VFun fmt ℕ) (FR : ℕ) (In : ℕ → Set)
  (tw : ∀ A → Once.LinCore.VCode.Emit.FramedChain.Twin fmt {FS} ldConst k ro H FR A C R In)
  -- its moves in the emitted program, and the pc past each (`FramedTwin.twin-move`, `twin-next`)
  (mv : ∀ {pc i} → In pc → FlatMachine.fetch {FS} C pc ≡ just i → Once.LinCore.VCode.Emit.FramedTwin.Move fmt {FS} ldConst k ro H FR i → FlatMachine.fetch {FS} R pc ≡ just i)
  (nx : ∀ {pc i} → In pc → FlatMachine.fetch {FS} C pc ≡ just i → Once.LinCore.VCode.Emit.FramedTwin.flows fmt {FS} ldConst k ro H FR i ≡ true → In (suc pc)) where

import Data.Nat
import Data.Maybe.Base
import Once.LinCore.VCode.Emit.FramedPush
import Once.LinCore.VCode.Emit.FramedCells
import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; vpush; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; ctrlC)
open import Once.LinCore.VCode.Compile.Alloc fmt using (defI; memN; minusN; none; module Walk)
open import Once.LinCore.VCode.Compile.Slot using (slot)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Seg; one)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (Kept; kept-refl; above-write)
open import Once.LinCore.VCode.Emit.Steady {FS} using (shifts)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; module Frames; onto; module Based; based)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (Grown; more; over; pushed; above; low-asc)
open import Once.LinCore.VCode.Emit.FramedCells fmt {FS} using (next; next-below; cells-push; cells-keep)
open import Once.LinCore.VCode.Emit.FramedMove fmt {FS} ldConst using (push-flat)
open import Once.LinCore.VCode.Emit.FramedTwin fmt {FS} ldConst k ro H FR using (Move; m-push)
open import Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H FR using (At; module At; at-st; Same; carry)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst using (ontoV; ontoM)
open import Once.LinCore.VCode.Emit.FramedRel fmt ans bw {FS} ldConst fr VP k ro H C R owner F FR In tw using (FLive; module FLive; flive)
open import Once.LinCore.VCode.Emit.FramedLive fmt {FS} ldConst fr VP k ro H C using (module FJ; push-live)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (rF)
open import Once.LinCore.VCode.Emit.FramedCode fmt {FS} ldConst k ro H FR using (o-get)
open import Once.CCC.Machine.Locations using (AtStack)
open FrameSemantics FS using (Frame; _≟F_)
open ExecFinal {FS} using (in-window; live-frames)
open AbstractExec {FS} using (reg-rd)
open MemOps {FS} using (readLoc)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; straight-at; flat-step-straight)
open FlatState using (floc; falloc; fpc)
open AllocState using (current-frame; frame-slots)
open Assemble ldConst fr VP k ro H C using (Live; module Live; AtO; stays; after; def-use; module CJ; module CFu; module CE)
open Calls ldConst fr VP k ro H C using (FunP; module FunP)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; pushM)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
open Once.LinCore.VCode.Emit.Placed fmt using (pos-tail)
module PL = Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP

private
  -- a slot of the current frame is live
  own-in : ∀ (al : AllocState {FS}) j → (j <ᵇ frame-slots al) ≡ true → in-window (live-frames al) (current-frame al) j ≡ true
  own-in al j lt = at (current-frame al ≟F current-frame al)
    where
      at : ∀ (d : Dec (current-frame al ≡ current-frame al)) → win-pick d (j <ᵇ frame-slots al) (in-window (AllocState.saved-frames al) (current-frame al) j) ≡ true
      at (yes refl) = cong (_∨ in-window (AllocState.saved-frames al) (current-frame al) j) lt
      at (no ne)    = ⊥-elim (ne refl)

  free-ctl : ∀ {σ : VState} {n} → ctrlC {FS} ldConst fr (VState.code σ) ≡ 0 → vctrl {FS} ldConst fr σ ≤ n
  free-ctl {σ} z = subst (_≤ _) (sym (by σ z (LocState.halted (Mem.loc (VState.vmem σ))))) z≤n
    where
      by : ∀ τ → ctrlC {FS} ldConst fr (VState.code τ) ≡ 0 → ∀ b → (if b then 0 else ctrlC {FS} ldConst fr (VState.code τ)) ≡ 0
      by τ z′ true  = refl
      by τ z′ false = z′

-- the registers as the code before the push left them: the names' and the frame register's as they were
record Left (P : FunP) (fs : FlatState) (r : Registers FS) : Set where
  field
    gpk  : FJ.GpKept P r (LocState.regs (floc fs))
    kept : Kept k (FunP.h P) (LocState.regs (floc fs)) r
    word : readReg r rF ≡ readReg (LocState.regs (floc fs)) rF
    rd   : reg-rd (record (floc fs) { regs = r }) rF ≡ reg-rd (floc fs) rF

-- ★ the relation past a push, `x` the word, `r` the registers as left
push-rel : ∀ (i : VIns ℕ) x r {c frm bl e m m₁ st A fs₀} (L : Live (vstate frm bl (i ⨾ c) e m st) fs₀) (G : Grown (falloc fs₀) A)
         → Once.LinCore.VCode.Emit.FramedPush.Asc fmt {FS} (current-frame (falloc fs₀)) (AllocState.saved-frames (falloc fs₀))
         → Once.LinCore.VCode.Emit.FramedCells.Cells fmt {FS} (Mem.loc m) (floc fs₀) G → At A C R In fs₀ → PL.At F (vstate frm bl (i ⨾ c) e m st)
         → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e m₁ st → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
         → CFu.seqI (Live.P L) i c ≡ true → defI i ≡ [] → NS x → Left (Live.P L) fs₀ r → In (fpc fs₀ + length (CE.insC (Live.P L) i))
         → FLive (vstate frm bl c e (pushM x (ontoM A m)) st) (onto (over A) (FJ.offF (Live.P L) (next A) x r (length (CE.insC (Live.P L) i)) fs₀))
push-rel i x r {c} {frm} {bl} {e} {m} {m₁} {st} {A} {fs₀} L G a cl S (q , p) eq ow sq d n lf w =
  flive (over A) (vstate frm bl c e (FJ.offM P (next A) x m) st) fs₁ refl refl
        (push-live i x (next A) r L eq ow sq d (next-below G) (Left.gpk lf) (Left.kept lf)) (more G) a (cells-push G x n (cells-keep {s = Mem.loc m} {t = floc fs₀} {s′ = Mem.loc m} {t′ = record (floc fs₀) { regs = r }} G (λ _ _ → refl) (λ _ _ → refl) cl))
        (at-st (At.slots S) (based (trans (Left.word lf) (Based.word (At.base S))) (trans (Left.rd lf) (Based.rd (At.base S)))
                                   (λ j lt → up (current-frame (falloc fs₀)) j (own-in (falloc fs₀) j lt)))
               up w)
        (q , pos-tail {F = F} p)
  where
    P = Live.P L
    fs₁ = FJ.offF P (next A) x r (length (CE.insC P i)) fs₀
    up = above {falloc fs₀} {over A} (low-asc (falloc fs₀) a) (more G)

private
  -- a slot the function's body reads is inside its frame (what the twin asks of a load)
  in-FR : ∀ {A pc j} → Once.LinCore.VCode.Emit.FramedChain.Fit fmt {FS} ldConst k ro H FR A C R In pc (load-from-slot j) → (j <ᵇ FR) ≡ true
  in-FR (Once.LinCore.VCode.Emit.FramedChain.f-one (o-get j r lt _) _ _ _) = lt
  in-FR (Once.LinCore.VCode.Emit.FramedChain.f-move ())

----------------------------------------------------------------------
-- ★★ THE STEP OF `vpush s`
----------------------------------------------------------------------

private
  ite : ∀ {X : Set} {b} {x y : X} → b ≡ true → (if b then x else y) ≡ x
  ite refl = refl

  itf : ∀ {X : Set} {b} {x y : X} → b ≡ false → (if b then x else y) ≡ y
  itf refl = refl

  -- the VCode machine's push
  vpush-eq : ∀ s {c frm bl e m st x} → LocState.halted (Mem.loc m) ≡ false → e s ≡ just x
           → stepS VP (vstate frm bl (vpush s ⨾ c) e m st) ≡ vstate frm bl c e (pushM x m) st
  vpush-eq s {c} {frm} {bl} {e} {m} {st} h es =
    trans (itf h) (cong (λ o → vstate frm bl c (proj₁ (Data.Maybe.Base.maybe′ (λ y → e , pushM y m) (e , Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m) o))
                                             (proj₂ (Data.Maybe.Base.maybe′ (λ y → e , pushM y m) (e , Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m) o)) st) es)

  -- a name's register, read
  reg-word : ∀ (rg : Registers FS) c {x} → (c <ᵇ FrameSemantics.fs-gp FS) ≡ true → (if reg-ok rg (Gp c) then just (readReg rg (Gp c)) else nothing) ≡ just x
           → ∀ (s : LocState FS) → LocState.regs s ≡ rg → opndWord s (ro-reg (Gp c)) ≡ just x
  reg-word rg c {x} g w s refl = trans (cong (λ b → ifRd (b ∧ reg-ok rg (Gp c)) (just (readReg rg (Gp c)))) g) (fin (reg-ok rg (Gp c)) w)
    where
      fin : ∀ o → (if o then just (readReg rg (Gp c)) else nothing) ≡ just x → ifRd o (just (readReg rg (Gp c))) ≡ just x
      fin true  p = p
      fin false ()

step-push : ∀ s {c σ fs} (f : FLive σ fs) → VState.code (FLive.σ₀ f) ≡ vpush s ⨾ c → CFu.seqI (Live.P (FLive.live f)) (vpush s) c ≡ true
          → Seg {FS} ldConst fr VP R FLive σ fs
step-push s {c} (flive A (vstate frm bl _ e m st) fs₀ refl refl L G a cl S p) refl sq = by (FunP.col P s <ᵇ k) refl
  where
    P  = Live.P L
    Rn = Live.run L
    σ₀ = vstate frm bl (vpush s ⨾ c) e m st
    σ  = ontoV fr VP A σ₀
    xs = def-use P (vpush s) Rn s (CJ.self-mem P s)
    x  = proj₁ xs
    es = proj₂ xs
    nsx : NS x
    nsx = CJ.Run.ns {P} Rn s x es
    -- live, as the instruction reads it
    lv : memN s (proj₁ (Walk.walk none (FunP.LI P) (FunP.Pm P) (vpush s ⨾ c))) ≡ true
    lv = mem-unionˡ s (s ∷ []) (minusN (proj₁ (Walk.walk none (FunP.LI P) (FunP.Pm P) c)) []) (CJ.self-mem P s)
    hv : LocState.halted (Mem.loc m) ≡ false
    hv = CJ.vm-runs P Rn
    hf : LocState.halted (floc fs₀) ≡ false
    hf = CJ.Run.runs {P} Rn
    ow : AtO P st (stepS VP σ₀)
    ow = stays L tt (after P (just (vpush s)) (λ _ _ _ → refl) c)
    eqA : stepS VP σ ≡ vstate frm bl c e (pushM x (ontoM A m)) st
    eqA = vpush-eq s {c} {frm} {bl} {e} {ontoM A m} {st} hv es
    rest = proj₁ (CE.codeC P (FunP.ps P) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) c)
    -- its own code in the plain program
    code : ∀ j {i} → fetch (CE.insC P (vpush s) ++ rest) j ≡ just i → fetch C (fpc fs₀ + j) ≡ just i
    code j {i} = CJ.at-seq P (fpc fs₀) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) (vpush s) c sq (CJ.Run.at {P} Rn) j i
    rgs = LocState.regs (floc fs₀)
    seg : ∀ {M fs₁} → FlatSteps R M (onto A fs₀) (onto (over A) fs₁) → FLive (vstate frm bl c e (pushM x (ontoM A m)) st) (onto (over A) fs₁)
        → Seg {FS} ldConst fr VP R FLive σ (onto A fs₀)
    seg ch F′ = one {FS} ldConst fr (_ , _ , ch , subst (λ τ → FLive τ _) (sym eqA) F′ , free-ctl {σ} refl , λ ())
    by : ∀ b → (FunP.col P s <ᵇ k) ≡ b → Seg {FS} ldConst fr VP R FLive σ (onto A fs₀)
    -- … in a register
    by true q = seg {1} {FJ.offF P (next A) x rgs (length (CE.insC P (vpush s))) fs₀} (subst (λ n → FlatSteps R 1 (onto A fs₀) (onto (over A) (FJ.offF P (next A) x rgs n fs₀))) (sym (cong length ins)) ch)
                    (push-rel (vpush s) x rgs L G a cl S p (vpush-eq s hv es) ow sq refl nsx lf (subst In pc′ (nx (At.here S) f₀ refl)))
      where
        r = Gp (FunP.col P s)
        ins : CE.insC P (vpush s) ≡ instr-ctrl (c-push r) ∷ []
        ins = ite q
        f₀ : fetch C (fpc fs₀) ≡ just (instr-ctrl (c-push r))
        f₀ = subst (λ z → fetch C z ≡ just (instr-ctrl (c-push r))) (Data.Nat.Properties.+-identityʳ (fpc fs₀)) (code 0 (cong (λ t → fetch (t ++ rest) 0) ins))
        pc′ : suc (fpc fs₀) ≡ fpc fs₀ + length (CE.insC P (vpush s))
        pc′ = trans (Data.Nat.Properties.+-comm 1 (fpc fs₀)) (cong (λ t → fpc fs₀ + length t) (sym ins))
        w₀ : opndWord (floc fs₀) (ro-reg r) ≡ just x
        w₀ = reg-word rgs (FunP.col P s) (FunP.gpfit P s q)
               (trans (sym (ite q)) (CJ.Run.names {P} Rn s lv x es)) (floc fs₀) refl
        ch : FlatSteps R 1 (onto A fs₀) (onto (over A) (FJ.offF P (next A) x rgs 1 fs₀))
        ch = subst (λ z → FlatSteps R 1 (onto A fs₀) (onto (over A) (record (pushed A x fs₀) { fpc = z }))) (Data.Nat.Properties.+-comm 1 (fpc fs₀))
                   (push-flat R A r x fs₀ hf (mv (At.here S) f₀ (m-push r)) w₀)
        lf : Left P fs₀ rgs
        lf = record { gpk = λ _ → refl ; kept = kept-refl (FunP.h P) rgs ; word = refl ; rd = refl }
    -- … in a slot: loaded into the scratch register, the emitted program through the frame register (`carry`)
    by false q = seg {2} {FJ.offF P (next A) x rs (length (CE.insC P (vpush s))) fs₀} (subst (λ n → FlatSteps R 2 (onto A fs₀) (onto (over A) (FJ.offF P (next A) x rs n fs₀))) (sym (cong length ins)) (FlatSteps-++ (proj₁ X) ch))
                     (push-rel (vpush s) x rs L G a cl S p (vpush-eq s hv es) ow sq refl nsx lf (subst In pc′ (nx (At.here S₁) f₁ refl)))
      where
        j = slot k (FunP.B P) (FunP.col P s)
        I₁ = load-from-slot j
        rs = writeReg rgs Output x
        ins : CE.insC P (vpush s) ≡ I₁ ∷ instr-ctrl (c-push Output) ∷ []
        ins = itf q
        F₁ = record fs₀ { floc = record (floc fs₀) { regs = rs } ; fpc = suc (fpc fs₀) }
        f₀ : fetch C (fpc fs₀) ≡ just I₁
        f₀ = subst (λ z → fetch C z ≡ just I₁) (Data.Nat.Properties.+-identityʳ (fpc fs₀)) (code 0 (cong (λ t → fetch (t ++ rest) 0) ins))
        f₁ : fetch C (suc (fpc fs₀)) ≡ just (instr-ctrl (c-push Output))
        f₁ = subst (λ z → fetch C z ≡ just (instr-ctrl (c-push Output))) (Data.Nat.Properties.+-comm (fpc fs₀) 1) (code 1 (cong (λ t → fetch (t ++ rest) 1) ins))
        -- the slot holds the word
        rd : readLoc (floc fs₀) (AtStack (current-frame (falloc fs₀)) j) ≡ just x
        rd = trans (sym (itf q)) (CJ.Run.names {P} Rn s lv x es)
        in? : (j <ᵇ frame-slots (falloc fs₀)) ≡ true
        in? = subst (λ n → (j <ᵇ n) ≡ true) (sym (At.slots S)) (in-FR (tw A (fpc fs₀) (At.here S) f₀))
        ex : flat-step-straight I₁ fs₀ ≡ F₁
        ex = trans (cong (λ b → straight-at b I₁ fs₀) in?)
                   (cong (λ o → record fs₀ { floc = ExecFinal.exec-load-with-value {FS} Output o (floc fs₀) ; fpc = suc (fpc fs₀) }) rd)
        zero-sh : ∀ {y} (e′ : F₁ ≡ y) → shifts (subst (λ z → FlatSteps C 0 z F₁) e′ []) ≡ 0
        zero-sh refl = refl
        X = carry A C R In (tw A) ((hf , f₀) ∷ subst (λ z → FlatSteps C 0 z F₁) (sym ex) []) (zero-sh (sym ex)) hf S
        S₁ = proj₁ (proj₂ (proj₂ (proj₂ X)))
        pc′ : suc (suc (fpc fs₀)) ≡ fpc fs₀ + length (CE.insC P (vpush s))
        pc′ = trans (Data.Nat.Properties.+-comm 2 (fpc fs₀)) (cong (λ t → fpc fs₀ + length t) (sym ins))
        ch : FlatSteps R 1 (onto A F₁) (onto (over A) (FJ.offF P (next A) x rs 2 fs₀))
        ch = subst (λ z → FlatSteps R 1 (onto A F₁) (onto (over A) (record (pushed A x F₁) { fpc = z }))) (Data.Nat.Properties.+-comm 2 (fpc fs₀))
                   (push-flat R A Output x F₁ hf (mv (At.here S₁) f₁ (m-push Output)) refl)
        lf : Left P fs₀ rs
        lf = record { gpk = λ _ → refl ; kept = λ _ → above-write rgs Output x tt ; word = refl ; rd = refl }
