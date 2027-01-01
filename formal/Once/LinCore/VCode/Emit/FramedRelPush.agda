-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedRelPush — plan 0.159 step 4a (3e): ★ A FRAMED FUNCTION'S PUSH, IN ITS RELATION. `FramedRel.FLive` from
-- before a push to after it: one frame more on (`over`), the plain pair past the instruction with the word below its frame
-- (`FramedLive.push-live`), the word among the cells. The emitted program pushes the name's register, or loads its slot through
-- the frame register and pushes that (`step-push`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_; _<ᵇ_)
open import Data.List.Base using (List; []; _∷_; length; _++_)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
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

module Once.LinCore.VCode.Emit.FramedRelPush (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C R : AbstractTrace) (owner : EntryId)
  -- the framed function that runs: itself, its frame, its body's pcs in both programs
  (F : Once.LinCore.VCode.Syntax.VFun fmt ℕ) (FR : ℕ) (In : ℕ → Set)
  (tw : ∀ A → Once.LinCore.VCode.Emit.FramedChain.Twin fmt {FS} ldConst k ro H FR A C R In)
  -- what is asked of the return addresses: the function calls nothing
  (Bk : List ℕ → Set) where

import Data.Nat
import Data.Maybe.Base
import Once.LinCore.VCode.Emit.FramedPush
import Once.LinCore.VCode.Emit.FramedCells
import Data.Nat.Properties
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; vpush; vpushz; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Alloc fmt using (defI; memN; minusN; unionN; none; module Walk)
open import Once.LinCore.VCode.Compile.Slot using (slot)
open import Once.LinCore.VCode.Emit.Steady {FS} using (in-++; in-one; steady-in)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Seg; one; Anywhere)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap; module Stopped)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (onto)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (Grown; more; over; pushed)
open import Once.LinCore.VCode.Emit.FramedCells fmt {FS} using (next; next-below; cells-push; cells-keep)
open import Once.LinCore.VCode.Emit.FramedMove fmt {FS} ldConst using (push-flat)
open import Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H FR using (At; module At)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst using (ontoV; ontoM)
open import Once.LinCore.VCode.Emit.FramedRel fmt ans bw {FS} ldConst fr VP k ro H C R owner F FR In tw Bk using (FRel; FLive; module FLive; flive; at-past; free-ctl; moved; moved-at; itf)
open import Once.LinCore.VCode.Emit.FramedRelOperand fmt ans bw {FS} ldConst fr VP k ro H C R owner F FR In tw Bk using (Left; module Left; opC; opR; s-out; s-in; rd-at; module Loaded; module Ready; ready)
open import Once.LinCore.VCode.Emit.FramedLive fmt {FS} ldConst fr VP k ro H C using (module FJ; push-live; skip-live)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.Memory.HeapAddress using (offsetHL)
open Stopped ldConst using (Stop)
open Rel ldConst using (module MemRel)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; flat-exec-instr; push-if; flat-fault; reg-test; tag-test; present)
open FlatState using (floc; falloc; fpc; fret)
open AllocState using (current-frame)
open Assemble ldConst fr VP k ro H C using (Live; module Live; AtO; stays; after; def-use; module CJ; module CFu; module CE)
open Calls ldConst fr VP k ro H C using (FunP; module FunP)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; pushM; pushzM; pushIf; faultM)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
open Once.LinCore.VCode.Emit.Placed fmt using (pos-tail)
module PL = Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP

-- ★ the relation past a push, `x` the word, `r` the registers as left
push-rel : ∀ (i : VIns ℕ) x r {c frm bl e m m₁ st A fs₀} (L : Live (vstate frm bl (i ⨾ c) e m st) fs₀) (G : Grown (falloc fs₀) A)
         → Once.LinCore.VCode.Emit.FramedPush.Asc fmt {FS} (current-frame (falloc fs₀)) (AllocState.saved-frames (falloc fs₀))
         → Once.LinCore.VCode.Emit.FramedCells.Cells fmt {FS} (Mem.loc m) (floc fs₀) G → At A C R In fs₀ → PL.At F (vstate frm bl (i ⨾ c) e m st) → Bk (fret fs₀)
         → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e m₁ st → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
         → CFu.seqI (Live.P L) i c ≡ true → defI i ≡ [] → NS x → Left (Live.P L) fs₀ r → In (fpc fs₀ + length (CE.insC (Live.P L) i))
         → FLive (vstate frm bl c e (pushM x (ontoM A m)) st) (onto (over A) (FJ.offF (Live.P L) (next A) x r (length (CE.insC (Live.P L) i)) fs₀))
push-rel i x r {c} {frm} {bl} {e} {m} {m₁} {st} {A} {fs₀} L G a cl S (q , p) b eq ow sq d n lf w =
  flive (over A) (vstate frm bl c e (FJ.offM P (next A) x m) st) fs₁ refl refl
        (push-live i x (next A) r L eq ow sq d (next-below G) (Left.gpk lf) (Left.kept lf)) (more G) a (cells-push G x n (cells-keep {s = Mem.loc m} {t = floc fs₀} {s′ = Mem.loc m} {t′ = record (floc fs₀) { regs = r }} G (λ _ _ → refl) (λ _ _ → refl) cl))
        (at-past _ _ a (more G) S (Left.word lf) (Left.rd lf) w)
        (q , pos-tail {F = F} p) b
  where
    P = Live.P L
    fs₁ = FJ.offF P (next A) x r (length (CE.insC P i)) fs₀

-- … nothing pushed
skip-rel : ∀ (i : VIns ℕ) r {c frm bl e m m₁ st A fs₀} (L : Live (vstate frm bl (i ⨾ c) e m st) fs₀) (G : Grown (falloc fs₀) A)
         → Once.LinCore.VCode.Emit.FramedPush.Asc fmt {FS} (current-frame (falloc fs₀)) (AllocState.saved-frames (falloc fs₀))
         → Once.LinCore.VCode.Emit.FramedCells.Cells fmt {FS} (Mem.loc m) (floc fs₀) G → At A C R In fs₀ → PL.At F (vstate frm bl (i ⨾ c) e m st) → Bk (fret fs₀)
         → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e m₁ st → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
         → CFu.seqI (Live.P L) i c ≡ true → defI i ≡ [] → Left (Live.P L) fs₀ r → In (fpc fs₀ + length (CE.insC (Live.P L) i))
         → FLive (vstate frm bl c e (ontoM A m) st) (onto A (rd-at r (length (CE.insC (Live.P L) i)) fs₀))
skip-rel i r {c} {frm} {bl} {e} {m} {m₁} {st} {A} {fs₀} L G a cl S (q , p) b eq ow sq d lf w =
  flive A (vstate frm bl c e m st) (rd-at r (length (CE.insC P i)) fs₀) refl refl (skip-live i r L eq ow sq d (Left.gpk lf) (Left.kept lf)) G a
        (cells-keep {s = Mem.loc m} {t = floc fs₀} G (λ _ _ → refl) (λ _ _ → refl) cl)
        (at-past _ _ a G S (Left.word lf) (Left.rd lf) w) (q , pos-tail {F = F} p) b
  where P = Live.P L

----------------------------------------------------------------------
-- ★★ THE STEPS
----------------------------------------------------------------------

private
  -- one instruction of the emitted program, its end given
  single : ∀ {i a b} → LocState.halted (floc a) ≡ false → fetch R (fpc a) ≡ just i → flat-exec-instr i R a ≡ b → FlatSteps R 1 a b
  single h f refl = (h , f) ∷ []

  -- each is its operand's code and then the push
  ins-push : ∀ (P : FunP) s → CE.insC P (vpush s) ≡ opC P s Output ++ instr-ctrl (c-push (opR P s Output)) ∷ []
  ins-push P s = go (FunP.col P s <ᵇ k)
    where
      cs = FunP.col P s
      l  = load-from-slot (slot k (FunP.B P) cs)
      go : ∀ b → (if b then instr-ctrl (c-push (Gp cs)) ∷ [] else l ∷ instr-ctrl (c-push Output) ∷ [])
               ≡ (if b then [] else l ∷ []) ++ instr-ctrl (c-push (if b then Gp cs else Output)) ∷ []
      go true  = refl
      go false = refl

  ins-pushz : ∀ (P : FunP) s j → CE.insC P (vpushz s j) ≡ opC P s Input1 ++ instr-ctrl (c-push-at (opR P s Input1) j) ∷ []
  ins-pushz P s j = go (FunP.col P s <ᵇ k)
    where
      cs = FunP.col P s
      l  = restore-input (slot k (FunP.B P) cs)
      go : ∀ b → (let p = if b then ([] , Gp cs) else (l ∷ [] , Input1) in proj₁ p ++ instr-ctrl (c-push-at (proj₂ p) j) ∷ [])
               ≡ (if b then [] else l ∷ []) ++ instr-ctrl (c-push-at (if b then Gp cs else Input1) j) ∷ []
      go true  = refl
      go false = refl

  live-in : ∀ (P : FunP) s c → memN s (unionN (s ∷ []) (minusN (proj₁ (Walk.walk none (FunP.LI P) (FunP.Pm P) c)) [])) ≡ true
  live-in P s c = mem-unionˡ s (s ∷ []) (minusN (proj₁ (Walk.walk none (FunP.LI P) (FunP.Pm P) c)) []) (CJ.self-mem P s)

  -- a VCode step of an instruction whose operand is there
  v-step : ∀ (g : StoredValue FS → Mem → Mem) {s e c m st frm bl} {x : StoredValue FS} (i : VIns ℕ)
         → (∀ m′ → LocState.halted (Mem.loc m′) ≡ false → stepS VP (vstate frm bl (i ⨾ c) e m′ st)
              ≡ vstate frm bl c (proj₁ (Data.Maybe.Base.maybe′ (λ y → e , g y m′) (e , faultM m′) (e s))) (proj₂ (Data.Maybe.Base.maybe′ (λ y → e , g y m′) (e , faultM m′) (e s))) st)
         → e s ≡ just x → LocState.halted (Mem.loc m) ≡ false → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e (g x m) st
  v-step g {e = e} {c} {m} {st} {frm} {bl} i E es h =
    trans (E m h) (cong (λ o → vstate frm bl c (proj₁ (Data.Maybe.Base.maybe′ (λ y → e , g y m) (e , faultM m) o)) (proj₂ (Data.Maybe.Base.maybe′ (λ y → e , g y m) (e , faultM m) o)) st) es)

step-push : ∀ s {c σ fs} (f : FLive σ fs) → VState.code (FLive.σ₀ f) ≡ vpush s ⨾ c → CFu.seqI (Live.P (FLive.live f)) (vpush s) c ≡ true
          → Seg {FS} ldConst fr VP R FRel (Anywhere {FS} ldConst fr) σ fs
step-push s {c} (flive A (vstate frm bl _ e m st) fs₀ refl refl L G a cl S p b) refl sq =
  one {FS} ldConst fr (_ , _ , FlatSteps-++ (Loaded.ch O) ch , subst (λ τ → FRel τ (onto (over A) fs₂)) (sym (eq (ontoM A m) hv)) (inj₁ F′) , free-ctl {ontoV fr VP A σ₀} refl , in-++ (Loaded.ch O) ch (steady-in (Loaded.ch O) (Loaded.still O)) (in-one ch (proj₁ mv) refl) , _)
  where
    P  = Live.P L
    Rn = Live.run L
    σ₀ = vstate frm bl (vpush s ⨾ c) e m st
    xs = def-use P (vpush s) Rn s (CJ.self-mem P s)
    x  = proj₁ xs
    hv : LocState.halted (Mem.loc m) ≡ false
    hv = CJ.vm-runs P Rn
    eq : ∀ m′ → LocState.halted (Mem.loc m′) ≡ false → stepS VP (vstate frm bl (vpush s ⨾ c) e m′ st) ≡ vstate frm bl c e (pushM x m′) st
    eq m′ h = v-step pushM {s} {m = m′} (vpush s) (λ _ → itf) (proj₂ xs) h
    Q  = ready (vpush s) s (instr-ctrl (c-push (opR P s Output))) x s-out L sq (ins-push P s) (live-in P s c) (proj₂ xs) S
    O  = Ready.op Q
    fs₁ = rd-at (Loaded.rs O) (Ready.n Q) fs₀
    mv = moved (tw A (fpc fs₁) (At.here (Loaded.at O)) (Ready.got Q))
    fs₂ = FJ.offF P (next A) x (Loaded.rs O) (length (CE.insC P (vpush s))) fs₀
    ch : FlatSteps R 1 (onto A fs₁) (onto (over A) fs₂)
    ch = subst (λ z → FlatSteps R 1 (onto A fs₁) (onto (over A) (record (pushed A x fs₁) { fpc = z }))) (Ready.end Q)
               (push-flat R A (opR P s Output) x fs₁ (CJ.Run.runs {P} Rn) (proj₁ mv) (cong₂ (λ b w → ifRd b (just w)) (Loaded.rdd O) (Loaded.wrd O)))
    F′ : FLive (vstate frm bl c e (pushM x (ontoM A m)) st) (onto (over A) fs₂)
    F′ = push-rel (vpush s) x (Loaded.rs O) L G a cl S p b (eq m hv) (stays L tt (after P (just (vpush s)) (λ _ _ _ → refl) c)) sq refl
                  (CJ.Run.ns {P} Rn s x (proj₂ xs)) (Loaded.left O) (subst In (Ready.end Q) (proj₂ mv))

-- ★ `vpushz s j`: the cell's word tested and read alike, whatever frames are on (its pointer is no stack pointer): a null passed over, any
-- other pushed, no word a fault on both
step-pushz : ∀ s j {c σ fs} (f : FLive σ fs) → VState.code (FLive.σ₀ f) ≡ vpushz s j ⨾ c → CFu.seqI (Live.P (FLive.live f)) (vpushz s j) c ≡ true
           → Seg {FS} ldConst fr VP R FRel (Anywhere {FS} ldConst fr) σ fs
step-pushz s j {c} (flive A (vstate frm bl _ e m st) fs₀ refl refl L G a cl S p b) refl sq =
  by T W refl (wns nsx) refl
  where
    P  = Live.P L
    Rn = Live.run L
    Rl = CJ.Run.rel {P} Rn
    σ₀ = vstate frm bl (vpushz s j ⨾ c) e m st
    σ  = ontoV fr VP A σ₀
    xs = def-use P (vpushz s j) Rn s (CJ.self-mem P s)
    x  = proj₁ xs
    nsx : NS x
    nsx = CJ.Run.ns {P} Rn s x (proj₂ xs)
    hv : LocState.halted (Mem.loc m) ≡ false
    hv = CJ.vm-runs P Rn
    I  = instr-ctrl (c-push-at (opR P s Input1) j)
    Q  = ready (vpushz s j) s I x s-in L sq (ins-pushz P s j) (live-in P s c) (proj₂ xs) S
    O  = Ready.op Q
    rs = Loaded.rs O
    fs₁ = rd-at rs (Ready.n Q) fs₀
    mv = moved-at (tw A (fpc fs₁) (At.here (Loaded.at O)) (Ready.got Q))
    lenI = length (CE.insC P (vpushz s j))
    gate : ∀ (al : AllocState {FS}) → StoredValue FS → Bool
    gate al y = present (ExecFinal.frame-gate {FS} al j (sv-as-loc y))
    -- the word, and its test
    W = atWord (Mem.loc m) j x
    T = ifRd (gate (falloc fs₀) x) (tag-test W)
    gate-any : ∀ {y} → NS y → ∀ al al′ → gate al y ≡ gate al′ y
    gate-any ns-lit  al al′ = refl
    gate-any ns-tag  al al′ = refl
    gate-any ns-code al al′ = refl
    gate-any ns-heap al al′ = refl
    read-any : ∀ {y} → NS y → atWord (record (floc fs₀) { regs = rs }) j y ≡ atWord (Mem.loc m) j y
    read-any ns-lit  = refl
    read-any ns-tag  = refl
    read-any ns-code = refl
    read-any (ns-heap {hl}) = sym (MemRel.pub Rl (AtDynamic (offsetHL hl j)) tt)
    wns : ∀ {y} → NS y → ∀ v → atWord (Mem.loc m) j y ≡ just v → NS v
    wns ns-lit  v ()
    wns ns-tag  v ()
    wns ns-code v ()
    wns (ns-heap {hl}) v w = CJ.Run.hns {P} Rn (offsetHL hl j) v w
    -- the VCode machine's step, any frames on
    eq : ∀ m′ → LocState.halted (Mem.loc m′) ≡ false → atWord (Mem.loc m′) j x ≡ W → stepS VP (vstate frm bl (vpushz s j ⨾ c) e m′ st) ≡ vstate frm bl c e (pushIf T W m′) st
    eq m′ h w = trans (v-step (pushzM j) {s} {m = m′} (vpushz s j) (λ _ → itf) (proj₂ xs) h)
                      (cong₂ (λ b z → vstate frm bl c e (pushIf (ifRd b (tag-test z)) z m′) st) (gate-any nsx (Mem.alloc m′) (falloc fs₀)) w)
    -- the emitted program's
    wf : opndWord (floc fs₁) (ro-at (opR P s Input1) j) ≡ W
    wf = trans (cong₂ (λ b v → ifRd b (atWord (floc fs₁) j v)) (Loaded.rdd O) (Loaded.wrd O)) (read-any nsx)
    tf : reg-test (falloc (onto A fs₁)) (floc fs₁) (cd-mem (opR P s Input1) j) ≡ T
    tf = trans (cong₂ (λ v w → ifRd (gate (falloc (onto A fs₁)) v ∧ true) (tag-test w)) (Loaded.wrd O) wf)
               (cong (λ b → ifRd b (tag-test W)) (trans (∧-tr _) (gate-any nsx (falloc (onto A fs₁)) (falloc fs₀))))
      where
        ∧-tr : ∀ b → (b ∧ true) ≡ b
        ∧-tr true  = refl
        ∧-tr false = refl
    run : ∀ {t w g} → T ≡ t → W ≡ w → push-if t w (onto A fs₁) ≡ g → FlatSteps R 1 (onto A fs₁) g
    run qt qw e′ = single (CJ.Run.runs {P} Rn) (proj₁ mv) (trans (cong₂ (λ t w → push-if t w (onto A fs₁)) (trans tf qt) (trans wf qw)) e′)
    ow : AtO P st (stepS VP σ₀)
    ow = stays L tt (after P (just (vpushz s j)) (λ _ _ _ → refl) c)
    seg : ∀ {t w g} → T ≡ t → W ≡ w → FlatSteps R 1 (onto A fs₁) g → FRel (vstate frm bl c e (pushIf t w (ontoM A m)) st) g → Seg {FS} ldConst fr VP R FRel (Anywhere {FS} ldConst fr) σ (onto A fs₀)
    seg {t} {w} {g} qt qw ch F′ =
      one {FS} ldConst fr (_ , g , FlatSteps-++ (Loaded.ch O) ch
        , subst (λ τ → FRel τ g) (sym (trans (eq (ontoM A m) hv refl) (cong₂ (λ t′ w′ → vstate frm bl c e (pushIf t′ w′ (ontoM A m)) st) qt qw))) F′ , free-ctl {σ} refl , in-++ (Loaded.ch O) ch (steady-in (Loaded.ch O) (Loaded.still O)) (in-one ch (proj₁ mv) refl) , _)
    here : In (fpc fs₀ + lenI)
    here = subst In (Ready.end Q) (proj₂ mv)
    stop : Stop (faultM (ontoM A m)) (flat-fault (onto A fs₁))
    stop = record { v-halted = refl ; f-halted = refl ; end-eq = cong (λ l → l , true) (MemRel.lft-eq Rl) ; log-eq = MemRel.log-eq Rl }
    by : ∀ t w → T ≡ t → (∀ v → w ≡ just v → NS v) → W ≡ w → Seg {FS} ldConst fr VP R FRel (Anywhere {FS} ldConst fr) σ (onto A fs₀)
    by (just true) w qt _ qw =
      seg qt qw (run qt qw (cong (λ z → onto A (record fs₁ { fpc = z })) (Ready.end Q)))
          (inj₁ (skip-rel (vpushz s j) rs L G a cl S p b (eq m hv refl) ow sq refl (Loaded.left O) here))
    by (just false) (just v) qt nv qw =
      seg qt qw (run qt qw (cong (λ z → onto (over A) (record (pushed A v fs₁) { fpc = z })) (Ready.end Q)))
          (inj₁ (push-rel (vpushz s j) v rs L G a cl S p b (eq m hv refl) ow sq refl (nv v refl) (Loaded.left O) here))
    by (just false) nothing qt _ qw = seg qt qw (run qt qw refl) (inj₂ stop)
    by nothing      w       qt _ qw = seg qt qw (run qt qw refl) (inj₂ stop)
