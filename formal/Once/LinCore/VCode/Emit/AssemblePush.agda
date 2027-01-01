-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssemblePush — plan 0.159 arm 2 (tree-general) B, step 3b-iv: THE PUSH MODE'S STEPS
-- ASSEMBLED. A push instruction runs in a bare function (`FunP.pushFR`: no frame, every name in a register).
--   * `vkeep s`: both machines push `s`'s word into a new frame of one slot (`Joint.joint-vkeep`); the frames are the
--     old chain under a `pushed` node (`SuspendedCallers.Chain.pushed`: the new frame below the old current one, the
--     write misses every frame above), the pushed words alike at the new frame and as before below it (`Live.vstk`).
--   * `vpop d`: over a pushed frame of one slot (`SlotsOK.one`) both machines pop its word — the same, `Live.vstk` —
--     into `d`'s register (`Joint.joint-vpop`), the frame under it current: the chain is the `pushed` node's own
--     (`pop-inv`), the register written below the function's bound (`RegsKept.Below` of `c-pop`); else both fault.
-- The rest of the straight steps: `VCode.Emit.Assemble`, `VCode.Emit.AssembleWords`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; s≤s; z≤n)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; head)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
import Data.Empty
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (just)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
import Data.Nat
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.AssemblePush (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.Vop
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vkeep; vpush; vpushz; vpop; module Step; module Machine; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (kept-refl; above-write)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (stack-same; stack-frame; module Rel)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; push-word; leave-frame; leave-frame-aux; by-push; do-pop; flat-fault)
open FlatState using (floc; falloc; fpc; fret)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (FlatSteps)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (pushedB; push-any)
open import Once.CCC.Machine.SavedFrames {FS} using (Saved; savedOf; pushOver)
open FrameSemantics FS using (Frame; _≺_; ≺-trans; ≺-irrefl; _≟F_; shift-frame; shift-≺)
open MemOps {FS} using (writeLocToStack)

-- two memories written alike at one frame's slot 0: alike there, and elsewhere as they were
wr-eq : ∀ (s₁ s₂ : LocState FS) f₁ f₂ x g → f₁ ≡ f₂ → (f₂ ≢ g → LocState.stackMem s₁ g 0 ≡ LocState.stackMem s₂ g 0)
      → LocState.stackMem (writeLocToStack s₁ f₁ 0 x) g 0 ≡ LocState.stackMem (writeLocToStack s₂ f₂ 0 x) g 0
wr-eq s₁ s₂ f .f x g refl old = go (f ≟F g)
  where
    go : Dec (f ≡ g) → LocState.stackMem (writeLocToStack s₁ f 0 x) g 0 ≡ LocState.stackMem (writeLocToStack s₂ f 0 x) g 0
    go (yes refl) = trans (stack-same s₁ f 0 x) (sym (stack-same s₂ f 0 x))
    go (no ne)    = trans (stack-frame s₁ f 0 x g 0 ne) (trans (old ne) (sym (stack-frame s₂ f 0 x g 0 ne)))

f≢t : false ≡ true → Data.Empty.⊥
f≢t ()

just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-inj refl = refl

≺-≢ : ∀ {f g} → f ≺ g → f ≢ g
≺-≢ lt refl = ≺-irrefl lt

-- the frame left: the pushed one on top the current
leave-pushed : ∀ (al : AllocState {FS}) f sl (S : Saved) → savedOf al ≡ pushOver f sl S
             → leave-frame al ≡ record al { current-frame = f ; frame-slots = sl ; saved-frames = proj₁ S ; marks = proj₂ S }
leave-pushed al f sl (sv , ms) e = cong (λ S → at S) e
  where
    at : Saved → AllocState {FS}
    at (svs , mks) = leave-frame-aux svs (record al { saved-frames = svs ; marks = mks })

module AssemblePush (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps)
                    (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image
  open Rel ldConst using (module MemRel)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; pushM; stepI; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; PushedIn; chain-keep; pushed; Chain; bottom; above)
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

  -- (the other tree walks W5) a push instruction: its function bare (`FunP.pushFR`)
  bare-push : ∀ (i : VIns ℕ) {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → vopI i ≡ false → FunP.setr (Live.P L) ≡ false → FunP.FR (Live.P L) ≡ 0
  bare-push i L vi = FunP.pushFR (Live.P L) (nv _ refl)
    where
      nv : ∀ b → Once.LinCore.VCode.Check.Soundness.allIF fmt vopI (FunP.fn (Live.P L)) ≡ b → b ≡ false
      nv true  q = ⊥-elim (f≢t (trans (sym vi) (Once.LinCore.VCode.Check.Soundness.allI-at fmt vopI (FunP.fn (Live.P L)) (proj₂ (Live.place L)) q)))
      nv false q = refl

  -- (the other tree walks W5) a word `x` pushed (no stack pointer), the joint step given: the new frame the running
  -- function's current one
  step-pushv : ∀ (i : VIns ℕ) x {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → FunP.FR (Live.P L) ≡ 0 → NS x
             → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
             → (stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e (pushM x m) st)
               × Σ (FlatSteps image 1 fs (push-word x fs)) (λ ch → CJ.Run (Live.P L) (vstate frm bl c e (pushM x m) st) (push-word x fs))
             → Σ FlatState λ fs′ → Σ (FlatSteps image 1 fs fs′) λ ch → Rel (stepS VP (vstate frm bl (i ⨾ c) e m st)) fs′
  step-pushv i x {c} {frm} {bl} {e} {m} {st} {fs} L fr0 nsx ow J =
    fs′ , proj₁ (proj₂ J) , subst (λ σ → Rel σ fs′) (sym (proj₁ J)) (inj₁ live′)
    where
      P  = Live.P L
      Rn = Live.run L
      fs′ = push-word x fs
      σ′ = vstate frm bl c e (pushM x m) st
      al  = falloc fs
      cur = AllocState.current-frame al
      g′  = shift-frame cur 1
      lt  : g′ ≺ cur
      lt  = shift-≺ cur 1 (s≤s z≤n)
      -- the frames: the old chain under the pushed frame (the write misses every frame from the old current one up)
      frames′ : Frames (FunP.B P) (keepsA P) (FunP.h P) st fs′
      -- the frame under the new one: of one slot when pushed, else the bare function's own, of none
      slq : ∀ b → pushedB fs ≡ b → AllocState.frame-slots al ≡ (if b then 1 else 0)
      slq true  q = CJ.SlotsOK.one {P} (CJ.Run.slots {P} Rn) q
      slq false q = trans (CJ.SlotsOK.own {P} (CJ.Run.slots {P} Rn) q) fr0
      frames′ = pushed lt (slq _ refl) (chain-keep {fs = fs} {fs′} (kept-refl (FunP.h P) (LocState.regs (floc fs)))
                                       (stack-frame (floc fs) g′ 0 x cur (FunP.B P) (≺-≢ lt))
                                       (λ f j lt′ → stack-frame (floc fs) g′ 0 x f j (≺-≢ (≺-trans lt lt′)))
                                       (Live.frames L))
      -- the pushed words: the same at the new frame, as before below it
      gv = shift-frame (AllocState.current-frame (Mem.alloc m)) 1
      gv-eq : gv ≡ g′
      gv-eq = cong (λ a → shift-frame (AllocState.current-frame a) 1) (MemRel.al-eq (CJ.Run.rel {P} Rn))
      old : ∀ g → PushedIn g′ ((cur , AllocState.frame-slots al) ∷ AllocState.saved-frames al) (false ∷ AllocState.marks al) g
          → g′ ≢ g → LocState.stackMem (Mem.loc m) g 0 ≡ LocState.stackMem (floc fs) g 0
      old g (inj₁ eg) ne = ⊥-elim (ne (sym eg))
      old g (inj₂ p)  ne = VStk.at (Live.vstk L) g p
      vstk′ : VStk σ′ fs′
      vstk′ = vstkC (λ g p → wr-eq (Mem.loc m) (floc fs) gv g′ x g gv-eq (old g p)) (λ g p w q → wns′ g (g′ ≟F g) p q)
        where
          wns′ : ∀ g {w} → Dec (g′ ≡ g) → PushedIn g′ ((cur , AllocState.frame-slots al) ∷ AllocState.saved-frames al) (false ∷ AllocState.marks al) g
               → LocState.stackMem (floc fs′) g 0 ≡ just w → NS w
          wns′ _ (yes refl) _ q = subst NS (just-inj (trans (sym (stack-same (floc fs) g′ 0 x)) q)) nsx
          wns′ g (no ne) (inj₁ eg) q = ⊥-elim (ne (sym eg))
          wns′ g (no ne) (inj₂ p) q = VStk.wns (Live.vstk L) g p _ (trans (sym (stack-frame (floc fs) g′ 0 x g 0 ne)) q)
      -- where it stands: past the instruction, in the same function
      a′ : AtO P st σ′
      a′ = subst (AtO P st) (proj₁ J) ow
      live′ : Live σ′ fs′
      live′ = record { P = P ; run = proj₂ (proj₂ J) ; frames = frames′ ; frm = Live.frm L ; place = proj₁ (proj₁ a′)
                     ; own = proj₂ a′ ; rok = Live.rok L ; vstk = vstk′ }

  -- a push of one register's word (`vkeep`'s, `vpush`'s), its joint step given
  step-push1 : ∀ (i : VIns ℕ) s {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → vopI i ≡ false → FunP.setr (Live.P L) ≡ false → memN s (useI i) ≡ true
             → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
             → (∀ {x} → FunP.FR (Live.P L) ≡ 0 → e s ≡ just x
                → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e (pushM x m) st
                  × Σ (FlatSteps image 1 fs (push-word x fs)) λ ch → CJ.Run (Live.P L) (vstate frm bl c e (pushM x m) st) (push-word x fs))
             → Σ FlatState λ fs′ → Σ (FlatSteps image 1 fs fs′) λ ch → Rel (stepS VP (vstate frm bl (i ⨾ c) e m st)) fs′
  step-push1 i s {c} {frm} {bl} {e} {m} {st} {fs} L vi sn us ow jt =
    step-pushv i (proj₁ xs) L fr0 (CJ.Run.ns {Live.P L} (Live.run L) s (proj₁ xs) (proj₂ xs)) ow (jt fr0 (proj₂ xs))
    where
      xs = def-use (Live.P L) i (Live.run L) s us
      fr0 = bare-push i L vi sn

  -- ★★ `vkeep s`: its word pushed on both sides, the new frame the running function's current one
  step-vkeep : ∀ {s c frm bl e m st fs} (L : Live (vstate frm bl (vkeep s ⨾ c) e m st) fs) → FunP.setr (Live.P L) ≡ false → CFu.seqI (Live.P L) (vkeep s) c ≡ true
             → Σ FlatState λ fs′ → Σ (FlatSteps image 1 fs fs′) λ ch → Rel (stepS VP (vstate frm bl (vkeep s ⨾ c) e m st)) fs′
  step-vkeep {s} {c} {frm} {bl} {e} {m} {st} {fs} L sn sq =
    step-push1 (vkeep s) s L refl sn (CJ.self-mem (Live.P L) s) (stays L tt (after (Live.P L) (just (vkeep s)) (λ _ _ _ → refl) c))
               (λ z es → CJ.joint-vkeep (Live.P L) s c frm bl e m st fs z es (Live.run L) sq)

  -- ★★ (the other tree walks W5) `vpush s`: the keep's step (the flat `c-push`, `do-push` as `c-keep`)
  step-vpush : ∀ {s c frm bl e m st fs} (L : Live (vstate frm bl (vpush s ⨾ c) e m st) fs) → FunP.setr (Live.P L) ≡ false → CFu.seqI (Live.P L) (vpush s) c ≡ true
             → Σ FlatState λ fs′ → Σ (FlatSteps image 1 fs fs′) λ ch → Rel (stepS VP (vstate frm bl (vpush s ⨾ c) e m st)) fs′
  step-vpush {s} {c} {frm} {bl} {e} {m} {st} {fs} L sn sq =
    step-push1 (vpush s) s L refl sn (CJ.self-mem (Live.P L) s) (stays L tt (after (Live.P L) (just (vpush s)) (λ _ _ _ → refl) c))
               (λ z es → CJ.joint-vpush (Live.P L) s c frm bl e m st fs z es (Live.run L) sq)

  -- ★★ (the other tree walks W5) `vpushz p j`: the cell's word read alike (`Joint.joint-vpushz`); a null left, both
  -- machines past it as they were (the frames and the pushed words as before: only the pc moved); another word pushed
  -- as a keep's; no word both stopped
  step-vpushz : ∀ {p j c frm bl e m st fs} (L : Live (vstate frm bl (vpushz p j ⨾ c) e m st) fs) → FunP.setr (Live.P L) ≡ false → CFu.seqI (Live.P L) (vpushz p j) c ≡ true
              → Σ FlatState λ fs′ → Σ (FlatSteps image 1 fs fs′) λ ch → Rel (stepS VP (vstate frm bl (vpushz p j ⨾ c) e m st)) fs′
  step-vpushz {p} {j} {c} {frm} {bl} {e} {m} {st} {fs} L sn sq = go (CJ.joint-vpushz P p j c frm bl e m st fs fr0 (proj₂ xs) Rn sq)
    where
      P  = Live.P L
      Rn = Live.run L
      σ₀ = vstate frm bl (vpushz p j ⨾ c) e m st
      xs = def-use P (vpushz p j) Rn p (CJ.self-mem P p)
      fr0 = bare-push (vpushz p j) L refl sn
      ow : AtO P st (stepS VP σ₀)
      ow = stays L tt (after P (just (vpushz p j)) (λ _ _ _ → refl) c)
      fs⁺ = record fs { fpc = suc (fpc fs) }
      go : CJ.PZ P c frm bl e m st fs (stepS VP σ₀) → Σ FlatState λ fs′ → Σ (FlatSteps image 1 fs fs′) λ ch → Rel (stepS VP σ₀) fs′
      go (CJ.pz-push v nv eq J) = step-pushv (vpushz p j) v L fr0 nv ow (eq , J)
      go (CJ.pz-stop eq ch S)   = flat-fault fs , ch , subst (λ σ → Rel σ (flat-fault fs)) (sym eq) (inj₂ S)
      go (CJ.pz-skip eq J)      = fs⁺ , proj₁ J , subst (λ σ → Rel σ fs⁺) (sym eq) (inj₁ live⁺)
        where
          a⁺ : AtO P st (vstate frm bl c e m st)
          a⁺ = subst (AtO P st) eq ow
          frames⁺ : Frames (FunP.B P) (keepsA P) (FunP.h P) st fs⁺
          frames⁺ = chain-keep {fs = fs} {fs⁺} (kept-refl (FunP.h P) (LocState.regs (floc fs))) refl (λ _ _ _ → refl) (Live.frames L)
          vstk⁺ : VStk (vstate frm bl c e m st) fs⁺
          vstk⁺ = vstkC (VStk.at (Live.vstk L)) (VStk.wns (Live.vstk L))
          live⁺ : Live (vstate frm bl c e m st) fs⁺
          live⁺ = record { P = P ; run = proj₂ J ; frames = frames⁺ ; frm = Live.frm L ; place = proj₁ (proj₁ a⁺)
                         ; own = proj₂ a⁺ ; rok = Live.rok L ; vstk = vstk⁺ }

  -- a pushed top: the current frame among the pushed
  in-cur : ∀ cur svs ms → by-push svs ms ≡ true → PushedIn cur svs ms cur
  in-cur cur ((f , _) ∷ svs) (false ∷ ms) q = inj₁ refl
  in-cur cur ((f , _) ∷ svs) (true ∷ ms)  ()
  in-cur cur ((f , _) ∷ svs) []           ()
  in-cur cur []              ms           ()

  -- the chain under a pushed top: a pushed frame over the rest
  record PopInv (g : Frame) (b : ℕ) (a : Bool) (h : ℕ) st (S : Saved) rets fs : Set where
    constructor popInv
    field
      f   : Frame
      sl  : ℕ
      sv  : Saved
      eq  : S ≡ pushOver f sl sv
      sle : sl ≡ (if by-push (proj₁ sv) (proj₂ sv) then 1 else 0)
      C   : Chain f b a h st sv rets fs

  pop-inv : ∀ {g b a h st S rets fs} → Chain g b a h st S rets fs → by-push (proj₁ S) (proj₂ S) ≡ true → PopInv g b a h st S rets fs
  pop-inv (bottom g b a h sv fs np) q = ⊥-elim (np (push-any (proj₁ sv) (proj₂ sv) q))
  pop-inv (above P le lt sb S rk pb C) ()
  pop-inv (pushed lt e C) q = popInv _ _ _ refl e C

  -- ★★ `vpop d`: over a pushed frame of one slot its word popped into `d` on both sides, the frame under it current
  step-vpop : ∀ {d c frm bl e m st fs} (L : Live (vstate frm bl (vpop d ⨾ c) e m st) fs) → FunP.setr (Live.P L) ≡ false → CFu.seqI (Live.P L) (vpop d) c ≡ true
            → Σ FlatState λ fs′ → Σ (FlatSteps image 1 fs fs′) λ ch → Rel (stepS VP (vstate frm bl (vpop d ⨾ c) e m st)) fs′
  step-vpop {d} {c} {frm} {bl} {e} {m} {st} {fs} L sn sq =
    do-pop r fs , proj₁ (proj₂ J) , subst (λ σ → Rel σ (do-pop r fs)) (sym (proj₁ J)) (proj₂ (proj₂ J))
    where
      P  = Live.P L
      Rn = Live.run L
      R  = CJ.Run.rel {P} Rn
      σ₀ = vstate frm bl (vpop d ⨾ c) e m st
      r  = Gp (FunP.col P d)
      nv : ∀ b → Once.LinCore.VCode.Check.Soundness.allIF fmt vopI (FunP.fn P) ≡ b → b ≡ false
      nv true  q = ⊥-elim (f≢t (Once.LinCore.VCode.Check.Soundness.allI-at fmt vopI (FunP.fn P) (proj₂ (Live.place L)) q))
      nv false q = refl
      fr0 : FunP.FR P ≡ 0
      fr0 = FunP.pushFR P (nv _ refl) sn
      al  = falloc fs
      cur = AllocState.current-frame al
      rgs = LocState.regs (floc fs)
      vs  = Live.vstk L
      -- the instruction's bound: its register below the function's
      bl0 : FunP.Bl P (instr-ctrl (c-pop r))
      bl0 = head (subst (All (FunP.Bl P)) (CJ.ins-vpop P fr0 d) (CJ.bel-hd P (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) (vpop d) c sq (CJ.Run.bel {P} Rn)))
      lv : (I : PopInv cur (FunP.B P) (keepsA P) (FunP.h P) st (savedOf al) (fret fs) fs)
         → leave-frame al ≡ record al { current-frame = PopInv.f I ; frame-slots = PopInv.sl I ; saved-frames = proj₁ (PopInv.sv I) ; marks = proj₂ (PopInv.sv I) }
      lv I = leave-pushed al (PopInv.f I) (PopInv.sl I) (PopInv.sv I) (PopInv.eq I)
      inv : pushedB fs ≡ true → PopInv cur (FunP.B P) (keepsA P) (FunP.h P) st (savedOf al) (fret fs) fs
      inv pb = pop-inv (Live.frames L) pb
      -- the frame under it: of one slot when pushed, else the bare function's own
      sl′ : pushedB fs ≡ true → ∀ lc → CJ.SlotsOK P (record fs { floc = lc ; falloc = leave-frame al ; fpc = suc (fpc fs) })
      sl′ pb lc = subst (λ A → CJ.SlotsOK P (record fs { floc = lc ; falloc = A ; fpc = suc (fpc fs) })) (sym (lv I))
                        (CJ.slotsOK {P} (λ q → trans (PopInv.sle I) (trans (cong (λ b → if b then 1 else 0) q) (sym fr0)))
                                        (λ _ → fr0)
                                        (λ q → trans (PopInv.sle I) (cong (λ b → if b then 1 else 0) q))
                                        (λ _ → fr0))
        where I = inv pb
      vw : pushedB fs ≡ true → LocState.stackMem (Mem.loc m) (AllocState.current-frame (Mem.alloc m)) 0 ≡ LocState.stackMem (floc fs) cur 0
      vw pb = trans (cong (λ a → LocState.stackMem (Mem.loc m) (AllocState.current-frame a) 0) (MemRel.al-eq R))
                    (VStk.at vs cur (in-cur cur (AllocState.saved-frames al) (AllocState.marks al) pb))
      wns : pushedB fs ≡ true → ∀ w → LocState.stackMem (floc fs) cur 0 ≡ just w → NS w
      wns pb = VStk.wns vs cur (in-cur cur (AllocState.saved-frames al) (AllocState.marks al) pb)
      -- the run on: the chain under the pushed frame, its pushed words as before
      qr : ∀ v → pushedB fs ≡ true → LocState.stackMem (floc fs) cur 0 ≡ just v
         → CJ.Run P (vstate frm bl c (set e d v) (CJ.popV P v m) st) (CJ.popF P r v fs)
         → Rel (vstate frm bl c (set e d v) (CJ.popV P v m) st) (CJ.popF P r v fs)
      qr v pb qw Rn′ = inj₁ live′
        where
          I   = inv pb
          fs′ = CJ.popF P r v fs
          σ′  = vstate frm bl c (set e d v) (CJ.popV P v m) st
          C′ : Chain (PopInv.f I) (FunP.B P) (keepsA P) (FunP.h P) st (PopInv.sv I) (fret fs) fs′
          C′ = chain-keep {fs = fs} {fs′} (λ lt → above-write rgs r v (proj₁ (proj₁ bl0 lt))) refl (λ _ _ _ → refl) (PopInv.C I)
          frames′ : Frames (FunP.B P) (keepsA P) (FunP.h P) st fs′
          frames′ = subst (λ A → Chain (AllocState.current-frame A) (FunP.B P) (keepsA P) (FunP.h P) st (savedOf A) (fret fs) fs′) (sym (lv I)) C′
          -- a frame pushed under the popped one was pushed under the old top
          up : ∀ g → PushedIn (PopInv.f I) (proj₁ (PopInv.sv I)) (proj₂ (PopInv.sv I)) g
             → PushedIn cur (AllocState.saved-frames al) (AllocState.marks al) g
          up g p = subst (λ S → PushedIn cur (proj₁ S) (proj₂ S) g) (sym (PopInv.eq I)) (inj₂ p)
          vstk′ : VStk σ′ fs′
          vstk′ = subst (λ A → VStk σ′ (record fs′ { falloc = A })) (sym (lv I))
                        (vstkC (λ g p → VStk.at vs g (up g p)) (λ g p → VStk.wns vs g (up g p)))
          a′ : AtO P st σ′
          st-eq : stepS VP σ₀ ≡ vstate frm bl c (proj₁ (stepI (vpop d) e m)) (proj₂ (stepI (vpop d) e m)) st
          st-eq = CJ.step-eq P {σ₀} refl (CJ.vm-runs P Rn)
          a′ = subst (AtO P st) st-eq (stays L tt (after P (just (vpop d)) (λ _ _ _ → refl) c))
          live′ : Live σ′ fs′
          live′ = record { P = P ; run = Rn′ ; frames = frames′ ; frm = Live.frm L ; place = proj₁ (proj₁ a′)
                         ; own = proj₂ a′ ; rok = Live.rok L ; vstk = vstk′ }
      J = CJ.joint-vpop P Rel d c frm bl e m st fs fr0 Rn sq vw wns sl′ qr (λ σ f S → inj₂ S)
