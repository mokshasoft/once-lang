-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedWhole — plan 0.159 step 4a (3e): ★★ THE STEP OVER A WHOLE PROGRAM, some of its functions emitted through
-- their frame register. Three relations of the VCode machine and the emitted program `R` (`WRel`): a plain function runs, the
-- states related as by the plain program `C`; a framed one runs, its pushed words on both (`FramedRel.FLive`); both stopped.
-- Each step of `C`'s theorem is one of `R`'s (`step`): a plain function's by `FramedLock.same`, a call's by `lock`, ending where the
-- callee's relation starts; a framed one's by `FramedRel.steady`, its pushes and pops, its return by `lock` once its words are
-- popped. A framed function's fault is the VCode run's (`Falls`): nothing is owed.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.List.Base using (List; []; _∷_; length)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Emit.FramedLock

module Once.LinCore.VCode.Emit.FramedWhole (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C R : AbstractTrace) (owner : EntryId)
  -- the framed functions, and where both programs have what
  {I : Set} (FN : I → Once.LinCore.VCode.Syntax.VFun fmt ℕ) (Pl : ℕ → Set) (En Hd Bd : I → ℕ → Set)
  (M : Once.LinCore.VCode.Emit.FramedLock.Map fmt {FS} ldConst k ro H C R (λ f → fr (FN f)) Pl En Hd Bd) where

import Data.Nat
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; n≤1+n)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (just)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VCode; _⨾_; ret; vpop; module Step; module Machine)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; Obs; vctrl; ctrlC)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Seg; module Seg; one; related; kindC; Anywhere)
open import Once.LinCore.VCode.Emit.StepSimulationWindowed fmt ans bw using (Fz; Falls)
open import Once.LinCore.VCode.Emit.StepKind using (Kind; still; words; back; into)
open import Once.LinCore.VCode.Emit.Steady {FS} using (Mv; shifts; pushes; enters; steady-mv; steady-in; mv-tame)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (pushedB; not-pushed)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Landing fmt {FS} ldConst fr k ro H using (Landed; module Landed)
open import Once.LinCore.VCode.Compile.EntryCode fmt ldConst k ro H using (entryR)
import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Emit.RunningFunction fmt {FS} ldConst fr VP using (RunsAt; runs-at; module RunsAt; stay)
open import Once.LinCore.VCode.Emit.StepMoves fmt ans bw {FS} ldConst fr VP using (still-stays; follow; next; onward; gone)
open import Once.LinCore.VCode.Emit.FramesAscend fmt {FS} using (AscF; asc-chain)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; onto; ontoA)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (own; over; Grown; none; more)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst
  using (ontoV; ontoM; Framed; f-mov; f-ld; f-st; f-addr; f-alloc; f-freec; f-lit; f-tag; f-code; f-z; f-nz; f-bumpt; f-room; f-fits; f-op)
open import Once.LinCore.VCode.Emit.FramedGood fmt {FS} ldConst fr VP k ro H C owner using (step-onto)
open import Once.LinCore.VCode.Emit.FramedBody fmt ans bw {FS} ldConst fr VP k ro H C owner
  using (FBody; b-ins; b-push; b-pushz; b-pop; b-jmp; b-brt; b-ret; FFun; body-at; still-code; along)
open import Once.LinCore.VCode.Emit.FramedFault fmt {FS} ldConst fr VP k ro H C owner using (Fltσ; module Flt; module Fltσ; running; flt-pop; flt-ret; pop-stops; ret-stops)
open import Once.LinCore.VCode.Emit.FramedFalls fmt ans bw {FS} ldConst fr VP k ro H C owner using (falls)
open import Once.LinCore.VCode.Emit.FramedResidue fmt ans bw {FS} ldConst fr VP k ro H C owner using (res-peel)
import Once.LinCore.VCode.Emit.FramedChain
import Once.LinCore.VCode.Emit.FramedCells
import Once.LinCore.VCode.Emit.FramedRel
import Once.LinCore.VCode.Emit.FramedRelPush
import Once.LinCore.VCode.Emit.FramedRelPop
import Once.LinCore.VCode.Trace.Residue
open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr VP using (VResR; frozen)
open FlatStepsAPI {FS} using (FlatSteps; [])
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState; module FlatState; find-entry)
open FlatState using (floc; falloc; fpc; fret)
open Assemble ldConst fr VP k ro H C using (Live; module Live; Rel; LitC; module CJ)
open Calls ldConst fr VP k ro H C using (FunP; module FunP; Chain; bottom; above; pushed)
open Stopped ldConst using (Stop; module Stop)
open Rel ldConst using (module MemRel)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (module Mem)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; findFn)
private
  module PL = Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At; Stays; stay)
  module L  = Once.LinCore.VCode.Emit.FramedLock fmt {FS} ldConst k ro H C R using (Go; Locked; at-bd; at-go; at-hd; leaves; lock; same; module Map)
  FRs : I → ℕ
  FRs f = fr (FN f)

Go : ℕ → Set
Go = L.Go FRs Pl En Hd Bd

private
  module FR (f : I) = Once.LinCore.VCode.Emit.FramedRel fmt ans bw {FS} ldConst fr VP k ro H C R owner (FN f) (FRs f) (Bd f) (L.Map.body M f) (All Go) using (FLive; FRel; flive; live-good; steady; module FLive)
  module FP (f : I) = Once.LinCore.VCode.Emit.FramedRelPush fmt ans bw {FS} ldConst fr VP k ro H C R owner (FN f) (FRs f) (Bd f) (L.Map.body M f) (All Go) using (step-push; step-pushz)
  module FQ (f : I) = Once.LinCore.VCode.Emit.FramedRelPop fmt ans bw {FS} ldConst fr VP k ro H C R owner (FN f) (FRs f) (Bd f) (L.Map.body M f) (All Go) using (step-pop)

  hlt : VState → Bool
  hlt σ = LocState.halted (Mem.loc (VState.vmem σ))

  O : VState → _
  O σ = Obs {FS} ldConst fr (locOf {FS} ldConst fr σ)

  t≢f : true ≡ false → ⊥
  t≢f ()

-- ★ what is asked of the program: of its functions, of its pcs, and the plain program's step
record Parts (Plain : VFun ℕ → Set) : Set₁ where
  field
    lc     : LitC
    finds  : ∀ {q F j} → findFn VP q ≡ just F → find-entry C q ≡ just j
           → (Plain F × Go (suc j + length (entryR (fr F) F))) ⊎ Σ I λ f → (FN f ≡ F) × Bd f (suc j + length (entryR (fr F) F))
    bodies : ∀ f → FFun (FN f)
    big    : ∀ f → fr (FN f) ≡ 0 → ⊥
    bd-go  : ∀ f {pc} → Bd f pc → Go pc → ⊥
    bd-hd  : ∀ f g {pc} → Bd f pc → Hd g pc → ⊥
    bd-bd  : ∀ f g {pc} → Bd f pc → Bd g pc → f ≡ g
    obsC   : ∀ {σ fs} → Rel σ fs → Obs {FS} ldConst fr (floc fs) ≡ O σ
    -- a plain function's step
    stepP  : ∀ {F σ fs} → Plain F → RunsAt Plain F σ → Live σ fs → VResR σ → (Fz {FS} ldConst fr σ → VResR (stepS VP σ))
           → Seg {FS} ldConst fr VP C Rel (Landed VP C) σ fs
    -- a framed one's, that moves no frame
    stepF  : ∀ {σ fs} → FBody (VState.code σ) → kindC (VState.code σ) ≡ still → Live σ fs → VResR σ → (Fz {FS} ldConst fr σ → VResR (stepS VP σ))
           → Seg {FS} ldConst fr VP C Rel (Landed VP C) σ fs
    -- its return
    stepB  : ∀ {frm bl xs e m st fs} → Live (vstate frm bl (ret xs) e m st) fs
           → Σ ℕ λ N → Σ FlatState λ fs′ → Σ (FlatSteps C N fs fs′) λ ch
             → Rel (stepS VP (vstate frm bl (ret xs) e m st)) fs′ × vctrl {FS} ldConst fr (vstate frm bl (ret xs) e m st) ≤ chain-ctrls ch × Mv back ch

-- ★ the return addresses are the suspended callers' number
chain-len : ∀ {g b a h st sv rs fs} → Chain g b a h st sv rs fs → length rs ≡ length st
chain-len (bottom _ _ _ _ _ _ _)     = refl
chain-len (above _ _ _ _ _ _ _ c)   = cong suc (chain-len c)
chain-len (pushed _ _ c)             = chain-len c

private
  -- what a chain of a kind has, one that counts alike has
  mv-as : ∀ {n m a b} {x : FlatSteps C n a b} {y : FlatSteps R m a b} u → shifts y ≡ shifts x → pushes y ≡ pushes x → enters y ≡ enters x → Mv u x → Mv u y
  mv-as still s p e z       = trans s z
  mv-as words s p e z       = trans e z
  mv-as back  s p e (z , w) = trans p z , trans e w
  mv-as into  s p e z       = trans p z

  -- a step that is no call enters nothing
  no-enter : ∀ {n a b} (ch : FlatSteps C n a b) u → (u ≡ into → ⊥) → Mv u ch → enters ch ≡ 0
  no-enter ch still n z       = steady-in ch z
  no-enter ch words n z       = z
  no-enter ch back  n (_ , z) = z
  no-enter ch into  n z       = ⊥-elim (n refl)

  -- a framed instruction moves no frame
  framed-still : ∀ {i} → Framed i → ∀ c → kindC (i ⨾ c) ≡ still
  framed-still (f-mov _ _) c = refl
  framed-still (f-ld _ _ _) c = refl
  framed-still (f-st _ _ _) c = refl
  framed-still (f-addr _ _ _) c = refl
  framed-still (f-alloc _ _) c = refl
  framed-still (f-freec _ _ _) c = refl
  framed-still (f-lit _ _ _) c = refl
  framed-still (f-tag _ _) c = refl
  framed-still (f-code _ _) c = refl
  framed-still (f-z _ _) c = refl
  framed-still (f-nz _ _) c = refl
  framed-still (f-bumpt _ _) c = refl
  framed-still (f-room _) c = refl
  framed-still f-fits c = refl
  framed-still (f-op _ _ _ _) c = refl

  is-into : ∀ u → (u ≡ into) ⊎ (u ≡ into → ⊥)
  is-into still = inj₂ (λ ())
  is-into words = inj₂ (λ ())
  is-into back  = inj₂ (λ ())
  is-into into  = inj₁ refl

  rets-of : ∀ {fs} → L.Locked FRs Pl En Hd Bd fs → All Go (fret fs)
  rets-of (L.at-go _ rs)     = rs
  rets-of (L.at-hd _ _ _ rs) = rs
  rets-of (L.at-bd _ _ rs)   = rs

  live-runs : ∀ {σ fs} → Live σ fs → LocState.halted (floc fs) ≡ false
  live-runs L = CJ.Run.runs {Live.P L} (Live.run L)

  alive : ∀ {σ fs} → Rel σ fs → LocState.halted (floc fs) ≡ false → Live σ fs
  alive (inj₁ L) h = L
  alive (inj₂ S) h = ⊥-elim (t≢f (trans (sym (Stop.f-halted S)) h))

  ended : ∀ {σ fs} → Rel σ fs → LocState.halted (floc fs) ≡ true → hlt σ ≡ true
  ended (inj₁ L) h = ⊥-elim (t≢f (trans (sym h) (live-runs L)))
  ended (inj₂ S) h = Stop.v-halted S

module _ {Plain : VFun ℕ → Set} (T : Parts Plain) where
  open Parts T

  -- ★ THE RELATION
  data WRel (σ : VState) (fs : FlatState) : Set where
    w-pl : Live σ fs → (Σ (VFun ℕ) λ F → Plain F × RunsAt Plain F σ) → Go (fpc fs) → All Go (fret fs) → AscF fs → WRel σ fs
    w-fr : ∀ f → FR.FLive f σ fs → RunsAt Plain (FN f) σ → WRel σ fs
    w-st : Stop (VState.vmem σ) fs → WRel σ fs

  obsW : ∀ {σ fs} → WRel σ fs → Obs {FS} ldConst fr (floc fs) ≡ O σ
  obsW (w-pl L _ _ _ _) = obsC (inj₁ L)
  obsW (w-fr f (FR.flive A σ₀ fs₀ refl refl L _ _ _ _ _ _) _) = obsC {σ₀} {fs₀} (inj₁ L)
  obsW {σ} {fs} (w-st S) = obsC {σ} {fs} (inj₂ S)

  Step : VState → FlatState → Set
  Step σ fs = Seg {FS} ldConst fr VP R WRel (Anywhere {FS} ldConst fr) σ fs ⊎ Falls {FS} ldConst fr VP σ

  private
    -- the plain program's segment, by a chain of the emitted one that counts alike
    reseat : ∀ {Lands σ fs} (g : Seg {FS} ldConst fr VP C Rel Lands σ fs) (ch : FlatSteps R (Seg.M g) fs (Seg.fs′ g))
           → chain-ctrls ch ≡ chain-ctrls (Seg.ch g) → shifts ch ≡ shifts (Seg.ch g) → pushes ch ≡ pushes (Seg.ch g) → enters ch ≡ enters (Seg.ch g)
           → WRel (stepsS VP (suc (Seg.K g)) σ) (Seg.fs′ g) → Seg {FS} ldConst fr VP R WRel (Anywhere {FS} ldConst fr) σ fs
    reseat {σ = σ} g ch c s p e r = record
      { K = Seg.K g ; M = Seg.M g ; fs′ = Seg.fs′ g ; ch = ch ; rel = r ; ctl = subst (_ ≤_) (sym c) (Seg.ctl g) ; qt = Seg.qt g
      ; mv = mv-as {x = Seg.ch g} {y = ch} (kindC (VState.code σ)) s p e (Seg.mv g) ; al = Seg.al g ; lnd = _ }

    -- a VCode step into a fault
    faults : ∀ {σ} → hlt (stepS VP σ) ≡ true → Fltσ (stepS VP σ) → Falls {FS} ldConst fr VP σ
    faults h f = record { K = 0 ; stops = h ; fault = Flt.is-fault (Fltσ.at-mem f) h ; quiet = λ { zero _ → refl , refl ; (suc _) () } }

    --------------------------------------------------------------------
    -- a plain function runs
    --------------------------------------------------------------------

    module _ {F σ fs} (L : Live σ fs) (pl : Plain F) (rn : RunsAt Plain F σ) (p : Go (fpc fs)) (rs : All Go (fret fs)) (a : AscF fs)
             (g : Seg {FS} ldConst fr VP C Rel (Landed VP C) σ fs) where
      private
        σ′ = stepsS VP (suc (Seg.K g)) σ
        fs′ = Seg.fs′ g

      -- no call: outside the framed functions still
      on-plain : (kindC (VState.code σ) ≡ into → ⊥) → Seg {FS} ldConst fr VP R WRel (Anywhere {FS} ldConst fr) σ fs
      on-plain n =
        let (ch , c , s , pu , e , o) = L.same FRs Pl En Hd Bd M (Seg.ch g) (no-enter (Seg.ch g) _ n (Seg.mv g)) (λ _ → p , rs)
        in reseat g ch c s pu e (to o (Seg.rel g))
        where
          to : (LocState.halted (floc fs′) ≡ false → Go (fpc fs′) × All Go (fret fs′)) → Rel σ′ fs′ → WRel σ′ fs′
          to o (inj₂ S)  = w-st S
          to o (inj₁ L′) =
            let (F₁ , g₁ , R₁) = next Plain {F} {σ} pl rn n
                (q , qs)       = o (live-runs L′)
            in w-pl L′ (F₁ , g₁ , follow Plain (Seg.K g) {F₁} {stepS VP σ} R₁ (Seg.al g)) q qs (asc-chain (Seg.ch g) a)

      -- a call: at its callee's code, in a plain function or in a framed one's body
      on-call : kindC (VState.code σ) ≡ into → Seg {FS} ldConst fr VP R WRel (Anywhere {FS} ldConst fr) σ fs
      on-call i =
        let (ch , c , s , pu , e , E) = L.lock FRs Pl En Hd Bd M (Seg.ch g) (Landed.runs D) (L.at-go p rs) (mv-tame (Seg.ch g) _ (Seg.mv g))
        in reseat g ch c s pu e (at E (finds (Landed.found D) (Landed.entry D)))
        where
          D  = Seg.lnd g i (live-runs L)
          L′ = alive (Seg.rel g) (Landed.runs D)
          F₂ = Landed.F D
          a′ = asc-chain (Seg.ch g) a
          R₂ : RunsAt Plain F₂ σ′
          R₂ = let (F₁ , R₁) = onward Plain {F} {σ} pl rn
               in runs-at (Landed.blks D , subst (Once.LinCore.VCode.Emit.Placed.Pos fmt F₂) (sym (Landed.code D)) (inj₁ Once.LinCore.VCode.Emit.Placed.here)) (Landed.frm D)
                          (RunsAt.stk (follow Plain (Seg.K g) {F₁} {stepS VP σ} R₁ (Seg.al g)))
          framed : ∀ f → FN f ≡ F₂ → Bd f (fpc fs′) → L.Locked FRs Pl En Hd Bd fs′ → WRel σ′ fs′
          framed f q b (L.at-go w _)       = ⊥-elim (bd-go f b w)
          framed f q b (L.at-hd f′ w _ _) = ⊥-elim (bd-hd f f′ b w)
          framed f q b (L.at-bd f′ S ws)  = same-f (bd-bd f f′ b (FRC.At.here S)) S
            where
              module FRC = Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H (FRs f′) (own (falloc fs′)) C R (Bd f′) using (module At)
              R₃ : RunsAt Plain (FN f) σ′
              R₃ = subst (λ G → RunsAt Plain G σ′) (sym q) R₂
              on-v : σ′ ≡ ontoV fr VP (own (falloc fs′)) σ′
              on-v = cong (λ A → record σ′ { vmem = record { loc = Mem.loc (VState.vmem σ′) ; alloc = A } })
                          (own-eq (MemRel.al-eq (CJ.Run.rel {Live.P L′} (Live.run L′))))
                where
                  own-eq : ∀ {x y : AllocState {FS}} → x ≡ y → x ≡ ontoA (own y) x
                  own-eq refl = refl
              same-f : f ≡ f′ → Once.LinCore.VCode.Emit.FramedChain.At fmt {FS} ldConst k ro H (FRs f′) (own (falloc fs′)) C R (Bd f′) fs′ → WRel σ′ fs′
              same-f refl S = w-fr f (FR.flive (own (falloc fs′)) σ′ fs′ on-v refl L′ none a′ tt S (RunsAt.at R₃) ws) R₃
          at : L.Locked FRs Pl En Hd Bd fs′ → (Plain F₂ × Go (suc (Landed.j D) + length (entryR (fr F₂) F₂)))
             ⊎ (Σ I λ f → (FN f ≡ F₂) × Bd f (suc (Landed.j D) + length (entryR (fr F₂) F₂))) → WRel σ′ fs′
          at E (inj₁ (g₂ , w))     = w-pl L′ (F₂ , g₂ , R₂) (subst Go (sym (Landed.pc D)) w) (rets-of E) a′
          at E (inj₂ (f , q , w)) = framed f q (subst (Bd f) (sym (Landed.pc D)) w) E

    --------------------------------------------------------------------
    -- a framed function runs
    --------------------------------------------------------------------

    module _ (f : I) where

      -- a segment of its own relation
      own-seg : ∀ {σ fs} → RunsAt Plain (FN f) σ → PL.Stays (VState.code σ) → Seg {FS} ldConst fr VP R (FR.FRel f) (Anywhere {FS} ldConst fr) σ fs
              → Seg {FS} ldConst fr VP R WRel (Anywhere {FS} ldConst fr) σ fs
      own-seg {σ} rn s g = related {FS} ldConst fr g (to (Seg.rel g))
        where
          to : FR.FRel f (stepsS VP (suc (Seg.K g)) σ) (Seg.fs′ g) → WRel (stepsS VP (suc (Seg.K g)) σ) (Seg.fs′ g)
          to (inj₂ S) = w-st S
          to (inj₁ X) = w-fr f X (follow Plain (Seg.K g) {FN f} {stepS VP σ} (stay Plain {FN f} {σ} rn s) (Seg.al g))

      module _ {A σ₀ fs₀} (L : Live σ₀ fs₀) (G : Grown (falloc fs₀) A) where

        -- its own frame is no pushed one
        bare-no : RunsAt Plain (FN f) σ₀ → pushedB fs₀ ≡ false
        bare-no rn = not-pushed fs₀ (λ q → big f (trans (sym (RunsAt.frm rn)) (trans (Live.frm L) (CJ.SlotsOK.bare {Live.P L} (CJ.Run.slots {Live.P L} (Live.run L)) q))))

        -- the peeled state, its own frames on
        on-own : ontoV fr VP (own (falloc fs₀)) σ₀ ≡ σ₀
        on-own = cong (λ B → record σ₀ { vmem = record { loc = Mem.loc (VState.vmem σ₀) ; alloc = B } }) (own-eq (MemRel.al-eq (CJ.Run.rel {Live.P L} (Live.run L))))
          where
            own-eq : ∀ {x y : AllocState {FS}} → x ≡ y → ontoA (own y) x ≡ x
            own-eq refl = refl

      -- ★ moving no frame
      on-still : ∀ {A σ₀ fs₀} (X : FR.FLive f (ontoV fr VP A σ₀) (onto A fs₀)) → FR.FLive.A X ≡ A → FR.FLive.σ₀ X ≡ σ₀ → FR.FLive.fs₀ X ≡ fs₀
               → RunsAt Plain (FN f) (ontoV fr VP A σ₀) → kindC (VState.code σ₀) ≡ still
               → VResR (ontoV fr VP A σ₀) → (Fz {FS} ldConst fr (ontoV fr VP A σ₀) → VResR (stepS VP (ontoV fr VP A σ₀))) → Step (ontoV fr VP A σ₀) (onto A fs₀)
      on-still {A} {σ₀} {fs₀} X@(FR.flive _ _ _ _ _ L G a cl S p bk) refl refl refl rn q r w = by (LocState.halted (floc (Seg.fs′ g))) refl
        where
          body : FBody (VState.code σ₀)
          body = body-at {FN f} {σ₀} (bodies f) p
          code = still-code body q
          good = FR.live-good f L
          w₀ : Fz {FS} ldConst fr σ₀ → VResR (stepS VP σ₀)
          w₀ z = res-peel A {stepS VP σ₀} (body-at {FN f} {stepS VP σ₀} (bodies f) (PL.stay (FN f) σ₀ p (proj₂ code))) (subst VResR (step-onto A (proj₁ code) good) (w z))
          g = stepF body q L (res-peel A {σ₀} body r) w₀
          kinds : ∀ j → j < suc (Seg.K g) → kindC (VState.code (stepsS VP j σ₀)) ≡ still
          kinds zero    _       = q
          kinds (suc j) (s≤s l) = Seg.al g j l
          W = along (bodies f) (suc (Seg.K g)) σ₀ p kinds
          by : ∀ b → LocState.halted (floc (Seg.fs′ g)) ≡ b → Step (ontoV fr VP A σ₀) (onto A fs₀)
          by false h = inj₁ (own-seg rn (proj₂ code) (FR.steady f lc X g (proj₁ W) (proj₂ W) (shifts-of (Seg.mv g)) h))
            where
              shifts-of : Mv (kindC (VState.code σ₀)) (Seg.ch g) → shifts (Seg.ch g) ≡ 0
              shifts-of m = subst (λ u → Mv u (Seg.ch g)) q m
          by true  h = inj₂ (falls lc A (Seg.K g) (proj₁ W) good (CJ.vm-runs (Live.P L) (Live.run L)) (ended (Seg.rel g) h) (Seg.qt g))

      -- ★ its return
      on-ret : ∀ {A frm bl xs e m st fs₀} (L : Live (vstate frm bl (ret xs) e m st) fs₀) → Grown (falloc fs₀) A → AscF fs₀
             → Once.LinCore.VCode.Emit.FramedChain.At fmt {FS} ldConst k ro H (FRs f) A C R (Bd f) fs₀ → All Go (fret fs₀)
             → RunsAt Plain (FN f) (vstate frm bl (ret xs) e m st) → Step (ontoV fr VP A (vstate frm bl (ret xs) e m st)) (onto A fs₀)
      on-ret {frm = frm} {bl} {xs} {e} {m} {st} {fs₀} L (more {B} G) a S bk rn =
        inj₂ (faults {ontoV fr VP (over B) (vstate frm bl (ret xs) e m st)} (ret-stops {frm} {bl} {xs} {e} {Mem.loc m} {ontoA (over B) (Mem.alloc m)} {st} refl) (flt-ret {m = ontoM (over B) m} (running {ontoV fr VP (over B) (vstate frm bl (ret xs) e m st)} (CJ.vm-runs (Live.P L) (Live.run L)))))
      on-ret {frm = frm} {bl} {xs} {e} {m} {st} {fs₀} L none a S bk rn =
        subst (λ σ → Step σ fs₀) (sym (on-own L none)) (by (hlt (stepS VP σ₀)) refl)
        where
          σ₀ = vstate frm bl (ret xs) e m st
          J  = stepB L
          fs′ = proj₁ (proj₂ J)
          ch  = proj₁ (proj₂ (proj₂ J))
          rl  = proj₁ (proj₂ (proj₂ (proj₂ J)))
          ct  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ J))))
          mv  = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J))))
          by : ∀ b → hlt (stepS VP σ₀) ≡ b → Step σ₀ fs₀
          by true  h = inj₂ (faults {σ₀} h (flt-ret {m = m} (running {σ₀} (CJ.vm-runs (Live.P L) (Live.run L)))))
          by false h = to rl
            where
              to : Rel (stepS VP σ₀) fs′ → Step σ₀ fs₀
              to (inj₂ Z)  = ⊥-elim (t≢f (trans (sym (Stop.v-halted Z)) h))
              to (inj₁ L′) = home (gone Plain rn h)
                where
                  home : (Σ (VFun ℕ) λ F′ → Plain F′ × RunsAt Plain F′ (stepS VP σ₀) × (suc (length (VState.stack (stepS VP σ₀))) ≡ length st)) → Step σ₀ fs₀
                  home (F′ , g′ , R′ , ln) =
                    let (ch′ , c , s , pu , en , _) = L.lock FRs Pl En Hd Bd M ch (live-runs L′) (L.at-bd f S bk) (proj₁ mv)
                        (q , qs) = L.leaves FRs Pl En Hd Bd M {f = f} ch (live-runs L′) S bk (proj₁ mv) (proj₂ mv)
                                     (≤-reflexive (trans (cong suc (chain-len (Live.frames L′))) (trans ln (sym (chain-len (Live.frames L))))))
                    in inj₁ (one {FS} ldConst fr (_ , fs′ , ch′ , w-pl L′ (F′ , g′ , R′) q qs (asc-chain ch a) , subst (_ ≤_) (sym c) ct
                                                  , mv-as {x = ch} {y = ch′} back s pu en mv , _))

      -- ★ any of its steps
      on-framed : ∀ {A} σ₀ {fs₀} → (L : Live σ₀ fs₀) → (G : Grown (falloc fs₀) A) → (a : AscF fs₀)
                → Once.LinCore.VCode.Emit.FramedCells.Cells fmt {FS} (locOf {FS} ldConst fr σ₀) (floc fs₀) G
                → Once.LinCore.VCode.Emit.FramedChain.At fmt {FS} ldConst k ro H (FRs f) A C R (Bd f) fs₀ → PL.At (FN f) σ₀ → All Go (fret fs₀)
                → RunsAt Plain (FN f) (ontoV fr VP A σ₀) → FBody (VState.code σ₀)
                → VResR (ontoV fr VP A σ₀) → (Fz {FS} ldConst fr (ontoV fr VP A σ₀) → VResR (stepS VP (ontoV fr VP A σ₀))) → Step (ontoV fr VP A σ₀) (onto A fs₀)
      on-framed {A} σ₀@(vstate frm bl (i ⨾ c) e m st) {fs₀} L G a cl S p bk rn (b-ins i′ b) r w =
        on-still (FR.flive A σ₀ fs₀ refl refl L G a cl S p bk) refl refl refl rn (framed-still i′ c) r w
      on-framed {A} σ₀@(vstate frm bl _ e m st) {fs₀} L G a cl S p bk rn (b-push {s} {c} b) r w =
        inj₁ (own-seg rn tt (FP.step-push f s (FR.flive A σ₀ fs₀ refl refl L G a cl S p bk) refl refl))
      on-framed {A} σ₀@(vstate frm bl _ e m st) {fs₀} L G a cl S p bk rn (b-pushz {s} {j} {c} b) r w =
        inj₁ (own-seg rn tt (FP.step-pushz f s j (FR.flive A σ₀ fs₀ refl refl L G a cl S p bk) refl refl))
      on-framed σ₀@(vstate frm bl _ e m st) {fs₀} L (more {B} G) a cl S p bk rn (b-pop {d} {c} b) r w =
        inj₁ (own-seg rn tt (FQ.step-pop f d (FR.flive (over B) σ₀ fs₀ refl refl L (more G) a cl S p bk) tt refl refl))
      on-framed σ₀@(vstate frm bl _ e m st) {fs₀} L none a cl S p bk rn (b-pop {d} {c} b) r w =
        inj₂ (faults {ontoV fr VP (own (falloc fs₀)) σ₀} (pop-stops {frm} {bl} {d} {c} {e} {Mem.loc m} {ontoA (own (falloc fs₀)) (Mem.alloc m)} {st} (bare-no L none (runs-at (RunsAt.at rn) (RunsAt.frm rn) (RunsAt.stk rn)))) (flt-pop {m = ontoM (own (falloc fs₀)) m} (running {ontoV fr VP (own (falloc fs₀)) σ₀} (CJ.vm-runs (Live.P L) (Live.run L)))))
      on-framed {A} σ₀@(vstate frm bl _ e m st) {fs₀} L G a cl S p bk rn b-jmp r w =
        on-still (FR.flive A σ₀ fs₀ refl refl L G a cl S p bk) refl refl refl rn refl r w
      on-framed {A} σ₀@(vstate frm bl _ e m st) {fs₀} L G a cl S p bk rn b-brt r w =
        on-still (FR.flive A σ₀ fs₀ refl refl L G a cl S p bk) refl refl refl rn refl r w
      on-framed σ₀@(vstate frm bl _ e m st) {fs₀} L G a cl S p bk rn b-ret r w =
        on-ret L G a S bk (runs-at (RunsAt.at rn) (RunsAt.frm rn) (RunsAt.stk rn))

  -- ★★ THE STEP
  step : ∀ {σ fs} → WRel σ fs → VResR σ → (Fz {FS} ldConst fr σ → VResR (stepS VP σ)) → Step σ fs
  step {σ} {fs} (w-pl L (F , pl , rn) p rs a) r w = by (is-into (kindC (VState.code σ)))
    where
      g = stepP pl rn L r w
      by : (kindC (VState.code σ) ≡ into) ⊎ (kindC (VState.code σ) ≡ into → ⊥) → Step σ fs
      by (inj₁ i) = inj₁ (on-call L pl rn p rs a g i)
      by (inj₂ n) = inj₁ (on-plain L pl rn p rs a g n)
  step (w-fr f (FR.flive A σ₀ fs₀ refl refl L G a cl S p bk) rn) r w =
    on-framed f σ₀ L G a cl S p bk rn (body-at {FN f} {σ₀} (bodies f) p) r w
  step {σ} {fs} (w-st S) r w =
    inj₁ (one {FS} ldConst fr (0 , fs , [] , subst (λ τ → WRel τ fs) (sym (frozen σ (Stop.v-halted S))) (w-st S)
                              , subst (λ b → (if b then 0 else ctrlC {FS} ldConst fr (VState.code σ)) ≤ 0) (sym (Stop.v-halted S)) z≤n
                              , steady-mv [] (kindC (VState.code σ)) refl , _))
