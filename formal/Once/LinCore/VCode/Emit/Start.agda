-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Start (was `VEmitStart`, T4b) — plan 0.159 (D743 item 5): ★ THE EMISSION'S
-- START for `VCode.Emit.StepResidue.Steps.ImageFacts.stepSimG`. The flat run begins at
-- master's start (`start-fs`: outside every frame, nothing in the heap or
-- the log), the image's first instruction (`c-start`, fetched at 0 of
-- `progC`) opens main's frame, and there the VCode machine's start
-- (`v₀`, main's entry over the memory after that step: `VBaseE.EB.vstart
-- VOwedApex.Start.m₀` at `mainF = mainV`) is related: an initial `Live`
-- (P = `funP mainF`, its `Run`: main's entry code at pc 1, block 0's label
-- after it; no frames below; placed at main's entry; main's returns with
-- an empty stack).
--
-- Over abstract names (D700): the program `mainF`, `VP`, the image with
-- `img : image ≡ progC mainF VP`; main's checker results are parameters
-- (as `pv` is for `VP`). `P` is a parameter with `MainP P` (its fields
-- main's): at `ImageFacts.funP mainF okM (inj₁ refl) …` every field is
-- `refl`. This module does not import `VCode.Emit.Step` (whose own check runs
-- past the 60 s cap); the call `stepSimG se sl (fst img fq) (ini P M)`
-- sits where `ImageFacts` is opened.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; _+_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Label using (EntryId)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Compile.Check
import Once.LinCore.VCode.Emit.Straight
import Once.LinCore.VCode.Emit.Assemble
import Once.LinCore.VCode.Emit.SuspendedCallers
import Once.LinCore.VCode.Compile.Bounds
open import Once.LinCore.VCode.Emit.RegsKept using (module Bounded)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ)

module Once.LinCore.VCode.Emit.Start (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module Step; module Machine)
open import Once.LinCore.VCode.Emit.Placed fmt using (here; PlacedIn; prevP)

------------------------------------------------------------------------
-- ★ block 0's label first in a function's blocks
------------------------------------------------------------------------

lab0 : ∀ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
       (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (ps : ℕ → List ℕ) (m : ℕ) (bs : List (VBlock ℕ))
     → 0 < length bs
     → FlatMachine.fetch {FS} (Once.LinCore.VCode.Compile.Emit.Emit.InFun.blocksC fmt ldConst k ro owner B fb col us ps 0 m bs) 0
       ≡ just (instr-ctrl (c-label (Once.LinCore.VCode.Compile.Emit.labOf fmt owner 0)))
lab0 ldConst k ro owner B fb col us ps m (b ∷ bs) _ = refl

------------------------------------------------------------------------
-- ★ the start: master's state, the image's first step, the VCode machine's start memory
------------------------------------------------------------------------

module Start {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) (mainF : VFun ℕ)
             (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS) where
  open FlatMachine {FS} using (FlatState; module FlatState; mkFlat; flat-exec-instr; fetch)
  open FlatStepsAPI {FS} using (FlatSteps; []; _∷_)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; ∅)
  -- master's start (`VCode.Apex.OwedInstance.Start.start-fs`)
  start-fs : FlatState
  start-fs = mkFlat (mkLocState entry-regs (λ _ _ → nothing) (λ _ → nothing) false [] false false (λ _ → false))
                    (mkAllocState entry-frame [] 0 0 1 (λ _ → 0) (λ _ → false) []) 0

  -- after the image's first instruction (`VCode.Apex.OwedInstance.Start.fs₁`)
  fs₁ : FlatState
  fs₁ = flat-exec-instr (instr-ctrl (c-start (fr mainF) start-stack-words)) image start-fs

  -- (`VCode.Apex.OwedInstance.Start.m₀`)
  m₀ : Mem
  m₀ = mem (FlatState.floc fs₁) (FlatState.falloc fs₁)

  -- ★ the VCode machine's start (`VCode.Sim.Base.MainEnd.EB.vstart m₀` at `mainF = mainV`)
  v₀ : VState
  v₀ = vstate (fr mainF) (VFun.blocks mainF) (VFun.entry mainF) ∅ m₀ []

  -- ★ se, sl: the flat run starts running, its log empty
  se : ending (FlatState.floc start-fs) ≡ (false , false)
  se = refl

  sl : LocState.ev-log (FlatState.floc start-fs) ≡ []
  sl = refl

  -- ★ fst: the first step, the image's `c-start` (at the sizing)
  fst : ∀ free → image ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC fmt ldConst k ro H free mainF VP
      → fr mainF ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf fmt ldConst k ro H free mainF → FlatSteps image 1 start-fs fs₁
  fst free img fq = (refl , trans (cong (λ im → fetch im 0) img)
                             (cong (λ b → just (instr-ctrl (c-start b start-stack-words))) (sym fq))) ∷ []

------------------------------------------------------------------------
-- ★ (plan 0.159 route 1) the start at another sizing equal to this one's, another image (`c-start` reads none), program
-- and names (unread): `Apex.Instance.I.start-eq`
------------------------------------------------------------------------

resize : ∀ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) {fr₁ fr₂ : VFun ℕ → ℕ} (e : fr₁ ≡ fr₂)
           (VP VP′ : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H H′ : Once.Spec.Name.CanonicalName → ℕ) (image image′ : AbstractTrace)
           (mF : VFun ℕ) (ef : FrameSemantics.Frame FS) (er : Registers FS)
       → subst (Machine.VState {FS} {ℕ} Data.Nat._≟_ ldConst) e (Start.v₀ {FS} ldConst fr₁ VP k ro H image mF ef er)
         ≡ Start.v₀ {FS} ldConst fr₂ VP′ k ro H′ image′ mF ef er
resize ldConst refl VP VP′ k ro H H′ image image′ mF ef er = refl

------------------------------------------------------------------------
-- ★ the initial `Live`: main's frame related at the start
------------------------------------------------------------------------

-- `P` is main's parameters: `VCode.Emit.Step.Steps.ImageFacts.funP mainF okM (inj₁ refl) …`, whose fields are
-- these by definition (`MainP`, every field `refl` there)
module Init {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
            (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) (image : AbstractTrace)
            (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS)
            (mainF : VFun ℕ)
            (img : image ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC fmt ldConst k ro H free mainF VP)
            (fq : fr mainF ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf fmt ldConst k ro H free mainF)
            -- main's checker result, its returns with an empty stack, no parameters
            (okM : Once.LinCore.VCode.Check.Soundness.Valid.validF fmt ldConst k ro H mainF ≡ true)
            (rtM : Once.LinCore.VCode.Check.Soundness.retF fmt nothing mainF ≡ true)
            (pmM : VFun.params mainF ≡ [])
            -- plan 0.159 C12.4: its code within its bound (`ImageBounds.main-held`), at a frame of 0 reaching none (D817)
            (bM : All (Bounded.Fl {FS} H k (Once.LinCore.VCode.Compile.Bounds.Held.boundE H k (VFun.name mainF)) (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf fmt ldConst k ro H free mainF))
                      (Once.LinCore.VCode.Compile.Emit.Emit.InFun.bodyC fmt ldConst k ro (VFun.name mainF) (Once.LinCore.VCode.Compile.Emit.Emit.bufOf fmt ldConst k ro mainF)
                         (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf fmt ldConst k ro H free mainF) (Once.LinCore.VCode.Compile.Emit.EmitAt.colOf fmt ldConst k ro H mainF)
                         (Once.LinCore.VCode.Compile.Emit.Emit.usesF fmt ldConst k ro mainF) mainF)) where
  open FlatMachine {FS} using (FlatState; module FlatState; fetch)
  open Once.LinCore.VCode.Emit.Assemble.Assemble fmt {FS} ldConst fr VP k ro H image using (Live; Rel; after; module CJ; vstk-none)
  open Once.LinCore.VCode.Emit.SuspendedCallers.Calls fmt {FS} ldConst fr VP k ro H image using (FunP; module FunP; OwnP; bottom)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; usesF; module InFun)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (progC; funsC; frOf)
  open Once.LinCore.VCode.Check.Soundness.Valid fmt ldConst k ro H using (module OfValid)
  open Once.LinCore.VCode.Compile.Alloc fmt using (none; module Walk)
  open Once.LinCore.VCode.Compile.Check fmt using (apart; module Defd)
  open Once.LinCore.VCode.Compile.Bounds.Held H k using (boundE)
  open Start {FS} ldConst fr VP k ro H image mainF entry-frame entry-regs using (start-fs; fs₁; v₀; se; sl; fst)

  nm = VFun.name mainF
  bs = VFun.blocks mainF
  psM = InFun.paramsAt nm (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) bs
  LIM = Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt mainF)
  PmM = Once.LinCore.VCode.Compile.Alloc.paramsOf fmt bs

  -- ★ `P` is main's (each `refl` at `funP mainF …`)
  record MainP (P : FunP) : Set where
    field
      eO   : FunP.owner P ≡ nm
      eB   : FunP.B P ≡ bufOf mainF
      efb  : FunP.fb P ≡ frOf mainF
      ecol : FunP.col P ≡ colOf mainF
      eus  : FunP.us P ≡ usesF mainF
      eps  : FunP.ps P ≡ psM
      enb  : FunP.nb P ≡ length bs
      eLI  : FunP.LI P ≡ LIM
      ePm  : FunP.Pm P ≡ PmM
      eFR  : FunP.FR P ≡ frOf mainF
      efn  : FunP.fn P ≡ mainF
      eh   : FunP.h P ≡ boundE nm

  private
    cE = InFun.codeC nm (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) psM 0 (length bs) (VFun.entry mainF)
    E  = proj₁ cE
    Bk = InFun.blocksC nm (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) psM 0 (proj₂ cE) bs

    -- the image past `c-start`: main's body, then the functions
    atB : Once.LinCore.VCode.Emit.Straight.At {FS} (progC mainF VP) 1 ((E ++ Bk) ++ funsC VP)
    atB j i e = e

    atEB : Once.LinCore.VCode.Emit.Straight.At {FS} image 1 (E ++ Bk)
    atEB = subst (λ im → Once.LinCore.VCode.Emit.Straight.At {FS} im 1 (E ++ Bk)) (sym img)
                 (Once.LinCore.VCode.Emit.Straight.At-++ˡ {FS} (progC mainF VP) 1 (E ++ Bk) (funsC VP) atB)

    -- main's entry code at pc 1
    atE : Once.LinCore.VCode.Emit.Straight.At {FS} image 1 E
    atE = Once.LinCore.VCode.Emit.Straight.At-++ˡ {FS} image 1 E Bk atEB

    -- block 0's label right after it
    fallE : 0 < length bs → fetch image (1 + length E) ≡ just (instr-ctrl (c-label (Once.LinCore.VCode.Compile.Emit.labOf fmt nm 0)))
    fallE lt = subst (λ q → fetch image q ≡ just (instr-ctrl (c-label (Once.LinCore.VCode.Compile.Emit.labOf fmt nm 0))))
                     (Data.Nat.Properties.+-identityʳ (1 + length E))
                     (Once.LinCore.VCode.Emit.Straight.At-++ʳ {FS} image 1 E Bk atEB 0 _
                        (lab0 {FS} ldConst k ro nm (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) psM (proj₂ cE) bs lt))

    -- over `P`'s fields
    atG : ∀ {o B fb col us ps nb} → o ≡ nm → B ≡ bufOf mainF → fb ≡ frOf mainF → col ≡ colOf mainF → us ≡ usesF mainF
        → ps ≡ psM → nb ≡ length bs
        → Once.LinCore.VCode.Emit.Straight.At {FS} image 1 (proj₁ (InFun.codeC o B fb col us ps 0 nb (VFun.entry mainF)))
    atG refl refl refl refl refl refl refl = atE

    fallG : ∀ {o B fb col us ps nb} → o ≡ nm → B ≡ bufOf mainF → fb ≡ frOf mainF → col ≡ colOf mainF → us ≡ usesF mainF
          → ps ≡ psM → nb ≡ length bs
          → 0 < nb → fetch image (1 + length (proj₁ (InFun.codeC o B fb col us ps 0 nb (VFun.entry mainF))))
                     ≡ just (instr-ctrl (c-label (Once.LinCore.VCode.Compile.Emit.labOf fmt o 0)))
    fallG refl refl refl refl refl refl refl = fallE

    belG : ∀ {o B fb col us ps nb h FR} → o ≡ nm → B ≡ bufOf mainF → fb ≡ frOf mainF → col ≡ colOf mainF → us ≡ usesF mainF
         → ps ≡ psM → nb ≡ length bs → h ≡ boundE nm → FR ≡ frOf mainF
         → All (Bounded.Fl {FS} H k h FR) (proj₁ (InFun.codeC o B fb col us ps 0 nb (VFun.entry mainF)))
    belG refl refl refl refl refl refl refl refl refl = ++⁻ˡ E bM

    apG : ∀ {col LI Pm} → col ≡ colOf mainF → LI ≡ LIM → Pm ≡ PmM
        → apart col (proj₂ (Walk.walk none LI Pm (VFun.entry mainF))) ≡ true
    apG refl refl refl = OfValid.S.apE mainF okM

    dfG : ∀ {LI Pm} → LI ≡ LIM → Pm ≡ PmM → Defd.codeD LI Pm (VFun.params mainF) (VFun.entry mainF) ≡ true
    dfG refl refl = OfValid.S.dfE mainF okM

    dfn₀ : ∀ n → Once.LinCore.VCode.Compile.Alloc.memN fmt n (VFun.params mainF) ≡ true → Σ (StoredValue FS) λ w → Machine.∅ {FS} {ℕ} Data.Nat._≟_ ldConst fr n ≡ just w
    dfn₀ n m = absurd (subst (λ ps → Once.LinCore.VCode.Compile.Alloc.memN fmt n ps ≡ true) pmM m)
      where
        absurd : false ≡ true → Σ (StoredValue FS) λ w → Machine.∅ {FS} {ℕ} Data.Nat._≟_ ldConst fr n ≡ just w
        absurd ()

  module _ (P : FunP) (M : MainP P) where
    open MainP M

    -- ★ main's frame related at the start
    run₀ : CJ.Run P v₀ fs₁
    run₀ = record
      { rel    = record { al-eq = refl ; hlt-eq = refl ; flt-eq = refl ; lft-eq = refl ; log-eq = refl ; pub = λ l _ → refl }
      ; runs   = refl
      ; slots  = CJ.slotsOK {P} (λ _ → trans fq (sym eFR)) (λ ()) (λ ()) (λ ())
      ; names  = λ n _ w ()
      ; apartC = apG ecol eLI ePm
      ; D      = VFun.params mainF
      ; defd   = dfG eLI ePm
      ; dfn    = dfn₀
      ; ns     = λ n w ()
      ; hns    = λ hl w ()
      ; nx     = 0
      ; lab    = length bs
      ; at     = atG eO eB efb ecol eus eps refl
      ; bel    = belG eO eB efb ecol eus eps refl eh eFR
      ; fall   = λ lt → fallG eO eB efb ecol eus eps refl (subst (0 <_) enb lt) }

    private
      -- main's entry, a block's start
      pl₀ : Σ (PlacedIn (FunP.fn P) (VFun.blocks mainF) (VFun.entry mainF)) λ a → OwnP P (prevP {F = FunP.fn P} (proj₂ a)) (VFun.entry mainF)
      pl₀ = subst (λ F → Σ (PlacedIn F (VFun.blocks mainF) (VFun.entry mainF)) λ a → OwnP P (prevP {F = F} (proj₂ a)) (VFun.entry mainF)) (sym efn)
                  ((refl , inj₁ here) , after P nothing (λ _ _ _ → refl) (VFun.entry mainF))

    -- ★★ ini: the initial `Live`
    live₀ : Live v₀ fs₁
    live₀ = record
      { P = P ; run = run₀ ; frames = bottom _ _ _ _ _ _ (λ ()) ; frm = trans fq (sym eFR)
      ; place = proj₁ pl₀ ; own = proj₂ pl₀
      ; rok = subst (λ F → Once.LinCore.VCode.Check.Soundness.retF fmt nothing F ≡ true) (sym efn) rtM
      ; vstk = vstk-none (λ ()) }

    ini : Rel v₀ fs₁
    ini = inj₁ live₀
