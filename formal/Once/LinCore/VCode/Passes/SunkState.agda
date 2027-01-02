-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.SunkState — plan 0.159, ana Part B, B4: ★ A RUN AND ITS SUNK RUN.
-- `Rel σ σ′`: the unsunk machine at `σ`, the sunk one at `σ′`, the pending instructions `D` between their codes
-- (`Passes.Sunk.Sk`): the unsunk names are the sunk ones with `D` run (`PureStep.runD`), the memories equal but for the
-- registers (`RegsOff.Off`), each suspended caller so too.
-- ★ `sim`: `N` unsunk steps whose residue's trace is given are matched — a pushed instruction by no step, a popped one a
-- step of the sunk machine alone, any other by one step of both. The trace says a pushed word SigOp's operands decode
-- (`Residue.OpEx.x-dec`), so popped later it does not fault.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_; _∸_; _<_; s≤s; z≤n)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (does)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk; _≟ᴱ_)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Memory.HeapAddress using (offsetHL)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.VCode.Passes.SunkState (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Machine.Straight fmt using (Straight; module Straight; headed; hd-straight)
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)
open import Once.LinCore.VCode.Compile.Sink fmt using (k-pure; kindI; loadI; pureK)
open import Once.LinCore.VCode.Compile.WordSig fmt using (wordSig)
open import Once.SigOp.Info using (module SigOpInfo; effect)
open import Once.LinCore.VCode.Passes.Sunk fmt
open import Once.LinCore.VCode.Machine.PureStep fmt using (Apart; Dj; dj; module Dj; past-dj; module PS)
import Once.LinCore.VCode.Machine.RegsOff
import Once.LinCore.VCode.Machine.OpRegs
import Once.LinCore.VCode.Machine.SinkStep
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Layers
import Once.LinCore.VCode.Emit.Stop
import Data.Bool.ListAction

private
  t≢f : true ≡ false → ⊥
  t≢f ()

------------------------------------------------------------------------
-- 1. ★ PROGRAMS: a function and its sunk form
------------------------------------------------------------------------

Pures : List (VIns ℕ) → Set
Pures = All (λ i → kindI i ≡ k-pure)

record FnR (fr fr′ : VFun ℕ → ℕ) (f f′ : VFun ℕ) : Set where
  field
    f-name  : VFun.name f ≡ VFun.name f′
    f-pars  : VFun.params f ≡ VFun.params f′
    f-entry : Sk [] (VFun.entry f) (VFun.entry f′)
    f-blks  : Blks (VFun.blocks f) (VFun.blocks f′)
    f-frame : fr f ≡ fr′ f′

-- both there or neither
data Both {A : Set} (R : A → A → Set) : Maybe A → Maybe A → Set where
  none : Both R nothing nothing
  some : ∀ {x y} → R x y → Both R (just x) (just y)

-- the returns are the same
sk-ret : ∀ mn {D c c′} → Sk D c c′ → Once.LinCore.VCode.Check.Soundness.retC fmt mn c ≡ Once.LinCore.VCode.Check.Soundness.retC fmt mn c′
sk-ret mn (ctl _)      = refl
sk-ret mn (push _ s)   = sk-ret mn s
sk-ret mn (pop _ _ s)  = sk-ret mn s
sk-ret mn (step _ _ s) = sk-ret mn s
sk-ret mn (load _ _ s) = sk-ret mn s
sk-ret mn (room s)     = sk-ret mn s

blks-ret : ∀ mn {bs bs′} → Blks bs bs′
         → Data.Bool.ListAction.all (λ b → Once.LinCore.VCode.Check.Soundness.retC fmt mn (VBlock.body b)) bs
           ≡ Data.Bool.ListAction.all (λ b → Once.LinCore.VCode.Check.Soundness.retC fmt mn (VBlock.body b)) bs′
blks-ret mn []             = refl
blks-ret mn (blkR s ∷ ss) = cong₂ _∧_ (sk-ret mn s) (blks-ret mn ss)

fn-ret : ∀ mn {fr fr′ f f′} → FnR fr fr′ f f′ → Once.LinCore.VCode.Check.Soundness.retF fmt mn f ≡ Once.LinCore.VCode.Check.Soundness.retF fmt mn f′
fn-ret mn r = cong₂ _∧_ (sk-ret mn (FnR.f-entry r)) (blks-ret mn (FnR.f-blks r))

------------------------------------------------------------------------
-- 2. ★ THE TWO MACHINES
------------------------------------------------------------------------

module SU {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (litW : ∀ {b} → Lit b → StoredValue FS)
          (litE : ∀ {b} (v : Lit b) m → Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (ldConst v) m ≡ Step.withO {FS} {ℕ} Data.Nat._≟_ ldConst (litW v) m)
          (fr fr′ : VFun ℕ → ℕ) (P P′ : List (VFun ℕ)) (PR : Pointwise (FnR fr fr′) P P′) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst
  open FlatMachine {FS} using (tag-test; by-call; leave-frame)
  open PS {FS} ldConst litW
  open Once.LinCore.VCode.Machine.RegsOff.RO fmt {FS} ldConst
  open Once.LinCore.VCode.Machine.OpRegs.OR fmt {FS} ldConst using (lift; regsM; stepOff; answerOff)
  open import Once.LinCore.VCode.Machine.AnswerKind fmt {FS} ldConst using (mem-kind)
  open Once.LinCore.VCode.Emit.Stop fmt {FS} using (ldOut; heapOf)
  open Once.LinCore.VCode.Machine.SinkStep.SS fmt {FS} ldConst using (Agree; module Agree; agree; gets-agree; sets-pt; sets-miss; memI; agree-hd; agree-tl)
  private
    module M  = Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; VState; blockAt; callS; codeEntry; enterM; faultS; findFn; jumpS; leaveM; retS; stepS; stepsS; susp; vstate; ∅; module VState)
    module M′ = Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr′ using (Susp; VState; blockAt; callS; codeEntry; enterM; faultS; findFn; jumpS; leaveM; retS; stepS; stepsS; susp; vstate; ∅; module VState)
    module R  = Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (CallOK; LoadOK; ResI; ResL; ResOp; Tr; frozen; frozens; res-op; running; module OpEx)
    module R′ = Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr′ P′ using (CallOK; LoadOK; ResI; ResL; ResOp; Tr; VRes; opx; running; tr-step)
    module Y  = Once.LinCore.VCode.Layers fmt ans bw using (Obs; ctrlC; locOf; vctrls)

  ----------------------------------------------------------------------
  -- the relation
  ----------------------------------------------------------------------

  data SusR : M.Susp → M′.Susp → Set where
    susR : ∀ {b bl bl′ e e′ c c′ rs D} → Blks bl bl′ → Sk D c c′ → Pures D → All (λ d → Dj d [] rs) D
         → e ≗ runD D e′ → ReadyD D e′ → SusR (M.susp b bl e c rs) (M′.susp b bl′ e′ c′ rs)

  data Rel : M.VState → M′.VState → Set where
    rel : ∀ {b bl bl′ c c′ e e′ m m′ st st′ D} → Blks bl bl′ → Sk D c c′ → Pures D → (running m → e ≗ runD D e′) → ReadyD D e′
        → Off m m′ → Pointwise SusR st st′ → Rel (M.vstate b bl c e m st) (M′.vstate b bl′ c′ e′ m′ st′)

  ----------------------------------------------------------------------
  -- 3. ★ what an instruction owes and gives, by its kind (one enumeration)
  ----------------------------------------------------------------------

  data View : VIns ℕ → Set₁ where
    v-op    : ∀ {s as rs} → View (vop s as rs)
    v-ld    : ∀ {h p j} → View (vld h p j)
    v-call  : ∀ {f as rs} → View (vcall f as rs)
    v-callt : ∀ {f as rs} → View (vcallt f as rs)
    v-callc : ∀ {x w as rs} → View (vcallc x w as rs)
    -- any other: no load, nothing owed, no control step
    v-no    : ∀ {i} → loadI i ≡ false → (∀ e → Ready i e) → (∀ c e m → R′.ResI i c e m) → (∀ c p j e m → R′.ResL p j (i ⨾ c) e m)
            → (∀ e al → FitI i e al) → (∀ c → Y.ctrlC {FS} ldConst fr (i ⨾ c) ≡ 0) → (∀ c → Y.ctrlC {FS} ldConst fr′ (i ⨾ c) ≡ 0) → Straight i → View i

  view : ∀ i → View i
  view (vop _ _ _)      = v-op
  view (vld _ _ _)      = v-ld
  view (vcall _ _ _)    = v-call
  view (vcallt _ _ _)   = v-callt
  view (vcallc _ _ _ _) = v-callc
  view (vmov _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vst _ _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vaddr _ _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (valloc _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vfree _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vfreec _ _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vpush _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vpop _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vpushz _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vtake _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vgive _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vbump _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vbumpt _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view vfits = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vroom _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vkeep _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vlit _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vtag _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vcode _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vnz _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
  view (vz _ _) = v-no refl (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ → tt) (λ _ → refl) (λ _ → refl) record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }

  private
    -- a word SigOp's answer is no memory's
    word-mem : ∀ s → pureW s ≡ true → in-memory? (Sig.sB s) ≡ true → ⊥
    word-mem s pw im = t≢f (trans (sym (∧₂ (wordsA (SigOpInfo.baseA (Sig.info s))) (∧₂ (pureS (effect (Sig.info s))) pw))) (cong regA (mem-kind (SigOpInfo.conB (Sig.info s)) im)))
      where
        ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
        ∧₂ true  e = e
        ∧₂ false ()

    mem-np : ∀ s → in-memory? (Sig.sB s) ≡ true → pureW s ≡ false
    mem-np s im = go (pureW s) refl
      where
        go : ∀ b → pureW s ≡ b → pureW s ≡ false
        go false q = q
        go true  q = ⊥-elim (word-mem s q im)

  -- a sinking instruction: its step, its readiness from the residue and its residue from that
  record PureF (i : VIns ℕ) : Set₁ where
    field
      p-str  : Straight i
      p-ctl  : ∀ c → Y.ctrlC {FS} ldConst fr (i ⨾ c) ≡ 0
      p-ctl′ : ∀ c → Y.ctrlC {FS} ldConst fr′ (i ⨾ c) ≡ 0
      p-rdy  : ∀ c e m → R.ResI i c e m → Ready i e
      p-res  : ∀ c e m → Ready i e → R′.ResI i c e m

  pureF : ∀ i → kindI i ≡ k-pure → PureF i
  pureF i k = go (view i) k
    where
      kd : ∀ b → pureK b ≡ k-pure → b ≡ true
      kd true  _ = refl
      kd false ()
      go : ∀ {i} → View i → kindI i ≡ k-pure → PureF i
      go (v-op {s}) k = record
        { p-str = record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl } ; p-ctl = λ _ → refl ; p-ctl′ = λ _ → refl
        ; p-rdy = λ { c e m (ws , g , x) → ws , g , R.OpEx.x-dec x pw }
        ; p-res = λ { c e m (ws , g , d) → ws , g , R′.opx (λ im → ⊥-elim (word-mem s pw im)) (λ _ → d) (λ n → ⊥-elim (t≢f (trans (sym pw) n))) } }
        where pw = word-pureW s (kd (wordSig s) k)
      go v-ld ()
      go v-call ()
      go v-callt ()
      go v-callc ()
      go (v-no _ r q _ _ c c′ S) k = record { p-str = S ; p-ctl = c ; p-ctl′ = c′ ; p-rdy = λ _ e _ _ → r e ; p-res = λ c e m _ → q c e m }

  ----------------------------------------------------------------------
  -- 4. ★ memories equal but for the registers
  ----------------------------------------------------------------------

  -- from one memory to two
  off-by : ∀ {m m₁ m′} → Off m m₁ → Off m m′ → Off m₁ m′
  off-by (off a b c d e f g h) (off a′ b′ c′ d′ e′ f′ g′ h′) =
    off (trans (sym a) a′) (trans (sym b) b′) (trans (sym c) c′) (trans (sym d) d′) (trans (sym e) e′) (trans (sym f) f′) (trans (sym g) g′) (trans (sym h) h′)

  off-then : ∀ {m m₁ m′} → Off m m₁ → Off m₁ m′ → Off m m′
  off-then (off a b c d e f g h) (off a′ b′ c′ d′ e′ f′ g′ h′) =
    off (trans a a′) (trans b b′) (trans c c′) (trans d d′) (trans e e′) (trans f f′) (trans g g′) (trans h h′)

  off-obs : ∀ {m m′} → Off m m′ → Y.Obs {FS} ldConst fr′ (Mem.loc m′) ≡ Y.Obs {FS} ldConst fr (Mem.loc m)
  off-obs {m} o = lift (λ x → Y.Obs {FS} ldConst fr′ (Mem.loc x) ≡ Y.Obs {FS} ldConst fr (Mem.loc m)) o refl

  litOff : LitOff
  litOff v s r al = subst₂ OffO (sym (litE v (mem s al))) (sym (litE v (mem (record s { regs = r }) al))) (offO same (λ _ → refl))

  private
    enterOff : ∀ b {m m′} → Off m m′ → Off (M.enterM b m) (M′.enterM b m′)
    enterOff b {mem s al} o = lift (λ x → Off (M.enterM b (mem s al)) (M′.enterM b x)) o same

    leaveOff : ∀ b {m m′} → Off m m′ → Off (M.leaveM b m) (M′.leaveM b m′)
    leaveOff b {mem s al} {m′} o = lift (λ x → Off (M.leaveM b (mem s al)) (M′.leaveM b x)) o (go (by-call (AllocState.marks al) ∧ (b ≡ᵇ AllocState.frame-slots al)))
      where
        go : ∀ q → Off (if q then mem s (leave-frame al) else faultM (mem s al))
                       (if q then mem (record s { regs = regsM m′ }) (leave-frame al) else faultM (mem (record s { regs = regsM m′ }) al))
        go true  = same
        go false = same

  ----------------------------------------------------------------------
  -- 5. ★ THE RESIDUE, carried over
  ----------------------------------------------------------------------

  opRes : ∀ s as {e e′ m m′} → Agree as e e′ → Off m m′ → R.ResOp s as e m → R′.ResOp s as e′ m′
  opRes s as {m = m} {m′} a o (ws , g , x) = ws , trans (sym (gets-agree as a)) g , R′.opx
      (λ im → let q = R.OpEx.x-ans x im in proj₁ q , trans (sym (answerOff s ws o (R.OpEx.x-fit x (mem-np s im)))) (proj₂ q))
      (R.OpEx.x-dec x) (λ n → subst (Fit s ws) (Off.al-eq o) (R.OpEx.x-fit x n))

  opFit : ∀ s as rs {e e′ m} → Agree as e e′ → R.ResOp s as e m → FitI (vop s as rs) e′ (Mem.alloc m)
  opFit s as rs {e} {e′} {m} a r g n = R.OpEx.x-fit (R.res-op {s} {as} {e} {m} r (trans (gets-agree as a) g)) n

  loadRes : ∀ p j {e e′ m m′} → e p ≡ e′ p → Off m m′ → R.LoadOK e m p j → R′.LoadOK e′ m′ p j
  loadRes p j {m = m} {m′} q o r {x} ex = let w = r (trans q ex) in proj₁ w , trans (sym (lift (λ y → ldOut j (heapOf x) (Mem.loc m) ≡ ldOut j (heapOf x) (Mem.loc y)) o (go (heapOf x)))) (proj₂ w)
    where
      go : ∀ h → ldOut j h (Mem.loc m) ≡ ldOut j h (record (Mem.loc m) { regs = regsM m′ })
      go nothing                          = refl
      go (just (Once.CCC.Machine.Locations.AtStack f k)) = refl
      go (just (AtDynamic hl))            = refl

  -- the same instruction next: the load owes the same
  nextRes : ∀ {c c′} p j {e e′ m m′} → Next c c′ → e p ≡ e′ p → Off m m′ → R.ResL p j c e m → R′.ResL p j c′ e′ m′
  nextRes p j {e} {e′} {m} {m′} (n-ins {i} {c} {c′}) q o = go (view i)
    where
      go : ∀ {i} → View i → R.ResL p j (i ⨾ c) e m → R′.ResL p j (i ⨾ c′) e′ m′
      go v-op    r = loadRes p j {e} {e′} {m} {m′} q o r
      go v-ld    r = tt
      go v-call  r = tt
      go v-callt r = tt
      go v-callc r = tt
      go (v-no _ _ _ l _ _ _ _) r = l c′ p j e′ m′
  nextRes p j (n-ctl c-jmp)   q o r = tt
  nextRes p j (n-ctl c-brt)   q o r = tt
  nextRes p j (n-ctl c-ret)   q o r = tt
  nextRes p j (n-ctl c-leave) q o r = tt
  nextRes p j n-room          q o r = tt

  -- a function found in one, its sunk form in the other
  find : ∀ {Q Q′} → Pointwise (FnR fr fr′) Q Q′ → ∀ x → Both (FnR fr fr′) (M.findFn Q x) (M′.findFn Q′ x)
  find []                                   x = none
  find (_∷_ {f} {f′} {fs} {fs′} r rs) x =
    subst (λ n → Both (FnR fr fr′) (if does (VFun.name f ≟ᴱ x) then just f else M.findFn fs x) (if does (n ≟ᴱ x) then just f′ else M′.findFn fs′ x))
          (FnR.f-name r) (go (does (VFun.name f ≟ᴱ x)))
    where
      go : ∀ b → Both (FnR fr fr′) (if b then just f else M.findFn fs x) (if b then just f′ else M′.findFn fs′ x)
      go true  = some r
      go false = find rs x

  callRes : ∀ {x w as rs e e′ m m′} → e x ≡ e′ x → Off m m′ → R.CallOK e m x w as rs → R′.CallOK e′ m′ x w as rs
  callRes {x} {w} {as} {rs} {e} {e′} {m} {m′} q o (hl , ℓ , F , ex , w1 , cw , ib , fF , ar , rt) = go (find PR (e-thunk ℓ)) refl fF
    where
      go : ∀ {mf mf′} → Both (FnR fr fr′) mf mf′ → M′.findFn P′ (e-thunk ℓ) ≡ mf′ → mf ≡ just F → R′.CallOK e′ m′ x w as rs
      go none     f′ ()
      go (some r) f′ refl = hl , ℓ , _ , trans (sym q) ex , w1 , trans (sym (cong (λ h → h (offsetHL hl w)) (Off.hp-eq o))) cw
                          , trans (sym (cong (λ a → ExecFinal.in-block? {FS} (AllocState.block-size a) (AtDynamic (offsetHL hl (w ∸ 1)))) (Off.al-eq o))) ib
                          , f′ , trans ar (cong length (FnR.f-pars r)) , trans (sym (fn-ret _ r)) rt

  ----------------------------------------------------------------------
  -- 6. ★ THE OUTCOME, and a step of one machine or both
  ----------------------------------------------------------------------

  -- `N` unsunk steps matched
  record Out (N : ℕ) (σ : M.VState) (σ′ : M′.VState) : Set where
    constructor out
    field
      M-n   : ℕ
      o-obs : Y.Obs {FS} ldConst fr′ (Y.locOf {FS} ldConst fr′ (M′.stepsS P′ M-n σ′)) ≡ Y.Obs {FS} ldConst fr (Y.locOf {FS} ldConst fr (M.stepsS P N σ))
      o-ctl : Y.vctrls {FS} ldConst fr P N σ ≡ Y.vctrls {FS} ldConst fr′ P′ M-n σ′
      o-tr  : R′.Tr M-n σ′

  private
    -- a running step
    cond : ∀ {A : Set} {b} {x y z : A} → z ≡ (if b then x else y) → b ≡ false → z ≡ y
    cond e refl = e

    zero-if : ∀ b n → b ≡ false → n ≡ 0 → (if b then 0 else n) ≡ 0
    zero-if false n _ q = q

    same-if : ∀ {b b′ n n′} → b ≡ false → b′ ≡ false → n ≡ n′ → (if b then 0 else n) ≡ (if b′ then 0 else n′)
    same-if refl refl q = q

    halted-ctl : ∀ N σ → LocState.halted (Y.locOf {FS} ldConst fr σ) ≡ true → Y.vctrls {FS} ldConst fr P N σ ≡ 0
    halted-ctl zero    σ h = refl
    halted-ctl (suc N) σ h = cong₂ _+_ (cong (λ b → if b then 0 else Y.ctrlC {FS} ldConst fr (M.VState.code σ)) h)
                               (trans (cong (Y.vctrls {FS} ldConst fr P N) (R.frozen σ h)) (halted-ctl N σ h))

  tail : ∀ {N σ τ} → M.stepS P σ ≡ τ → R.Tr (suc N) σ → R.Tr N τ
  tail refl t j lt = t (suc j) (s≤s lt)

  both : ∀ {N σ σ′ τ τ′} → R.running σ → R′.running σ′ → M.stepS P σ ≡ τ → M′.stepS P′ σ′ ≡ τ′
       → Y.ctrlC {FS} ldConst fr (M.VState.code σ) ≡ Y.ctrlC {FS} ldConst fr′ (M′.VState.code σ′) → R′.VRes σ′ → Out N τ τ′ → Out (suc N) σ σ′
  both h h′ refl refl c r (out n o q t) = out (suc n) o (cong₂ _+_ (same-if h h′ c) q) (R′.tr-step (λ _ → r) t)

  left : ∀ {N σ σ′ τ} → R.running σ → M.stepS P σ ≡ τ → Y.ctrlC {FS} ldConst fr (M.VState.code σ) ≡ 0 → Out N τ σ′ → Out (suc N) σ σ′
  left {σ = σ} h refl c (out n o q t) = out n o (cong₂ _+_ (zero-if _ (Y.ctrlC {FS} ldConst fr (M.VState.code σ)) h c) q) t

  right : ∀ {N σ σ′ τ′} → R′.running σ′ → M′.stepS P′ σ′ ≡ τ′ → Y.ctrlC {FS} ldConst fr′ (M′.VState.code σ′) ≡ 0 → R′.VRes σ′ → Out N σ τ′ → Out N σ σ′
  right {σ′ = σ′} h refl c r (out n o q t) =
    out (suc n) o (trans q (sym (cong (_+ Y.vctrls {FS} ldConst fr′ P′ n (M′.stepS P′ σ′)) (zero-if _ (Y.ctrlC {FS} ldConst fr′ (M′.VState.code σ′)) h c)))) (R′.tr-step (λ _ → r) t)

  ----------------------------------------------------------------------
  -- 7. ★ A STRAIGHT INSTRUCTION, run by both past the pending ones
  ----------------------------------------------------------------------

  private
    -- the pending ones keep what an instruction they pass reads
    runD-agree : ∀ {U Df} D → All (λ d → Dj d U Df) D → ∀ e → Agree U (runD D e) e
    runD-agree []      []       e = agree (λ _ _ → refl)
    runD-agree {U} (d ∷ D) (p ∷ ps) e = agree λ x m →
      trans (Agree.at (runD-agree D ps (eff d e)) x m) (Agree.at (Act.keeps (act-eff d) U e (Dj.d-u p)) x m)

    uses : ∀ {U Df} D {e e′} → All (λ d → Dj d U Df) D → e ≗ runD D e′ → Agree U e e′
    uses D {e′ = e′} ps q = agree λ x m → trans (q x) (Agree.at (runD-agree D ps e′) x m)

  straightR : ∀ {j b bl bl′ c c′ e e′ m m′ st st′ D} → All (λ d → Dj d (useI j) (defI j)) D → Blks bl bl′ → Sk D c c′ → Pures D
            → e ≗ runD D e′ → ReadyD D e′ → Off m m′ → Pointwise SusR st st′ → FitI j e′ (Mem.alloc m)
            → Rel (M.vstate b bl c (proj₁ (stepI j e m)) (proj₂ (stepI j e m)) st) (M′.vstate b bl′ c′ (proj₁ (stepI j e′ m′)) (proj₂ (stepI j e′ m′)) st′)
  straightR {j} {e = e} {e′} {m} {m′} {D = D} ps bk s pu q rd o st ft = rel bk s pu env (readyD-act (act-step j m′) D ps e′ rd) mm st
    where
      A : Agree (useI j) e e′
      A = uses D ps q
      M-e : proj₂ (stepI j e m) ≡ proj₂ (stepI j e′ m)
      M-e = memI j e e′ m A
      S : Res (stepI j e′ m) (stepI j e′ m′)
      S = stepOff litOff j e′ o ft
      mm : Off (proj₂ (stepI j e m)) (proj₂ (stepI j e′ m′))
      mm = subst (λ x → Off x (proj₂ (stepI j e′ m′))) (sym M-e) (Res.r-off S)
      env : running (proj₂ (stepI j e m)) → proj₁ (stepI j e m) ≗ runD D (proj₁ (stepI j e′ m′))
      env h y = trans (Act.cong≗ (act-step j m) q y)
                  (trans (comm-D (act-step j m) D ps e′ y) (runD-cong D (Res.r-env S (subst running M-e h)) y))

  ----------------------------------------------------------------------
  -- 8. ★ CONTROL
  ----------------------------------------------------------------------

  faultR : ∀ {σ σ′} → Rel σ σ′ → Rel (M.faultS σ) (M′.faultS σ′)
  faultR (rel bk s pu q rd o st) = rel bk s pu (λ ()) rd (fault-off o) st

  private
    -- by one word (or its absence) read on both sides
    mayR : ∀ {A : Set} {k k′ z z′} {mx mx′ : Maybe A} → mx ≡ mx′ → (∀ x → Rel (k x) (k′ x)) → Rel z z′ → Rel (maybe′ k z mx) (maybe′ k′ z′ mx′)
    mayR {mx = just x}  refl f g = f x
    mayR {mx = nothing} refl f g = g

    blk-at : ∀ {bl bl′} → Blks bl bl′ → ∀ l → Both BlkR (M.blockAt bl l) (M′.blockAt bl′ l)
    blk-at []       l       = none
    blk-at (r ∷ rs) zero    = some r
    blk-at (r ∷ rs) (suc l) = blk-at rs l

    dj-res : ∀ {d U rs} → Dj d U rs → Dj d [] rs
    dj-res (dj _ a b) = dj (λ _ _ → refl) a b

    act-sets : ∀ rs ws → Act (λ e → sets e rs ws) [] rs
    act-sets rs ws = record { frame = λ e y n → sets-miss e rs ws y n ; pt = λ e e′ _ y q → sets-pt e e′ rs ws y q }

  jumpR : ∀ {b bl bl′ k k′ e e′ m m′ st st′} → Rel (M.vstate b bl k e m st) (M′.vstate b bl′ k′ e′ m′ st′) → Blks bl bl′ → e ≗ e′ → Off m m′ → Pointwise SusR st st′
        → ∀ l as → Rel (M.jumpS (M.vstate b bl k e m st) l as) (M′.jumpS (M′.vstate b bl′ k′ e′ m′ st′) l as)
  jumpR {b} {bl} {bl′} {k} {k′} {e} {e′} {m} {m′} {st} {st′} F bk q o ss l as = go (blk-at bk l)
    where
      σ  = M.vstate b bl k e m st
      σ′ = M′.vstate b bl′ k′ e′ m′ st′
      go : ∀ {x x′} → Both BlkR x x′
         → Rel (maybe′ (λ b → maybe′ (λ ws → record σ { code = VBlock.body b ; env = sets e (VBlock.params b) ws }) (M.faultS σ) (gets e as)) (M.faultS σ) x)
               (maybe′ (λ b → maybe′ (λ ws → record σ′ { code = VBlock.body b ; env = sets e′ (VBlock.params b) ws }) (M′.faultS σ′) (gets e′ as)) (M′.faultS σ′) x′)
      go none                = faultR F
      go (some (blkR {ps} s)) = mayR (gets-agree as (≗-agree q)) (λ ws → rel bk s [] (λ _ y → sets-pt e e′ ps ws y (q y)) tt o ss) (faultR F)

  private
    calleeR : ∀ {x x′ ps ps′ bl bl′ c c′ n n′ st st′} → x ≡ x′ → ps ≡ ps′ → Blks bl bl′ → Sk [] c c′ → Off n n′ → Pointwise SusR st st′ → ∀ ws
            → Rel (M.vstate x bl c (sets M.∅ ps ws) (M.enterM x n) st) (M′.vstate x′ bl′ c′ (sets M′.∅ ps′ ws) (M′.enterM x′ n′) st′)
    calleeR {x} refl refl bk s o ss ws = rel bk s [] (λ _ _ → refl) tt (enterOff x o) ss

  -- a function entered, its caller suspended
  enterR : ∀ {b bl bl′ k k′ e e′ n n′ st st′ c c′ rs D f f′} → FnR fr fr′ f f′ → Off n n′ → Blks bl bl′ → Sk D c c′ → Pures D
         → All (λ d → Dj d [] rs) D → e ≗ runD D e′ → ReadyD D e′ → Pointwise SusR st st′ → ∀ ws
         → Rel (M.callS (M.vstate b bl k e n st) (just f) ws c rs) (M′.callS (M′.vstate b bl′ k′ e′ n′ st′) (just f′) ws c′ rs)
  enterR r o bk s pu ds q rd ss ws = calleeR (FnR.f-frame r) (FnR.f-pars r) (FnR.f-blks r) (FnR.f-entry r) o (susR bk s pu ds q rd ∷ ss) ws

  -- a named call
  callR : ∀ {b bl bl′ k k′ e e′ m m′ st st′ c c′ rs D} as → Rel (M.vstate b bl k e m st) (M′.vstate b bl′ k′ e′ m′ st′)
        → Off m m′ → Blks bl bl′ → Sk D c c′ → Pures D → All (λ d → Dj d as rs) D → e ≗ runD D e′ → ReadyD D e′ → Pointwise SusR st st′ → ∀ x
        → Rel (maybe′ (λ ws → M.callS (M.vstate b bl k e m st) (M.findFn P x) ws c rs) (M.faultS (M.vstate b bl k e m st)) (gets e as))
              (maybe′ (λ ws → M′.callS (M′.vstate b bl′ k′ e′ m′ st′) (M′.findFn P′ x) ws c′ rs) (M′.faultS (M′.vstate b bl′ k′ e′ m′ st′)) (gets e′ as))
  callR {b} {bl} {bl′} {k} {k′} {e} {e′} {m} {m′} {st} {st′} {c} {c′} {rs} {D} as F o bk s pu ds q rd ss x =
    mayR (gets-agree as (uses D ds q)) (λ ws → go ws (find PR x)) (faultR F)
    where
      go : ∀ ws {y y′} → Both (FnR fr fr′) y y′
         → Rel (M.callS (M.vstate b bl k e m st) y ws c rs) (M′.callS (M′.vstate b bl′ k′ e′ m′ st′) y′ ws c′ rs)
      go ws none     = faultR F
      go ws (some r) = enterR {k = k} {k′} r o bk s pu (Data.List.Relation.Unary.All.map dj-res ds) q rd ss ws

  -- a cell's: its load reads the code word (the residue)
  private
    ldM : ℕ → W → Mem → Mem
    ldM w p m = run (load-at w) (withI p m)

    ld-is : ∀ w hl {v} m → LocState.heapMem (Mem.loc m) (offsetHL hl w) ≡ just v
          → ldM w (SV-Ptr (AtDynamic hl)) m
            ≡ mem (record (Mem.loc m) { regs = writeReg (writeReg (regsM m) Input1 (SV-Ptr (AtDynamic hl))) Output v }) (Mem.alloc m)
    ld-is w hl (mem s al) q =
      cong (λ mv → mem (ExecFinal.exec-load-with-value {FS} Output mv (record s { regs = writeReg (LocState.regs s) Input1 (SV-Ptr (AtDynamic hl)) })) al) q

    ld-off : ∀ m {r} → Off m (mem (record (Mem.loc m) { regs = r }) (Mem.alloc m))
    ld-off (mem s al) = same

  cellR : ∀ {b bl bl′ k k′ e e′ m m′ st st′ c c′ rs D} x w as → Rel (M.vstate b bl k e m st) (M′.vstate b bl′ k′ e′ m′ st′)
        → Off m m′ → Blks bl bl′ → Sk D c c′ → Pures D → All (λ d → Dj d (x ∷ as) rs) D → e ≗ runD D e′ → ReadyD D e′ → Pointwise SusR st st′
        → R.CallOK e m x w as rs
        → Rel (maybe′ (λ p → maybe′ (λ ws → maybe′ (λ y → M.callS (M.vstate b bl k e (ldM w p m) st) (M.findFn P y) ws c rs)
                                                   (M.faultS (M.vstate b bl k e m st)) (M.codeEntry (ldM w p m)))
                                    (M.faultS (M.vstate b bl k e m st)) (gets e as))
                      (M.vstate b bl k e (faultM m) st) (e x))
              (maybe′ (λ p → maybe′ (λ ws → maybe′ (λ y → M′.callS (M′.vstate b bl′ k′ e′ (ldM w p m′) st′) (M′.findFn P′ y) ws c′ rs)
                                                   (M′.faultS (M′.vstate b bl′ k′ e′ m′ st′)) (M′.codeEntry (ldM w p m′)))
                                    (M′.faultS (M′.vstate b bl′ k′ e′ m′ st′)) (gets e′ as))
                      (M′.vstate b bl′ k′ e′ (faultM m′) st′) (e′ x))
  cellR {b} {bl} {bl′} {k} {k′} {e} {e′} {m} {m′} {st} {st′} {c} {c′} {rs} {D} x w as F o bk s pu ds q rd ss (hl , ℓ , G , ex , _ , cw , _ , fG , _) =
    subst₂ Rel (sym (cong (maybe′ _ _) ex)) (sym (cong (maybe′ _ _) (trans (sym (agree-hd A)) ex)))
      (mayR (gets-agree as (agree-tl A))
        (λ ws → subst₂ (λ n n′ → Rel (maybe′ (λ y → M.callS (M.vstate b bl k e n st) (M.findFn P y) ws c rs) (M.faultS (M.vstate b bl k e m st)) (M.codeEntry n))
                                     (maybe′ (λ y → M′.callS (M′.vstate b bl′ k′ e′ n′ st′) (M′.findFn P′ y) ws c′ rs) (M′.faultS (M′.vstate b bl′ k′ e′ m′ st′)) (M′.codeEntry n′)))
                       (sym (ld-is w hl m cw)) (sym (ld-is w hl m′ cw′)) (go ws (find PR (e-thunk ℓ)) fG))
        (faultR F))
    where
      A : Agree (x ∷ as) e e′
      A = uses D ds q
      cw′ : LocState.heapMem (Mem.loc m′) (offsetHL hl w) ≡ just (SV-Code ℓ)
      cw′ = trans (sym (cong (λ h → h (offsetHL hl w)) (Off.hp-eq o))) cw
      go : ∀ ws {y y′ r r′} → Both (FnR fr fr′) y y′ → y ≡ just G
         → Rel (M.callS (M.vstate b bl k e (mem (record (Mem.loc m) { regs = r }) (Mem.alloc m)) st) y ws c rs)
               (M′.callS (M′.vstate b bl′ k′ e′ (mem (record (Mem.loc m′) { regs = r′ }) (Mem.alloc m′)) st′) y′ ws c′ rs)
      go ws none     ()
      go ws (some r) _ = enterR {k = k} {k′} r (off-by (ld-off m) (off-then o (ld-off m′))) bk s pu (Data.List.Relation.Unary.All.map dj-res ds) q rd ss ws

  retR : ∀ {b bl bl′ k k′ e e′ m m′ st st′} → Rel (M.vstate b bl k e m st) (M′.vstate b bl′ k′ e′ m′ st′) → Off m m′ → Pointwise SusR st st′
       → ∀ {ws ws′} → ws ≡ ws′ → Rel (M.retS (M.vstate b bl k e m st) st ws) (M′.retS (M′.vstate b bl′ k′ e′ m′ st′) st′ ws′)
  retR F o []       refl = faultR F
  retR F o (susR bk s pu ds q rd ∷ ss) {nothing} refl = faultR F
  retR {b} F o (susR {e = e} {e′} {rs = rs} {D} bk s pu ds q rd ∷ ss) {just ws} refl =
    rel bk s pu (λ _ y → trans (sets-pt e (runD D e′) rs ws y (q y)) (comm-D (act-sets rs ws) D ds e′ y)) (readyD-act (act-sets rs ws) D ds e′ rd) (leaveOff b o) ss

  leaveR : ∀ {b bl bl′ e e′ m m′ st st′} → Blks bl bl′ → Off m m′ → Pointwise SusR st st′
         → Rel (M.vstate b bl leave e (mem (record (Mem.loc m) { halted = true ; left = true }) (Mem.alloc m)) st)
               (M′.vstate b bl′ leave e′ (mem (record (Mem.loc m′) { halted = true ; left = true }) (Mem.alloc m′)) st′)
  leaveR bk (off a b c _ l _ f r) ss = rel bk (ctl c-leave) [] (λ ()) tt (off a b c refl l refl f r) ss

  ----------------------------------------------------------------------
  -- 9. ★★ THE SIMULATION
  ----------------------------------------------------------------------

  private
    pasts : ∀ {D j} → All (λ d → Past d j) D → All (λ d → Dj d (useI j) (defI j)) D
    pasts = Data.List.Relation.Unary.All.map past-dj

  sim : ∀ N {σ σ′} → Rel σ σ′ → R.Tr N σ → Out N σ σ′
  runS : ∀ N {b bl bl′ c c′ e e′ m m′ st st′ D} → Blks bl bl′ → Sk D c c′ → Pures D → running m → e ≗ runD D e′ → ReadyD D e′
       → Off m m′ → Pointwise SusR st st′ → R.Tr (suc N) (M.vstate b bl c e m st) → Out (suc N) (M.vstate b bl c e m st) (M′.vstate b bl′ c′ e′ m′ st′)

  sim zero    (rel _ _ _ _ _ o _) t = out 0 (off-obs o) refl (λ _ ())
  sim (suc N) {σ} {σ′} (rel {m = m} bk s pu q rd o ss) t = go (LocState.halted (Mem.loc m)) refl
    where
      go : ∀ b → LocState.halted (Mem.loc m) ≡ b → Out (suc N) σ σ′
      go false h = runS N bk s pu h (q h) rd o ss t
      go true  h = out 0 (trans (off-obs o) (sym (cong (λ τ → Y.Obs {FS} ldConst fr (Y.locOf {FS} ldConst fr τ)) (R.frozens (suc N) σ h)))) (halted-ctl (suc N) σ h) (λ _ ())

  -- a pushed instruction: the unsunk machine's step
  runS N {e = e} {e′} {m} {D = D} bk (push {i = i} k s) pu h q rd o ss t =
    left h (cond (Straight.steps (PureF.p-str F) _ _ _ _ _ _ _ _ _ _) h) (PureF.p-ctl F _) (sim N (rel bk s (Data.List.Relation.Unary.All.Properties.++⁺ pu (k ∷ []))
      (λ _ y → trans (cong (λ f → f y) (Eff.e-env E)) (trans (Act.cong≗ (act-eff i) q y) (cong (λ f → f y) (sym (runD-++ D (i ∷ []) e′)))))
      (readyD-++ D (i ∷ []) e′ rd (ready-agree i (≗-agree q) r , tt)) (off-by (Eff.e-off E) o) ss) (tail (cond (Straight.steps (PureF.p-str F) _ _ _ _ _ _ _ _ _ _) h) t))
    where
      F = pureF i k
      r : Ready i e
      r = PureF.p-rdy F _ e m (t 0 (s≤s z≤n) h)
      E = pure-step litE i e m k r

  -- a popped one: the sunk machine's
  runS N {e = e} {e′} {m} {m′} bk (pop D₁ {D₂} {i} ps s) pu h q rd o ss t =
    right h′ (cond (Straight.steps (PureF.p-str F) _ _ _ _ _ _ _ _ _ _) h′) (PureF.p-ctl′ F _) (PureF.p-res F _ e′ m′ r)
      (runS N bk s (Data.List.Relation.Unary.All.Properties.++⁺ (Data.List.Relation.Unary.All.Properties.++⁻ˡ D₁ pu) (Data.List.Relation.Unary.All.tail pi)) h
        (λ y → trans (q y) (trans (runD-pop D₁ i D₂ ds e′ y) (cong (λ f → runD (D₁ ++ D₂) f y) (sym (Eff.e-env E)))))
        (subst (ReadyD (D₁ ++ D₂)) (sym (Eff.e-env E)) (readyD-pop D₁ i D₂ ds e′ rd)) (off-then o (Eff.e-off E)) ss t)
    where
      ds = pasts ps
      pi = Data.List.Relation.Unary.All.Properties.++⁻ʳ D₁ pu
      k  = Data.List.Relation.Unary.All.head pi
      F  = pureF i k
      h′ : running m′
      h′ = trans (sym (Off.hlt-eq o)) h
      r : Ready i e′
      r = pop-ready D₁ i D₂ ds e′ rd
      E = pure-step litE i e′ m′ k r

  -- one both run
  runS N {b} {bl} {bl′} {e = e} {e′} {m} {m′} {st} {st′} {D} bk (step {j = j} {c} {c′} l ps s) pu h q rd o ss t = go (view j) l ps refl (t 0 (s≤s z≤n) h)
    where
      h′ : running m′
      h′ = trans (sym (Off.hlt-eq o)) h
      go : ∀ {j′} → View j′ → loadI j′ ≡ false → All (λ d → Past d j′) D → j ≡ j′ → R.ResI j′ c e m
         → Out (suc N) (M.vstate b bl (j ⨾ c) e m st) (M′.vstate b bl′ (j ⨾ c′) e′ m′ st′)
      go (v-op {σ} {as} {rs}) _ ps refl r =
        both h h′ (cond refl h) (cond refl h′) refl (opRes σ as {e} {e′} {m} {m′} A o r)
          (sim N (straightR {vop σ as rs} (pasts ps) bk s pu q rd o ss (λ {ws} → opFit σ as rs {e} {e′} {m} A r {ws})) (tail (cond refl h) t))
        where
          A : Agree as e e′
          A = uses D (pasts ps) q
      go v-ld () _ _ _
      go (v-call {f} {as} {rs}) l ps refl r =
        both h h′ (cond refl h) (cond refl h′) refl tt
          (sim N (callR as (rel bk (step l ps s) pu (λ _ → q) rd o ss) o bk s pu (pasts ps) q rd ss (e-fn f)) (tail (cond refl h) t))
      go (v-callt {f} {as} {rs}) l ps refl r =
        both h h′ (cond refl h) (cond refl h′) refl tt
          (sim N (callR as (rel bk (step l ps s) pu (λ _ → q) rd o ss) o bk s pu (pasts ps) q rd ss (e-fn f)) (tail (cond refl h) t))
      go (v-callc {x} {w} {as} {rs}) l ps refl r =
        both h h′ (cond refl h) (cond refl h′) refl (callRes {x} {w} {as} {rs} {e} {e′} {m} {m′} (agree-hd {x} {as} {e} {e′} (uses D (pasts ps) q)) o r)
          (sim N (cellR x w as (rel bk (step l ps s) pu (λ _ → q) rd o ss) o bk s pu (pasts ps) q rd ss r) (tail (cond refl h) t))
      go (v-no _ _ n _ ft c₀ c₀′ S) _ ps refl r =
        both h h′ (cond (Straight.steps S _ _ _ _ _ _ _ _ _ _) h) (cond (Straight.steps S _ _ _ _ _ _ _ _ _ _) h′) (trans (c₀ c) (sym (c₀′ c′))) (n c′ e′ m′)
          (sim N (straightR {j} (pasts ps) bk s pu q rd o ss (ft e′ (Mem.alloc m))) (tail (cond (Straight.steps S _ _ _ _ _ _ _ _ _ _) h) t))

  -- a load: nothing pending, the same instruction next in both
  runS N {b} {bl} {bl′} {e = e} {e′} {m} {m′} {st} {st′} bk (load {j} {c} {c′} l n s) pu h q rd o ss t = go (view j) l refl (t 0 (s≤s z≤n) h)
    where
      h′ : running m′
      h′ = trans (sym (Off.hlt-eq o)) h
      go : ∀ {j′} → View j′ → loadI j′ ≡ true → j ≡ j′ → R.ResI j′ c e m
         → Out (suc N) (M.vstate b bl (j ⨾ c) e m st) (M′.vstate b bl′ (j ⨾ c′) e′ m′ st′)
      go v-op    () _ _
      go v-call  () _ _
      go v-callt () _ _
      go v-callc () _ _
      go (v-no a _ _ _ _ _ _ _) b _ _ = ⊥-elim (t≢f (trans (sym b) a))
      go (v-ld {d} {p} {k}) _ refl r =
        both h h′ (cond refl h) (cond refl h′) refl (nextRes p k {e} {e′} {m} {m′} n (q p) o r)
          (sim N (straightR {vld d p k} [] bk s pu q rd o ss tt) (tail (cond refl h) t))

  -- a room check, the second's alone: its memory as it was (the flat machine's check passes, the real one's is `PushCheck`'s)
  runS N {m′ = mem _ _} bk (room s) pu h q rd o ss t =
    right h′ (cond refl h′) refl tt (runS N bk s pu h q rd o ss t)
    where
      h′ = trans (sym (Off.hlt-eq o)) h

  -- control, nothing pending
  runS N {b} {bl} {bl′} {e = e} {e′} {m} {m′} {st} {st′} bk (ctl x) pu h q rd o ss t = go x (rel bk (ctl x) pu (λ _ → q) rd o ss) t
    where
      h′ : running m′
      h′ = trans (sym (Off.hlt-eq o)) h
      go : ∀ {c} → Ctl c → Rel (M.vstate b bl c e m st) (M′.vstate b bl′ c e′ m′ st′) → R.Tr (suc N) (M.vstate b bl c e m st)
         → Out (suc N) (M.vstate b bl c e m st) (M′.vstate b bl′ c e′ m′ st′)
      go (c-jmp {l} {as}) F t = both h h′ (cond refl h) (cond refl h′) refl tt (sim N (jumpR F bk q o ss l as) (tail (cond refl h) t))
      go (c-brt {x} {l₀} {a₀} {l₁} {a₁}) F t =
        both h h′ (cond refl h) (cond refl h′) refl tt
          (sim N (mayR (q x) (λ w → mayR {mx = tag-test (just w)} refl (λ z → by z) (faultR F)) (faultR F)) (tail (cond refl h) t))
        where
          by : ∀ z → Rel (if z then M.jumpS (M.vstate b bl _ e m st) l₀ a₀ else M.jumpS (M.vstate b bl _ e m st) l₁ a₁)
                         (if z then M′.jumpS (M′.vstate b bl′ _ e′ m′ st′) l₀ a₀ else M′.jumpS (M′.vstate b bl′ _ e′ m′ st′) l₁ a₁)
          by true  = jumpR F bk q o ss l₀ a₀
          by false = jumpR F bk q o ss l₁ a₁
      go (c-ret {xs}) F t = both h h′ (cond refl h) (cond refl h′) refl tt (sim N (retR F o ss (gets-agree xs (≗-agree q))) (tail (cond refl h) t))
      go c-leave F t = both h h′ (cond refl h) (cond refl h′) refl tt (sim N (leaveR bk o ss) (tail (cond refl h) t))
