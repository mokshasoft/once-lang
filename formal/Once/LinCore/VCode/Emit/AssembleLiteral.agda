{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssembleLiteral — plan 0.159 L1: ★ A BRANCH ON THE TAG
-- JUST WRITTEN, in the relation.
--
-- From a related running state at `vtag t v ⨾ brt t l₀ a₀ l₁ a₁`: the tag's
-- code (none when the branch is its one use) to the jump's state
-- (`JointLit.litAt`), then the jump's own proof (`JointJmp.jump-tail`) to
-- the arm's block, the frames kept (the tag's code as any straight trace,
-- the moves and the pc as the jump's, `AssembleJmp.frames-kept`); the VCode
-- side two steps (`JointLit.step₁`, `step₂`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_)
open import Data.Bool using (Bool; true; false)
import Data.Bool
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (tt)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.AssembleLiteral (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Emit.Jump
open import Once.LinCore.VCode.Compile.Emit fmt using (pickL)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; module Step; module Machine; vtag; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; module Walk)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble; module AssembleJmp; gets-total)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JointJmp; subN-mem)
open import Once.LinCore.VCode.Compile.Check fmt using (subN)
open import Once.LinCore.VCode.Emit.Branch fmt {FS} using (module JointBrt)
open import Once.LinCore.VCode.Emit.LiteralBranch fmt {FS} using (module JointLit)
open import Once.LinCore.VCode.Emit.Names fmt using (∧-l; refl-ᵇ)
open import Once.LinCore.VCode.Check.Soundness fmt using (tgtOK; tgt-at; codeT-pos; allS-at)
open import Once.LinCore.VCode.Emit.LiteralBranch fmt {FS} using (pick-∧)
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.Joint
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatMachine {FS} using (FlatState)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)

module AssembleLit (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; blockAt)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; Frames; keepsA)
  open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (AtS; stayS)
  open AssembleJmp ldConst fr VP k ro image using (frames-kept)
  module CLt (P : FunP) = JointLit ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CJm (P : FunP) = JointJmp ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CB (P : FunP) = JointBrt ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CW (P : FunP) = Walk (FunP.LI P) (FunP.Pm P)
  open Once.LinCore.VCode.Emit.Placed.Sizes fmt ldConst k ro using (buf-pos; code-buf)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; bufI)

  -- (D587) the buffer's needs, from the placed code (its function's buffer within the reserved one)
  codeB : ∀ {σ fs} (L : Live σ fs) → proj₂ (sizeC (VState.code σ)) ≤ FunP.B (Live.P L)
  codeB L = Data.Nat.Properties.≤-trans (code-buf (FunP.fn (Live.P L)) (proj₂ (Live.place L))) (FunP.fnbuf (Live.P L))

  posB : ∀ {σ fs} (L : Live σ fs) → 0 < FunP.B (Live.P L)
  posB L = Data.Nat.Properties.≤-trans (buf-pos (FunP.fn (Live.P L))) (FunP.fnbuf (Live.P L))

  -- (D600) a jump's target block, from the function's checks
  tgtB : ∀ {σ fs} (L : Live σ fs) l as → tgtOK (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true → VBlock ℕ
  tgtB L l as tq = proj₁ (tgt-at (VFun.blocks (FunP.fn (Live.P L))) l as tq)

  tgtQ : ∀ {frm bl c e m st fs} (L : Live (vstate frm bl c e m st) fs) l as tq → blockAt bl l ≡ just (tgtB L l as tq)
  tgtQ L l as tq =
    trans (cong (λ bs → blockAt bs l) (proj₁ (Live.place L)))
      (trans (Once.LinCore.VCode.Check.Soundness.blockAt-eq fmt {FS} Data.Nat._≟_ ldConst fr (VFun.blocks (FunP.fn (Live.P L))) l)
        (proj₁ (proj₂ (tgt-at (VFun.blocks (FunP.fn (Live.P L))) l as tq))))

  -- the literal branch's outcome at a block `b`: the two VCode steps (the tag, the branch into `b`) and a flat run
  -- to a related state
  LitOut : ∀ {t v l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (vtag t v ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs) → VBlock ℕ → Set
  LitOut {t} {v} {l₀} {a₀} {l₁} {a₁} {frm} {bl} {e} {m} {st} {fs} L b =
    Σ (List (StoredValue FS)) λ ws
    → stepS VP (vstate frm bl (vtag t v ⨾ brt t l₀ a₀ l₁ a₁) e m st) ≡ CLt.At.σ₁ (Live.P L) t v l₀ a₀ l₁ a₁ frm bl e m st fs (Live.run L)
    × stepS VP (CLt.At.σ₁ (Live.P L) t v l₀ a₀ l₁ a₁ frm bl e m st fs (Live.run L))
      ≡ vstate frm bl (VBlock.body b) (sets (CLt.At.e₁ (Live.P L) t v l₀ a₀ l₁ a₁ frm bl e m st fs (Live.run L)) (VBlock.params b) ws)
               (CLt.At.m₁ (Live.P L) t v l₀ a₀ l₁ a₁ frm bl e m st fs (Live.run L)) st
    × Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → 1 ≤ chain-ctrls ch
      × Rel (vstate frm bl (VBlock.body b) (sets (CLt.At.e₁ (Live.P L) t v l₀ a₀ l₁ a₁ frm bl e m st fs (Live.run L)) (VBlock.params b) ws)
                    (CLt.At.m₁ (Live.P L) t v l₀ a₀ l₁ a₁ frm bl e m st fs (Live.run L)) st) fs′

  -- ★ the literal branch: its joint (hypotheses: the program check's deadness, the picked arm's target, its arity, the
  -- buffer), the frames kept
  module LitStep {t v l₀ a₀ l₁ a₁ frm bl e m st fs b} (lc : LitC) (L : Live (vstate frm bl (vtag t v ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs)
                 (dead : CE.once (Live.P L) t ≡ true → memN t (unionN (CW.jlive (Live.P L) l₀ a₀) (CW.jlive (Live.P L) l₁ a₁)) ≡ false)
                 (bq : blockAt bl (pickL v l₀ l₁) ≡ just b)
                 (BA : Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro (FunP.B (Live.P L)) (FunP.owner (Live.P L)) (FunP.fb (Live.P L)) (FunP.col (Live.P L)) (FunP.us (Live.P L)) (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (FunP.ps (Live.P L)) (FunP.nb (Live.P L)) image (pickL v l₀ l₁) b)
                 (lp : length (pickL v a₀ a₁) ≡ length (VBlock.params b)) (lb : length (pickL v a₀ a₁) ≤ FunP.B (Live.P L)) (bp : 0 < FunP.B (Live.P L)) where
    P  = Live.P L
    Rn = Live.run L
    module A = CLt.At P t v l₀ a₀ l₁ a₁ frm bl e m st fs Rn
    open CJ P using (Flat; module Flat)
    l = pickL v l₀ l₁
    a = pickL v a₀ a₁
    G  : Σ (List (StoredValue FS)) λ ws → gets A.e₁ a ≡ just ws
    G  = gets-total {ldConst} A.e₁ a (λ n mn → A.dfn₁ n (subN-mem n a (unionN (t ∷ []) (CJ.Run.D {P} Rn)) (∧-l (subN a (unionN (t ∷ []) (CJ.Run.D {P} Rn))) A.jd₁) mn))
    ws = proj₁ G
    F  = A.flat₁
    J  = CJm.jump-tail P l a frm bl A.e₁ A.m₁ st A.fs₁ {b} {ws} (proj₂ G) BA (A.litAt dead) lp (Data.Nat.Properties.m≤n⇒m≤1+n lb)
    s₂ : stepS VP A.σ₁ ≡ vstate frm bl (VBlock.body b) (sets A.e₁ (VBlock.params b) ws) A.m₁ st
    s₂ = trans A.step₂ (CJm.jump-eq P A.σ₁ l a bq (proj₂ G))
    ctl : 1 ≤ chain-ctrls (FlatSteps-++ (Flat.e-chain F) (proj₁ (proj₂ (proj₂ J))))
    ctl = subst (1 ≤_) (sym (trans (chain-ctrls-++ (Flat.e-chain F) (proj₁ (proj₂ (proj₂ J)))) (cong (_+ chain-ctrls (proj₁ (proj₂ (proj₂ J)))) (Flat.e-ctrl F))))
                (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ J)))))
    -- the frames: through the tag's code (a straight trace), then the jump's moves and its pc
    F₁ : Frames (FunP.B P) (keepsA P) st A.fs₁
    F₁ = CB.Kept.k-run {P} (frames-kept P st) (CLt.pre P t v) fs
           (CLt.pre-all P t v (CJ.vtag-keep P t v))
           (CLt.pre-all P t v (CF.syn-free P (lit-free lc) (CF.s-tag {P} t v)))
           (CLt.pre-all P t v (CF.syn-freeB P (lit-freeB lc (FunP.B P)) (CF.s-tag {P} t v)))
           (Live.frames L)
    F₃ : Frames (FunP.B P) (keepsA P) st (proj₁ (proj₂ J))
    F₃ = subst (Frames (FunP.B P) (keepsA P) st) (sym (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J))))))
               (CB.Kept.k-pc {P} (frames-kept P st) _ _ (CB.moves-kept P (frames-kept P st) bp l a A.fs₁ lb F₁))
    -- in the function: the tag's step, then the branch's
    at₁ : AtS (FunP.fn P) st A.σ₁
    at₁ = subst (AtS (FunP.fn P) st) A.step₁ (stays L tt)
    at₂ : AtS (FunP.fn P) st (vstate frm bl (VBlock.body b) (sets A.e₁ (VBlock.params b) ws) A.m₁ st)
    at₂ = subst (AtS (FunP.fn P) st) s₂ (stayS (FunP.fn P) A.σ₁ (proj₁ at₁) tt)

    out : LitOut L b
    out = ws , A.step₁ , s₂ , Flat.e-M F + proj₁ J , proj₁ (proj₂ J) , FlatSteps-++ (Flat.e-chain F) (proj₁ (proj₂ (proj₂ J))) , ctl
        , lift L (inj₁ (proj₁ (proj₂ (proj₂ (proj₂ J))))) F₃ refl at₂

  step-lit : LitC → ∀ {t v l₀ a₀ l₁ a₁ frm bl e m st fs b} (L : Live (vstate frm bl (vtag t v ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs)
           → (CE.once (Live.P L) t ≡ true → memN t (unionN (CW.jlive (Live.P L) l₀ a₀) (CW.jlive (Live.P L) l₁ a₁)) ≡ false)
           → blockAt bl (pickL v l₀ l₁) ≡ just b
           → Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro (FunP.B (Live.P L)) (FunP.owner (Live.P L)) (FunP.fb (Live.P L)) (FunP.col (Live.P L)) (FunP.us (Live.P L)) (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (FunP.ps (Live.P L)) (FunP.nb (Live.P L)) image (pickL v l₀ l₁) b
           → length (pickL v a₀ a₁) ≡ length (VBlock.params b) → length (pickL v a₀ a₁) ≤ FunP.B (Live.P L) → 0 < FunP.B (Live.P L)
           → LitOut L b
  step-lit lc L dead bq BA lp lb bp = LitStep.out lc L dead bq BA lp lb bp

  -- the picked arm within the arms' buffer
  pick-len : ∀ v {a₀ a₁ : List ℕ} → length (pickL v a₀ a₁) ≤ length a₀ ⊔ length a₁
  pick-len zero    {a₀} {a₁} = Data.Nat.Properties.m≤m⊔n (length a₀) (length a₁)
  pick-len (suc _) {a₀} {a₁} = Data.Nat.Properties.m≤n⊔m (length a₀) (length a₁)

  -- ★★ the literal branch at a placed state: the program check's deadness, the picked arm's block, its arity and buffer
  -- from the function's checks (`FunP.fzT`, `FunP.tgts`, `FunP.blk`)
  module LitPlaced {t v l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (vtag t v ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs) where
    P   = Live.P L
    pos = proj₂ (Live.place L)
    l   = pickL v l₀ l₁
    a   = pickL v a₀ a₁
    -- (L1) the program's check: the tag, when not written, dead past the branch
    dead : CE.once P t ≡ true → memN t (unionN (CW.jlive P l₀ a₀) (CW.jlive P l₁ a₁)) ≡ false
    dead o = Once.LinCore.VCode.Emit.Joint.FuseCheck.lit-dead fmt {FS} ldConst k ro (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
               (FunP.LI P) (FunP.Pm P) t v t l₀ a₀ l₁ a₁
               (allS-at (Once.LinCore.VCode.Emit.Joint.FuseCheck.fzDeadI fmt {FS} ldConst k ro (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P))
                  (FunP.fn P) pos (FunP.fzT P))
               (subst (λ x → x Data.Bool.∧ CE.once P t ≡ true) (sym (refl-ᵇ t)) o)
    -- the picked arm's block
    tg : tgtOK (VFun.blocks (FunP.fn P)) l a ≡ true
    tg = pick-∧ (tgtOK (VFun.blocks (FunP.fn P))) v {l₀} {l₁} {a₀} {a₁} (codeT-pos (FunP.fn P) pos (FunP.tgts P))
    T  = tgt-at (VFun.blocks (FunP.fn P)) l a tg
    b  : VBlock ℕ
    b  = proj₁ T
    bq : blockAt bl l ≡ just b
    bq = tgtQ L l a tg
    BA = FunP.blk P l (subst (λ bs → blockAt bs l ≡ just b) (proj₁ (Live.place L)) bq)
    lb : length a ≤ FunP.B P
    lb = Data.Nat.Properties.≤-trans (pick-len v {a₀} {a₁})
           (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (bufI (vtag t v)) (length a₀ ⊔ length a₁)) (codeB L))

  step-lit-at : LitC → ∀ {t v l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (vtag t v ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs)
              → Σ (VBlock ℕ) (LitOut L)
  step-lit-at lc L =
    LitPlaced.b L , step-lit lc L (LitPlaced.dead L) (LitPlaced.bq L) (LitPlaced.BA L) (proj₂ (proj₂ (LitPlaced.T L))) (LitPlaced.lb L) (posB L)
