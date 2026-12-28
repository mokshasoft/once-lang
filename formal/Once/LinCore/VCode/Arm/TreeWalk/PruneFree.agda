-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.PruneFree — plan 0.159, the other tree walks, prune B E4b: ★★ A CUT TREE FREED IN
-- LINE (`Lowering.TreeWrite.Prune.F`: the owned walk `TreeRead.D′` at the prune's `freeL`). From its start block
-- (`vmov r x ⨾ vtag l null ⨾ vpush l ⨾ jmp` the walk's node block: the root in `r`, a null under the walk) over the
-- pending words `rs` the prune's loop has pushed, the walk (`LoopOwn.LO.Loop.run-tree` at base `b`, its carried part
-- the registers off `x` and `l`: `r` and the loop's own kept), the null popped (`NodeLent.pop-runH`), the chain from
-- the last met to the root freed (`Free.FR.freeLnk`), on to the loop's pop block `popL₀`. As `FnWalk.FW.Walk`'s node
-- case for a function's free, but entered with the root moved into `r` and left by a jump.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; SV-Tag)

module Once.LinCore.VCode.Arm.TreeWalk.PruneFree (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minr; wsz; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vtag; vpush; vpop; vmov; vfreec; jmp; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (norm-norm)
open import Once.LinCore.VCode.Arm.TreeWalk.FnFree fmt ans bw using (freeSem)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (v[])
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; module VS)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.LoopOwn
import Once.LinCore.VCode.Arm.TreeWalk.TermsRun
import Once.LinCore.VCode.Arm.TreeWalk.Free
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.CCC.Codegen.AllocExpandChain
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Trace.Residue

module PF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM; pushM; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (place)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Freed; Cells; module Cells; jmp-step; step+; mov-step; kept-refl)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (Stk; module Stk; stk-push; stk-pop; pop-step; same-pop; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.TreeWalk.Free.FR fmt ans bw {FS} U ncty wordOf ldConst fr P using (freeLnk)
  open Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF fmt ans bw {FS} U ncty wordOf ldConst fr P using (ser-map; cs-tids; cells-↭; freed-walk)
  open VS {FS} U wordOf using (LW; Chain; ends)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk; lnk-frame)
  open Lowering U ncty using (module TreeNames; module TreeRead; cellOff; noLeaf)
  open Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO fmt ans bw {FS} U ncty wordOf ldConst fr P using (hLo; pLo; eLo; TsRun)

  tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
  tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

  -- ★ the registers off `x` and `l` as at `e₃`: the in-line free's carried part
  KeepOff : ℕ → Env → Env → Set
  KeepOff x e₃ e = ∀ y → ¬ y ≡ x → ¬ y ≡ TreeNames.l x → e y ≡ e₃ y

  -- ★★ THE IN-LINE FREE, at the cut tree's node `v`
  module At {G : LF} (fG : Flat G)
            (x wC p : ℕ) (qs : List ℕ) (kE : p ∷ qs ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
            (wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC) (offP : cellOff wC p ≡ suc p)
            (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (b popL₀ : ℕ)
            (b0 : blockAt bl b ≡ just (vblock [] (vmov (TreeNames.r x) x ⨾ vtag (TreeNames.l x) nullTag ⨾ vpush (TreeNames.l x) ⨾ jmp (hLo x wC p qs b) [])))
            (b1 : blockAt bl (hLo x wC p qs b) ≡ just (vblock [] (TreeRead.D′.nextC true x wC p qs [] noLeaf [] b)))
            (b2 : blockAt bl (pLo x wC p qs b) ≡ just (vblock [] (vpop x ⨾ brt x (eLo x wC p qs b) [] (hLo x wC p qs b) [])))
            (b3 : blockAt bl (eLo x wC p qs b) ≡ just (vblock [] (vfreec (TreeNames.l x) (TreeNames.r x) wC ⨾ jmp popL₀ [])))
            where
    open TreeNames x using (acc; t; l; r)
    open SM fG using (sz)
    open SlotsOf {G} using (T)

    nodeC endC startC : VCode ℕ
    nodeC  = TreeRead.D′.nextC true x wC p qs [] noLeaf [] b
    endC   = vfreec l r wC ⨾ jmp popL₀ []
    startC = vmov r x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp (hLo x wC p qs b) []

    -- (the walk's names apart: `x`, its link `l`, the root's `r`)
    x≢l : ¬ x ≡ l
    x≢l q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n x)

    l≢r : ¬ l ≡ r
    l≢r q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n (suc x))

    x≢r : ¬ x ≡ r
    x≢r q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n<1+n x) (Data.Nat.Properties.n≤1+n (suc x)))

    -- ★ the walk at the cut: over the heap `hp₀` and the allocation the cut finds, its carried part the registers off
    -- `x` and `l` as after the start (`e₃`)
    module Run (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) (a₀ : AllocState {FS}) (M₀ : ℕ → Bool)
               (live : ∀ y → AllocState.freed al₀ y ≡ false → M₀ y ≡ false)
               (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
               (csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.SumSem.kidsN (freeSem fG) pv nv))
               (e₃ : Env) where
      ac-x : ∀ {A : ⟦ int ⟧b} e w → KeepOff x e₃ e → KeepOff x e₃ (set e x w)
      ac-x e w k y nx nl = trans (set-miss e x w y nx) (k y nx nl)

      ac-l : ∀ {A : ⟦ int ⟧b} e w → KeepOff x e₃ e → KeepOff x e₃ (set e l w)
      ac-l e w k y nx nl = trans (set-miss e l w y nl) (k y nx nl)

      tsR : TsRun {G} [] x wC p qs frm bl st nodeC (λ _ → KeepOff x e₃) b
      tsR ci H ss sym-ok v[] e₁ m ex ea hO hm′ = record
        { N = 0 ; e′ = e₁ ; m′ = m ; run = refl ; hold = ea ; keepE = λ _ _ _ → refl ; kept = kept-refl m hm′ ; stk = λ _ _ → refl ; tr = λ _ () }

      open Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO.Loop fmt ans bw {FS} U ncty wordOf ldConst fr P
             fG (freeSem fG) x wC p qs kE nE wlen offP frm bl st nodeC endC b b1 b2 b3 θ hp₀ al₀ a₀ M₀ live size csK
             (λ _ → KeepOff x e₃) (λ {A} → ac-x {A}) (λ {A} → ac-l {A}) tsR
        using (run-tree; Out; module Out; popC)
