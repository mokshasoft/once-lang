-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyCall — plan 0.159, the other tree walks, map B47: ★★ THE LENT COPY'S CALL
-- (`Lowering.TreeWrite.copyFun`), from the caller's `vcall` to its next code, at a meaning of the copy's writes
-- (`CopySetup.CMeaning`), as `FnMap.FM.Call` for the owned map and `ListMap.CallFresh` for the lent list map: the frame
-- entered (`Walk.CallReuse.CR.Wrap`); at nil the tree's word returned (`ret x`); at a node the root's copy allocated and
-- kept on the stack under the null stop (block 0), its node run (`CopyBody.CB.Run.At′.node-body` over the loop's
-- `CopyLoop.CL.Run.Lp.run-tree`/`run-list`), the stop popped to the end block, the root's copy popped and returned.
-- The heap as it was off the copies' blocks, the answer related there, the allocator bumped a cell a node.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; SV-Tag)
import Once.CCC.Machine.Flat
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
import Data.List.Relation.Unary.All

module Once.LinCore.VCode.Arm.TreeWrite.CopyCall (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vbumpt; vst; vfits; vtag; vpush; vpop; brt; jmp; ret; _⨾_; vcall; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOut fmt ans bw using (module CO)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyBody fmt ans bw using (module CB)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyLoop fmt ans bw using (module CL)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCallEnd fmt ans bw using (module CCE)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCallNode fmt ans bw using (module CCN)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.CallReuse
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Sim.FreeKeepsWords

module CC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open VRelW {FS} U wordOf using (VV; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; popM; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM; allocM; bumpt-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; jmp-step; brt-step; jump-eq; Kept; module Kept)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (Stk; module Stk; stk-push; stk-pop; out-pop; pop-step; Same; module Same; same-pop; same-trans)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Wrap)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (bump; bumpN; next-bumpN; freed-bumpN; size-new; stk-alloc)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (vv-frame)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; module Loop)
  open CCE {FS} U ncty wordOf ldConst fr P using (Res; module End)
  open Lowering U ncty using (module TreeNames)
  open Once.CCC.Machine.Flat.FlatMachine {FS} using (leave-frame; leave-frame-aux; by-call)

  open CCN {FS} U ncty wordOf ldConst fr P using (startOf)

  -- ★ the call of a lent copy: the entry's branch (a nil returned, a node to the root's block `rootL`), the root's run
  -- (`rr`: on to the start block kept, to the return with the null cut), the visits (`vr`), the start block, the end
  module Call (C : CCode) (F : VFun ℕ) (g : CanonicalName) (fF : findFn P (e-fn g) ≡ just F) (afterL rootL : ℕ)
              (eF : VFun.entry F ≡ brt (CCode.x C) afterL [] rootL [])
              (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (startOf C)))
              (ba : blockAt (VFun.blocks F) afterL ≡ just (vblock [] (ret (CCode.x C ∷ []))))
              (be : blockAt (VFun.blocks F) (CCode.endL C) ≡ just (vblock [] (vpop (TreeNames.acc (CCode.x C)) ⨾ vfits ⨾ ret (TreeNames.acc (CCode.x C) ∷ []))))
              (SC : ∀ st → CSetup C (fr F) (VFun.blocks F) st)
              (rootC : VCode ℕ) (br : blockAt (VFun.blocks F) rootL ≡ just (vblock [] rootC))
              (vr : ∀ st θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
                    → CO.Run.At.VRun {FS} U ncty wordOf ldConst fr P (SC st) θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF)
              (rr : ∀ st θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
                    → CO.Run.At.VRunAt {FS} U ncty wordOf ldConst fr P (SC st) θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
                        rootC (startOf C) (ret (CCode.x C ∷ []))) where
    open CCode C
    open TreeNames x using (t; acc; d)
    open SlotsOf {G} using (T)
    open TCs fG using (cs; csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
    module WR = Wrap F g x fF
    module ND = CCN.Node {FS} U ncty wordOf ldConst fr P C F g fF afterL rootL eF b0 ba be SC rootC br vr rr
    open ND using (In; module In; nodeRun)

    -- ★★ THE CALL, at a meaning of the copy's writes at the allocator the call ends at, `K` copies allocated
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ (θ : Id → ℕ) (vn : MV T × ℕ) (I : In frm₀ bl₀ cK st₀ e₀ m₀ as r₀ θ vn) K
            → let hp₀ = LocState.heapMem (Mem.loc m₀) ; al₀ = Mem.alloc m₀ ; stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
                  alF = bumpN wC K al₀ in
              ∀ {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set)
              (Mn : Loop.CMeaning (SC stF) θ hp₀ al₀ φ ansOf Good alF) → Good vn
            → Loop.AOT (SC stF) θ hp₀ al₀ φ (AllocState.next-heap-ref al₀) vn K
            → (csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv))
            → Res frm₀ bl₀ cK st₀ e₀ m₀ g as r₀ (Loop.ansW (SC stF) θ hp₀ al₀ φ vn) wC K
                  (λ h → VV (φ , h , alF) (ansOf vn) (Loop.ansW (SC stF) θ hp₀ al₀ φ vn ∷ []))
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ θ (mmu j (minl mone) , nv) I .0 φ ansOf Good Mn gd Loop.ao-nil csK = record
      { N = suc (1 + 1) ; m′ = mem (Mem.loc mE) (leave-frame (Mem.alloc mE)) ; run = proj₁ WRp
      ; off = λ _ _ → refl ; got = Loop.CMeaning.mc-nil Mn j nv _ gd ; al = refl ; hlt = In.hm I ; log = refl ; tr = proj₂ WRp }
      where
        open In I
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) aw
        mE = enterM (fr F) m₀
        σE σb σR : VState
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σb = vstate (fr F) (VFun.blocks F) (brt x afterL [] rootL []) eP mE stF
        σR = vstate (fr F) (VFun.blocks F) (ret (x ∷ [])) eP mE stF
        Bb : stepS P σb ≡ σR
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF x afterL [] rootL [] eP mE ex (tag-tree θ (mmu j (minl mone))) hm) (jump-eq σb afterL [] ba refl)
        B : stepS P σE ≡ σR
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt x afterL [] rootL []} eF) Bb
        WRp = WR.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ aw eg hm 1 eP mE (step+ 0 σE σR B refl) ex hm refl refl
               (subst (λ cd → Tr 1 (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (tr-step (λ _ → tt) (subst (Tr 0) (sym Bb) (λ _ ()))))
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ θ (mmu i (minr pv) , nv) = nodeRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ θ i pv nv
