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
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; jmp-step; brt-step; jump-eq)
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

  module Call (C : CCode) (F : VFun ℕ) (g : CanonicalName) (fF : findFn P (e-fn g) ≡ just F) (afterL : ℕ)
              (eF : VFun.entry F ≡ brt (CCode.x C) afterL [] 0 [])
              (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vbumpt (TreeNames.acc (CCode.x C)) (CCode.wC C) ⨾ vpush (TreeNames.acc (CCode.x C))
                                                                 ⨾ vtag (TreeNames.t (CCode.x C)) nullTag ⨾ vpush (TreeNames.t (CCode.x C)) ⨾ jmp (CCode.nodeL C) [])))
              (ba : blockAt (VFun.blocks F) afterL ≡ just (vblock [] (ret (CCode.x C ∷ []))))
              (be : blockAt (VFun.blocks F) (CCode.endL C) ≡ just (vblock [] (vpop (TreeNames.acc (CCode.x C)) ⨾ vfits ⨾ ret (TreeNames.acc (CCode.x C) ∷ []))))
              (SC : ∀ st → CSetup C (fr F) (VFun.blocks F) st)
              (aK : ∀ i pv nv → CCode.keep C i pv nv ≡ true)
              (vh : CCode.visitC C ≡ vbumpt (TreeNames.acc (CCode.x C)) (CCode.wC C) ⨾ vst (TreeNames.d (CCode.x C)) 0 (TreeNames.acc (CCode.x C)) ⨾ jmp (CCode.nodeL C) [])
              (hv0 : CCode.have C ≡ []) where
    open CCode C
    open TreeNames x using (t; acc; d)
    open SM fG using (sz; szL)
    open SlotsOf {G} using (T)
    open TCs fG using (cs; csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree; steps-∘)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (hpOf)
    module WR = Wrap F g x fF
    open End C F g fF be using (nodeFin)

    acc≢x : ¬ acc ≡ x
    acc≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    t≢x : ¬ t ≡ x
    t≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {2}))

    t≢acc : ¬ t ≡ acc
    t≢acc q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n t)

    -- ★ what the call reads: a tree at the walked placement, held in the call's argument; the allocator's counter past
    -- block 0 with nothing freed beyond it
    record In (frm₀ : ℕ) (bl₀ : List (VBlock ℕ)) (cK : VCode ℕ) (st₀ : List Susp) (e₀ : Env) (m₀ : Mem) (as : List ℕ) (r₀ : ℕ)
              (θ : Id → ℕ) (vn : MV T × ℕ) : Set where
      field
        aw  : List W
        eg  : gets e₀ as ≡ just aw
        ex  : sets ∅ (VFun.params F) aw x ≡ just (treeW θ (proj₁ vn))
        tv  : TV θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀) vn
        hm  : LocState.halted (Mem.loc m₀) ≡ false
        c1  : 1 ≤ AllocState.next-heap-ref (Mem.alloc m₀)
        cf  : ∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false

    -- (the copies' blocks live where the call ends)
    liveF : ∀ (m₀ : Mem) k → 1 ≤ AllocState.next-heap-ref (Mem.alloc m₀)
          → (∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false)
          → ∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → b < AllocState.next-heap-ref (Mem.alloc m₀) + k → LiveB (bumpN wC k (Mem.alloc m₀)) b wC
    liveF m₀ k c1 cf b lo hi =
      trans (freed-bumpN wC k (Mem.alloc m₀) b) (cf b lo) , size-new wC k (Mem.alloc m₀) b lo hi
      , subst (b <_) (sym (next-bumpN wC k (Mem.alloc m₀))) hi , Data.Nat.Properties.≤-trans c1 lo

    -- ★★ THE CALL, at a meaning of the copy's writes at the allocator the call ends at
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ (θ : Id → ℕ) (vn : MV T × ℕ) (I : In frm₀ bl₀ cK st₀ e₀ m₀ as r₀ θ vn)
            → let hp₀ = LocState.heapMem (Mem.loc m₀) ; al₀ = Mem.alloc m₀ ; stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
                  alF = bumpN wC (sz (proj₁ vn)) al₀ in
              ∀ {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set)
              (Mn : Loop.CMeaning (SC stF) θ hp₀ al₀ φ ansOf Good alF) → Good vn
            → Loop.AOT (SC stF) θ hp₀ al₀ φ (AllocState.next-heap-ref al₀) vn (sz (proj₁ vn))
            → (csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv))
            → Res frm₀ bl₀ cK st₀ e₀ m₀ g as r₀ (treeW φ (proj₁ vn)) wC (sz (proj₁ vn))
                  (λ h → VV (φ , h , alF) (ansOf vn) (treeW φ (proj₁ vn) ∷ []))
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ θ (mmu j (minl mone) , nv) I φ ansOf Good Mn gd A csK = record
      { N = suc (1 + 1) ; m′ = mem (Mem.loc mE) (leave-frame (Mem.alloc mE)) ; run = proj₁ WRp
      ; off = λ _ _ → refl ; got = Loop.CMeaning.mc-nil Mn j nv _ gd ; al = refl ; hlt = In.hm I ; log = refl ; tr = proj₂ WRp }
      where
        open In I
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) aw
        mE = enterM (fr F) m₀
        σE σb σR : VState
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σb = vstate (fr F) (VFun.blocks F) (brt x afterL [] 0 []) eP mE stF
        σR = vstate (fr F) (VFun.blocks F) (ret (x ∷ [])) eP mE stF
        Bb : stepS P σb ≡ σR
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF x afterL [] 0 [] eP mE ex (tag-tree θ (mmu j (minl mone))) hm) (jump-eq σb afterL [] ba refl)
        B : stepS P σE ≡ σR
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt x afterL [] 0 []} eF) Bb
        WRp = WR.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ aw eg hm 1 eP mE (step+ 0 σE σR B refl) ex hm refl refl
               (subst (λ cd → Tr 1 (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (tr-step (λ _ → tt) (subst (Tr 0) (sym Bb) (λ _ ()))))
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ θ (mmu i (minr pv) , nv) I φ ansOf Good Mn gd A csK =
      nodeFin frm₀ bl₀ cK st₀ e₀ m₀ as r₀ aw eg hm k c (treeW φ v) cφ {σE} refl R6 T6 (Out.N O) (Out.e′ O) (Out.m′ O) (Out.run O) (Out.tr O) (Out.stk O)
        (λ hl nr → Out.off O hl (λ ()) nr) (Out.log O) φ alF (ansOf (v , nv)) (Out.got O)
      where
        open In I
        v : MV T
        v = mmu i (minr pv)
        k : ℕ
        k = sz v
        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        alF = bumpN wC k al₀
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        S = SC stF
        eP = sets ∅ (VFun.params F) aw
        mE = enterM (fr F) m₀
        a₀ = Mem.alloc mE
        M₀ = AllocState.freed a₀
        N₀ = AllocState.next-heap-ref a₀
        open CO.Run {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀ using (nodeB; module BK; module At)
        open BK using (popT)
        open At φ ansOf Good alF Mn csK M₀ N₀ (N₀ + k) using (Out; module Out; vrun-head; have-0)
        open CL.Run {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀ using (tv-node; module NodeV; module Lp)
        LF = liveF m₀ k c1 cf
        open Lp φ ansOf Good alF Mn csK M₀ N₀ (N₀ + k) Data.Nat.Properties.≤-refl cf LF (vrun-head aK vh hv0) using (run-tree; run-list; out-q)
        open CB.Run {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀ using (module At′)
        open At′ φ ansOf Good alF Mn csK M₀ N₀ (N₀ + k) Data.Nat.Properties.≤-refl cf LF using (node-body)
        NV = tv-node tv
        c : W
        c = cellPtr (0 , N₀)
        nul : W
        nul = SV-Tag nullTag
        e₁ e₃ : Env
        e₁ = set eP acc c
        e₃ = set e₁ t nul
        m₁ m₂ m₃ m₄ : Mem
        m₁ = allocM mE wC
        m₂ = pushM c m₁
        m₃ = tagM m₂ nullTag
        m₄ = pushM nul m₃
        S₀ : Stk a₀ M₀ [] mE
        S₀ = record { al = refl ; sf = tt ; hlt = hm }
        S₂ : Stk (bump wC a₀) M₀ (c ∷ []) m₂
        S₂ = stk-push c (stk-alloc wC S₀)
        S₃ : Stk (bump wC a₀) M₀ (c ∷ []) m₃
        S₃ = record { al = Stk.al S₂ ; sf = Stk.sf S₂ ; hlt = Stk.hlt S₂ }
        S₄ : Stk (bump wC a₀) M₀ (nul ∷ c ∷ []) m₄
        S₄ = stk-push nul S₃
        ex₃ : e₃ x ≡ just (treeW θ v)
        ex₃ = trans (set-miss e₁ t nul x (λ q → t≢x (sym q))) (trans (set-miss eP acc c x (λ q → acc≢x (sym q))) ex)
        φI : φ i ≡ N₀
        φI = φi A
          where
            f≢t : false ≡ true → Data.Empty.⊥
            f≢t ()
            φi : ∀ {K} → Loop.AOT S θ hp₀ al₀ φ N₀ (v , nv) K → φ i ≡ N₀
            φi (Loop.ao-node _ e _ _ _) = e
            φi (Loop.ao-cut kc)         = Data.Empty.⊥-elim (f≢t (trans (sym kc) (aK i pv nv)))
        cφ : c ≡ treeW φ v
        cφ = cong (λ n → cellPtr (0 , n)) (sym φI)
        ea₃ : e₃ acc ≡ just (cellPtr (0 , φ i))
        ea₃ = trans (set-miss e₁ t nul acc (λ q → t≢acc (sym q))) (trans (set-hit eP acc c) (cong just cφ))
        O : Out nodeB e₃ m₄ a₀ (nul ∷ c ∷ []) [] k (λ h → VV (φ , h , alF) (ansOf (v , nv)) (treeW φ v ∷ []))
        O = out-q (λ {h} a → subst (λ w → VV (φ , h , alF) (ansOf (v , nv)) (w ∷ [])) (Loop.ansW-keep S θ hp₀ al₀ φ (aK i pv nv)) a) (node-body (szL fG pv) i pv nv (NodeV.vvp NV) (NodeV.at NV) (NodeV.ilt NV) Data.Nat.Properties.≤-refl gd (aK i pv nv) a₀ k A
              Data.Nat.Properties.≤-refl Data.Nat.Properties.≤-refl e₃ m₄ (nul ∷ c ∷ []) ex₃ ea₃ (have-0 (NodeV.vvp NV) (NodeV.at NV) nv e₃ hv0) (λ _ _ → refl) S₄
              (run-tree (szL fG pv)) (run-list (szL fG pv)))
        σE σb σ0 σ1 σ2 σ3 σ4 σ5 : VState
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σb = vstate (fr F) (VFun.blocks F) (brt x afterL [] 0 []) eP mE stF
        σ0 = vstate (fr F) (VFun.blocks F) (vbumpt acc wC ⨾ vpush acc ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp nodeL []) eP mE stF
        σ1 = vstate (fr F) (VFun.blocks F) (vpush acc ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp nodeL []) e₁ m₁ stF
        σ2 = vstate (fr F) (VFun.blocks F) (vtag t nullTag ⨾ vpush t ⨾ jmp nodeL []) e₁ m₂ stF
        σ3 = vstate (fr F) (VFun.blocks F) (vpush t ⨾ jmp nodeL []) e₃ m₃ stF
        σ4 = vstate (fr F) (VFun.blocks F) (jmp nodeL []) e₃ m₄ stF
        σ5 = vstate (fr F) (VFun.blocks F) nodeB e₃ m₄ stF
        Bb : stepS P σb ≡ σ0
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF x afterL [] 0 [] eP mE ex (tag-tree θ v) hm) (jump-eq σb 0 [] b0 refl)
        B : stepS P σE ≡ σ0
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt x afterL [] 0 []} eF) Bb
        L1 : stepS P σ0 ≡ σ1
        L1 = bumpt-step (fr F) (VFun.blocks F) (vpush acc ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp nodeL []) stF acc wC eP mE hm
        L2 : stepS P σ1 ≡ σ2
        L2 = push-step (fr F) (VFun.blocks F) (vtag t nullTag ⨾ vpush t ⨾ jmp nodeL []) stF acc e₁ m₁ (set-hit eP acc c) hm
        L3 : stepS P σ2 ≡ σ3
        L3 = tag-step (fr F) (VFun.blocks F) (vpush t ⨾ jmp nodeL []) stF t nullTag e₁ m₂ hm
        L4 : stepS P σ3 ≡ σ4
        L4 = push-step (fr F) (VFun.blocks F) (jmp nodeL []) stF t e₃ m₃ (set-hit e₁ t nul) hm
        L5 : stepS P σ4 ≡ σ5
        L5 = jmp-step (fr F) (VFun.blocks F) stF nodeL [] e₃ m₄ (CSetup.b2 S) refl hm
        R6 : stepsS P 6 σE ≡ σ5
        R6 = step+ 5 σE σ0 B (step+ 4 σ0 σ1 L1 (step+ 3 σ1 σ2 L2 (step+ 2 σ2 σ3 L3 (step+ 1 σ3 σ4 L4 (step+ 0 σ4 σ5 L5 refl)))))
        T6 : Tr 6 σE
        T6 = subst (λ cd → Tr 6 (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF)
               (tr-step (λ _ → tt) (subst (Tr 5) (sym Bb)
                 (tr-step (λ _ → tt) (subst (Tr 4) (sym L1)
                   (tr-step (λ _ → tt) (subst (Tr 3) (sym L2)
                     (tr-step (λ _ → tt) (subst (Tr 2) (sym L3)
                       (tr-step (λ _ → tt) (subst (Tr 1) (sym L4)
                         (tr-step (λ _ → tt) (subst (Tr 0) (sym L5) tr-0))))))))))))
