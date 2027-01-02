-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.FnMap — plan 0.159, the other tree walks, map B11: ★★ THE OWNED MAP'S CALL
-- (`Lowering.TreeWrite.mapFun`), from the caller's `vcall` to its next code, at a meaning of the node's writes
-- (`LoopSetup.Meaning`): the frame entered (`Walk.CallReuse.CR.Wrap`); at nil the tree's word returned (`ret x`); at a
-- node the root's word kept in `m`, the null stop pushed (block 0), the walk (`LoopMap.run-tree`), the stop popped
-- (`NodeLent.pop-runL`) and `ret m`. The heap as it was off the tree's blocks, the answer related there, the
-- allocator as it was.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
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

module Once.LinCore.VCode.Arm.TreeWrite.FnMap (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vld; vmov; vtag; vpush; vpop; brt; jmp; ret; _⨾_; vcall; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Arm.TreeWrite.Waits
import Once.LinCore.VCode.Arm.TreeWrite.LoopMap
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.CallReuse
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Data.List.Relation.Unary.All

module FM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; popM; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; mov-step; jmp-step; brt-step; jump-eq)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Wrap)
  open Lowering U ncty using (cellOff; module TreeNames)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; Setup; module Loop)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (vv-frame)
  module LRm = Once.LinCore.VCode.Arm.TreeWrite.LoopMap.LR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Run)

  -- ★ the call's result: the caller's next code with the answer's word bound, the heap as it was off the tree's blocks,
  -- `Q` of the heap, the allocator as it was
  record Res (frm₀ : ℕ) (bl₀ : List (VBlock ℕ)) (cK : VCode ℕ) (st₀ : List Susp) (e₀ : Env) (m₀ : Mem) (g : CanonicalName)
             (as : List ℕ) (r₀ : ℕ) (xw : W) (Bs : List ℕ) (Q : (HeapLocation → Maybe W) → Set) : Set where
    field
      N   : ℕ
      m′  : Mem
      run : stepsS P N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀) ≡ vstate frm₀ bl₀ cK (set e₀ r₀ xw) m′ st₀
      off : ∀ hl → ¬ ref-of {FS} hl ∈ Bs → LocState.heapMem (Mem.loc m′) hl ≡ LocState.heapMem (Mem.loc m₀) hl
      got : Q (LocState.heapMem (Mem.loc m′))
      al  : Mem.alloc m′ ≡ Mem.alloc m₀
      hlt : LocState.halted (Mem.loc m′) ≡ false
      log : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
      tr  : Tr N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀)

  module Call (C : Code) (F : VFun ℕ) (g : CanonicalName) (fF : findFn P (e-fn g) ≡ just F)
              (afterL endL : ℕ)
              (eF : VFun.entry F ≡ brt (Code.x C) afterL [] 0 [])
              (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vmov (TreeNames.acc (Code.x C)) (Code.x C) ⨾ vtag (TreeNames.t (Code.x C)) nullTag
                                                                  ⨾ vpush (TreeNames.t (Code.x C)) ⨾ jmp 1 [])))
              (ba : blockAt (VFun.blocks F) afterL ≡ just (vblock [] (ret (Code.x C ∷ []))))
              (SC : ∀ st → Setup C (fr F) (VFun.blocks F) st) where
    open Code C
    open TreeNames x using (t; acc; flds)
    open SM fG using (sz)
    open SlotsOf {G} using (T)
    open TCs fG using (cs)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
    open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘; pop-runL)
    module WR = Wrap F g x fF using (wrap)
    module WA = Wrap F g acc fF using (wrap)

    acc≢x : ¬ acc ≡ x
    acc≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    t≢x : ¬ t ≡ x
    t≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {2}))

    t≢acc : ¬ t ≡ acc
    t≢acc q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n t)

    acc<flds : acc < flds
    acc<flds = Data.Nat.Properties.+-monoˡ-< x {4} {6} (Data.Nat.s≤s (Data.Nat.s≤s (Data.Nat.s≤s (Data.Nat.s≤s (Data.Nat.s≤s Data.Nat.z≤n)))))

    -- the frame's end, at a variable count (a numeral's `stepsS` would run the machine in conversion)
    finish : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ ws {xw Bs} {Q : (HeapLocation → Maybe W) → Set}
           → gets e₀ as ≡ just ws → LocState.halted (Mem.loc m₀) ≡ false
           → ∀ N₁ e′ m′ → stepsS P N₁ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀))
                          ≡ vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e′ m′ (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀)
           → e′ acc ≡ just xw → LocState.halted (Mem.loc m′) ≡ false → Mem.alloc m′ ≡ Mem.alloc (enterM (fr F) m₀)
           → (∀ hl → ¬ ref-of {FS} hl ∈ Bs → LocState.heapMem (Mem.loc m′) hl ≡ LocState.heapMem (Mem.loc m₀) hl)
           → Q (LocState.heapMem (Mem.loc m′)) → LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
           → Tr N₁ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀))
           → Res frm₀ bl₀ cK st₀ e₀ m₀ g as r₀ xw Bs Q
    finish frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm N₁ e′ m′ RN EA HL AL OF GT LG TR = record
      { N = suc (N₁ + 1) ; m′ = mem (Mem.loc m′) (Once.CCC.Machine.Flat.FlatMachine.leave-frame {FS} (Mem.alloc m′)) ; run = proj₁ WRp
      ; off = OF ; got = GT ; al = cong (Once.CCC.Machine.Flat.FlatMachine.leave-frame {FS}) {x = Mem.alloc m′} {y = Mem.alloc (enterM (fr F) m₀)} AL
      ; hlt = HL ; log = LG ; tr = proj₂ WRp }
      where
        WRp = WA.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm N₁ e′ m′ RN EA HL
                (cong AllocState.frame-slots AL) (cong (λ a → Once.CCC.Machine.Flat.FlatMachine.by-call {FS} (AllocState.marks a)) AL) TR

    -- ★★ THE CALL, at a meaning of the node's writes
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ ws (θ : Id → ℕ) (vn : MV T × ℕ)
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws x ≡ just (treeW θ (proj₁ vn))
            → let hp₀ = LocState.heapMem (Mem.loc m₀) ; al₀ = Mem.alloc m₀ ; stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀ in
              TV θ hp₀ al₀ vn → Unique (map θ (cs (proj₁ vn))) → LocState.halted (Mem.loc m₀) ≡ false
            → ∀ {B : LTy} (θ′ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (Mn : Loop.Meaning C (fr F) (VFun.blocks F) stF θ hp₀ al₀ θ′ ansOf Good) → Good vn
            → (bp : blockAt (VFun.blocks F) popL ≡ just (vblock [] (vpop x ⨾ brt x endL [] 1 [])))
            → (bh : blockAt (VFun.blocks F) 1 ≡ just (vblock [] nodeC))
            → (be : blockAt (VFun.blocks F) endL ≡ just (vblock [] (ret (acc ∷ []))))
            → (wb : Once.LinCore.VCode.Arm.TreeWrite.Waits.AW.Wait.WB fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                      (fr F) (VFun.blocks F) stF x t wC (Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK.ckI fmt bw U ncty x wC p qs fs x p ⨾ brt x popL [] 1 []) (Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK.ckI fmt bw U ncty x wC p qs fs) waitL qs)
            → (kidP : Lowering.TreeWrite.kid U ncty x wC p qs fs p ≡ true) (kidQ : ∀ {q} → q ∈ qs → Lowering.TreeWrite.kid U ncty x wC p qs fs q ≡ true)
            → (csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.LayerSem.kidsN LS pv nv))
            → Res frm₀ bl₀ cK st₀ e₀ m₀ g as r₀ (treeW θ (proj₁ vn)) (map θ (cs (proj₁ vn)))
                  (λ h → VV (θ′ , h , al₀) (ansOf vn) (treeW θ (proj₁ vn) ∷ []))
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws θ (mmu j (minl mone) , nv) eg ex tv U0 hm θ′ ansOf Good Mn gd bp bh be wb kidP kidQ csK = record
      { N = suc (1 + 1) ; m′ = mem (Mem.loc mE) (Once.CCC.Machine.Flat.FlatMachine.leave-frame {FS} (Mem.alloc mE)) ; run = proj₁ WRp
      ; off = λ _ _ → refl ; got = Loop.Meaning.m-nil Mn j nv _ gd ; al = refl ; hlt = hm ; log = refl ; tr = proj₂ WRp }
      where
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σE σb σR : VState
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σb = vstate (fr F) (VFun.blocks F) (brt x afterL [] 0 []) eP mE stF
        σR = vstate (fr F) (VFun.blocks F) (ret (x ∷ [])) eP mE stF
        Bb : stepS P σb ≡ σR
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF x afterL [] 0 [] eP mE ex (tag-tree θ (mmu j (minl mone))) hm) (jump-eq σb afterL [] ba refl)
        B : stepS P σE ≡ σR
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt x afterL [] 0 []} eF) Bb
        WRp = WR.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm 1 eP mE (step+ 0 σE σR B refl) ex hm refl refl
               (subst (λ cd → Tr 1 (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (tr-step (λ _ → tt) (subst (Tr 0) (sym Bb) (λ _ ()))))
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws θ (mmu i (minr pv) , nv) eg ex tv U0 hm θ′ ansOf Good Mn gd bp bh be wb kidP kidQ csK = fin NN RUN TRb
      where
        v : MV T
        v = mmu i (minr pv)
        xw : W
        xw = treeW θ v
        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        S = SC stF
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        a₀ = Mem.alloc mE
        M₀ = AllocState.freed a₀
        module RA = LRm.Run.At S θ hp₀ al₀ θ′ ansOf Good Mn endL (ret (acc ∷ [])) bp bh be wb kidP kidQ a₀ M₀ (λ _ q → q) (λ _ → refl) csK using (run-tree; module Out)
        e₁ e₂ : Env
        e₁ = set eP acc xw
        e₂ = set e₁ t (SV-Tag nullTag)
        m₂ m₃ : Mem
        m₂ = tagM mE nullTag
        m₃ = pushM (SV-Tag nullTag) m₂
        S₀ : Stk a₀ M₀ [] mE
        S₀ = record { al = refl ; sf = tt ; hlt = hm }
        S₂ : Stk a₀ M₀ [] m₂
        S₂ = record { al = Stk.al S₀ ; sf = tt ; hlt = hm }
        S₃ : Stk a₀ M₀ (SV-Tag nullTag ∷ []) m₃
        S₃ = stk-push (SV-Tag nullTag) S₂
        ex₂ : e₂ x ≡ just xw
        ex₂ = trans (set-miss e₁ t _ x (λ q → t≢x (sym q))) (trans (set-miss eP acc xw x (λ q → acc≢x (sym q))) ex)
        O = RA.run-tree (sz v) (v , nv) Data.Nat.Properties.≤-refl tv gd e₂ m₃ (SV-Tag nullTag ∷ []) U0 ex₂ (λ _ _ → refl) S₃
        PR = pop-runL (fr F) (VFun.blocks F) stF x endL (ret (acc ∷ [])) nodeC be bh (RA.Out.e′ O) (RA.Out.m′ O)
               {a₀} {M₀} {SV-Tag nullTag} {[]} {true} (RA.Out.stk O) refl
        e₉ : Env
        e₉ = set (RA.Out.e′ O) x (SV-Tag nullTag)
        m₉ : Mem
        m₉ = popM (RA.Out.m′ O)
        S₉ : Stk a₀ M₀ [] m₉
        S₉ = proj₁ (proj₂ PR)
        SM₉ : Same (RA.Out.m′ O) m₉
        SM₉ = proj₁ (proj₂ (proj₂ PR))
        AL9 : Mem.alloc m₉ ≡ Mem.alloc mE
        AL9 = Stk.al S₉
        EA : e₉ acc ≡ just xw
        EA = trans (set-miss (RA.Out.e′ O) x _ acc acc≢x)
               (trans (RA.Out.keepE O acc acc<flds (λ q → t≢acc (sym q)) acc≢x)
                 (trans (set-miss e₁ t _ acc (λ q → t≢acc (sym q))) (set-hit eP acc xw)))
        σE σb σ0 σ1 σ2 σ3 σ4 σ5 σ6 σ7 : VState
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σb = vstate (fr F) (VFun.blocks F) (brt x afterL [] 0 []) eP mE stF
        σ0 = vstate (fr F) (VFun.blocks F) (vmov acc x ⨾ vtag t nullTag ⨾ vpush t ⨾ jmp 1 []) eP mE stF
        σ1 = vstate (fr F) (VFun.blocks F) (vtag t nullTag ⨾ vpush t ⨾ jmp 1 []) e₁ mE stF
        σ2 = vstate (fr F) (VFun.blocks F) (vpush t ⨾ jmp 1 []) e₂ m₂ stF
        σ3 = vstate (fr F) (VFun.blocks F) (jmp 1 []) e₂ m₃ stF
        σ4 = vstate (fr F) (VFun.blocks F) nodeC e₂ m₃ stF
        σ5 = vstate (fr F) (VFun.blocks F) (vpop x ⨾ brt x endL [] 1 []) (RA.Out.e′ O) (RA.Out.m′ O) stF
        σ6 = vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e₉ m₉ stF
        σ7 = σ6
        Bb : stepS P σb ≡ σ0
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF x afterL [] 0 [] eP mE ex (tag-tree θ v) hm) (jump-eq σb 0 [] b0 refl)
        B : stepS P σE ≡ σ0
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt x afterL [] 0 []} eF) Bb
        L1 : stepS P σ0 ≡ σ1
        L1 = mov-step (fr F) (VFun.blocks F) (vtag t nullTag ⨾ vpush t ⨾ jmp 1 []) stF acc x eP mE ex hm
        L2 : stepS P σ1 ≡ σ2
        L2 = tag-step (fr F) (VFun.blocks F) (vpush t ⨾ jmp 1 []) stF t nullTag e₁ mE hm
        L3 : stepS P σ2 ≡ σ3
        L3 = push-step (fr F) (VFun.blocks F) (jmp 1 []) stF t e₂ m₂ (set-hit e₁ t _) hm
        L4 : stepS P σ3 ≡ σ4
        L4 = jmp-step (fr F) (VFun.blocks F) stF 1 [] e₂ m₃ bh refl (Stk.hlt S₃)
        R5 : stepsS P 5 σE ≡ σ4
        R5 = step+ 4 σE σ0 B (step+ 3 σ0 σ1 L1 (step+ 2 σ1 σ2 L2 (step+ 1 σ2 σ3 L3 (step+ 0 σ3 σ4 L4 refl))))
        T5 : Tr 5 σE
        T5 = subst (λ cd → Tr 5 (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF)
               (tr-step (λ _ → tt) (subst (Tr 4) (sym Bb)
                 (tr-step (λ _ → tt) (subst (Tr 3) (sym L1)
                   (tr-step (λ _ → tt) (subst (Tr 2) (sym L2)
                     (tr-step (λ _ → tt) (subst (Tr 1) (sym L3)
                       (tr-step (λ _ → tt) (subst (Tr 0) (sym L4) tr-0))))))))))
        NN : ℕ
        NN = 5 + (RA.Out.N O + 2)
        RUN : stepsS P NN σE ≡ σ6
        RUN = steps-∘ 5 (RA.Out.N O + 2) σE σ4 σ6 R5 (steps-∘ (RA.Out.N O) 2 σ4 σ5 σ6 (RA.Out.run O) (proj₁ PR))
        TRb : Tr NN σE
        TRb = tr-+ {5} {RA.Out.N O + 2} {σE} T5 (subst (Tr (RA.Out.N O + 2)) (sym R5)
                (tr-+ {RA.Out.N O} {2} {σ4} (RA.Out.tr O) (subst (Tr 2) (sym (RA.Out.run O)) (proj₂ (proj₂ (proj₂ PR))))))
        -- the end at a variable count (so no step is computed in conversion)
        fin : ∀ N₁ → stepsS P N₁ σE ≡ σ6 → Tr N₁ σE
            → Res frm₀ bl₀ cK st₀ e₀ m₀ g as r₀ xw (map θ (cs v)) (λ h → VV (θ′ , h , al₀) (ansOf (v , nv)) (xw ∷ []))
        fin N₁ RN TR =
          finish frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm N₁ e₉ m₉ RN EA (Stk.hlt S₉) AL9
            (λ hl nm → trans (Same.s-heap SM₉ hl) (RA.Out.off O hl nm))
            (vv-frame {θ′} (record { h-miss = λ hl _ → Same.s-heap SM₉ hl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl })
                    (λ _ _ _ → Data.List.Relation.Unary.All.[]) (RA.Out.got O))
            (trans (Same.s-log SM₉) (RA.Out.log O)) TR
