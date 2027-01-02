-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneLoop — plan 0.159, the other tree walks, prune B P3c: ★★ THE PRUNE'S LOOP, by
-- fuel, as the owned map's (`LoopMap.LR`). A tree's run from its hole (`run-tree`): a nil, the pop at once, its hole
-- already the answer's word (`PruneMean.w-nil`); a node, its test's side decides (`Node.case`): kept, its block and the
-- runs below it (`PruneKept.PK.Run.At.Body.res`), cut, its blocks freed and null into its hole
-- (`PruneCutCase.PC.Run.At.Cut.res`). The pending holes' runs from the pop (`run-list`): none (`PruneItem.list-nil`), or
-- one popped, its subtree's run and the rest's (`PruneItem.PI.Run.At.LB.res`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≤_; s≤s)
import Data.Nat
import Data.Empty
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.AllPairs
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.PruneLoop (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.PruneSetup
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Arm.TreeWrite.PruneOut
import Once.LinCore.VCode.Arm.TreeWrite.PruneKept
import Once.LinCore.VCode.Arm.TreeWrite.PruneCutCase
import Once.LinCore.VCode.Arm.TreeWrite.PruneItem
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Trace.Residue

module PL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; place; LiveB; vcons; vmuC)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-0)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Lowering U ncty using (module TreeNames; module TreeWrite)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneSetup.PS fmt ans bw {FS} U ncty wordOf ldConst fr P using (PSetup)

  module Run (C : Code) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (S : PSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open Code C
    open PSetup S
    open Loop C frm bl st θ hp₀ al₀ using (hpOf; Agr)
    open SM fG using (szL)
    open SlotsOf {G} using (T)
    open SM.LayerSem LS using (kidsN; kids-len)
    open TCs fG using (cs; csL; css)
    open TreeNames x using (t)
    open TreeWrite x wC p qs fs using (h)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    module OR = Once.LinCore.VCode.Arm.TreeWrite.PruneOut.PO.Run fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀ using (testC; module At)
    open OR using (testC)

    module At (θ′ : Id → ℕ) {B : LTy} (ansOf : MV T × ℕ → MV B) (ansW : MV T × ℕ → W) (Good : MV T × ℕ → Set)
              (Mn : Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning fmt ans bw {FS} U ncty wordOf ldConst fr P
                      C frm bl st θ hp₀ al₀ tst inr θ′ ansOf ansW Good)
              (a₀ : AllocState {FS}) (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
              (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv))
              (nxt : AllocState.next-heap-ref a₀ ≡ AllocState.next-heap-ref al₀) where
      open Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning Mn using (m-sd; w-nil; m-nil)
      module OA = OR.At θ′ ansOf ansW Good Mn a₀ size csK using (AnsV; HoleI; Out; RL; RT; module HoleI)
      open OA using (AnsV; HoleI; module HoleI; Out; RT; RL)

      -- ★ a node at its hole, with the runs below it (its test's side not yet read)
      record NodeIn : Set where
        field
          f   : ℕ
          i   : Id
          pv  : MV (LF∙ G T)
          nv  : ℕ
          wp  : List W
          vvp : VV (θ , hp₀ , al₀) pv wp
          at  : At hp₀ (place θ i) 0 (ordW wp)
          lb  : LiveB al₀ (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)))
          le  : szL fG pv ≤ f
          gd  : Good (mmu i (minr pv) , nv)
          e₀  : Env
          m   : Mem
          M   : ℕ → Bool
          rs  : List W
          hl₀ : HeapLocation
          U0  : Unique (map θ (cs (mmu i (minr pv))))
          hoff : All (λ b → ¬ ref-of {FS} hl₀ ≡ b) (map θ (cs (mmu i (minr pv))))
          ex  : e₀ x ≡ just (cellPtr (place θ i))
          Hh  : HoleI M m ((mmu i (minr pv) , nv) , hl₀)
          eh  : e₀ h ≡ just (addrPtr (HoleI.hi Hh) (HoleI.hk Hh))
          ag  : Agr (cs (mmu i (minr pv))) m
          mf  : All (λ b → M b ≡ false) (map θ (cs (mmu i (minr pv))))
          St  : Stk a₀ M rs m
          rt  : RT f
          rl  : ∀ L → RL f L

      module Node (I : NodeIn) where
        open NodeIn I

        Q : Set
        Q = Out testC e₀ m M rs (hl₀ ∷ []) (cs (mmu i (minr pv)))
              (λ hp M′ → (hp hl₀ ≡ just (ansW (mmu i (minr pv) , nv))) × AnsV hp M′ (mmu i (minr pv) , nv))

        zero-suc : ∀ {k} → 0 ≡ suc k → Data.Empty.⊥
        zero-suc ()

        -- the test's side: cut, its blocks freed; kept, its block, then its children (one at least: `kE`)
        case : Dec (m-sd i pv nv gd ≡ inr) → ∀ ks′ → kidsN pv nv ≡ ks′ → Q
        case (no sdc) _ _ =
          Once.LinCore.VCode.Arm.TreeWrite.PruneCutCase.PC.Run.At.Cut.res fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀
            θ′ ansOf ansW Good Mn a₀ size csK nxt
            (record { i = i ; pv = pv ; nv = nv ; wp = wp ; vvp = vvp ; at = at ; lb = lb ; gd = gd ; sdc = sdc ; e₀ = e₀ ; m = m ; M = M
                    ; rs = rs ; hl₀ = hl₀ ; U0 = U0 ; hoff = hoff ; ex = ex ; Hh = Hh ; eh = eh ; ag = ag ; mf = mf ; St = St })
        case (yes sdk) [] kN =
          Data.Empty.⊥-elim (zero-suc (trans (sym (cong length kN)) (trans (sym (kids-len pv nv)) (sym (cong length kE)))))
        case (yes sdk) (kp ∷ kq) kN =
          Once.LinCore.VCode.Arm.TreeWrite.PruneKept.PK.Run.At.Body.res fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀
            θ′ ansOf ansW Good Mn a₀ size csK
            (record { f = f ; i = i ; pv = pv ; nv = nv ; wp = wp ; vvp = vvp ; at = at ; lb = lb ; le = le ; gd = gd ; sdk = sdk
                    ; kp = kp ; kq = kq ; kN = kN ; e₀ = e₀ ; m = m ; M = M ; rs = rs ; hl₀ = hl₀ ; U0 = U0 ; hoff = hoff ; ex = ex
                    ; Hh = Hh ; eh = eh ; ag = ag ; mf = mf ; St = St ; rt = rt ; rl = rl })

        res : Q
        res = case (Data.Bool.Properties._≟_ (m-sd i pv nv gd) inr) (kidsN pv nv) refl

      -- ★★ THE LOOP: by fuel, the cases' bodies (the recursion only here)
      run-tree : ∀ f → RT f
      run-list : ∀ f L → RL f L

      run-tree f (mmu j (minl mone) , nv) le tv gd e₀ m M rs (.(mmu j (minl mone) , nv) , hl) refl U0 hoff ex H eh ag mf St = record
        { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; keepE = λ _ _ _ _ _ _ _ → refl ; M′ = M ; mM = λ _ _ → refl
        ; off = λ _ _ _ → refl ; got = trans (HoleI.hc H) (cong just (sym (w-nil j nv))) , m-nil j nv (hpOf m) (record al₀ { freed = M }) gd
        ; stk = St ; log = refl ; tr = tr-0 }
      run-tree zero    (mmu i (minr pv) , nv) () tv
      run-tree (suc f) (mmu i (minr pv) , nv) (s≤s le) (vcons vvp at lb) gd e₀ m M rs (.(mmu i (minr pv) , nv) , hl) refl U0 hoff ex H eh ag mf St =
        Node.res (record { f = f ; i = i ; pv = pv ; nv = nv ; wp = _ ; vvp = vvp ; at = at ; lb = lb ; le = le ; gd = gd ; e₀ = e₀ ; m = m
                         ; M = M ; rs = rs ; hl₀ = hl ; U0 = U0 ; hoff = hoff ; ex = ex ; Hh = H ; eh = eh ; ag = ag ; mf = mf ; St = St
                         ; rt = run-tree f ; rl = run-list f })
      run-tree (suc f) (mmu i (minr pv) , nv) le (vmuC () _ _ _)

      run-list f [] = Once.LinCore.VCode.Arm.TreeWrite.PruneItem.PI.Run.At.list-nil fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀
                        θ′ ansOf ansW Good Mn a₀ size csK f
      run-list f (((mmu j (minl mone) , nv) , hl) ∷ L) rs le tvs gds (() ∷ nds)
      run-list f (((mmu j (minr pv) , nv) , hl) ∷ L) rs le (tv ∷ tvs) (gd ∷ gds) (nd ∷ nds) e₀ m M UQ (hn Data.List.Relation.Unary.AllPairs.∷ UH)
               (HI ∷ HIs) (ho ∷ hos) ag mf St =
        Once.LinCore.VCode.Arm.TreeWrite.PruneItem.PI.Run.At.LB.res fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀
          θ′ ansOf ansW Good Mn a₀ size csK
          (record { f = f ; j = j ; pv = pv ; nv = nv ; hl = hl ; L = L ; rs = rs ; le = le ; tv = tv ; tvs = tvs ; gd = gd ; gds = gds ; nds = nds
                  ; e₀ = e₀ ; m = m ; M = M ; UQ = UQ ; hn = hn ; UH = UH ; HI = HI ; HIs = HIs ; ho = ho ; hos = hos ; ag = ag ; mf = mf ; St = St
                  ; rt = run-tree f ; rl = run-list f L })
