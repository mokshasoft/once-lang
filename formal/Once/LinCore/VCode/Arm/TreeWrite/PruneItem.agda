-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneItem — plan 0.159, the other tree walks, prune B P3c: ★★ THE PENDING HOLES'
-- RUN, from the pop (`PruneOut.PO.Run.At.RL`). None: the pop at once (`list-nil`). One: its hole popped and the subtree
-- it holds taken (`HoleTake.HT.Take.take-run`), the subtree's run (`IH1`, `RT`), the rest's (`IH2`, `RL`), each a
-- module's parameter as in `PruneKept`. The first answer kept through the rest's run (its cells apart from the rest's:
-- `FrameAt.FA.vv-at`), its hole untouched by the rest (the holes distinct, none in a waiting tree's cells).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.PruneItem (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; uniq-l; sep; uniqR)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM; mp; inL; inR)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.HoleTake
import Once.LinCore.VCode.Arm.TreeWrite.PruneSetup
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Arm.TreeWrite.PruneOut
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FrameAt
import Once.LinCore.VCode.Trace.Residue

private
  module MP = Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)

module PI {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; Same; module Same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-+)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Once.LinCore.VCode.Sim.FrameAt.FA fmt ans bw {FS} U wordOf using (FrmAt; vv-at)
  open Lowering U ncty using (module TreeNames; module TreeWrite)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneSetup.PS fmt ans bw {FS} U ncty wordOf ldConst fr P using (PSetup)

  module Run (C : Code) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (S : PSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open Code C
    open PSetup S
    open Loop C frm bl st θ hp₀ al₀ using (hpOf; Agr; Nd)
    open SM fG using (sz; szs)
    open SlotsOf {G} using (T)
    open TCs fG using (cs; csL; css)
    open TreeNames x using (t; l; r; flds)
    open TreeWrite x wC p qs fs using (h)
    open SM.LayerSem LS using (kidsN)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; Pend; stkH)
    module OR = Once.LinCore.VCode.Arm.TreeWrite.PruneOut.PO.Run fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀ using (popC; testC; module At)
    open OR using (popC; testC)
    module TKm = Once.LinCore.VCode.Arm.TreeWrite.HoleTake.HT.Take fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x h endL takeL testC using (TOut; take-run; module TOut)
    open TKm using (take-run; TOut; module TOut)

    tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
    tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

    module At (θ′ : Id → ℕ) {B : LTy} (ansOf : MV T × ℕ → MV B) (ansW : MV T × ℕ → W) (Good : MV T × ℕ → Set)
              (Mn : Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning fmt ans bw {FS} U ncty wordOf ldConst fr P
                      C frm bl st θ hp₀ al₀ tst inr θ′ ansOf ansW Good)
              (a₀ : AllocState {FS}) (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
              (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) where
      open Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning Mn using (m-cells)
      module OA = OR.At θ′ ansOf ansW Good Mn a₀ size csK using (AnsV; HoleI; Out; RL; RT; module HoleI; module Out)
      open OA using (AnsV; HoleI; module HoleI; Out; module Out; RT; RL)

      -- ★ no pending hole: the pop at once
      list-nil : ∀ f → RL f []
      list-nil f rs le tvs gds nds e₀ m M UQ UH HIs hos ag mf St = record
        { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; keepE = λ _ _ _ _ _ _ _ → refl ; M′ = M ; mM = λ _ _ → refl
        ; off = λ _ _ _ → refl ; got = [] ; stk = St ; log = refl ; tr = tr-0 }

      -- ★ a pending hole, its subtree a node
      record LIn : Set where
        field
          f   : ℕ
          j   : Id
          pv  : MV (LF∙ G T)
          nv  : ℕ
          hl  : HeapLocation
          L   : List Pend
          rs  : List W
          le  : sz (mmu j (minr pv)) + szs (map proj₁ L) ≤ f
          tv  : TV θ hp₀ al₀ (mmu j (minr pv) , nv)
          tvs : All (λ pd → TV θ hp₀ al₀ (proj₁ pd)) L
          gd  : Good (mmu j (minr pv) , nv)
          gds : All (λ pd → Good (proj₁ pd)) L
          nds : All (λ pd → Nd (proj₁ pd)) L
          e₀  : Env
          m   : Mem
          M   : ℕ → Bool
          UQ  : Unique (map θ (cs (mmu j (minr pv)) ++ css (map proj₁ L)))
          hn  : All (λ l′ → ¬ hl ≡ l′) (map proj₂ L)
          UH  : Unique (map proj₂ L)
          HI  : HoleI M m ((mmu j (minr pv) , nv) , hl)
          HIs : All (HoleI M m) L
          ho  : All (λ b → ¬ ref-of {FS} hl ≡ b) (map θ (cs (mmu j (minr pv)) ++ css (map proj₁ L)))
          hos : All (λ pd → All (λ b → ¬ ref-of {FS} (proj₂ pd) ≡ b) (map θ (cs (mmu j (minr pv)) ++ css (map proj₁ L)))) L
          ag  : Agr (cs (mmu j (minr pv)) ++ css (map proj₁ L)) m
          mf  : All (λ b → M b ≡ false) (map θ (cs (mmu j (minr pv)) ++ css (map proj₁ L)))
          St  : Stk a₀ M (stkH (((mmu j (minr pv) , nv) , hl) ∷ L) ++ rs) m
          rt  : RT f
          rl  : RL f L

      module LB (I : LIn) where
        open LIn I
        vn : MV T × ℕ
        vn = mmu j (minr pv) , nv
        v : MV T
        v = proj₁ vn
        A Bq : List Id
        A = cs v
        Bq = css (map proj₁ L)
        UAB : Unique (map θ A ++ map θ Bq)
        UAB = mp θ A Bq UQ
        hi = HoleI.hi HI
        hk = HoleI.hk HI
        he : hl ≡ cellLoc hi hk
        he = HoleI.he HI
        ap : W
        ap = addrPtr hi hk
        St′ : Stk a₀ M (ap ∷ stkH L ++ rs) m
        St′ = subst (λ l′ → Stk a₀ M (stkH ((vn , l′) ∷ []) ++ stkH L ++ rs) m) he St
        opaque
          TO : TOut e₀ m a₀ M (stkH L ++ rs) hi hk (treeW θ v)
          TO = take-run btk b1 e₀ m hi hk St′ (subst (λ l′ → hpOf m l′ ≡ just (treeW θ v)) he (HoleI.hc HI))
        e₁ : Env
        e₁ = set (set e₀ h ap) x (treeW θ v)
        m₁ : Mem
        m₁ = TOut.m′ TO
        heap₁ : ∀ hl′ → hpOf m₁ hl′ ≡ hpOf m hl′
        heap₁ = Same.s-heap (TOut.same TO)
        hoA : ∀ {b} → b ∈ map θ A → ¬ ref-of {FS} hl ≡ b
        hoA bm = Data.List.Relation.Unary.All.lookup ho (inL θ A Bq bm)
        hoB : ∀ {b} → b ∈ map θ Bq → ¬ ref-of {FS} hl ≡ b
        hoB bm = Data.List.Relation.Unary.All.lookup ho (inR θ A Bq bm)
        -- (a waiting hole of the rest is in no waiting tree's cells)
        hosA : ∀ {pd} → pd ∈ L → ∀ {b} → b ∈ map θ A → ¬ ref-of {FS} (proj₂ pd) ≡ b
        hosA pm bm = Data.List.Relation.Unary.All.lookup (Data.List.Relation.Unary.All.lookup hos pm) (inL θ A Bq bm)
        hosB : ∀ {pd} → pd ∈ L → ∀ {b} → b ∈ map θ Bq → ¬ ref-of {FS} (proj₂ pd) ≡ b
        hosB pm bm = Data.List.Relation.Unary.All.lookup (Data.List.Relation.Unary.All.lookup hos pm) (inR θ A Bq bm)
        inH : ∀ {hl′} → hl′ ∈ map proj₂ L → Σ Pend λ pd → (pd ∈ L) × (proj₂ pd ≡ hl′)
        inH lm = let (pd , pm , e) = MP.∈-map⁻ proj₂ lm in pd , pm , sym e
        HI₁ : HoleI M m₁ (vn , hl)
        HI₁ = record { hi = hi ; hk = hk ; he = he ; fz = HoleI.fz HI ; lt = HoleI.lt HI ; hc = trans (heap₁ hl) (HoleI.hc HI) }
        R4 : stepsS P (TOut.N TO) (vstate frm bl popC e₀ m st) ≡ vstate frm bl testC e₁ m₁ st
        R4 = TOut.run TO
        T4 : Tr (TOut.N TO) (vstate frm bl popC e₀ m st)
        T4 = TOut.tr TO
        x≢h : ¬ x ≡ h
        x≢h = Data.Nat.Properties.m≢1+n+m x {4}
        -- ★ the subtree's run
        IH1T : Set
        IH1T = Out testC e₁ m₁ M (stkH L ++ rs) (hl ∷ []) A (λ hp M′ → (hp hl ≡ just (ansW vn)) × AnsV hp M′ vn)

        module M1 (IH1 : IH1T) where
          m₃ : Mem
          m₃ = Out.m′ IH1
          M₁ : ℕ → Bool
          M₁ = Out.M′ IH1
          offL : ∀ {pd} → pd ∈ L → hpOf m₃ (proj₂ pd) ≡ hpOf m (proj₂ pd)
          offL {pd} pm = trans (Out.off IH1 (proj₂ pd) (λ { (here e) → Data.List.Relation.Unary.All.lookup hn (MP.∈-map⁺ proj₂ pm) (sym e) ; (there ()) })
                                 (λ bm → hosA pm bm refl))
                              (heap₁ (proj₂ pd))
          HIL : All (HoleI M₁ m₃) L
          HIL = Data.List.Relation.Unary.All.tabulate (λ {pd} pm → let H′ = Data.List.Relation.Unary.All.lookup HIs pm in record
            { hi = HoleI.hi H′ ; hk = HoleI.hk H′ ; he = HoleI.he H′
            ; fz = trans (Out.mM IH1 _ (λ bm → hosA pm bm (cong (ref-of {FS}) (HoleI.he H′)))) (HoleI.fz H′)
            ; lt = HoleI.lt H′ ; hc = trans (offL pm) (HoleI.hc H′) })
          hosL : All (λ pd → All (λ b → ¬ ref-of {FS} (proj₂ pd) ≡ b) (map θ Bq)) L
          hosL = Data.List.Relation.Unary.All.tabulate (λ pm → Data.List.Relation.Unary.All.tabulate (λ bm → hosB pm bm))
          ag₃ : Agr Bq m₃
          ag₃ hl′ hm = trans (Out.off IH1 hl′ (λ { (here e) → hoB hm (cong (ref-of {FS}) (sym e)) ; (there ()) }) (λ ha → sep (map θ A) UAB ha hm refl))
                             (trans (heap₁ hl′) (ag hl′ (inR θ A Bq hm)))
          mfL : All (λ b → M₁ b ≡ false) (map θ Bq)
          mfL = Data.List.Relation.Unary.All.tabulate (λ {b} bm → trans (Out.mM IH1 b (λ ba → sep (map θ A) UAB ba bm refl))
                                                                         (Data.List.Relation.Unary.All.lookup mf (inR θ A Bq bm)))
          IH2T : Set
          IH2T = Out popC (Out.e′ IH1) m₃ M₁ rs (map proj₂ L) Bq
                     (λ hp M′ → All (λ pd → (hp (proj₂ pd) ≡ just (ansW (proj₁ pd))) × AnsV hp M′ (proj₁ pd)) L)

          module M2 (IH2 : IH2T) where
            m₄ : Mem
            m₄ = Out.m′ IH2
            M₂ : ℕ → Bool
            M₂ = Out.M′ IH2
            h₄ : Heap
            h₄ = hpOf m₄
            -- the first hole untouched by the rest
            HOLE : h₄ hl ≡ just (ansW vn)
            HOLE = trans (Out.off IH2 hl (λ lm → Data.List.Relation.Unary.All.lookup hn lm refl) (λ bm → hoB bm refl)) (proj₁ (Out.got IH1))
            -- the first answer, its blocks apart from the rest's
            fra : ∀ i′ → θ′ i′ ∈ map θ A → FrmAt (hpOf m₃) h₄ (record al₀ { freed = M₁ }) (record al₀ { freed = M₂ }) (θ′ i′)
            fra i′ bm = record
              { h-at = λ hl′ e → Out.off IH2 hl′
                                   (λ lm → let (pd , pm , e′) = inH lm in hosA pm bm (trans (cong (ref-of {FS}) e′) e))
                                   (λ bl′ → sep (map θ A) UAB (subst (_∈ map θ A) (sym e) bm) bl′ refl)
              ; s-at = refl
              ; f-at = trans (Out.mM IH2 (θ′ i′) (λ bl′ → sep (map θ A) UAB bm bl′ refl))
              ; n-at = λ z → z }
            ANS : AnsV h₄ M₂ vn
            ANS = vv-at (λ i′ c1 t1 → fra i′ (m-cells vn gd i′ c1 t1)) (proj₂ (Out.got IH1))
            σ₀ σ₁ σ₂ σ₃ : VState
            σ₀ = vstate frm bl popC e₀ m st
            σ₁ = vstate frm bl testC e₁ m₁ st
            σ₂ = vstate frm bl popC (Out.e′ IH1) m₃ st
            σ₃ = vstate frm bl popC (Out.e′ IH2) m₄ st
            -- (the pop and take's count a variable here, as `CopyItem`'s)
            mk : ∀ n → stepsS P n σ₀ ≡ σ₁ → Tr n σ₀
               → Out popC e₀ m M rs (hl ∷ map proj₂ L) (A ++ Bq)
                     (λ hp M′ → All (λ pd → (hp (proj₂ pd) ≡ just (ansW (proj₁ pd))) × AnsV hp M′ (proj₁ pd)) ((vn , hl) ∷ L))
            mk n R Tn = record
              { N = n + (Out.N IH1 + Out.N IH2) ; e′ = Out.e′ IH2 ; m′ = m₄
              ; run = steps-∘ n (Out.N IH1 + Out.N IH2) σ₀ σ₁ σ₃ R (steps-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ σ₃ (Out.run IH1) (Out.run IH2))
              ; keepE = λ y lt nt nx nh nl nr → trans (Out.keepE IH2 y lt nt nx nh nl nr)
                          (trans (Out.keepE IH1 y lt nt nx nh nl nr) (trans (set-miss (set e₀ h ap) x (treeW θ v) y (λ q → nx q)) (set-miss e₀ h ap y (λ q → nh q))))
              ; M′ = M₂
              ; mM = λ y ny → trans (Out.mM IH2 y (λ bm → ny (inR θ A Bq bm))) (Out.mM IH1 y (λ bm → ny (inL θ A Bq bm)))
              ; off = λ hl′ nh nr → trans (Out.off IH2 hl′ (λ lm → nh (there lm)) (λ bm → nr (inR θ A Bq bm)))
                                      (trans (Out.off IH1 hl′ (λ { (here e) → nh (here e) ; (there ()) }) (λ bm → nr (inL θ A Bq bm))) (heap₁ hl′))
              ; got = (HOLE , ANS) ∷ Out.got IH2
              ; stk = Out.stk IH2
              ; log = trans (Out.log IH2) (trans (Out.log IH1) (Same.s-log (TOut.same TO)))
              ; tr = tr-∘ n (Out.N IH1 + Out.N IH2) σ₀ σ₁ R Tn (tr-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ (Out.run IH1) (Out.tr IH1) (Out.tr IH2)) }
            res : Out popC e₀ m M rs (hl ∷ map proj₂ L) (A ++ Bq)
                      (λ hp M′ → All (λ pd → (hp (proj₂ pd) ≡ just (ansW (proj₁ pd))) × AnsV hp M′ (proj₁ pd)) ((vn , hl) ∷ L))
            res = mk (TOut.N TO) R4 T4

          res : Out popC e₀ m M rs (hl ∷ map proj₂ L) (A ++ Bq)
                    (λ hp M′ → All (λ pd → (hp (proj₂ pd) ≡ just (ansW (proj₁ pd))) × AnsV hp M′ (proj₁ pd)) ((vn , hl) ∷ L))
          res = M2.res (rl rs (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs (map proj₁ L)) (sz v)) le) tvs gds nds
                          (Out.e′ IH1) m₃ M₁ (uniqR (map θ A) UAB) UH HIL hosL ag₃ mfL (Out.stk IH1))

        res : Out popC e₀ m M rs (hl ∷ map proj₂ L) (A ++ Bq)
                  (λ hp M′ → All (λ pd → (hp (proj₂ pd) ≡ just (ansW (proj₁ pd))) × AnsV hp M′ (proj₁ pd)) ((vn , hl) ∷ L))
        res = M1.res (rt vn (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz v) (szs (map proj₁ L))) le) tv gd e₁ m₁ M (stkH L ++ rs)
                        (vn , hl) refl (uniq-l (map θ A) (map θ Bq) UAB) (Data.List.Relation.Unary.All.tabulate hoA)
                        (set-hit (set e₀ h ap) x (treeW θ v)) HI₁ (trans (set-miss (set e₀ h ap) x (treeW θ v) h (λ q → x≢h (sym q))) (set-hit e₀ h ap))
                        (λ hl′ hm → trans (heap₁ hl′) (ag hl′ (inL θ A Bq hm)))
                        (Data.List.Relation.Unary.All.tabulate (λ bm → Data.List.Relation.Unary.All.lookup mf (inL θ A Bq bm))) (TOut.stk TO))
