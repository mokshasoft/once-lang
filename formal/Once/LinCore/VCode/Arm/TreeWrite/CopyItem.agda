-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyItem — plan 0.159, the other tree walks, map B37: ★ THE LENT COPY'S PENDING
-- TREE, from the pop: its hole popped, the tree it holds taken (`HoleTake.HT.Take.take-run`), its run (a tree's,
-- `RT`), the rest's (`RL`) (`CI.Run.Lp′.LB.res`, its inputs one record `LIn`). Each run writes its holes and its fresh
-- blocks only, so the holes still to fill keep their trees (`mv`) and the answer made keeps its own (`ans-frame`).
-- With the composition lemmas the loop (`CopyLoop`) shares.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
import Data.Unit.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.Unique.Propositional
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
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
import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.TreeWrite.CopyItem (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng; rng-in)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOut fmt ans bw using (module CO)
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Trace.Residue

-- (a run of blocks inside a longer one)
rng-l : ∀ N k₁ k₂ {b} → b ∈ rng N k₁ → b ∈ rng N (k₁ + k₂)
rng-l N (suc k₁) k₂ (here e)  = here e
rng-l N (suc k₁) k₂ (there m) = there (rng-l (suc N) k₁ k₂ m)

rng-r : ∀ N k₁ k₂ {b} → b ∈ rng (N + k₁) k₂ → b ∈ rng N (k₁ + k₂)
rng-r N zero     k₂ {b} m = subst (λ z → b ∈ rng z k₂) (Data.Nat.Properties.+-identityʳ N) m
rng-r N (suc k₁) k₂ {b} m = there (rng-r (suc N) k₁ k₂ (subst (λ z → b ∈ rng z k₂) (Data.Nat.Properties.+-suc N k₁) m))

module CI {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; place; LiveB; vcons; vmuC)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (wh-hit; wh-miss)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bumpN; bumpN-+; next-bumpN; size-old)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; module Loop)
  open Lowering U ncty using (module TreeNames)

  module Run {C : CCode} {frm : ℕ} {bl : List (VBlock ℕ)} {st : List Susp} (S : CSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open CCode C
    open CSetup S
    open Loop S θ hp₀ al₀
    open CO.Run {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀
    open BK using (headC; popT; Hole; module Hole; head-run; module HOut; fill-run; module FOut)
    open TK using (take-run; TOut; module TOut)
    open SM fG using (sz; szL; szs)
    open SlotsOf {G} using (T)
    open TCs fG using (csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (steps-∘)
    open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (Nd)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; hpOf; Pend; stkH)
    open TreeNames x using (acc; d)

    tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
    tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

    -- (the runs composed in this module's copy of the machine: met at a literal count, two copies run it)
    st-∘ : ∀ a b (σ τ υ : VState) → stepsS P a σ ≡ τ → stepsS P b τ ≡ υ → stepsS P (a + b) σ ≡ υ
    st-∘ a b σ τ υ p q = steps-∘ a b σ τ υ p q

    x≢acc : ¬ x ≡ acc
    x≢acc = Data.Nat.Properties.m≢1+n+m x {3}

    not1 : ∀ {l l′ : HeapLocation} → ¬ l ≡ l′ → ¬ l ∈ (l′ ∷ [])
    not1 ne (here e) = ne e

    below : ∀ {b M′ k} → b < M′ → ¬ b ∈ rng M′ k
    below {b} {M′} {k} lt m = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans lt (proj₁ (rng-in M′ k m)))

    above : ∀ {b M′ k} → M′ + k ≤ b → ¬ b ∈ rng M′ k
    above {b} {M′} {k} le m = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans (proj₂ (rng-in M′ k m)) le)

    ao-φ : ∀ {φ N i pv nv} → AOT φ N (mmu i (minr pv) , nv) → φ i ≡ N
    ao-φ (ao-node e _ _ _) = e

    module Lp′ {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (alF : AllocState {FS})
              (Mn : CMeaning φ ansOf Good alF) (csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv))
              (M : ℕ → Bool) (N₀ NF : ℕ) where
      open CMeaning Mn
      open Range csK φ
      open At φ ansOf Good alF Mn csK M N₀ NF

      -- a cell met before (at or above `N₀`) is not the walked tree's
      not-old : ∀ {hl : HeapLocation} i k → ref-of {FS} hl < N₀ → N₀ ≤ serial i → ¬ hl ≡ cellLoc i k
      not-old i k lt lo e = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans (subst (λ z → ref-of {FS} z < N₀) e lt) lo)

      -- ★ no pending tree
      list-nil : RL 0 []
      list-nil a rs le tvs gds nds AO n0 nf UQ e₀ m HIs ag St = record
        { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; off = λ _ _ _ → refl ; got = [] , [] ; stk = St ; log = refl ; tr = tr-0 }

      -- ★ a pending tree: its hole popped, the tree it holds taken, its run, the rest's
      record LIn : Set where
        field
          f   : ℕ
          j   : Id
          pv  : MV (LF∙ G T)
          nv  : ℕ
          hl  : HeapLocation
          L   : List Pend
          a   : AllocState {FS}
          rs  : List W
          le  : sz (mmu j (minr pv)) + szs (map proj₁ L) ≤ f
          tv  : TV θ hp₀ al₀ (mmu j (minr pv) , nv)
          tvs : All (λ pd → TV θ hp₀ al₀ (proj₁ pd)) L
          gd  : Good (mmu j (minr pv) , nv)
          gds : All (λ pd → Good (proj₁ pd)) L
          nds : All (λ pd → Nd (proj₁ pd)) L
          A   : AOT φ (AllocState.next-heap-ref a) (mmu j (minr pv) , nv)
          AL  : AOL φ (AllocState.next-heap-ref a + sz (mmu j (minr pv))) (map proj₁ L)
          n0  : N₀ ≤ AllocState.next-heap-ref a
          nf  : AllocState.next-heap-ref a + (sz (mmu j (minr pv)) + szs (map proj₁ L)) ≤ NF
          hn  : All (λ l → ¬ hl ≡ l) (map proj₂ L)
          UQ  : Data.List.Relation.Unary.Unique.Propositional.Unique (map proj₂ L)
          e₀  : Env
          m   : Mem
          HI  : HoleIt a m ((mmu j (minr pv) , nv) , hl)
          HIs : All (HoleIt a m) L
          ag  : Agr m
          St  : Stk a M (stkH (((mmu j (minr pv) , nv) , hl) ∷ L) ++ rs) m
          rt  : RT f
          rl  : RL f L

      -- (the pending tree's run, its inputs one record, its runs modules' parameters: `CopyBody`'s `Body`)
      module LB (I : LIn) where
        open LIn I
        ResT : Set
        ResT = Out popT e₀ m a rs (hl ∷ map proj₂ L) (sz (mmu j (minr pv)) + szs (map proj₁ L))
                 (λ h → All (λ pd → (h (proj₂ pd) ≡ just (treeW φ (proj₁ (proj₁ pd))))) (((mmu j (minr pv) , nv) , hl) ∷ L)
                      × All (λ pd → AnsV h (proj₁ pd)) (((mmu j (minr pv) , nv) , hl) ∷ L))
        v : MV T
        v = mmu j (minr pv)
        N : ℕ
        N = AllocState.next-heap-ref a
        hi = HoleIt.hi HI
        hk = HoleIt.hk HI
        he : hl ≡ cellLoc hi hk
        he = HoleIt.he HI
        ap : W
        ap = addrPtr hi hk
        St′ : Stk a M (ap ∷ stkH L ++ rs) m
        St′ = subst (λ l → Stk a M (stkH ((((mmu j (minr pv) , nv) , l)) ∷ []) ++ stkH L ++ rs) m) he St
        opaque
          TO : TOut e₀ m a M (stkH L ++ rs) hi hk (treeW θ v)
          TO = take-run bt b1 e₀ m hi hk St′ (subst (λ l → hpOf m l ≡ just (treeW θ v)) he (HoleIt.hc HI))
        e₁ : Env
        e₁ = set (set e₀ d ap) x (treeW θ v)
        m₁ : Mem
        m₁ = TOut.m′ TO
        ag₁ : Agr m₁
        ag₁ hl′ lt = trans (Same.s-heap (TOut.same TO) hl′) (ag hl′ lt)
        a₂ : AllocState {FS}
        a₂ = bumpN wC (sz v) a
        N₂ : AllocState.next-heap-ref a₂ ≡ N + sz v
        N₂ = next-bumpN wC (sz v) a
        N≤₂ : N ≤ AllocState.next-heap-ref a₂
        N≤₂ = subst (N ≤_) (sym N₂) (Data.Nat.Properties.m≤m+n N (sz v))
        sub2 : ∀ {b} → b ∈ rng (AllocState.next-heap-ref a₂) (szs (map proj₁ L)) → b ∈ rng N (sz v + szs (map proj₁ L))
        sub2 {b} rm = rng-r N (sz v) (szs (map proj₁ L)) (subst (λ z → b ∈ rng z (szs (map proj₁ L))) N₂ rm)
        old₂ : ¬ ref-of {FS} hl ∈ rng (AllocState.next-heap-ref a₂) (szs (map proj₁ L))
        old₂ rm = below (Data.Nat.Properties.<-≤-trans (Hole.old (HoleIt.hl HI)) N≤₂) (subst (_∈ rng _ _) (cong (ref-of {FS}) he) rm)
        -- the answer: its blocks the run's, written by none of the rest's
        Lb : List ℕ
        Lb = map (ref-of {FS}) (map proj₂ L) ++ rng (AllocState.next-heap-ref a₂) (szs (map proj₁ L))
        dj : ∀ {b} → b ∈ rng N (sz v) → ¬ b ∈ Lb
        dj {b} bm lm = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (map (ref-of {FS}) (map proj₂ L)) lm)
          where
            by : _ → Data.Empty.⊥
            by (inj₁ hm) = let (l , l∈ , e) = Data.List.Membership.Propositional.Properties.∈-map⁻ (ref-of {FS}) hm
                               (pd , pm , e′) = Data.List.Membership.Propositional.Properties.∈-map⁻ proj₂ l∈
                               h = Data.List.Relation.Unary.All.lookup HIs pm
                           in below (Hole.old (HoleIt.hl h))
                                    (subst (_∈ rng N (sz v)) (trans e (trans (cong (ref-of {FS}) e′) (cong (ref-of {FS}) (HoleIt.he h)))) bm)
            by (inj₂ rm) = above (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym N₂)) (proj₁ (rng-in _ _ rm))) bm
        IH1T : Set
        IH1T = Out headC e₁ m₁ a (stkH L ++ rs) (cellLoc hi hk ∷ []) (sz v) (λ h → (h (cellLoc hi hk) ≡ just (treeW φ v)) × AnsV h (v , nv))
        module M1 (IH1 : IH1T) where
          m₂ : Mem
          m₂ = Out.m′ IH1
          -- the holes still to fill keep their trees
          mv1 : ∀ pd → ¬ hl ≡ proj₂ pd → HoleIt a m pd → HoleIt a₂ m₂ pd
          mv1 pd ne h = record
            { hi = HoleIt.hi h ; hk = HoleIt.hk h ; he = HoleIt.he h
            ; hl = record { lt = subst (HoleIt.hk h <_) (sym (size-old wC (sz v) a (serial (HoleIt.hi h)) (Hole.old (HoleIt.hl h)))) (Hole.lt (HoleIt.hl h))
                          ; fz = Hole.fz (HoleIt.hl h)
                          ; old = Data.Nat.Properties.<-≤-trans (Hole.old (HoleIt.hl h)) N≤₂ }
            ; lo = HoleIt.lo h
            ; hc = trans (Out.off IH1 (proj₂ pd) (not1 (λ e → ne (trans he (sym e))))
                            (λ rm → below (Hole.old (HoleIt.hl h)) (subst (_∈ rng N (sz v)) (cong (ref-of {FS}) (HoleIt.he h)) rm)))
                         (trans (Same.s-heap (TOut.same TO) (proj₂ pd)) (HoleIt.hc h)) }
          mv : ∀ L′ → All (λ l → ¬ hl ≡ l) (map proj₂ L′) → All (HoleIt a m) L′ → All (HoleIt a₂ m₂) L′
          mv [] _ [] = []
          mv (pd ∷ L′) (ne ∷ nes) (h ∷ hs) = mv1 pd ne h ∷ mv L′ nes hs
          ag₂ : Agr m₂
          ag₂ hl′ lt = trans (Out.off IH1 hl′ (not1 (not-old hi hk lt (HoleIt.lo HI))) (below (Data.Nat.Properties.<-≤-trans lt n0))) (ag₁ hl′ lt)
          IH2T : Set
          IH2T = Out popT (Out.e′ IH1) m₂ a₂ rs (map proj₂ L) (szs (map proj₁ L))
                    (λ h → All (λ pd → (h (proj₂ pd) ≡ just (treeW φ (proj₁ (proj₁ pd))))) L × All (λ pd → AnsV h (proj₁ pd)) L)
          module M2 (IH2 : IH2T) where
            h₃ : Heap
            h₃ = hpOf (Out.m′ IH2)
            HOLE : h₃ hl ≡ just (treeW φ v)
            HOLE = trans (Out.off IH2 hl (Data.List.Relation.Unary.All.Properties.All¬⇒¬Any hn) old₂)
                     (subst (λ l → hpOf m₂ l ≡ just (treeW φ v)) (sym he) (proj₁ (Out.got IH1)))
            ANS : AnsV h₃ (v , nv)
            ANS = ans-frame A gd Lb dj
                    (λ hl′ nm → Out.off IH2 hl′ (λ lm → nm (Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (Data.List.Membership.Propositional.Properties.∈-map⁺ (ref-of {FS}) lm)))
                                            (λ rm → nm (Data.List.Membership.Propositional.Properties.∈-++⁺ʳ _ rm)))
                    (proj₂ (Out.got IH1))
            σ₀ σ₁ σ₂ σ₃ : VState
            σ₀ = vstate frm bl popT e₀ m st
            σ₁ = vstate frm bl headC e₁ m₁ st
            σ₂ = vstate frm bl popT (Out.e′ IH1) m₂ st
            σ₃ = vstate frm bl popT (Out.e′ IH2) (Out.m′ IH2) st
            -- (the pop's and take's count a variable here, as `tree-node`'s)
            mk : ∀ n → stepsS P n σ₀ ≡ σ₁ → Tr n σ₀
               → Out popT e₀ m a rs (hl ∷ map proj₂ L) (sz (mmu j (minr pv)) + szs (map proj₁ L))
                     (λ h → All (λ pd → (h (proj₂ pd) ≡ just (treeW φ (proj₁ (proj₁ pd))))) (((mmu j (minr pv) , nv) , hl) ∷ L)
                          × All (λ pd → AnsV h (proj₁ pd)) (((mmu j (minr pv) , nv) , hl) ∷ L))
            mk n R T = record
              { N = n + (Out.N IH1 + Out.N IH2) ; e′ = Out.e′ IH2 ; m′ = Out.m′ IH2
              ; run = st-∘ n (Out.N IH1 + Out.N IH2) σ₀ σ₁ σ₃ R (st-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ σ₃ (Out.run IH1) (Out.run IH2))
              ; off = λ hl′ nh nr → trans (Out.off IH2 hl′ (λ lm → nh (there lm)) (λ rm → nr (sub2 rm)))
                                      (trans (Out.off IH1 hl′ (not1 (λ e → nh (here (trans e (sym he))))) (λ rm → nr (rng-l _ (sz v) (szs (map proj₁ L)) rm)))
                                             (Same.s-heap (TOut.same TO) hl′))
              ; got = (HOLE ∷ proj₁ (Out.got IH2)) , (ANS ∷ proj₂ (Out.got IH2))
              ; stk = subst (λ z → Stk z M rs (Out.m′ IH2)) (bumpN-+ wC (sz v) (szs (map proj₁ L)) a) (Out.stk IH2)
              ; log = trans (Out.log IH2) (trans (Out.log IH1) (Same.s-log (TOut.same TO)))
              ; tr = tr-∘ n (Out.N IH1 + Out.N IH2) σ₀ σ₁ R T (tr-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ (Out.run IH1) (Out.tr IH1) (Out.tr IH2)) }
            res : ResT
            res = mk (TOut.N TO) (TOut.run TO) (TOut.tr TO)
          res : ResT
          res = M2.res (rl a₂ rs (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs (map proj₁ L)) (sz v)) le) tvs gds nds
                  (subst (λ z → AOL φ z (map proj₁ L)) (sym N₂) AL) (Data.Nat.Properties.≤-trans n0 N≤₂)
                  (subst (_≤ NF) (sym (trans (cong (_+ szs (map proj₁ L)) N₂) (Data.Nat.Properties.+-assoc N (sz v) (szs (map proj₁ L))))) nf)
                  UQ (Out.e′ IH1) m₂ (mv L hn HIs) ag₂ (Out.stk IH1))
        res : ResT
        res = M1.res (rt (v , nv) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz v) (szs (map proj₁ L))) le) tv gd a A n0
                (Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ N (Data.Nat.Properties.m≤m+n (sz v) (szs (map proj₁ L)))) nf)
                e₁ m₁ (stkH L ++ rs) hi hk (HoleIt.hl HI) (HoleIt.lo HI)
                (trans (set-miss (set e₀ d ap) x (treeW θ v) d (λ q → x≢d (sym q))) (set-hit e₀ d ap)) (set-hit (set e₀ d ap) x (treeW θ v))
                ag₁ (TOut.stk TO))

