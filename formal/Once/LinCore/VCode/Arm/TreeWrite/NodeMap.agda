-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.NodeMap — plan 0.159, the other tree walks, map B8: ★ THE OWNED MAP'S NODE BLOCK
-- RUN. Its code at a node (`Lowering.TreeWrite.mapFun`'s node block, read in place by `MapCode`): the fields read
-- loaded (`TreeWalk.Loads`), the changed own words written (`Writes.writes-run`), the waiting children pushed from
-- their own blocks (`Waits.waits-run`), the first child loaded into `x` and the branch: to the pop block where it is
-- nil, back to the node block where it is a node (`node-map`). As `TreeWalk.NodeLent.node-lent`, the heap written at
-- the node's changed words alone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
import Data.List.Properties
import Data.Bool.ListAction
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.NodeMap (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.TreeWrite.Writes
import Once.LinCore.VCode.Arm.TreeWrite.Waits
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Sunk

module NM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ld-step; ldM; LitOK)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept; brt-step; jump-eq; step+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same; same-trans)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; isNil; pushK; stkW; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree; steps-∘)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC; module Loads)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Once.LinCore.VCode.Arm.TreeWrite.Writes.WR fmt ans bw {FS} U ncty wordOf ldConst fr P using (Heap; module Words)
  open Once.LinCore.VCode.Arm.TreeWrite.Waits.AW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (module Wait)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; res-at)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (load-ok)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr P using (resL)
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite)

  -- `popL`/`headL` the pop and node blocks, `waitL` the first push block
  module Node (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (n : ℕ) (ks : List ℕ) (popL headL waitL : ℕ) where
    open TreeNames x using (t; flds)
    open TreeWrite x wC p qs fs using (kid)
    open Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs using (ckI; ck-ld)
    open Once.LinCore.VCode.Arm.TreeWrite.ChildK fmt bw using (all-∈)

    stepC : VCode ℕ
    stepC = ckI x p ⨾ brt x popL [] headL []

    open Wait frm bl st x t wC stepC (ckI t) using (wts; WB; WOut; module WOut; waits-run; ka-ko)

    xlt : x < flds
    xlt = Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5})

    x≢t : ¬ x ≡ t
    x≢t q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {2}))

    -- ★ what the node block's run gives
    record NOut (cd : VCode ℕ) (e₀ : Env) (m₀ : Mem) (popC nodeC : VCode ℕ) (vp : MV T) (θ : Id → ℕ)
                (a₀ : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (wr : List (ℕ × W)) (H′ : Heap → List (ℕ × W) → Heap) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl cd e₀ m₀ st) ≡ vstate frm bl (if isNil vp then popC else nodeC) e′ m′ st
        xE    : e′ x ≡ just (treeW θ vp)
        keepE : ∀ y → y < flds → ¬ y ≡ t → ¬ y ≡ x → e′ y ≡ e₀ y
        heap  : ∀ l → LocState.heapMem (Mem.loc m′) l ≡ H′ (LocState.heapMem (Mem.loc m₀)) wr l
        log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        stk   : Stk a₀ M rs m′
        tr    : Tr N (vstate frm bl cd e₀ m₀ st)

    -- ★★ THE NODE BLOCK'S RUN
    node-map : ∀ (ci : Id) (H : ℕ → W) (R : List ℕ) (ss : Syms)
                 (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h) (rown : ∀ {k} → k ∈ R → OwnF ks n k)
             → let open Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H R ss sym-ok rown using (WOk; wrs; wrH) in
               Data.Bool.ListAction.all (λ j → TreeWrite.src x wC p qs fs j Data.Nat.≡ᵇ j) (p ∷ qs) ≡ true
             → ∀ ws (ok : WOk ws) c {wcode c″} → TreeWrite.goW x wC p qs fs ws c ≡ just (wcode , c″) → flds + n ≤ c
             → WB waitL qs → ∀ (popC nodeC : VCode ℕ) → blockAt bl popL ≡ just (vblock [] popC) → blockAt bl headL ≡ just (vblock [] nodeC)
             → kid p ≡ true → (∀ {q} → q ∈ qs → kid q ≡ true)
             → ∀ (e₀ : Env) m θ {a₀ M} pend base kidsQ vp → e₀ x ≡ just (cellPtr ci)
             → (∀ {j} → j ∈ R → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j)) ≡ just (H j))
             → AllocState.freed (Mem.alloc m) (serial ci) ≡ false
             → (∀ {j e} → (j , e) ∈ ws → cellOff wC j < AllocState.block-size (Mem.alloc m) (serial ci))
             → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs kidsQ
             → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC p)) ≡ just (treeW θ vp)
             → Stk a₀ M (stkW θ pend ++ base) m
             → NOut (ldsC x flds wC R (seqI wcode (wts waitL qs))) e₀ m popC nodeC vp θ a₀ M (stkW θ (pushK kidsQ pend) ++ base) (wrs ok) wrH
    node-map ci H R ss sym-ok rown ipl ws ok c {wcode} {c″} eqG flc wb popC nodeC bp bh kp kqs e₀ m θ {a₀} {M} pend base kidsQ vp ex hR live bnd KA hp S = record
      { N = LOut.N O1 + (W′.WOut.N O2 + (WOut.N O3 + 2)) ; e′ = e₄ ; m′ = m₄
      ; run = RUN ; xE = set-hit e₃ x w
      ; keepE = λ y lt nt nx → trans (set-miss e₃ x w y nx) (trans (WOut.keepE O3 y nt)
                  (trans (W′.WOut.keepE O2 y (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n flds n) flc)))
                         (LD.keep O1 y lt)))
      ; heap = λ l → trans (Same.s-heap (WOut.same O3) l) (trans (W′.WOut.heap O2 l) (trans (wr0 _ l) (wrH-cong (Kept.k-heap (LOut.kept O1)) (wrs ok) l)))
      ; log = trans (Same.s-log (WOut.same O3)) (trans (W′.WOut.log O2) (Kept.k-log (LOut.kept O1)))
      ; stk = stk-same (WOut.stk O3) refl (λ _ _ → refl) (Stk.hlt (WOut.stk O3))
      ; tr = TR }
      where
        module W′ = Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H R ss sym-ok rown
        open W′ using (WOk; wrs; wrH; wrH-cong; wrH-miss; kid-off; wrs-kid; writes-run; mvI; mvW; moves-none)
        -- (a map: no moves)
        nm : mvI ≡ []
        nm = moves-none ipl
        no-mv : ∀ {A : Set} {j} → j ∈ mvI → A
        no-mv {A} {j} jm = none (subst (j ∈_) nm jm)
          where
            none : j ∈ [] → A
            none ()
        -- (the writes then no moves: the writes)
        wr0 : ∀ hp l → wrH hp (wrs ok ++ mvW mvI) l ≡ wrH hp (wrs ok) l
        wr0 hp l = trans (cong (λ z → wrH hp (wrs ok ++ mvW z) l) nm) (cong (λ z → wrH hp z l) (Data.List.Properties.++-identityʳ (wrs ok)))
        module LD = Loads frm bl st x flds wC ci H xlt
        open LD using (LOut; module LOut; loads-run)
        O1 : LOut R (seqI wcode (wts waitL qs)) e₀ m
        O1 = loads-run R (seqI wcode (wts waitL qs)) e₀ m ex hR (Stk.hlt S)
        e₁ = LOut.e′ O1
        m₁ = LOut.m′ O1
        ex₁ : e₁ x ≡ just (cellPtr ci)
        ex₁ = trans (LD.keep O1 x xlt) ex
        al₁ = Kept.k-al (LOut.kept O1)
        O2 = writes-run no-mv ws ok c eqG flc (wts waitL qs) e₁ m₁ ex₁ (λ kR → LOut.got O1 kR)
               (trans (cong (λ al → AllocState.freed al (serial ci)) al₁) live)
               (λ mem → subst (λ al → cellOff wC _ < AllocState.block-size al (serial ci)) (sym al₁) (bnd mem))
               no-mv
               (Kept.k-hlt (LOut.kept O1))
        e₂ = W′.WOut.e′ O2
        m₂ = W′.WOut.m′ O2
        ex₂ : e₂ x ≡ just (cellPtr ci)
        ex₂ = trans (W′.WOut.keepE O2 x (Data.Nat.Properties.<-≤-trans xlt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n flds n) flc))) ex₁
        -- the writes miss the children's fields
        hp₂ : ∀ {q} → kid q ≡ true → LocState.heapMem (Mem.loc m₂) (cellLoc ci (cellOff wC q)) ≡ LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC q))
        hp₂ kq = trans (W′.WOut.heap O2 _) (trans (wr0 _ _) (trans (wrH-miss (LocState.heapMem (Mem.loc m₁)) (wrs ok) _ (λ mem → kid-off (wrs-kid ok mem) kq))
                                               (Kept.k-heap (LOut.kept O1) _)))
        ka₂ : ∀ {qs′ ks′} → (∀ {q} → q ∈ qs′ → kid q ≡ true) → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs′ ks′
            → KidsAt (LocState.heapMem (Mem.loc m₂)) ci θ wC qs′ ks′
        ka₂ kq ka[] = ka[]
        ka₂ kq (ka∷ h K) = ka∷ (trans (hp₂ (kq (here refl))) h) (ka₂ (λ mem → kq (there mem)) K)
        S₂ : Stk a₀ M (stkW θ pend ++ base) m₂
        S₂ = stk-same S (trans (W′.WOut.al O2) al₁) (λ f j → trans (W′.WOut.stk O2 f j) (LOut.stk O1 f j)) (W′.WOut.hlt O2)
        O3 : WOut waitL qs e₂ m₂ a₀ M θ kidsQ pend base
        O3 = waits-run waitL qs wb ci θ kidsQ e₂ pend base m₂ x≢t ex₂ (ka-ko (λ {q} mq → ck-ld t q (all-∈ (λ j → TreeWrite.src x wC p qs fs j Data.Nat.≡ᵇ j) {p ∷ qs} ipl (there mq))) (ka₂ kqs KA)) S₂
        e₃ = WOut.e′ O3
        m₃ = WOut.m′ O3
        S₃ = WOut.stk O3
        ex₃ : e₃ x ≡ just (cellPtr ci)
        ex₃ = trans (WOut.keepE O3 x x≢t) ex₂
        w : W
        w = treeW θ vp
        hp₃ : LocState.heapMem (Mem.loc m₃) (cellLoc ci (cellOff wC p)) ≡ just w
        hp₃ = trans (Same.s-heap (WOut.same O3) _) (trans (hp₂ kp) hp)
        e₄ = set e₃ x w
        m₄ = ldM m₃ (cellPtr ci) w
        σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : VState
        σ₀ = vstate frm bl (ldsC x flds wC R (seqI wcode (wts waitL qs))) e₀ m st
        σ₁ = vstate frm bl (seqI wcode (wts waitL qs)) e₁ m₁ st
        σ₂ = vstate frm bl (wts waitL qs) e₂ m₂ st
        σ₃ = vstate frm bl stepC e₃ m₃ st
        σ₄ = vstate frm bl (brt x popL [] headL []) e₄ m₄ st
        σ₅ = vstate frm bl (if isNil vp then popC else nodeC) e₄ m₄ st
        L4 : stepS P σ₃ ≡ σ₄
        ckp : ckI x p ≡ vld x x (cellOff wC p)
        ckp = ck-ld x p (all-∈ (λ j → TreeWrite.src x wC p qs fs j Data.Nat.≡ᵇ j) {p ∷ qs} ipl (here refl))
        L4 = subst (λ i → stepS P (vstate frm bl (i ⨾ brt x popL [] headL []) e₃ m₃ st) ≡ σ₄) (sym ckp)
               (ld-step frm bl (brt x popL [] headL []) st x x (cellOff wC p) ci e₃ m₃ ex₃ hp₃ (Stk.hlt S₃))
        jmp-if : ∀ b → (if b then jumpS σ₄ popL [] else jumpS σ₄ headL []) ≡ vstate frm bl (if b then popC else nodeC) e₄ m₄ st
        jmp-if true  = jump-eq σ₄ popL [] bp refl
        jmp-if false = jump-eq σ₄ headL [] bh refl
        R4 : stepsS P 2 σ₃ ≡ σ₅
        R4 = step+ 1 σ₃ σ₄ L4 (step+ 0 σ₄ σ₅ (trans (brt-step frm bl st x popL [] headL [] e₄ m₄ (set-hit e₃ x w) (tag-tree θ vp) (Stk.hlt S₃)) (jmp-if (isNil vp))) refl)
        T4 : Tr 2 σ₃
        T4 = tr-step (λ _ → res-at σ₃ (cong (_⨾ brt x popL [] headL []) ckp) (resL {e₃} {m₃} {x} {cellOff wC p} (brt x popL [] headL []) (load-ok e₃ m₃ x ci (cellOff wC p) ex₃ hp₃)))
                     (subst (Tr 1) (sym L4) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ())))
        RUN : stepsS P (LOut.N O1 + (W′.WOut.N O2 + (WOut.N O3 + 2))) σ₀ ≡ σ₅
        RUN = steps-∘ (LOut.N O1) (W′.WOut.N O2 + (WOut.N O3 + 2)) σ₀ σ₁ σ₅ (LOut.run O1)
                (steps-∘ (W′.WOut.N O2) (WOut.N O3 + 2) σ₁ σ₂ σ₅ (W′.WOut.run O2) (steps-∘ (WOut.N O3) 2 σ₂ σ₃ σ₅ (WOut.run O3) R4))
        TR : Tr (LOut.N O1 + (W′.WOut.N O2 + (WOut.N O3 + 2))) σ₀
        TR = tr-+ (LOut.tr O1) (subst (Tr (W′.WOut.N O2 + (WOut.N O3 + 2))) (sym (LOut.run O1))
               (tr-+ (W′.WOut.tr O2) (subst (Tr (WOut.N O3 + 2)) (sym (W′.WOut.run O2)) (tr-+ (WOut.tr O3) (subst (Tr 2) (sym (WOut.run O3)) T4)))))
