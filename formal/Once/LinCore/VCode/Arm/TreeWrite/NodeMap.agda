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

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _≡ᵇ_)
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
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF; own-lt)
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
    open TreeWrite x wC p qs fs using (kid; src)
    open Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs using (ckI; ck-ld; ck-mv; src-id; map-src)
    open Once.LinCore.VCode.Arm.TreeWrite.ChildK fmt bw using (all-∈)

    stepC : VCode ℕ
    stepC = ckI x p ⨾ brt x popL [] headL []

    open Wait frm bl st x t wC stepC ckI using (wts; WB; WOut; module WOut; waits-run; KidOK; KOs; ko[]; ko∷; kstep)

    xlt : x < flds
    xlt = Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5})

    x≢t : ¬ x ≡ t
    x≢t q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {2}))

    tlt : t < flds
    tlt = Data.Nat.Properties.+-monoˡ-< x {3} {6} (Data.Nat.s≤s (Data.Nat.s≤s (Data.Nat.s≤s (Data.Nat.s≤s Data.Nat.z≤n))))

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

    -- ★★ THE NODE BLOCK'S RUN, its children moved or not: child slot `q` walks the word at field `src q`
    node-mapG : ∀ (ci : Id) (H : ℕ → W) (R : List ℕ) (ss : Syms)
                 (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h) (rown : ∀ {k} → k ∈ R → OwnF ks n k)
              → let open Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H R ss sym-ok rown using (WOk; wrs; wrH; mvI; mvW) in
                (∀ {j} → j ∈ mvI → src j ∈ R)
              → ∀ ws (ok : WOk ws) c {wcode c″} → TreeWrite.goW x wC p qs fs ws c ≡ just (wcode , c″) → flds + n ≤ c
              → WB waitL qs → ∀ (popC nodeC : VCode ℕ) → blockAt bl popL ≡ just (vblock [] popC) → blockAt bl headL ≡ just (vblock [] nodeC)
              → kid p ≡ true → (∀ {q} → q ∈ qs → kid q ≡ true)
              → ∀ (e₀ : Env) m θ {a₀ M} pend base kidsQ vp → e₀ x ≡ just (cellPtr ci)
              → (∀ {j} → j ∈ R → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j)) ≡ just (H j))
              → AllocState.freed (Mem.alloc m) (serial ci) ≡ false
              → (∀ {j e} → (j , e) ∈ ws → cellOff wC j < AllocState.block-size (Mem.alloc m) (serial ci))
              → (∀ {j} → j ∈ mvI → cellOff wC j < AllocState.block-size (Mem.alloc m) (serial ci))
              → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC (map src qs) kidsQ
              → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC (src p))) ≡ just (treeW θ vp)
              → Stk a₀ M (stkW θ pend ++ base) m
              → NOut (ldsC x flds wC R (seqI wcode (wts waitL qs))) e₀ m popC nodeC vp θ a₀ M (stkW θ (pushK kidsQ pend) ++ base) (wrs ok ++ mvW mvI) wrH
    node-mapG ci H R ss sym-ok rown mr ws ok c {wcode} {c″} eqG flc wb popC nodeC bp bh kp kqs e₀ m θ {a₀} {M} pend base kidsQ vp ex hR live bnd bndK KA hp S = record
      { N = LOut.N O1 + (W′.WOut.N O2 + (WOut.N O3 + 2)) ; e′ = e₄ ; m′ = m₄
      ; run = RUN ; xE = set-hit e₃ x w
      ; keepE = λ y lt nt nx → trans (set-miss e₃ x w y nx) (trans (WOut.keepE O3 y nt)
                  (trans (W′.WOut.keepE O2 y (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n flds n) flc)))
                         (LD.keep O1 y lt)))
      ; heap = λ l → trans (Same.s-heap SM₄ l) (trans (Same.s-heap (WOut.same O3) l)
                       (trans (W′.WOut.heap O2 l) (wrH-cong (Kept.k-heap (LOut.kept O1)) (wrs ok ++ mvW mvI) l)))
      ; log = trans (Same.s-log SM₄) (trans (Same.s-log (WOut.same O3)) (trans (W′.WOut.log O2) (Kept.k-log (LOut.kept O1))))
      ; stk = S₄
      ; tr = TR }
      where
        module W′ = Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H R ss sym-ok rown
        open W′ using (WOk; wrs; wrH; wrH-cong; wrH-miss; writes-run; mvI; mvW; mvI-in; wm-miss)
        module LD = Loads frm bl st x flds wC ci H xlt
        open LD using (LOut; module LOut; loads-run)
        hp₀ : Heap
        hp₀ = LocState.heapMem (Mem.loc m)
        O1 : LOut R (seqI wcode (wts waitL qs)) e₀ m
        O1 = loads-run R (seqI wcode (wts waitL qs)) e₀ m ex hR (Stk.hlt S)
        e₁ = LOut.e′ O1
        m₁ = LOut.m′ O1
        ex₁ : e₁ x ≡ just (cellPtr ci)
        ex₁ = trans (LD.keep O1 x xlt) ex
        al₁ = Kept.k-al (LOut.kept O1)
        O2 = writes-run mr ws ok c eqG flc (wts waitL qs) e₁ m₁ ex₁ (λ kR → LOut.got O1 kR)
               (trans (cong (λ al → AllocState.freed al (serial ci)) al₁) live)
               (λ mem → subst (λ al → cellOff wC _ < AllocState.block-size al (serial ci)) (sym al₁) (bnd mem))
               (λ mem → subst (λ al → cellOff wC _ < AllocState.block-size al (serial ci)) (sym al₁) (bndK mem))
               (Kept.k-hlt (LOut.kept O1))
        e₂ = W′.WOut.e′ O2
        m₂ = W′.WOut.m′ O2
        ex₂ : e₂ x ≡ just (cellPtr ci)
        ex₂ = trans (W′.WOut.keepE O2 x (Data.Nat.Properties.<-≤-trans xlt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n flds n) flc))) ex₁
        -- the writes and the moves miss a child's field where the child has not moved
        hp₂ : ∀ {q} → kid q ≡ true → (src q ≡ᵇ q) ≡ true → LocState.heapMem (Mem.loc m₂) (cellLoc ci (cellOff wC q)) ≡ hp₀ (cellLoc ci (cellOff wC q))
        hp₂ kq e = trans (W′.WOut.heap O2 _) (trans (wrH-miss (LocState.heapMem (Mem.loc m₁)) (wrs ok ++ mvW mvI) _ (λ mem → wm-miss ok kq e mem))
                                               (Kept.k-heap (LOut.kept O1) _))
        -- a loaded field's name: below `c` (kept by the writes), not `t`, not `x`
        fl-lt : ∀ {j} → j ∈ R → flds + j < c
        fl-lt jR = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< flds (own-lt {ks} (rown jR))) flc
        fl-t : ∀ j → ¬ flds + j ≡ t
        fl-t j eq = Data.Nat.Properties.<-irrefl (sym eq) (Data.Nat.Properties.<-≤-trans tlt (Data.Nat.Properties.m≤m+n flds j))
        fl-x : ∀ j → ¬ flds + j ≡ x
        fl-x j eq = Data.Nat.Properties.<-irrefl (sym eq) (Data.Nat.Properties.<-≤-trans xlt (Data.Nat.Properties.m≤m+n flds j))
        e₂-fl : ∀ {j} → j ∈ R → e₂ (flds + j) ≡ just (H j)
        e₂-fl {j} jR = trans (W′.WOut.keepE O2 (flds + j) (fl-lt jR)) (LOut.got O1 jR)
        -- ★ a child's word into `y`, at a state after the writes: at its field where it has not moved, in its source's name
        -- where it has
        kidOK : ∀ y (e′ : Env) (hp′ : Heap) {q} v nv → q ∈ p ∷ qs → ¬ flds + src q ≡ y
              → ((src q ≡ᵇ q) ≡ true → hp′ (cellLoc ci (cellOff wC q)) ≡ hp₀ (cellLoc ci (cellOff wC q)))
              → (src q ∈ R → e′ (flds + src q) ≡ e₂ (flds + src q))
              → hp₀ (cellLoc ci (cellOff wC (src q))) ≡ just (treeW θ v)
              → ∀ b → (src q ≡ᵇ q) ≡ b → KidOK y e′ hp′ ci θ q (v , nv)
        kidOK y e′ hp′ {q} v nv mq ny hq eq h true  b =
          inj₁ (ck-ld y q b , trans (hq b) (subst (λ z → hp₀ (cellLoc ci (cellOff wC z)) ≡ just (treeW θ v)) (src-id q b) h))
        kidOK y e′ hp′ {q} v nv mq ny hq eq h false b =
          inj₂ (flds + src q , ck-mv y q b , ny , trans (eq (mr (mvI-in mq b))) (trans (e₂-fl (mr (mvI-in mq b))) (trans (sym (hR (mr (mvI-in mq b)))) h)))
        -- the waiting children's words
        kos : ∀ qs′ {ks′} → (∀ {q} → q ∈ qs′ → q ∈ qs) → KidsAt hp₀ ci θ wC (map src qs′) ks′ → KOs e₂ (LocState.heapMem (Mem.loc m₂)) ci θ qs′ ks′
        kos [] sub ka[] = ko[]
        kos (q ∷ qs′) {(v , nv) ∷ ks′} sub (ka∷ h K) =
          ko∷ (kidOK t e₂ (LocState.heapMem (Mem.loc m₂)) v nv (there (sub (here refl))) (fl-t (src q)) (hp₂ (kqs (sub (here refl)))) (λ _ → refl) h
                     (src q ≡ᵇ q) refl)
              (kos qs′ (λ mm → sub (there mm)) K)
        S₂ : Stk a₀ M (stkW θ pend ++ base) m₂
        S₂ = stk-same S (trans (W′.WOut.al O2) al₁) (λ f j → trans (W′.WOut.stk O2 f j) (LOut.stk O1 f j)) (W′.WOut.hlt O2)
        O3 : WOut waitL qs e₂ m₂ a₀ M θ kidsQ pend base
        O3 = waits-run waitL qs wb ci θ kidsQ e₂ pend base m₂ x≢t ex₂ (kos qs (λ mm → mm) KA) S₂
        e₃ = WOut.e′ O3
        m₃ = WOut.m′ O3
        S₃ = WOut.stk O3
        ex₃ : e₃ x ≡ just (cellPtr ci)
        ex₃ = trans (WOut.keepE O3 x x≢t) ex₂
        w : W
        w = treeW θ vp
        -- the first child into `x`
        kp₃ : KidOK x e₃ (LocState.heapMem (Mem.loc m₃)) ci θ p (vp , 0)
        kp₃ = kidOK x e₃ (LocState.heapMem (Mem.loc m₃)) vp 0 (here refl) (fl-x (src p))
                (λ b → trans (Same.s-heap (WOut.same O3) _) (hp₂ kp b)) (λ _ → WOut.keepE O3 (flds + src p) (fl-t (src p))) hp (src p ≡ᵇ p) refl
        KP = kstep x ci θ p vp 0 (brt x popL [] headL []) e₃ m₃ ex₃ kp₃ S₃
        e₄ = set e₃ x w
        m₄ : Mem
        m₄ = proj₁ KP
        SM₄ : Same m₃ m₄
        SM₄ = proj₁ (proj₂ (proj₂ KP))
        S₄ = proj₁ (proj₂ (proj₂ (proj₂ KP)))
        σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : VState
        σ₀ = vstate frm bl (ldsC x flds wC R (seqI wcode (wts waitL qs))) e₀ m st
        σ₁ = vstate frm bl (seqI wcode (wts waitL qs)) e₁ m₁ st
        σ₂ = vstate frm bl (wts waitL qs) e₂ m₂ st
        σ₃ = vstate frm bl stepC e₃ m₃ st
        σ₄ = vstate frm bl (brt x popL [] headL []) e₄ m₄ st
        σ₅ = vstate frm bl (if isNil vp then popC else nodeC) e₄ m₄ st
        L4 : stepS P σ₃ ≡ σ₄
        L4 = proj₁ (proj₂ KP)
        jmp-if : ∀ b → (if b then jumpS σ₄ popL [] else jumpS σ₄ headL []) ≡ vstate frm bl (if b then popC else nodeC) e₄ m₄ st
        jmp-if true  = jump-eq σ₄ popL [] bp refl
        jmp-if false = jump-eq σ₄ headL [] bh refl
        R4 : stepsS P 2 σ₃ ≡ σ₅
        R4 = step+ 1 σ₃ σ₄ L4 (step+ 0 σ₄ σ₅ (trans (brt-step frm bl st x popL [] headL [] e₄ m₄ (set-hit e₃ x w) (tag-tree θ vp) (Stk.hlt S₄)) (jmp-if (isNil vp))) refl)
        T4 : Tr 2 σ₃
        T4 = tr-step (proj₂ (proj₂ (proj₂ (proj₂ KP)))) (subst (Tr 1) (sym L4) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ())))
        RUN : stepsS P (LOut.N O1 + (W′.WOut.N O2 + (WOut.N O3 + 2))) σ₀ ≡ σ₅
        RUN = steps-∘ (LOut.N O1) (W′.WOut.N O2 + (WOut.N O3 + 2)) σ₀ σ₁ σ₅ (LOut.run O1)
                (steps-∘ (W′.WOut.N O2) (WOut.N O3 + 2) σ₁ σ₂ σ₅ (W′.WOut.run O2) (steps-∘ (WOut.N O3) 2 σ₂ σ₃ σ₅ (WOut.run O3) R4))
        TR : Tr (LOut.N O1 + (W′.WOut.N O2 + (WOut.N O3 + 2))) σ₀
        TR = tr-+ (LOut.tr O1) (subst (Tr (W′.WOut.N O2 + (WOut.N O3 + 2))) (sym (LOut.run O1))
               (tr-+ (W′.WOut.tr O2) (subst (Tr (WOut.N O3 + 2)) (sym (W′.WOut.run O2)) (tr-+ (WOut.tr O3) (subst (Tr 2) (sym (WOut.run O3)) T4)))))

    -- ★★ THE NODE BLOCK'S RUN, no child moved (a map): `node-mapG`'s instance
    node-map : ∀ (ci : Id) (H : ℕ → W) (R : List ℕ) (ss : Syms)
                 (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h) (rown : ∀ {k} → k ∈ R → OwnF ks n k)
             → let open Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H R ss sym-ok rown using (WOk; wrs; wrH) in
               Data.Bool.ListAction.all (λ j → src j Data.Nat.≡ᵇ j) (p ∷ qs) ≡ true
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
    node-map ci H R ss sym-ok rown ipl ws ok c eqG flc wb popC nodeC bp bh kp kqs e₀ m θ pend base kidsQ vp ex hR live bnd KA hp S = record
      { N = NOut.N GR ; e′ = NOut.e′ GR ; m′ = NOut.m′ GR ; run = NOut.run GR ; xE = NOut.xE GR ; keepE = NOut.keepE GR
      ; heap = λ l → trans (NOut.heap GR l) (wr0 (LocState.heapMem (Mem.loc m)) l) ; log = NOut.log GR ; stk = NOut.stk GR ; tr = NOut.tr GR }
      where
        module W′ = Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H R ss sym-ok rown
        open W′ using (wrs; wrH; mvI; mvW; moves-none)
        nm : mvI ≡ []
        nm = moves-none ipl
        no-mv : ∀ {A : Set} {j} → j ∈ mvI → A
        no-mv {A} {j} jm = none (subst (j ∈_) nm jm)
          where
            none : j ∈ [] → A
            none ()
        wr0 : ∀ hp l → wrH hp (wrs ok ++ mvW mvI) l ≡ wrH hp (wrs ok) l
        wr0 hp l = trans (cong (λ z → wrH hp (wrs ok ++ mvW z) l) nm) (cong (λ z → wrH hp z l) (Data.List.Properties.++-identityʳ (wrs ok)))
        ipq : ∀ {q} → q ∈ p ∷ qs → (src q Data.Nat.≡ᵇ q) ≡ true
        ipq mq = all-∈ (λ j → src j Data.Nat.≡ᵇ j) {p ∷ qs} ipl mq
        GR = node-mapG ci H R ss sym-ok rown no-mv ws ok c eqG flc wb popC nodeC bp bh kp kqs e₀ m θ pend base kidsQ vp ex hR live bnd no-mv
              (subst (λ z → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC z kidsQ) (sym (map-src qs (λ mq → ipq (there mq)))) KA)
              (subst (λ z → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC z)) ≡ just (treeW θ vp)) (sym (src-id p (ipq (here refl)))) hp)
              S
