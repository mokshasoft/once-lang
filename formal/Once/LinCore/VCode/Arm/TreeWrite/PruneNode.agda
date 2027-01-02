-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneNode — plan 0.159, the other tree walks, prune B P3: ★ THE OWNED PRUNE'S NODE
-- BLOCK RUN (`Lowering.TreeWrite.Prune.pruneFun`'s block 2, a kept node's): the fields read and not yet loaded by the
-- test loaded (`TreeWalk.Loads`), the changed words written (`Writes.Words.writes-run`, the map's), the waiting children's
-- holes pushed (`PruneWaits`), the first child's hole into `h` and its word into `x`, the branch: to the pop block where
-- it is nil, to the test block where it is a node (`node-run`). As `NodeMap.NM.Node.node-mapG`, the waits in holes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _≡ᵇ_; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.List.Membership.Propositional.Properties
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.PruneNode (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vaddr; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.TreeWrite.Writes
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.PruneWaits
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

module PN {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; LitOK; ltb)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr; vaddr-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept; brt-step; jump-eq; step+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; isNil; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC; module Loads)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF; own-lt)
  open Once.LinCore.VCode.Arm.TreeWrite.Writes.WR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Words)
  open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; hpOf; Pend; stkH; bs-of)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; VResR)
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite)

  -- `u` the test's name (above the fields'), `popL` the pop block; the test block is block 1, the waits from block 3
  module Node (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (n : ℕ) (ks : List ℕ) (u popL : ℕ) where
    open TreeNames x using (t; flds)
    open TreeWrite x wC p qs fs using (kid; src; h)
    open Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs using (ckI; ck-ld; ck-mv; src-id)

    stepP : VCode ℕ
    stepP = vaddr h x (cellOff wC p) ⨾ ckI x p ⨾ brt x popL [] 1 []

    module PWW = Once.LinCore.VCode.Arm.TreeWrite.PruneWaits.PW.Waits fmt ans bw {FS} U ncty wordOf ldConst fr P {G} frm bl st x u wC p qs fs stepP
    open PWW using (KidP; KPs; kp[]; kp∷; fl≢t; module H; module AW)

    xlt : x < flds
    xlt = Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5})

    hlt′ : h < flds
    hlt′ = s≤s (Data.Nat.Properties.≤-refl {5 + x})

    ne-lt : ∀ {a b} → a < b → ¬ a ≡ b
    ne-lt lt eq = Data.Nat.Properties.<-irrefl eq lt

    x≢t : ¬ x ≡ t
    x≢t = ne-lt (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {2}))

    x≢h : ¬ x ≡ h
    x≢h = ne-lt (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {4}))

    fl-x : ∀ j → ¬ flds + j ≡ x
    fl-x j eq = Data.Nat.Properties.<-irrefl (sym eq) (Data.Nat.Properties.<-≤-trans xlt (Data.Nat.Properties.m≤m+n flds j))

    fl-h : ∀ j → ¬ flds + j ≡ h
    fl-h j eq = Data.Nat.Properties.<-irrefl (sym eq) (Data.Nat.Properties.<-≤-trans hlt′ (Data.Nat.Properties.m≤m+n flds j))

    -- (three steps' trace, over states as variables)
    tr-3 : ∀ (σ τ υ : VState) → stepS P σ ≡ τ → stepS P τ ≡ υ → VResR σ → VResR τ → Tr 1 υ → Tr 3 σ
    tr-3 σ τ υ a b ra rb t1 = tr-step ra (subst (Tr 2) (sym a) (tr-step rb (subst (Tr 1) (sym b) t1)))

    -- ★ the waiting children's words after the writes, at a heap `hp₂` that keeps a child's field where it has not moved,
    -- at a name of its source's where it has
    module Kids (ci : Id) (θ : Id → ℕ) (hp₀ : Heap)
                (E2 : ∀ {q} → q ∈ p ∷ qs → (src q ≡ᵇ q) ≡ false → Σ W λ w → (¬ flds + src q ≡ u) × (hp₀ (cellLoc ci (cellOff wC (src q))) ≡ just w)) where
      kidP : ∀ (e′ : Env) (hp′ : Heap) {q} v nv → q ∈ p ∷ qs
           → ((src q ≡ᵇ q) ≡ true → hp′ (cellLoc ci (cellOff wC q)) ≡ hp₀ (cellLoc ci (cellOff wC q)))
           → ((src q ≡ᵇ q) ≡ false → e′ (flds + src q) ≡ hp₀ (cellLoc ci (cellOff wC (src q))))
           → hp₀ (cellLoc ci (cellOff wC (src q))) ≡ just (treeW θ v)
           → ∀ b → (src q ≡ᵇ q) ≡ b → KidP e′ hp′ ci θ q (v , nv)
      kidP e′ hp′ {q} v nv mq hq eq hs true  b =
        inj₁ (b , trans (hq b) (subst (λ z → hp₀ (cellLoc ci (cellOff wC z)) ≡ just (treeW θ v)) (src-id q b) hs))
      kidP e′ hp′ {q} v nv mq hq eq hs false b = inj₂ (b , proj₁ (proj₂ (E2 mq b)) , trans (eq b) hs)

      kps : ∀ (e′ : Env) (hp′ : Heap) → (∀ {q} → q ∈ qs → (src q ≡ᵇ q) ≡ true → hp′ (cellLoc ci (cellOff wC q)) ≡ hp₀ (cellLoc ci (cellOff wC q)))
          → (∀ {q} → q ∈ qs → (src q ≡ᵇ q) ≡ false → e′ (flds + src q) ≡ hp₀ (cellLoc ci (cellOff wC (src q))))
          → ∀ qs′ {ks′} → (∀ {q} → q ∈ qs′ → q ∈ qs) → KidsAt hp₀ ci θ wC (map src qs′) ks′ → KPs e′ hp′ ci θ qs′ ks′
      kps e′ hp′ hq eq [] sub ka[] = kp[]
      kps e′ hp′ hq eq (q ∷ qs′) {(v , nv) ∷ ks′} sub (ka∷ hs K) =
        kp∷ (kidP e′ hp′ v nv (there (sub (here refl))) (hq (sub (here refl))) (eq (sub (here refl))) hs (src q ≡ᵇ q) refl)
            (kps e′ hp′ hq eq qs′ (λ mm → sub (there mm)) K)

    -- ★ what the node block's run gives: on to the first child's block, its hole in `h`, its word in `x`
    record NOut (cd : VCode ℕ) (e₀ : Env) (m₀ : Mem) (popC testC : VCode ℕ) (vp : MV T) (θ : Id → ℕ) (ci : Id)
                (a₀ : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (H′ : Heap → Heap) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl cd e₀ m₀ st) ≡ vstate frm bl (if isNil vp then popC else testC) e′ m′ st
        xE    : e′ x ≡ just (treeW θ vp)
        hE    : e′ h ≡ just (addrPtr ci (cellOff wC p))
        keepE : ∀ y → y < flds → ¬ y ≡ t → ¬ y ≡ x → ¬ y ≡ h → e′ y ≡ e₀ y
        heap  : ∀ l → hpOf m′ l ≡ H′ (hpOf m₀) l
        log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        stk   : Stk a₀ M rs m′
        tr    : Tr N (vstate frm bl cd e₀ m₀ st)

    -- ★★ THE NODE BLOCK'S RUN: the fields `R` the writes read, each loaded here (`Rl`) or already (by the test)
    node-run : ∀ (ci : Id) (H : ℕ → W) (R Rl Rm : List ℕ) (ss : Syms)
                 (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h) (rown : ∀ {k} → k ∈ R → OwnF ks n k)
             → let open Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H R ss sym-ok rown using (WOk; wrs; wrH; mvI; mvW) in
               (∀ {j} → j ∈ mvI → src j ∈ Rm) → (∀ {k} → k ∈ Rm → k < n)
             → ∀ ws (ok : WOk ws) c {wcode c″} → TreeWrite.goW x wC p qs fs ws c ≡ just (wcode , c″) → flds + n ≤ c → flds + n ≤ u
             → H.WB 3 qs → ∀ (popC testC : VCode ℕ) → blockAt bl popL ≡ just (vblock [] popC) → blockAt bl 1 ≡ just (vblock [] testC)
             → kid p ≡ true → (∀ {q} → q ∈ qs → kid q ≡ true)
             → ∀ (e₀ : Env) m θ {a₀ M} pend base kidsQ vp → e₀ x ≡ just (cellPtr ci)
             → (∀ {k} → k ∈ R → k ∈ Rl ⊎ e₀ (flds + k) ≡ just (H k))
             → (∀ {j} → j ∈ Rl ++ Rm → hpOf m (cellLoc ci (cellOff wC j)) ≡ just (H j))
             → AllocState.freed (Mem.alloc m) (serial ci) ≡ false
             → (∀ {j e} → (j , e) ∈ ws → cellOff wC j < AllocState.block-size (Mem.alloc m) (serial ci))
             → (∀ {j} → j ∈ mvI → cellOff wC j < AllocState.block-size (Mem.alloc m) (serial ci))
             → (∀ {q} → q ∈ p ∷ qs → cellOff wC q < AllocState.block-size a₀ (serial ci))
             → KidsAt (hpOf m) ci θ wC (map src qs) kidsQ
             → hpOf m (cellLoc ci (cellOff wC (src p))) ≡ just (treeW θ vp)
             → Stk a₀ M (stkH pend ++ base) m
             → NOut (ldsC x flds wC (Rl ++ Rm) (seqI wcode (H.wts 3 qs))) e₀ m popC testC vp θ ci a₀ M
                    (stkH (H.pushH ci qs kidsQ pend) ++ base) (λ hp → wrH hp (wrs ok ++ mvW mvI))
    node-run ci H R Rl Rm ss sym-ok rown mr rmlt ws ok c {wcode} {c″} eqG flc flu wb popC testC bp bh kp kqs e₀ m θ {a₀} {M} pend base kidsQ vp
             ex fa₀ hR live bnd bndK bndQ KA hp S = record
      { N = LOut.N O1 + (W′.WOut.N O2 + (WO.N O3 + 3)) ; e′ = e₅ ; m′ = m₅
      ; run = RUN ; xE = set-hit e₄ x w ; hE = trans (set-miss e₄ x w h (λ q → x≢h (sym q))) (set-hit e₃ h hw)
      ; keepE = λ y lt nt nx nh → trans (set-miss e₄ x w y nx) (trans (set-miss e₃ h hw y nh) (trans (WO.keepE O3 y (ne-u lt) nt)
                  (trans (W′.WOut.keepE O2 y (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n flds n) flc)))
                         (LD.keep O1 y lt))))
      ; heap = λ l → trans (Same.s-heap SM₅ l) (trans (PR.hwQ-id qs kidsQ (hpOf m₂) l ▸ WO.heap O3 l)
                       (trans (W′.WOut.heap O2 l) (wrH-cong (Kept.k-heap (LOut.kept O1)) (wrs ok ++ mvW mvI) l)))
      ; log = trans (Same.s-log SM₅) (trans (WO.log O3) (trans (W′.WOut.log O2) (Kept.k-log (LOut.kept O1))))
      ; stk = S₅
      ; tr = TR }
      where
        module W′ = Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H R ss sym-ok rown using (WOk; WOut; mvI; mvI-in; mvW; wm-miss; wrH; wrH-cong; wrH-miss; writes-run; wrs; module WOut)
        open W′ using (WOk; wrs; wrH; wrH-cong; wrH-miss; writes-run; mvI; mvW; mvI-in; wm-miss)
        module LD = Loads frm bl st x flds wC ci H xlt
        open LD using (LOut; module LOut; loads-run)
        _▸_ : ∀ {A : Set} {a b c : A} → b ≡ c → a ≡ b → a ≡ c
        q ▸ q′ = trans q′ q
        ne-u : ∀ {y} → y < flds → ¬ y ≡ u
        ne-u lt eq = Data.Nat.Properties.<-irrefl eq (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n flds n) flu))
        -- (a moved child's source's load name below `u`)
        ufl : ∀ {q} → q ∈ p ∷ qs → (src q ≡ᵇ q) ≡ false → ¬ flds + src q ≡ u
        ufl mq b eq = Data.Nat.Properties.<-irrefl eq (Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< flds (rmlt (mr (mvI-in mq b)))) flu)
        hp₀ : Heap
        hp₀ = hpOf m
        O1 : LOut (Rl ++ Rm) (seqI wcode (H.wts 3 qs)) e₀ m
        O1 = loads-run (Rl ++ Rm) (seqI wcode (H.wts 3 qs)) e₀ m ex hR (Stk.hlt S)
        inL : ∀ {j} → j ∈ Rl → j ∈ Rl ++ Rm
        inL jR = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ jR
        inRm : ∀ {j} → j ∈ Rm → j ∈ Rl ++ Rm
        inRm jR = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ Rl jR
        e₁ : Env
        e₁ = LOut.e′ O1
        m₁ : Mem
        m₁ = LOut.m′ O1
        ex₁ : e₁ x ≡ just (cellPtr ci)
        ex₁ = trans (LD.keep O1 x xlt) ex
        al₁ = Kept.k-al (LOut.kept O1)
        -- (a field the writes read: loaded here, or by the test and kept)
        fa₁ : ∀ {k} → k ∈ R → e₁ (flds + k) ≡ just (H k)
        fa₁ {k} kR = by (fa₀ kR)
          where
            by : k ∈ Rl ⊎ e₀ (flds + k) ≡ just (H k) → e₁ (flds + k) ≡ just (H k)
            by (inj₁ kl) = LOut.got O1 (inL kl)
            by (inj₂ ek) = on (LOut.oth O1 (flds + k))
              where
                on : (e₁ (flds + k) ≡ e₀ (flds + k)) ⊎ (Σ ℕ λ j → (j ∈ Rl ++ Rm) × (flds + k ≡ flds + j) × (e₁ (flds + k) ≡ just (H j)))
                   → e₁ (flds + k) ≡ just (H k)
                on (inj₁ q) = trans q ek
                on (inj₂ (j , _ , eq , ej)) = trans ej (cong (λ z → just (H z)) (sym (Data.Nat.Properties.+-cancelˡ-≡ flds k j eq)))
        O2 : W′.WOut wcode (H.wts 3 qs) e₁ m₁ c ok (mvW mvI)
        O2 = writes-run (λ jm → rmlt (mr jm)) ws ok c eqG flc (H.wts 3 qs) e₁ m₁ ex₁ fa₁ (λ jm → LOut.got O1 (inRm (mr jm)))
               (trans (cong (λ al → AllocState.freed al (serial ci)) al₁) live)
               (λ mem → subst (λ al → cellOff wC _ < AllocState.block-size al (serial ci)) (sym al₁) (bnd mem))
               (λ mem → subst (λ al → cellOff wC _ < AllocState.block-size al (serial ci)) (sym al₁) (bndK mem))
               (Kept.k-hlt (LOut.kept O1))
        e₂ : Env
        e₂ = W′.WOut.e′ O2
        m₂ : Mem
        m₂ = W′.WOut.m′ O2
        ex₂ : e₂ x ≡ just (cellPtr ci)
        ex₂ = trans (W′.WOut.keepE O2 x (Data.Nat.Properties.<-≤-trans xlt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n flds n) flc))) ex₁
        hp₂ : ∀ {q} → kid q ≡ true → (src q ≡ᵇ q) ≡ true → hpOf m₂ (cellLoc ci (cellOff wC q)) ≡ hp₀ (cellLoc ci (cellOff wC q))
        hp₂ kq e = trans (W′.WOut.heap O2 _) (trans (wrH-miss (hpOf m₁) (wrs ok ++ mvW mvI) _ (λ mem → wm-miss ok kq e mem))
                                               (Kept.k-heap (LOut.kept O1) _))
        j-lt : ∀ {j} → j ∈ Rm → flds + j < c
        j-lt jR = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< flds (rmlt jR)) flc
        e₂-mv : ∀ {q} → q ∈ p ∷ qs → (src q ≡ᵇ q) ≡ false → e₂ (flds + src q) ≡ just (H (src q))
        e₂-mv mq b = trans (W′.WOut.keepE O2 _ (j-lt (mr (mvI-in mq b)))) (LOut.got O1 (inRm (mr (mvI-in mq b))))
        -- (a moved child's source: its load name apart from `u`, its field's word at the name after the writes)
        E2 : ∀ {q} → q ∈ p ∷ qs → (src q ≡ᵇ q) ≡ false → Σ W λ w → (¬ flds + src q ≡ u) × (hp₀ (cellLoc ci (cellOff wC (src q))) ≡ just w)
        E2 mq b = H (src _) , ufl mq b , hR (inRm (mr (mvI-in mq b)))
        e₂-hp : ∀ {q} → q ∈ p ∷ qs → (src q ≡ᵇ q) ≡ false → e₂ (flds + src q) ≡ hp₀ (cellLoc ci (cellOff wC (src q)))
        e₂-hp mq b = trans (e₂-mv mq b) (sym (hR (inRm (mr (mvI-in mq b)))))
        module KD = Kids ci θ hp₀ E2 using (kidP; kps)
        S₂ : Stk a₀ M (stkH pend ++ base) m₂
        S₂ = stk-same S (trans (W′.WOut.al O2) al₁) (λ f j → trans (W′.WOut.stk O2 f j) (LOut.stk O1 f j)) (W′.WOut.hlt O2)
        module PR = PWW.Run ci θ a₀ M (λ q → ne-u xlt q) using (Ok; hw; hwQ-id; ldR; okNil; okP)
        module RO = H.Run.Of θ ci a₀ M PR.hw (λ q v e l → e l) PR.Ok PR.ldR PR.okP (λ {q′} {qs′} {e′} {m′} → PR.okNil {q′} {qs′} {e′} {m′}) using (waits-run; module WOut; WOut)
        module WO = RO.WOut using (N; e′; heap; keepE; log; m′; run; stk; tr)
        O3 : RO.WOut 3 qs e₂ m₂ kidsQ pend base
        O3 = RO.waits-run 3 qs wb kidsQ e₂ pend base m₂ (λ q → ne-u xlt q) x≢t ex₂ (λ mm → bndQ (there mm)) (ex₂ , KD.kps e₂ (hpOf m₂) (λ mq → hp₂ (kqs mq)) (λ mq → e₂-hp (there mq)) qs (λ mm → mm) KA) S₂
        e₃ : Env
        e₃ = WO.e′ O3
        m₃ : Mem
        m₃ = WO.m′ O3
        S₃ : Stk a₀ M (stkH (H.pushH ci qs kidsQ pend) ++ base) m₃
        S₃ = WO.stk O3
        ex₃ : e₃ x ≡ just (cellPtr ci)
        ex₃ = trans (WO.keepE O3 x (λ q → ne-u xlt q) x≢t) ex₂
        -- the first child's hole into `h`
        hw : W
        hw = addrPtr ci (cellOff wC p)
        e₄ : Env
        e₄ = set e₃ h hw
        m₄ : Mem
        m₄ = ldM m₃ (cellPtr ci) hw
        S₄ : Stk a₀ M (stkH (H.pushH ci qs kidsQ pend) ++ base) m₄
        S₄ = stk-same S₃ refl (λ _ _ → refl) (Stk.hlt S₃)
        ex₄ : e₄ x ≡ just (cellPtr ci)
        ex₄ = trans (set-miss e₃ h hw x x≢h) ex₃
        w : W
        w = treeW θ vp
        -- the first child into `x`
        kp₄ : AW.KidOK x e₄ (hpOf m₄) ci θ p (vp , 0)
        kp₄ = by (KD.kidP e₄ (hpOf m₄) vp 0 (here refl)
                (λ b → trans (PR.hwQ-id qs kidsQ (hpOf m₂) _ ▸ WO.heap O3 _) (hp₂ kp b))
                (λ b → trans (set-miss e₃ h hw _ (fl-h (src p))) (trans (WO.keepE O3 _ (ufl (here refl) b) (fl≢t (src p))) (e₂-hp (here refl) b))) hp (src p ≡ᵇ p) refl)
          where
            by : KidP e₄ (hpOf m₄) ci θ p (vp , 0) → AW.KidOK x e₄ (hpOf m₄) ci θ p (vp , 0)
            by (inj₁ (b , hq)) = inj₁ (ck-ld x p b , hq)
            by (inj₂ (b , _ , hq)) = inj₂ (flds + src p , ck-mv x p b , fl-x (src p) , hq)
        KP = AW.kstep x ci θ p vp 0 (brt x popL [] 1 []) e₄ m₄ ex₄ kp₄ S₄
        e₅ : Env
        e₅ = set e₄ x w
        m₅ : Mem
        m₅ = proj₁ KP
        SM₅ : Same m₃ m₅
        SM₅ = record { s-heap = λ l → Same.s-heap (proj₁ (proj₂ (proj₂ KP))) l ; s-log = Same.s-log (proj₁ (proj₂ (proj₂ KP))) }
        S₅ : Stk a₀ M (stkH (H.pushH ci qs kidsQ pend) ++ base) m₅
        S₅ = proj₁ (proj₂ (proj₂ (proj₂ KP)))
        σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ : VState
        σ₀ = vstate frm bl (ldsC x flds wC (Rl ++ Rm) (seqI wcode (H.wts 3 qs))) e₀ m st
        σ₁ = vstate frm bl (seqI wcode (H.wts 3 qs)) e₁ m₁ st
        σ₂ = vstate frm bl (H.wts 3 qs) e₂ m₂ st
        σ₃ = vstate frm bl stepP e₃ m₃ st
        σ₄ = vstate frm bl (ckI x p ⨾ brt x popL [] 1 []) e₄ m₄ st
        σ₅ = vstate frm bl (brt x popL [] 1 []) e₅ m₅ st
        σ₆ = vstate frm bl (if isNil vp then popC else testC) e₅ m₅ st
        L3 : stepS P σ₃ ≡ σ₄
        L3 = vaddr-step frm bl (ckI x p ⨾ brt x popL [] 1 []) st h x ci (cellOff wC p) e₃ m₃ ex₃
               (ltb (cellOff wC p) _ (subst (cellOff wC p <_) (sym (bs-of S₃ (serial ci))) (bndQ (here refl)))) (Stk.hlt S₃)
        L4 : stepS P σ₄ ≡ σ₅
        L4 = proj₁ (proj₂ KP)
        jmp-if : ∀ b → (if b then jumpS σ₅ popL [] else jumpS σ₅ 1 []) ≡ vstate frm bl (if b then popC else testC) e₅ m₅ st
        jmp-if true  = jump-eq σ₅ popL [] bp refl
        jmp-if false = jump-eq σ₅ 1 [] bh refl
        R3 : stepsS P 3 σ₃ ≡ σ₆
        R3 = step+ 2 σ₃ σ₄ L3 (step+ 1 σ₄ σ₅ L4 (step+ 0 σ₅ σ₆ (trans (brt-step frm bl st x popL [] 1 [] e₅ m₅ (set-hit e₄ x w) (tag-tree θ vp) (Stk.hlt S₅)) (jmp-if (isNil vp))) refl))
        T3 : Tr 3 σ₃
        T3 = tr-3 σ₃ σ₄ σ₅ L3 L4 (λ _ → Data.Unit.Base.tt) (proj₂ (proj₂ (proj₂ (proj₂ KP)))) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ()))
        RUN : stepsS P (LOut.N O1 + (W′.WOut.N O2 + (WO.N O3 + 3))) σ₀ ≡ σ₆
        RUN = steps-∘ (LOut.N O1) (W′.WOut.N O2 + (WO.N O3 + 3)) σ₀ σ₁ σ₆ (LOut.run O1)
                (steps-∘ (W′.WOut.N O2) (WO.N O3 + 3) σ₁ σ₂ σ₆ (W′.WOut.run O2) (steps-∘ (WO.N O3) 3 σ₂ σ₃ σ₆ (WO.run O3) R3))
        TR : Tr (LOut.N O1 + (W′.WOut.N O2 + (WO.N O3 + 3))) σ₀
        TR = tr-+ (LOut.tr O1) (subst (Tr (W′.WOut.N O2 + (WO.N O3 + 3))) (sym (LOut.run O1))
               (tr-+ (W′.WOut.tr O2) (subst (Tr (WO.N O3 + 3)) (sym (W′.WOut.run O2)) (tr-+ (WO.tr O3) (subst (Tr 3) (sym (WO.run O3)) T3)))))
