-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneKept — plan 0.159, the other tree walks, prune B P3c: ★★ A KEPT NODE'S RUN,
-- from its test to the pop. The test on to the node block (`PruneBody.PB.Run.TK.test-kept`), the node block
-- (`PruneNode.PN.Node.node-run`), the first child's run (`IH1`, in its hole the node's first child field) and the pushed
-- holes' (`IH2`), each a module's parameter (`M1`, `M2`, `M3`: the runs named, their results small). The node's cell
-- then holds its words as written and in each child field that child's answer word (`HoleFill.HF.H.upd`); its hole,
-- untouched, its own word: the answer (`PMeaning.m-node`). The first child's answer kept through the pushed ones' frees
-- (`FrameAt.FA.vv-at`). The heap moves only at the hole and the tree's blocks, the marks only at those blocks.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
import Data.List.Relation.Unary.AllPairs
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional
import Data.List.Relation.Binary.Permutation.Propositional.Properties
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
import Data.Maybe.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Sum.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.PruneKept (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; serial; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; uniq-↭; uniq-l; uniq-hd; sep; uniqR)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈; in-has)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (kids-uniq; kids-in)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (find; walk; walk-↭)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM; mp; inL; inR)
open import Once.LinCore.VCode.Arm.TreeWrite.HoleFill fmt ans bw using (off-inj; module HF)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneBody fmt ans bw using (miss-or; miss-sub)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.NodeOwn
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts
import Once.LinCore.VCode.Arm.TreeWrite.PruneSetup
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Arm.TreeWrite.PruneBody
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Sim.FrameAt
import Once.LinCore.VCode.Trace.Residue

private
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭; map⁺; ↭-length; ∈-resp-↭)
  module MP = Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-map⁺)

module PK {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeOwn.NO fmt ans bw {FS} U ncty wordOf ldConst fr P using (size-enterN)
  open Once.LinCore.VCode.Sim.FrameAt.FA fmt ans bw {FS} U wordOf using (FrmAt; vv-at)
  open Lowering U ncty using (readsF; cellOff; module TreeNames; module TreeWrite)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneSetup.PS fmt ans bw {FS} U ncty wordOf ldConst fr P using (PSetup)

  module Run (C : Code) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (S : PSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open Code C
    open PSetup S
    open Loop C frm bl st θ hp₀ al₀ using (hpOf; Agr; Nd; module NodeAt)
    open SM fG using (sz; szL; szs; szs-↭)
    open SlotsOf {G} using (T)
    open SM.LayerSem LS using (kidsN; syms; kids-len; sz-kids)
    open TCs fG using (cs; csL; css; css-↭)
    open TreeNames x using (t; l; r; flds)
    open TreeWrite x wC p qs fs using (h; kid; src; moved)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; Pend; stkH)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil; pushK; KidsAt; ka-walk)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV; n; ks)
    open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘)
    open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (szs-pushK; pushK-all; pushK-nd; pushK-back; css-pushK)
    module BR = Once.LinCore.VCode.Arm.TreeWrite.PruneBody.PB.Run fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀ using (KT; ka-at; ka-hd; ka-mv; ka-tl; srcIn; tr-∘; utl; xlt; module At; module KT; module NN; module OR; module TK)
    open BR using (KT; module KT; module TK; module NN; module OR; xlt; srcIn; ka-mv; ka-at; ka-hd; ka-tl; utl; tr-∘)
    open OR using (popC; testC)
    open NN using (NOut; module NOut; node-run)

    module At (θ′ : Id → ℕ) {B : LTy} (ansOf : MV T × ℕ → MV B) (ansW : MV T × ℕ → W) (Good : MV T × ℕ → Set)
              (Mn : Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning fmt ans bw {FS} U ncty wordOf ldConst fr P
                      C frm bl st θ hp₀ al₀ tst inr θ′ ansOf ansW Good)
              (a₀ : AllocState {FS}) (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
              (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) where
      open Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning Mn
      module BA = BR.At θ′ ansOf ansW Good Mn a₀ size csK using (ansW-ident; look; w-nil′; module KW; module OA)
      open BA using (module OA; module KW; w-nil′; ansW-ident; look)
      open OA using (AnsV; HoleI; module HoleI; Out; module Out; RT; RL)

      -- ★ a kept node at its hole, with the runs below it
      record BodyIn : Set where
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
          sdk : m-sd i pv nv gd ≡ inr
          kp  : MV T × ℕ
          kq  : List (MV T × ℕ)
          kN  : kidsN pv nv ≡ kp ∷ kq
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

      -- ★ a kept node from its node block, its test run already (at the root: no hole, the answer kept in `m`)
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
          sdk : m-sd i pv nv gd ≡ inr
          kp  : MV T × ℕ
          kq  : List (MV T × ℕ)
          kN  : kidsN pv nv ≡ kp ∷ kq
          m   : Mem
          M   : ℕ → Bool
          rs  : List W
          U0  : Unique (map θ (cs (mmu i (minr pv))))
          ag  : Agr (cs (mmu i (minr pv))) m
          mf  : All (λ b → M b ≡ false) (map θ (cs (mmu i (minr pv))))
          -- the test's run: its names and memory, the heap as it was
          e₁  : Env
          m₁  : Mem
          heap₁ : ∀ hl → hpOf m₁ hl ≡ hpOf m hl
          St₁ : Stk a₀ M rs m₁
          xE₁ : e₁ x ≡ just (cellPtr (place θ i))
          got₁ : ∀ {j} → j ∈ readsF tst [] → e₁ (flds + j) ≡ just (NodeAt.ND.H vvp at nv j)
          rt  : RT f
          rl  : ∀ L → RL f L

      module Node (I : NodeIn) where
        open NodeIn I
        vn : MV T × ℕ
        vn = mmu i (minr pv) , nv
        ci : Id
        ci = place θ i
        module NA = NodeAt vvp at nv using (module ND; module WS)
        ok = m-ok vvp at nv gd sdk
        wrm : List (ℕ × W)
        wrm = NA.WS.wrs ok ++ NA.WS.mvW NA.WS.mvI
        -- the walked children: field `q` holds the child at `src q`
        Wk kws : List (MV T × ℕ)
        Wk = walk kp (p ∷ qs) (kp ∷ kq) (map src (p ∷ qs))
        kws = walk kp (p ∷ qs) (kp ∷ kq) (map src qs)
        kw : MV T × ℕ
        kw = find kp (p ∷ qs) (kp ∷ kq) (src p)
        UPQ : Unique (p ∷ qs)
        UPQ = subst Unique (sym kE) (kids-uniq G 0)
        UQ : Unique qs
        UQ = utl UPQ
        lenK : length (p ∷ qs) ≡ length (kp ∷ kq)
        lenK = trans (cong length kE) (trans (kids-len pv nv) (cong length kN))
        WP : Wk ↭ kp ∷ kq
        WP = walk-↭ kp (p ∷ qs) (kp ∷ kq) (map src (p ∷ qs)) UPQ lenK perm
        lenQ : length qs ≡ length kws
        lenQ = Data.Nat.Properties.suc-injective (trans lenK (sym (PP′.↭-length WP)))
        A Bq : List Id
        A = cs (proj₁ kw)
        Bq = css kws
        CK : csL fG pv ↭ A ++ Bq
        CK = ↭-trans (↭-reflexive (trans (csK pv nv) (cong css kN))) (css-↭ (↭-sym WP))
        CKi : i ∷ csL fG pv ↭ i ∷ (A ++ Bq)
        CKi = Data.List.Relation.Binary.Permutation.Propositional.prep i CK
        U0′ : Unique (θ i ∷ map θ (A ++ Bq))
        U0′ = uniq-↭ U0 (PP′.map⁺ θ CKi)
        NI : All (λ b → ¬ θ i ≡ b) (map θ (A ++ Bq))
        NI = uniq-hd U0′
        UAB : Unique (map θ A ++ map θ Bq)
        UAB = mp θ A Bq (utl U0′)
        inCs : ∀ {b} → b ∈ map θ (i ∷ (A ++ Bq)) → b ∈ map θ (cs (mmu i (minr pv)))
        inCs bm = PP′.∈-resp-↭ (PP′.map⁺ θ (↭-sym CKi)) bm
        inA : ∀ {b} → b ∈ map θ A → b ∈ map θ (cs (mmu i (minr pv)))
        inA bm = inCs (there (inL θ A Bq bm))
        inB : ∀ {b} → b ∈ map θ Bq → b ∈ map θ (cs (mmu i (minr pv)))
        inB bm = inCs (there (inR θ A Bq bm))
        niA : ∀ {b} → b ∈ map θ A → ¬ θ i ≡ b
        niA bm = Data.List.Relation.Unary.All.lookup NI (inL θ A Bq bm)
        niB : ∀ {b} → b ∈ map θ Bq → ¬ θ i ≡ b
        niB bm = Data.List.Relation.Unary.All.lookup NI (inR θ A Bq bm)
        mfAll : All (λ b → M b ≡ false) (map θ (i ∷ (A ++ Bq)))
        mfAll = PP′.All-resp-↭ (PP′.map⁺ θ CKi) mf
        mfi : M (θ i) ≡ false
        mfi = Data.List.Relation.Unary.All.head mfAll
        mfAB : ∀ {b} → b ∈ map θ (A ++ Bq) → M b ≡ false
        mfAB bm = Data.List.Relation.Unary.All.lookup (Data.List.Relation.Unary.All.tail mfAll) bm
        -- the node's cell read as the walk began
        agI : ∀ k → hpOf m (cellLoc ci k) ≡ hp₀ (cellLoc ci k)
        agI k = ag _ (here refl)
        KAll = NA.ND.kids-at p qs kE (kids-len pv nv)
        KA : KidsAt hp₀ ci θ wC (p ∷ qs) (kp ∷ kq)
        KA = subst (KidsAt hp₀ ci θ wC (p ∷ qs)) kN (proj₁ KAll)
        TVs : All (TV θ hp₀ al₀) Wk
        TVs = PP′.All-resp-↭ (↭-sym WP) (subst (All (TV θ hp₀ al₀)) kN (proj₂ KAll))
        GL : All Good Wk
        GL = PP′.All-resp-↭ (↭-sym WP) (subst (All Good) kN (m-kids i pv nv gd))
        KAw : KidsAt hp₀ ci θ wC (map src (p ∷ qs)) Wk
        KAw = ka-walk (map src (p ∷ qs)) KA (λ ym → PP′.∈-resp-↭ perm ym)
        cw : AllocState.block-size al₀ (θ i) ≡ cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))
        cw = proj₁ (proj₂ lb)
        kB0 : ∀ {q} → q ∈ p ∷ qs → cellOff wC q < AllocState.block-size a₀ (θ i)
        kB0 qm = subst (cellOff wC _ <_) (sym (trans (size (θ i)) cw)) (m-kB qm)

        bs₁ : ∀ y → AllocState.block-size (Mem.alloc m₁) y ≡ AllocState.block-size al₀ y
        bs₁ y = trans (cong (λ a → AllocState.block-size a y) (Stk.al St₁)) (trans (size-enterN {G} (length rs) a₀ y) (size y))
        KAm₁ : KidsAt (hpOf m₁) ci θ wC (map src (p ∷ qs)) Wk
        KAm₁ = ka-at (λ k → trans (heap₁ _) (agI k)) KAw

        -- ★ the node block
        L : List Pend
        L = NN.PWW.H.pushH ci qs kws []
        hR : ∀ {k} → k ∈ R → k ∈ Rl ⊎ e₁ (flds + k) ≡ just (NA.ND.H k)
        hR km = Data.Sum.Base.map (subst (_ ∈_) (sym rlE)) got₁ (miss-or (readsF tst []) R km)
        fa₀ : ∀ {j} → j ∈ Rl ++ moved → hpOf m₁ (cellLoc ci (cellOff wC j)) ≡ just (NA.ND.H j)
        fa₀ {j} jm = trans (heap₁ _) (trans (agI _) (Data.Sum.Base.[ (λ m′ → NA.ND.hO (rown (miss-sub (readsF tst []) R (subst (_ ∈_) rlE m′))))
                                                              , (λ m′ → NA.ND.hW (mvlt m′)) ]′ (MP.∈-++⁻ Rl jm)))
        O : NOut nodeC e₁ m₁ popC testC (proj₁ kw) θ ci a₀ M (stkH L ++ rs) (λ hp → NA.WS.wrH hp wrm)
        O = subst (λ c → NOut c e₁ m₁ popC testC (proj₁ kw) θ ci a₀ M (stkH L ++ rs) (λ hp → NA.WS.wrH hp wrm)) (sym nodeE)
              (node-run ci NA.ND.H R Rl moved (syms pv nv) NA.ND.sym-ok rown (λ jm → MP.∈-map⁺ src jm) mvlt ws ok c₀ goE flc flu wb popC testC bp b1
                 kidP kidQ e₁ m₁ θ {a₀} {M} [] rs kws (proj₁ kw) xE₁ hR fa₀
                 (trans (cong (λ a → AllocState.freed a (θ i)) (Stk.al St₁)) mfi)
                 (λ mem → subst (cellOff wC _ <_) (sym (trans (bs₁ (θ i)) cw)) (m-bnd mem))
                 (λ mem → subst (cellOff wC _ <_) (sym (trans (bs₁ (θ i)) cw)) (mvB mem))
                 kB0 (ka-tl KAm₁) (ka-hd KAm₁) St₁)
        m₂ : Mem
        m₂ = NOut.m′ O
        -- the node's writes miss every other block
        wmiss : ∀ hl → ¬ ref-of {FS} hl ≡ θ i → hpOf m₂ hl ≡ hpOf m hl
        wmiss hl ne = trans (NOut.heap O hl) (trans (NA.WS.wrH-miss (hpOf m₁) wrm hl (λ _ eq → ne (sym (cong (ref-of {FS}) eq)))) (heap₁ hl))
        kidsrc : ∀ {k} → k ∈ p ∷ qs → hpOf m₁ (cellLoc ci (cellOff wC (src k))) ≡ just (NA.ND.H (src k))
        kidsrc km = trans (heap₁ _) (trans (agI _) (NA.ND.hW (proj₂ (kids-in G 0 (subst (src _ ∈_) kE (srcIn km))))))
        slotW : ∀ {q} → q ∈ p ∷ qs → hpOf m₂ (cellLoc ci (cellOff wC q)) ≡ hpOf m₁ (cellLoc ci (cellOff wC (src q)))
        slotW qm = trans (NOut.heap O _) (NA.WS.kid-src-at ok (hpOf m₁) UPQ kidsrc qm (in-has qm))
        hole₁ : HeapLocation
        hole₁ = cellLoc ci (cellOff wC p)
        KA₂ : KidsAt (hpOf m₂) ci θ wC qs kws
        KA₂ = ka-mv qs kws (λ qm → slotW (there qm)) (ka-tl KAm₁)
        p≢ : ∀ {q} → q ∈ qs → ¬ cellLoc ci (cellOff wC q) ≡ hole₁
        p≢ qm e = Data.List.Relation.Unary.All.lookup (uniq-hd UPQ) qm (sym (off-inj {U} {ncty} wC _ p (cong HeapLocation.heap-offset e)))
        module HL′ = HF.H {FS} U ncty wordOf ldConst fr P {G} frm bl st x x u t wC NN.stepP NN.PWW.ldP ci using (fst-pushH; hc-pushH; holes-pushH; uniq-pushH; upd)
        HLq : ∀ {hl} → hl ∈ map proj₂ L → Σ ℕ λ q → q ∈ qs × (hl ≡ cellLoc ci (cellOff wC q))
        HLq lm = Data.Sum.Base.[ (λ r′ → r′) , (λ ()) ]′ (HL′.holes-pushH qs kws [] lm)
        refL : ∀ {hl} → hl ∈ map proj₂ L → ref-of {FS} hl ≡ θ i
        refL lm = let (q , qm , e) = HLq lm in cong (ref-of {FS}) e
        FST : map proj₁ L ≡ pushK kws []
        FST = HL′.fst-pushH qs kws [] lenQ
        PK′ : css (map proj₁ L) ↭ Bq
        PK′ = ↭-trans (↭-reflexive (cong css FST)) (↭-trans (css-pushK kws []) (↭-reflexive (Data.List.Properties.++-identityʳ Bq)))
        inBL : ∀ {b} → b ∈ map θ (css (map proj₁ L)) → b ∈ map θ Bq
        inBL bm = PP′.∈-resp-↭ (PP′.map⁺ θ PK′) bm
        allL : ∀ {Q : MV T × ℕ → Set} → All Q kws → All (λ pd → Q (proj₁ pd)) L
        allL {Q} aq = Data.List.Relation.Unary.All.Properties.map⁻ (subst (All Q) (sym FST) (pushK-all kws [] aq []))
        LE : sz (proj₁ kw) + szs kws ≤ f
        LE = subst (_≤ f) (trans (sz-kids pv nv) (trans (cong szs kN) (szs-↭ (↭-sym WP)))) le
        HI₁ : HoleI M m₂ (kw , hole₁)
        HI₁ = record { hi = ci ; hk = cellOff wC p ; he = refl ; fz = mfi ; lt = kB0 (here refl) ; hc = trans (slotW (here refl)) (ka-hd KAm₁) }

        module M1 (IH1 : Out (if isNil (proj₁ kw) then popC else testC) (NOut.e′ O) m₂ M (stkH L ++ rs) (hole₁ ∷ []) A
                             (λ hp M′ → (hp hole₁ ≡ just (ansW kw)) × AnsV hp M′ kw)) where
          m₃ : Mem
          m₃ = Out.m′ IH1
          M₁ : ℕ → Bool
          M₁ = Out.M′ IH1
          -- (the node's block is not the first child's)
          off₁i : ∀ hl → ref-of {FS} hl ≡ θ i → ¬ hl ≡ hole₁ → hpOf m₃ hl ≡ hpOf m₂ hl
          off₁i hl e ne = Out.off IH1 hl (λ { (here e′) → ne e′ ; (there ()) }) (λ bm → niA bm (sym e))
          M₁i : M₁ (θ i) ≡ false
          M₁i = trans (Out.mM IH1 (θ i) (λ bm → niA bm refl)) mfi
          HIL : All (HoleI M₁ m₃) L
          HIL = Data.List.Relation.Unary.All.tabulate (λ {pd} pm → mk pd pm (MP.∈-map⁺ proj₂ pm))
            where
              HC₂ = HL′.hc-pushH θ qs kws [] KA₂ []
              mk : ∀ pd → pd ∈ L → proj₂ pd ∈ map proj₂ L → HoleI M₁ m₃ pd
              mk pd pm lm = let (q , qm , e) = HLq lm in record
                { hi = ci ; hk = cellOff wC q ; he = e ; fz = M₁i ; lt = kB0 (there qm)
                ; hc = trans (off₁i (proj₂ pd) (trans (cong (ref-of {FS}) e) refl) (λ e′ → p≢ qm (trans (sym e) e′)))
                             (Data.List.Relation.Unary.All.lookup HC₂ pm) }
          hoffL : All (λ pd → All (λ b → ¬ ref-of {FS} (proj₂ pd) ≡ b) (map θ (css (map proj₁ L)))) L
          hoffL = Data.List.Relation.Unary.All.tabulate (λ {pd} pm → Data.List.Relation.Unary.All.tabulate (λ bm e →
                    niB (inBL bm) (trans (sym (refL (MP.∈-map⁺ proj₂ pm))) e)))
          ag₃ : Agr (css (map proj₁ L)) m₃
          ag₃ hl hm = let hb = inBL hm in
            trans (Out.off IH1 hl (λ { (here e) → niB hb (sym (cong (ref-of {FS}) e)) ; (there ()) }) (λ ha → sep (map θ A) UAB ha hb refl))
                  (trans (wmiss hl (λ eq → niB hb (sym eq))) (ag hl (inB hb)))
          mfL : All (λ b → M₁ b ≡ false) (map θ (css (map proj₁ L)))
          mfL = Data.List.Relation.Unary.All.tabulate (λ {b} bm → trans (Out.mM IH1 b (λ ba → sep (map θ A) UAB ba (inBL bm) refl))
                                                                         (mfAB (inR θ A Bq (inBL bm))))
          ULq : Unique (map θ (css (map proj₁ L)))
          ULq = uniq-↭ (uniqR (map θ A) UAB) (PP′.map⁺ θ (↭-sym PK′))
          UHL : Unique (map proj₂ L)
          UHL = HL′.uniq-pushH qs kws [] UQ [] Data.List.Relation.Unary.AllPairs.[]
          le₂ : szs (map proj₁ L) ≤ f
          le₂ = subst (_≤ f) (sym (trans (cong szs FST) (trans (szs-pushK kws []) (Data.Nat.Properties.+-identityʳ (szs kws)))))
                  (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs kws) (sz (proj₁ kw))) LE)
          NdL : All (λ pd → Nd (proj₁ pd)) L
          NdL = Data.List.Relation.Unary.All.Properties.map⁻ (subst (All Nd) (sym FST) (pushK-nd kws [] []))

          module M2 (IH2 : Out popC (Out.e′ IH1) m₃ M₁ rs (map proj₂ L) (css (map proj₁ L))
                               (λ hp M′ → All (λ pd → (hp (proj₂ pd) ≡ just (ansW (proj₁ pd))) × AnsV hp M′ (proj₁ pd)) L)) where
            m₄ : Mem
            m₄ = Out.m′ IH2
            M₂ : ℕ → Bool
            M₂ = Out.M′ IH2
            h₄ : Heap
            h₄ = hpOf m₄
            -- (the node's block is none of the pushed trees')
            off₂i : ∀ hl → ref-of {FS} hl ≡ θ i → ¬ hl ∈ map proj₂ L → h₄ hl ≡ hpOf m₃ hl
            off₂i hl e nm = Out.off IH2 hl nm (λ bm → niB (inBL bm) (sym e))
            M₂i : M₂ (θ i) ≡ false
            M₂i = trans (Out.mM IH2 (θ i) (λ bm → niB (inBL bm) refl)) M₁i
            HP : h₄ hole₁ ≡ just (ansW kw)
            HP = trans (off₂i hole₁ refl (λ lm → let (q , qm , e) = HLq lm in p≢ qm (sym e))) (proj₁ (Out.got IH1))
            KEEPq : ∀ {q} → q ∈ qs → ¬ cellLoc ci (cellOff wC q) ∈ map proj₂ L → h₄ (cellLoc ci (cellOff wC q)) ≡ hpOf m₂ (cellLoc ci (cellOff wC q))
            KEEPq qm nm = trans (off₂i _ refl nm) (off₁i _ refl (p≢ qm))
            KWall : KW.KidsW h₄ ci wC ansW (p ∷ qs) Wk
            KWall = KW.kw∷ HP (proj₁ (HL′.upd θ ansW w-nil′ qs kws [] UQ [] KA₂ KEEPq (Data.List.Relation.Unary.All.map proj₁ (Out.got IH2))))
            UK : Unique (map θ (css (kidsN pv nv)))
            UK = subst (λ X → Unique (map θ X)) (csK pv nv) (utl U0)
            inK : ∀ {kv} → kv ∈ Wk → kv ∈ kidsN pv nv
            inK km = subst (_ ∈_) (sym kN) (PP′.∈-resp-↭ WP km)
            -- ★ a child field: the answer word of the child whose word stood at its source
            kidSlot : ∀ {q kv} → kid q ≡ true → kv ∈ kidsN pv nv → hp₀ (cellLoc ci (cellOff wC (src q))) ≡ just (treeW θ (proj₁ kv))
                    → h₄ (cellLoc ci (cellOff wC q)) ≡ just (ansW kv)
            kidSlot {q} {kv} kq km hs = let (kv′ , km′ , a′ , w′) = look KWall KAw (has-∈ (p ∷ qs) q kq) in
              trans a′ (cong just (ansW-ident (inK km′) km UK (Data.Maybe.Properties.just-injective (trans (sym w′) hs))))
            noKid : ∀ {j q} → kid j ≡ false → q ∈ p ∷ qs → ¬ j ≡ q
            noKid kj qm refl = ft (trans (sym kj) (in-has qm))
              where
                ft : false ≡ true → Data.Empty.⊥
                ft ()
            -- ★ a word field: as the node block wrote it
            hEw : ∀ j → kid j ≡ false → h₄ (cellLoc ci (cellOff wC j)) ≡ NA.WS.wrH hp₀ wrm (cellLoc ci (cellOff wC j))
            hEw j kj = trans (off₂i _ refl (λ lm → let (q , qm , e) = HLq lm in noKid kj (there qm) (off-inj {U} {ncty} wC j q (cong HeapLocation.heap-offset e))))
                         (trans (off₁i _ refl (λ e → noKid kj (here refl) (off-inj {U} {ncty} wC j p (cong HeapLocation.heap-offset e))))
                                (trans (NOut.heap O _) (NA.WS.wrH-pt wrm _ (trans (heap₁ _) (agI _)))))
            lbA : LiveB (record al₀ { freed = M₂ }) (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)))
            lbA = M₂i , cw , proj₁ (proj₂ (proj₂ lb)) , proj₂ (proj₂ (proj₂ lb))
            -- the first child's answer, its blocks apart from the pushed trees'
            fra : ∀ j → θ′ j ∈ map θ A → FrmAt (hpOf m₃) h₄ (record al₀ { freed = M₁ }) (record al₀ { freed = M₂ }) (θ′ j)
            fra j bm = record
              { h-at = λ hl e → Out.off IH2 hl (λ lm → niA bm (trans (sym (refL lm)) e))
                                  (λ bl′ → sep (map θ A) UAB (subst (_∈ map θ A) (sym e) bm) (inBL bl′) refl)
              ; s-at = refl
              ; f-at = trans (Out.mM IH2 (θ′ j) (λ bl′ → sep (map θ A) UAB bm (inBL bl′) refl))
              ; n-at = λ z → z }
            a1 : AnsV h₄ M₂ kw
            a1 = vv-at (λ j c1 t1 → fra j (m-cells kw (Data.List.Relation.Unary.All.head GL) j c1 t1)) (proj₂ (Out.got IH1))
            aq : All (AnsV h₄ M₂) kws
            aq = proj₁ (pushK-back (λ j nv′ g → m-nil j nv′ h₄ (record al₀ { freed = M₂ }) g) kws [] (Data.List.Relation.Unary.All.tail GL)
                          (subst (All (AnsV h₄ M₂)) FST (Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.map proj₂ (Out.got IH2)))))
            ANS : AnsV h₄ M₂ vn
            ANS = subst (λ w → VV (θ′ , h₄ , record al₀ { freed = M₂ }) (ansOf vn) (w ∷ [])) (sym (w-kept i pv nv gd sdk))
                    (m-node vvp at nv gd sdk h₄ (record al₀ { freed = M₂ }) lbA hEw kidSlot
                       (subst (All (AnsV h₄ M₂)) (sym kN) (PP′.All-resp-↭ WP (a1 ∷ aq))))
            σ₁ σ₂ σ₃ σ₄ : VState
            σ₁ = vstate frm bl nodeC e₁ m₁ st
            σ₂ = vstate frm bl (if isNil (proj₁ kw) then popC else testC) (NOut.e′ O) m₂ st
            σ₃ = vstate frm bl popC (Out.e′ IH1) m₃ st
            σ₄ = vstate frm bl popC (Out.e′ IH2) m₄ st
            NS : ℕ
            NS = NOut.N O + (Out.N IH1 + Out.N IH2)
            RUN : stepsS P NS σ₁ ≡ σ₄
            RUN = steps-∘ (NOut.N O) _ σ₁ σ₂ σ₄ (NOut.run O) (steps-∘ (Out.N IH1) (Out.N IH2) σ₂ σ₃ σ₄ (Out.run IH1) (Out.run IH2))
            TR : Tr NS σ₁
            TR = tr-∘ (NOut.N O) _ σ₁ σ₂ (NOut.run O) (NOut.tr O) (tr-∘ (Out.N IH1) (Out.N IH2) σ₂ σ₃ (Out.run IH1) (Out.tr IH1) (Out.tr IH2))
            inN : ∀ {hl} → ref-of {FS} hl ≡ θ i → ref-of {FS} hl ∈ map θ (cs (mmu i (minr pv)))
            inN e = subst (_∈ map θ (cs (mmu i (minr pv)))) (sym e) (here refl)
            res : Out nodeC e₁ m₁ M rs [] (cs (mmu i (minr pv))) (λ hp M′ → AnsV hp M′ vn)
            res = record
              { N = NS ; e′ = Out.e′ IH2 ; m′ = m₄ ; run = RUN
              ; keepE = λ y lt nt nx nh nl nr → trans (Out.keepE IH2 y lt nt nx nh nl nr)
                          (trans (Out.keepE IH1 y lt nt nx nh nl nr) (NOut.keepE O y lt nt nx nh))
              ; M′ = M₂
              ; mM = λ y ny → trans (Out.mM IH2 y (λ bm → ny (inB (inBL bm)))) (Out.mM IH1 y (λ bm → ny (inA bm)))
              ; off = λ hl nh nr → trans (Out.off IH2 hl (λ lm → nr (inN {hl} (refL lm))) (λ bm → nr (inB (inBL bm))))
                                     (trans (Out.off IH1 hl (λ { (here e) → nr (inN {hl} (cong (ref-of {FS}) e)) ; (there ()) }) (λ bm → nr (inA bm)))
                                            (trans (wmiss hl (λ e → nr (inN {hl} e))) (sym (heap₁ hl))))
              ; got = ANS ; stk = Out.stk IH2
              ; log = trans (Out.log IH2) (trans (Out.log IH1) (NOut.log O))
              ; tr = TR }

          res : Out nodeC e₁ m₁ M rs [] (cs (mmu i (minr pv))) (λ hp M′ → AnsV hp M′ vn)
          res = M2.res (rl L rs le₂ (allL (Data.List.Relation.Unary.All.tail TVs)) (allL (Data.List.Relation.Unary.All.tail GL)) NdL
                          (Out.e′ IH1) m₃ M₁ ULq UHL HIL hoffL ag₃ mfL (Out.stk IH1))

        res : Out nodeC e₁ m₁ M rs [] (cs (mmu i (minr pv))) (λ hp M′ → AnsV hp M′ vn)
        res = M1.res (rt kw (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz (proj₁ kw)) (szs kws)) LE)
                        (Data.List.Relation.Unary.All.head TVs) (Data.List.Relation.Unary.All.head GL) (NOut.e′ O) m₂ M (stkH L ++ rs) (kw , hole₁) refl
                        (uniq-l (map θ A) (map θ Bq) UAB) (Data.List.Relation.Unary.All.tabulate (λ bm → niA bm)) (NOut.xE O) HI₁ (NOut.hE O)
                        (λ hl hm → trans (wmiss hl (λ eq → niA hm (sym eq))) (ag hl (inA hm)))
                        (Data.List.Relation.Unary.All.tabulate (λ bm → mfAB (inL θ A Bq bm))) (NOut.stk O))

      -- ★ a kept node in its hole: the test, on to the node block, then the node's run; the hole untouched, its own word
      module Body (I : BodyIn) where
        open BodyIn I
        vn : MV T × ℕ
        vn = mmu i (minr pv) , nv
        module NA = NodeAt vvp at nv using (module ND)
        agI : ∀ k → hpOf m (cellLoc (place θ i) k) ≡ hp₀ (cellLoc (place θ i) k)
        agI k = ag _ (here refl)
        module TKI = TK (place θ i) NA.ND.H (syms pv nv) NA.ND.sym-ok using (test-kept)
        T₁ : KT nodeC e₀ m NA.ND.H
        T₁ = TKI.test-kept (m-tst i pv nv gd) sdk e₀ m ex (λ ow → trans (agI _) (NA.ND.hO ow)) (Stk.hlt St)
        heap₁ : ∀ hl → hpOf (KT.m′ T₁) hl ≡ hpOf m hl
        heap₁ = Kept.k-heap (KT.kept T₁)
        ND : Out nodeC (KT.e′ T₁) (KT.m′ T₁) M rs [] (cs (mmu i (minr pv))) (λ hp M′ → AnsV hp M′ vn)
        ND = Node.res (record
               { f = f ; i = i ; pv = pv ; nv = nv ; wp = wp ; vvp = vvp ; at = at ; lb = lb ; le = le ; gd = gd ; sdk = sdk
               ; kp = kp ; kq = kq ; kN = kN ; m = m ; M = M ; rs = rs ; U0 = U0 ; ag = ag ; mf = mf
               ; e₁ = KT.e′ T₁ ; m₁ = KT.m′ T₁ ; heap₁ = heap₁
               ; St₁ = stk-same St (Kept.k-al (KT.kept T₁)) (KT.stk T₁) (Kept.k-hlt (KT.kept T₁))
               ; xE₁ = trans (KT.keepE T₁ x xlt) ex ; got₁ = KT.got T₁ ; rt = rt ; rl = rl })
        GOT : hpOf (Out.m′ ND) hl₀ ≡ just (ansW vn)
        GOT = trans (Out.off ND hl₀ (λ ()) (λ bm → Data.List.Relation.Unary.All.lookup hoff bm refl))
                (trans (heap₁ hl₀) (trans (HoleI.hc Hh) (cong just (sym (w-kept i pv nv gd sdk)))))
        σ₀ σ₁ σ₂ : VState
        σ₀ = vstate frm bl testC e₀ m st
        σ₁ = vstate frm bl nodeC (KT.e′ T₁) (KT.m′ T₁) st
        σ₂ = vstate frm bl popC (Out.e′ ND) (Out.m′ ND) st
        res : Out testC e₀ m M rs (hl₀ ∷ []) (cs (mmu i (minr pv))) (λ hp M′ → (hp hl₀ ≡ just (ansW vn)) × AnsV hp M′ vn)
        res = record
          { N = KT.N T₁ + Out.N ND ; e′ = Out.e′ ND ; m′ = Out.m′ ND
          ; run = steps-∘ (KT.N T₁) (Out.N ND) σ₀ σ₁ σ₂ (KT.run T₁) (Out.run ND)
          ; keepE = λ y lt nt nx nh nl nr → trans (Out.keepE ND y lt nt nx nh nl nr) (KT.keepE T₁ y lt)
          ; M′ = Out.M′ ND ; mM = Out.mM ND
          ; off = λ hl nh nr → trans (Out.off ND hl (λ ()) nr) (heap₁ hl)
          ; got = GOT , Out.got ND ; stk = Out.stk ND
          ; log = trans (Out.log ND) (Kept.k-log (KT.kept T₁))
          ; tr = tr-∘ (KT.N T₁) (Out.N ND) σ₀ σ₁ (KT.run T₁) (KT.tr T₁) (Out.tr ND) }
