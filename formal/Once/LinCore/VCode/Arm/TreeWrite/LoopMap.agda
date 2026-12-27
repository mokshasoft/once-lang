-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.LoopMap — plan 0.159, the other tree walks, map B10: ★★ THE OWNED MAP'S LOOP, by
-- fuel, as the owned sum's (`TreeWalk.LoopOwn.LO.Loop`), over a meaning of the node's writes (`LoopSetup.Meaning`):
-- a tree's run from its block to the pop block leaves the heap as it was off the tree's blocks and the tree's answer
-- related there (`run-tree`); the pending trees' runs each theirs (`run-list`). A node's run is its block's
-- (`NodeMap.NM.Node.node-mapG`: the node's own words written and its moved children's, its children pushed, each slot's
-- child the one at its source field: the walked children `Walked.walk`, a permutation of the node's), its first child's, its pushed
-- children's; the blocks apart (`Unique`), so a run's writes miss the node's cell and the trees met before
-- (`FreeKeepsWords.vv-frame`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.AllPairs
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional
import Data.List.Membership.Propositional.Properties
import Data.Sum
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (PW; pw[]; pw∷; find; walk; walk-↭; pw-walk)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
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

module Once.LinCore.VCode.Arm.TreeWrite.LoopMap (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vpop; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (kids-uniq)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; uniq-↭; uniq-l; uniq-hd)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM; sep; uniqR; mp; inL; inR)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeOwn
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Arm.TreeWrite.Waits
import Once.LinCore.VCode.Arm.TreeWrite.Writes
import Once.LinCore.VCode.Arm.TreeWrite.NodeMap
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Trace.Residue

private
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties

module LR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc; At)
  open VRelW {FS} U wordOf using (VV; place; vmuC; vcons)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-+)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeOwn.NO fmt ans bw {FS} U ncty wordOf ldConst fr P using (size-enterN)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (vv-frame)
  open Lowering U ncty using (cellOff; module TreeNames; module TreeWrite)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; Setup; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.Writes.WR fmt ans bw {FS} U ncty wordOf ldConst fr P using (Heap)

  module Run {C : Code} {frm : ℕ} {bl : List (VBlock ℕ)} {st : List Susp} (S : Setup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open Code C
    open Setup S
    open Loop S θ hp₀ al₀
    open SM fG using (sz; szL; szs; szs-↭)
    open SlotsOf {G} using (T)
    open SM.LayerSem LS using (kidsN; syms; kids-len; sz-kids)
    open TCs fG using (cs; csL; css; css-↭)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil; pushK; stkW; KidsAt; ka∷; ka[])
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV; n; ks)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree; steps-∘; pop-runL)
    module NMN = Once.LinCore.VCode.Arm.TreeWrite.NodeMap.NM.Node fmt ans bw {FS} U ncty wordOf ldConst fr P {G} lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀})
                   frm bl st x wC p qs fs n ks popL 1 waitL
    open NMN using (NOut; module NOut; node-mapG)

    module At {B : LTy} (θ′ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (Mn : Meaning θ′ ansOf Good)
              (endL : ℕ) (endC : VCode ℕ)
              (bp : blockAt bl popL ≡ just (vblock [] (vpop x ⨾ brt x endL [] 1 []))) (bh : blockAt bl 1 ≡ just (vblock [] nodeC))
              (be : blockAt bl endL ≡ just (vblock [] endC))
              (wb : Once.LinCore.VCode.Arm.TreeWrite.Waits.AW.Wait.WB fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                      frm bl st x (TreeNames.t x) wC (Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK.ckI fmt bw U ncty x wC p qs fs x p ⨾ brt x popL [] 1 []) (Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK.ckI fmt bw U ncty x wC p qs fs) waitL qs)
              (kidP : TreeWrite.kid x wC p qs fs p ≡ true) (kidQ : ∀ {q} → q ∈ qs → TreeWrite.kid x wC p qs fs q ≡ true)
              (a₀ : AllocState {FS}) (M₀ : ℕ → Bool)
              (live : ∀ y → AllocState.freed al₀ y ≡ false → M₀ y ≡ false)
              (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
              (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) where
      open Meaning Mn

      popC : VCode ℕ
      popC = vpop x ⨾ brt x endL [] 1 []

      AnsV : Heap → MV T × ℕ → Set
      AnsV h vn = VV (θ′ , h , al₀) (ansOf vn) (treeW θ (proj₁ vn) ∷ [])

      -- (a value off blocks none of its tree's is in)
      off-ans : ∀ vn → Good vn → (L : List ℕ) → (∀ {b} → b ∈ map θ (cs (proj₁ vn)) → ¬ b ∈ L)
              → Once.LinCore.VCode.Sim.FreeKeepsWords.F.Off fmt ans bw {FS} U wordOf θ′ (ansOf vn) L
      off-ans vn gd L dj j c1 t1 = Data.List.Relation.Unary.All.tabulate (λ {b} bm eq → dj (m-cells vn gd j c1 t1) (subst (_∈ L) (sym eq) bm))

      uniq-tl : ∀ {a : ℕ} {xs} → Unique (a ∷ xs) → Unique xs
      uniq-tl (_ Data.List.Relation.Unary.AllPairs.∷ u) = u

      ka-hd : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → hp (cellLoc ci (cellOff wC q)) ≡ just (treeW θ (proj₁ vn))
      ka-hd (ka∷ h K) = h

      ka-tl : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → KidsAt hp ci θ wC qs′ ks′
      ka-tl (ka∷ h K) = K

      ka-at : ∀ {hp hp′ ci qs′ ks′} → (∀ k → hp′ (cellLoc ci k) ≡ hp (cellLoc ci k)) → KidsAt hp ci θ wC qs′ ks′ → KidsAt hp′ ci θ wC qs′ ks′
      ka-at q ka[]      = ka[]
      ka-at q (ka∷ h K) = ka∷ (trans (q _) h) (ka-at q K)

      -- (the children at their fields, a fact pointwise: walked as `Walked` walks)
      KP : Heap → Id → ℕ → MV T × ℕ → Set
      KP hp ci q v = hp (cellLoc ci (cellOff wC q)) ≡ just (treeW θ (proj₁ v))

      ka-pw : ∀ {hp ci qs′ ks′} → KidsAt hp ci θ wC qs′ ks′ → PW (KP hp ci) qs′ ks′
      ka-pw ka[]      = pw[]
      ka-pw (ka∷ h K) = pw∷ h (ka-pw K)

      pw-ka : ∀ {hp ci qs′ ks′} → PW (KP hp ci) qs′ ks′ → KidsAt hp ci θ wC qs′ ks′
      pw-ka pw[]      = ka[]
      pw-ka (pw∷ h K) = ka∷ h (pw-ka K)

      tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
      tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

      -- ★ what a run from a block to the pop block gives: the heap as it was off the blocks `Cs`, `Q` of the heap
      record Out (cd : VCode ℕ) (e₀ : Env) (m : Mem) (rs : List W) (Cs : List Id) (Q : Heap → Set) : Set where
        field
          N   : ℕ
          e′  : Env
          m′  : Mem
          run : stepsS P N (vstate frm bl cd e₀ m st) ≡ vstate frm bl popC e′ m′ st
          keepE : ∀ y → y < TreeNames.flds x → ¬ y ≡ TreeNames.t x → ¬ y ≡ x → e′ y ≡ e₀ y
          off : ∀ hl → ¬ ref-of {FS} hl ∈ map θ Cs → hpOf m′ hl ≡ hpOf m hl
          got : Q (hpOf m′)
          stk : Stk a₀ M₀ rs m′
          log : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
          tr  : Tr N (vstate frm bl cd e₀ m st)

      RT : ℕ → Set
      RT f = ∀ (vn : MV T × ℕ) → sz (proj₁ vn) ≤ f → TV θ hp₀ al₀ vn → Good vn → ∀ (e₀ : Env) m rs → Unique (map θ (cs (proj₁ vn)))
           → e₀ x ≡ just (treeW θ (proj₁ vn)) → Agr (cs (proj₁ vn)) m → Stk a₀ M₀ rs m
           → Out (if isNil (proj₁ vn) then popC else nodeC) e₀ m rs (cs (proj₁ vn)) (λ h → AnsV h vn)

      RL : ℕ → List (MV T × ℕ) → Set
      RL f L = ∀ rs → szs L ≤ f → All (TV θ hp₀ al₀) L → All Good L → All Nd L → ∀ (e₀ : Env) m → Unique (map θ (css L)) → Agr (css L) m
             → Stk a₀ M₀ (stkW θ L ++ rs) m → Out popC e₀ m rs (css L) (λ h → All (AnsV h) L)

      -- ★ a node's run: its block (its words written, its children pushed), its first child's run, its pushed children's
      node-body : ∀ f i (pv : MV (LF∙ G T)) nv {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp))
                → VRelW.LiveB {FS} U wordOf al₀ (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
                → szL fG pv ≤ f → ∀ (e₀ : Env) m rs → Unique (map θ (cs (mmu i (minr pv))))
                → e₀ x ≡ just (cellPtr (place θ i)) → Agr (cs (mmu i (minr pv))) m → Stk a₀ M₀ rs m
                → Good (mmu i (minr pv) , nv) → ∀ kp kq → kidsN pv nv ≡ kp ∷ kq → RT f → (∀ L → RL f L)
                → Out nodeC e₀ m rs (cs (mmu i (minr pv))) (λ h → AnsV h (mmu i (minr pv) , nv))
      node-body f i pv nv {wp} vvp at lb le e₀ m rs U0 ex ag St gd kp kq kN rt rl = record
        { N = NN ; e′ = Out.e′ IH2 ; m′ = Out.m′ IH2 ; run = RUN
        ; keepE = λ y lt nt nx → trans (Out.keepE IH2 y lt nt nx) (trans (Out.keepE IH1 y lt nt nx) (NOut.keepE O y lt nt nx)) ; off = OFF ; got = ANS ; stk = Out.stk IH2
        ; log = trans (Out.log IH2) (trans (Out.log IH1) (NOut.log O)) ; tr = TR }
        where
          module NA = NodeAt vvp at nv
          ci : Id
          ci = place θ i
          ok = m-ok vvp at nv
          wr = NA.WS.wrs ok
          src′ : ℕ → ℕ
          src′ = TreeWrite.src x wC p qs fs
          -- ★ the walked children: slot q walks the child at field src q (a map: its own)
          Wk : List (MV T × ℕ)
          Wk = walk kp (p ∷ qs) (kp ∷ kq) (map src′ (p ∷ qs))
          kw : MV T × ℕ
          kw = find kp (p ∷ qs) (kp ∷ kq) (src′ p)
          kws : List (MV T × ℕ)
          kws = walk kp (p ∷ qs) (kp ∷ kq) (map src′ qs)
          lenK : length (p ∷ qs) ≡ length (kp ∷ kq)
          lenK = trans (cong length kE) (trans (kids-len pv nv) (cong length kN))
          WP : Wk ↭ kp ∷ kq
          WP = walk-↭ kp (p ∷ qs) (kp ∷ kq) (map src′ (p ∷ qs)) (subst Unique (sym kE) (kids-uniq G 0)) lenK perm
          A Bq : List Id
          A = cs (proj₁ kw)
          Bq = css kws
          CK : csL fG pv ↭ A ++ Bq
          CK = ↭-trans (↭-reflexive (trans (csK pv nv) (cong css kN))) (css-↭ (↭-sym WP))
          CKi : i ∷ csL fG pv ↭ i ∷ (A ++ Bq)
          CKi = Data.List.Relation.Binary.Permutation.Propositional.prep i CK
          U0′ : Unique (θ i ∷ map θ (A ++ Bq))
          U0′ = uniq-↭ U0 (PP′.map⁺ θ CKi)
          ag′ : Agr (i ∷ (A ++ Bq)) m
          ag′ hl hm = ag hl (PP′.∈-resp-↭ (PP′.map⁺ θ (↭-sym CKi)) hm)
          NI : All (λ b → ¬ θ i ≡ b) (map θ (A ++ Bq))
          NI = uniq-hd U0′
          UAB : Unique (map θ A ++ map θ Bq)
          UAB = mp θ A Bq (uniq-tl U0′)
          -- the node's cell read as the walk began
          agI : ∀ k → hpOf m (cellLoc ci k) ≡ hp₀ (cellLoc ci k)
          agI k = ag _ (here refl)
          KAll = NA.ND.kids-at p qs kE (kids-len pv nv)
          KA : KidsAt hp₀ ci θ wC (p ∷ qs) (kp ∷ kq)
          KA = subst (KidsAt hp₀ ci θ wC (p ∷ qs)) kN (proj₁ KAll)
          AL : All (TV θ hp₀ al₀) Wk
          AL = PP′.All-resp-↭ (↭-sym WP) (subst (All (TV θ hp₀ al₀)) kN (proj₂ KAll))
          GL : All Good Wk
          GL = PP′.All-resp-↭ (↭-sym WP) (subst (All Good) kN (m-kids i pv nv gd))
          KAw : KidsAt hp₀ ci θ wC (map src′ (p ∷ qs)) Wk
          KAw = pw-ka (pw-walk kp (map src′ (p ∷ qs)) (ka-pw KA) (λ ym → PP′.∈-resp-↭ perm ym))
          KAm : KidsAt (hpOf m) ci θ wC (map src′ (p ∷ qs)) Wk
          KAm = ka-at agI KAw
          bs-eq : ∀ y → AllocState.block-size (Mem.alloc m) y ≡ AllocState.block-size al₀ y
          bs-eq y = trans (cong (λ a → AllocState.block-size a y) (Stk.al St)) (trans (size-enterN {G} (length rs) a₀ y) (size y))
          L : List (MV T × ℕ)
          L = pushK kws []
          wrm : List (ℕ × W)
          wrm = wr ++ NA.WS.mvW NA.WS.mvI
          O : NOut nodeC e₀ m popC nodeC (proj₁ kw) θ a₀ M₀ (stkW θ L ++ rs) wrm NA.WS.wrH
          O = subst (λ c → NOut c e₀ m popC nodeC (proj₁ kw) θ a₀ M₀ (stkW θ L ++ rs) wrm NA.WS.wrH) (sym nodeE)
                (node-mapG ci NA.ND.H R (TreeWrite.moved x wC p qs fs) (syms pv nv) NA.ND.sym-ok rown
                   (λ jm → Data.List.Membership.Propositional.Properties.∈-map⁺ src′ jm) mvlt ws ok c₀ goE flc wb popC nodeC bp bh kidP kidQ
                   e₀ m θ [] rs kws (proj₁ kw) ex
                   (λ jm → trans (agI _) (Data.Sum.[ (λ m′ → NA.ND.hO (rown m′)) , (λ m′ → NA.ND.hW (mvlt m′)) ]′
                                                    (Data.List.Membership.Propositional.Properties.∈-++⁻ R jm)))
                   (trans (cong (λ a → AllocState.freed a (θ i)) (Stk.al St)) (live (θ i) (proj₁ lb)))
                   (λ mem → subst (cellOff wC _ <_) (sym (trans (bs-eq (θ i)) (proj₁ (proj₂ lb)))) (m-bnd mem))
                   (λ mem → subst (cellOff wC _ <_) (sym (trans (bs-eq (θ i)) (proj₁ (proj₂ lb)))) (mvB mem))
                   (ka-tl KAm) (ka-hd KAm) St)
          m₁ : Mem
          m₁ = NOut.m′ O
          -- the node's writes miss every other block
          wmiss : ∀ hl → ¬ ref-of {FS} hl ≡ θ i → hpOf m₁ hl ≡ hpOf m hl
          wmiss hl ne = trans (NOut.heap O hl) (NA.WS.wrH-miss (hpOf m) wrm hl (λ _ eq → ne (sym (cong (ref-of {FS}) eq))))
          LE : sz (proj₁ kw) + szs kws ≤ f
          LE = subst (_≤ f) (trans (sz-kids pv nv) (trans (cong szs kN) (szs-↭ (↭-sym WP)))) le
          IH1 : Out (if isNil (proj₁ kw) then popC else nodeC) (NOut.e′ O) m₁ (stkW θ L ++ rs) A (λ h → AnsV h kw)
          IH1 = rt kw (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz (proj₁ kw)) (szs kws)) LE)
                  (Data.List.Relation.Unary.All.head AL) (Data.List.Relation.Unary.All.head GL) (NOut.e′ O) m₁ (stkW θ L ++ rs) (uniq-l (map θ A) (map θ Bq) UAB)
                  (NOut.xE O) (λ hl hm → trans (wmiss hl (λ eq → Data.List.Relation.Unary.All.lookup NI (inL θ A Bq hm) (sym eq))) (ag′ hl (there (inL θ A Bq hm)))) (NOut.stk O)
          PK : css L ↭ Bq
          PK = ↭-trans (css-pushK kws []) (↭-reflexive (Data.List.Properties.++-identityʳ Bq))
          m₂ : Mem
          m₂ = Out.m′ IH1
          IH2 : Out popC (Out.e′ IH1) m₂ rs (css L) (λ h → All (AnsV h) L)
          IH2 = rl L rs
                  (subst (_≤ f) (sym (trans (szs-pushK kws []) (Data.Nat.Properties.+-identityʳ (szs kws))))
                         (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs kws) (sz (proj₁ kw))) LE))
                  (pushK-all kws [] (Data.List.Relation.Unary.All.tail AL) []) (pushK-all kws [] (Data.List.Relation.Unary.All.tail GL) []) (pushK-nd kws [] [])
                  (Out.e′ IH1) m₂ (uniq-↭ (uniqR (map θ A) UAB) (PP′.map⁺ θ (↭-sym PK)))
                  (λ hl hm → let hb = PP′.∈-resp-↭ (PP′.map⁺ θ PK) hm in
                     trans (Out.off IH1 hl (λ ha → sep (map θ A) UAB ha hb refl)) (trans (wmiss hl (λ eq → Data.List.Relation.Unary.All.lookup NI (inR θ A Bq hb) (sym eq))) (ag′ hl (there (inR θ A Bq hb)))))
                  (Out.stk IH1)
          h₃ : Heap
          h₃ = hpOf (Out.m′ IH2)
          -- the answers: the first child's kept through the others' writes, nil's, the pushed ones'
          a1 : AnsV h₃ kw
          a1 = vv-frame {θ′} (frm-of (map θ (css L)) (Out.off IH2)) (off-ans kw (Data.List.Relation.Unary.All.head GL) (map θ (css L)) (λ ba bl′ → sep (map θ A) UAB ba (PP′.∈-resp-↭ (PP′.map⁺ θ PK) bl′) refl)) (Out.got IH1)
          aq : All (AnsV h₃) kws
          aq = proj₁ (pushK-back (λ j nv′ g → m-nil j nv′ h₃ g) kws [] (Data.List.Relation.Unary.All.tail GL) (Out.got IH2))
          cellE : ∀ k → h₃ (cellLoc ci k) ≡ NA.WS.wrH hp₀ wrm (cellLoc ci k)
          cellE k = trans (Out.off IH2 _ (λ bm → Data.List.Relation.Unary.All.lookup NI (inR θ A Bq (PP′.∈-resp-↭ (PP′.map⁺ θ PK) bm)) refl))
                     (trans (Out.off IH1 _ (λ bm → Data.List.Relation.Unary.All.lookup NI (inL θ A Bq bm) refl)) (trans (NOut.heap O _) (NA.WS.wrH-pt wrm _ (agI k))))
          ANS : AnsV h₃ (mmu i (minr pv) , nv)
          ANS = m-node vvp at nv h₃ gd cellE (subst (All (AnsV h₃)) (sym kN) (PP′.All-resp-↭ WP (a1 ∷ aq)))
          OFF : ∀ hl → ¬ ref-of {FS} hl ∈ map θ (cs (mmu i (minr pv))) → h₃ hl ≡ hpOf m hl
          OFF hl nm = trans (Out.off IH2 hl (λ bm → n′ (there (inR θ A Bq (PP′.∈-resp-↭ (PP′.map⁺ θ PK) bm)))))
                        (trans (Out.off IH1 hl (λ bm → n′ (there (inL θ A Bq bm)))) (wmiss hl (λ eq → n′ (here eq))))
            where
              n′ : ¬ ref-of {FS} hl ∈ map θ (i ∷ (A ++ Bq))
              n′ mm = nm (PP′.∈-resp-↭ (PP′.map⁺ θ (↭-sym CKi)) mm)
          σ₀ σ₁ σ₂ σ₃ : VState
          σ₀ = vstate frm bl nodeC e₀ m st
          σ₁ = vstate frm bl (if isNil (proj₁ kw) then popC else nodeC) (NOut.e′ O) m₁ st
          σ₂ = vstate frm bl popC (Out.e′ IH1) m₂ st
          σ₃ = vstate frm bl popC (Out.e′ IH2) (Out.m′ IH2) st
          NN : ℕ
          NN = NOut.N O + (Out.N IH1 + Out.N IH2)
          RUN : stepsS P NN σ₀ ≡ σ₃
          RUN = steps-∘ (NOut.N O) (Out.N IH1 + Out.N IH2) σ₀ σ₁ σ₃ (NOut.run O)
                  (steps-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ σ₃ (Out.run IH1) (Out.run IH2))
          TR : Tr NN σ₀
          TR = tr-∘ (NOut.N O) (Out.N IH1 + Out.N IH2) σ₀ σ₁ (NOut.run O) (NOut.tr O)
                 (tr-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ (Out.run IH1) (Out.tr IH1) (Out.tr IH2))

      -- ★ a pending tree's run: popped, then walked
      list-body : ∀ f j (pv : MV (LF∙ G T)) nv L rs → sz (mmu j (minr pv)) + szs L ≤ f → TV θ hp₀ al₀ (mmu j (minr pv) , nv)
                → All (TV θ hp₀ al₀) L → Good (mmu j (minr pv) , nv) → All Good L → All Nd L → ∀ (e₀ : Env) m → Unique (map θ (css ((mmu j (minr pv) , nv) ∷ L)))
                → Agr (css ((mmu j (minr pv) , nv) ∷ L)) m → Stk a₀ M₀ (stkW θ ((mmu j (minr pv) , nv) ∷ L) ++ rs) m
                → RT f → RL f L → Out popC e₀ m rs (css ((mmu j (minr pv) , nv) ∷ L)) (λ h → All (AnsV h) ((mmu j (minr pv) , nv) ∷ L))
      list-body f j pv nv L rs le tv tvs gd gds nds e₀ m U0 ag St rt rl = record
        { N = 2 + (Out.N IH1 + Out.N IH2) ; e′ = Out.e′ IH2 ; m′ = Out.m′ IH2 ; run = RUN
        ; keepE = λ y lt nt nx → trans (Out.keepE IH2 y lt nt nx) (trans (Out.keepE IH1 y lt nt nx) (set-miss e₀ x w y nx))
        ; off = λ hl nm → trans (Out.off IH2 hl (λ bm → nm (inR θ A Bl bm))) (trans (Out.off IH1 hl (λ bm → nm (inL θ A Bl bm))) (hp1 hl))
        ; got = vv-frame {θ′} (frm-of (map θ Bl) (Out.off IH2)) (off-ans (v , nv) gd (map θ Bl) (λ ba bb → sep (map θ A) UAB ba bb refl)) (Out.got IH1) ∷ Out.got IH2
        ; stk = Out.stk IH2 ; log = trans (Out.log IH2) (trans (Out.log IH1) (Same.s-log SM₁)) ; tr = TR }
        where
          v : MV T
          v = mmu j (minr pv)
          w : W
          w = treeW θ v
          A Bl : List Id
          A = cs v
          Bl = css L
          UAB : Unique (map θ A ++ map θ Bl)
          UAB = mp θ A Bl U0
          PR = pop-runL frm bl st x endL endC nodeC be bh e₀ m {a₀} {M₀} {w} {stkW θ L ++ rs} {false} St (tag-tree θ v)
          SM₁ : Same m (popM m)
          SM₁ = proj₁ (proj₂ (proj₂ PR))
          hp1 : ∀ hl → hpOf (popM m) hl ≡ hpOf m hl
          hp1 hl = Same.s-heap SM₁ hl
          e₁ : Env
          e₁ = set e₀ x w
          IH1 : Out nodeC e₁ (popM m) (stkW θ L ++ rs) A (λ h → AnsV h (v , nv))
          IH1 = rt (v , nv) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz v) (szs L)) le) tv gd e₁ (popM m) (stkW θ L ++ rs)
                  (uniq-l (map θ A) (map θ Bl) UAB) (set-hit e₀ x w) (λ hl hm → trans (hp1 hl) (ag hl (inL θ A Bl hm))) (proj₁ (proj₂ PR))
          IH2 : Out popC (Out.e′ IH1) (Out.m′ IH1) rs Bl (λ h → All (AnsV h) L)
          IH2 = rl rs (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs L) (sz v)) le) tvs gds nds (Out.e′ IH1) (Out.m′ IH1)
                  (uniqR (map θ A) UAB) (λ hl hm → trans (Out.off IH1 hl (λ ha → sep (map θ A) UAB ha hm refl)) (trans (hp1 hl) (ag hl (inR θ A Bl hm))))
                  (Out.stk IH1)
          σ₀ σ₁ σ₂ σ₃ : VState
          σ₀ = vstate frm bl popC e₀ m st
          σ₁ = vstate frm bl nodeC e₁ (popM m) st
          σ₂ = vstate frm bl popC (Out.e′ IH1) (Out.m′ IH1) st
          σ₃ = vstate frm bl popC (Out.e′ IH2) (Out.m′ IH2) st
          RUN : stepsS P (2 + (Out.N IH1 + Out.N IH2)) σ₀ ≡ σ₃
          RUN = steps-∘ 2 (Out.N IH1 + Out.N IH2) σ₀ σ₁ σ₃ (proj₁ PR) (steps-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ σ₃ (Out.run IH1) (Out.run IH2))
          TR : Tr (2 + (Out.N IH1 + Out.N IH2)) σ₀
          TR = tr-∘ 2 (Out.N IH1 + Out.N IH2) σ₀ σ₁ (proj₁ PR) (proj₂ (proj₂ (proj₂ PR)))
                 (tr-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ (Out.run IH1) (Out.tr IH1) (Out.tr IH2))

      -- ★★ THE LOOP: by fuel, the cases' bodies above (the recursion only here)
      run-tree : ∀ f → RT f
      node-case : ∀ f i (pv : MV (LF∙ G T)) nv {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp))
                → VRelW.LiveB {FS} U wordOf al₀ (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
                → szL fG pv ≤ f → ∀ (e₀ : Env) m rs → Unique (map θ (cs (mmu i (minr pv))))
                → e₀ x ≡ just (cellPtr (place θ i)) → Agr (cs (mmu i (minr pv))) m → Stk a₀ M₀ rs m
                → Good (mmu i (minr pv) , nv) → ∀ ks′ → kidsN pv nv ≡ ks′ → Out nodeC e₀ m rs (cs (mmu i (minr pv))) (λ h → AnsV h (mmu i (minr pv) , nv))
      run-list : ∀ f L → RL f L

      run-tree f (mmu j (minl mone) , nv) le tv gd e₀ m rs U ex ag St = record
        { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; keepE = λ _ _ _ _ → refl ; off = λ _ _ → refl ; got = m-nil j nv (hpOf m) gd ; stk = St ; log = refl ; tr = tr-0 }
      run-tree zero    (mmu i (minr pv) , nv) () tv
      run-tree (suc f) (mmu i (minr pv) , nv) (s≤s le) (vcons vvp at lb) gd e₀ m rs U ex ag St =
        node-case f i pv nv vvp at lb le e₀ m rs U ex ag St gd (kidsN pv nv) refl
      run-tree (suc f) (mmu i (minr pv) , nv) le (vmuC () _ _ _)

      node-case f i pv nv vvp at lb le e₀ m rs U ex ag St gd [] kN =
        Data.Empty.⊥-elim (zero-suc (trans (sym (cong length kN)) (trans (sym (kids-len pv nv)) (sym (cong length kE)))))
        where
          zero-suc : ∀ {k} → 0 ≡ suc k → Data.Empty.⊥
          zero-suc ()
      node-case f i pv nv vvp at lb le e₀ m rs U ex ag St gd (kp ∷ kq) kN =
        node-body f i pv nv vvp at lb le e₀ m rs U ex ag St gd kp kq kN (run-tree f) (run-list f)

      run-list f [] rs le tvs gds nds e₀ m U ag St = record
        { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; keepE = λ _ _ _ _ → refl ; off = λ _ _ → refl ; got = [] ; stk = St ; log = refl ; tr = tr-0 }
      run-list f ((mmu j (minl mone) , nv) ∷ L) rs le tvs gds (() ∷ nds)
      run-list f ((mmu j (minr pv) , nv) ∷ L) rs le (tv ∷ tvs) (gd ∷ gds) (nd ∷ nds) e₀ m U ag St =
        list-body f j pv nv L rs le tv tvs gd gds nds e₀ m U ag St (run-tree f) (run-list f L)
