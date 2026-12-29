-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneBody — plan 0.159, the other tree walks, prune B P3c: ★ A KEPT NODE'S RUN.
-- From its test (block 1) to the pop: the test on to the node block (`test-kept`: kept on the `inr` side), the node
-- block (`PruneNode.PN.Node.node-run`: its words written, its children pushed into their holes, the first child's
-- hole in `h`), the first child's run (`IH1`), the pushed holes' (`IH2`), each a module's parameter. The node's cell
-- then holds its written words and in each child field the child's answer word (`HoleFill.HF.H.upd`, the first's from
-- `IH1`), its hole its own word: its answer (`PruneMean.PM.Mean.PMeaning.m-node`). The answers of the children walked
-- first kept as the later ones free their cut trees (`FrameAt.FA.vv-at`: their blocks apart).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Data.Bool.Base
import Relation.Nullary.Decidable.Core
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.Bool.ListAction using (any)
import Data.List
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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Ptr; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.Locations using (AtDynamic)

module Once.LinCore.VCode.Arm.TreeWrite.PruneBody (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; serial; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vtag; vst; jmp; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null; nullTag)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; uniq-↭; uniq-l; uniq-hd; sep; uniqR)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (kids-uniq; kids-in)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (find; walk; walk-↭)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM; mp; inL; inR)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (AtTag; tag-inl; tag-inr)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneTest fmt ans bw using (Side; sl; sr)
open import Once.LinCore.VCode.Arm.TreeWrite.HoleFill fmt ans bw using (off-inj; module HF)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeOwn
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts
import Once.LinCore.VCode.Arm.TreeWrite.PruneSetup
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Arm.TreeWrite.PruneOut
import Once.LinCore.VCode.Arm.TreeWrite.PruneTest
import Once.LinCore.VCode.Arm.TreeWrite.PruneNode
import Once.LinCore.VCode.Arm.TreeWrite.Writes
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Sim.FrameAt
import Once.LinCore.VCode.Trace.Residue

private
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties

-- (a field the test has not loaded, or one it has)
any-∈ : ∀ (k : ℕ) have → any (k ≡ᵇ_) have ≡ true → k ∈ have
any-∈ k (y ∷ ys) e = by (k ≡ᵇ y) refl e
  where
    by : ∀ b → (k ≡ᵇ y) ≡ b → (b Data.Bool.Base.∨ any (k ≡ᵇ_) ys) ≡ true → k ∈ y ∷ ys
    by true  eb _ = here (Data.Nat.Properties.≡ᵇ⇒≡ k y (subst Data.Bool.Base.T (sym eb) _))
    by false eb e′ = there (any-∈ k ys e′)

miss-or : ∀ have R {k} → k ∈ R → k ∈ Data.List.filterᵇ (λ i → Data.Bool.Base.not (any (i ≡ᵇ_) have)) R ⊎ k ∈ have
miss-or have (y ∷ R) (here refl) = by (any (y ≡ᵇ_) have) refl
  where
    by : ∀ b → any (y ≡ᵇ_) have ≡ b → y ∈ Data.List.filterᵇ (λ i → Data.Bool.Base.not (any (i ≡ᵇ_) have)) (y ∷ R) ⊎ y ∈ have
    by true  eb = inj₂ (any-∈ y have eb)
    by false eb = inj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁺ (λ i → Relation.Nullary.Decidable.Core.T? (Data.Bool.Base.not (any (i ≡ᵇ_) have)))
                          (here refl) (subst (λ b → Data.Bool.Base.T (Data.Bool.Base.not b)) (sym eb) _))
miss-or have (y ∷ R) (there km) = by (miss-or have R km)
  where
    by : _ → _
    by (inj₁ fm) = inj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁺ (λ i → Relation.Nullary.Decidable.Core.T? (Data.Bool.Base.not (any (i ≡ᵇ_) have)))
                           (there (proj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ i → Relation.Nullary.Decidable.Core.T? (Data.Bool.Base.not (any (i ≡ᵇ_) have))) {xs = R} fm)))
                           (proj₂ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ i → Relation.Nullary.Decidable.Core.T? (Data.Bool.Base.not (any (i ≡ᵇ_) have))) {xs = R} fm)))
    by (inj₂ hm) = inj₂ hm

miss-sub : ∀ have R {k} → k ∈ Data.List.filterᵇ (λ i → Data.Bool.Base.not (any (i ≡ᵇ_) have)) R → k ∈ R
miss-sub have R fm = proj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ i → Relation.Nullary.Decidable.Core.T? (Data.Bool.Base.not (any (i ≡ᵇ_) have))) {xs = R} fm)

module PB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeOwn.NO fmt ans bw {FS} U ncty wordOf ldConst fr P using (size-enterN)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)
  open Lowering U ncty using (readsF; seqI; cellOff; svCE; envF; module TreeNames; module TreeWrite)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneSetup.PS fmt ans bw {FS} U ncty wordOf ldConst fr P using (PSetup)

  -- (a cell's pointer names its block)
  ptr-ser : ∀ {a b : ℕ} → cellPtr (0 , a) ≡ cellPtr (0 , b) → a ≡ b
  ptr-ser refl = refl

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
    open TreeWrite x wC p qs fs using (h; way; kid; src; moved)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; Pend; stkH)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil; pushK; KidsAt; ka∷; ka[]; ka-walk)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV; n; ks)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (steps-∘)
    open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (szs-pushK; pushK-all; pushK-nd; pushK-back; css-pushK)
    module OR = Once.LinCore.VCode.Arm.TreeWrite.PruneOut.PO.Run fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀
    open OR using (popC; testC)
    module NN = Once.LinCore.VCode.Arm.TreeWrite.PruneNode.PN.Node fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                  lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks u popL
    open NN using (NOut; module NOut; node-run)

    -- (a child's source a child field)
    srcIn : ∀ {k} → k ∈ p ∷ qs → src k ∈ p ∷ qs
    srcIn km = PP′.∈-resp-↭ perm (Data.List.Membership.Propositional.Properties.∈-map⁺ src km)

    xlt : x < flds
    xlt = Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5})

    -- the cut block
    cutB : VCode ℕ
    cutB = vtag t nullTag ⨾ vst h 0 t ⨾ jmp freeL []

    -- ★ the test's run, on to the block `Bt` of the node's side (kept: the node block; cut: the cut block)
    record KT (Bt : VCode ℕ) (e₀ : Env) (m₀ : Mem) (Hw : ℕ → W) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl testC e₀ m₀ st) ≡ vstate frm bl Bt e′ m′ st
        keepE : ∀ y → y < flds → e′ y ≡ e₀ y
        got   : ∀ {j} → j ∈ readsF tst [] → e′ (flds + j) ≡ just (Hw j)
        kept  : Kept m₀ m′
        stk   : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m₀) f j
        tr    : Tr N (vstate frm bl testC e₀ m₀ st)

    module TK (ci : Id) (Hw : ℕ → W) (ss : Syms) (sym-ok : ∀ {k b h′} → (k , (b , h′)) ∈ ss → OwnF ks n k → Hw k ≡ wordOf {b} h′) where
      module TS = Once.LinCore.VCode.Arm.TreeWrite.PruneTest.PT.Test fmt ans bw {FS} U ncty wordOf ldConst fr P
                    lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x flds wC n ks ci Hw xlt

      -- (a test's run to a block, as a tuple)
      TT : VCode ℕ → VCode ℕ → Env → Mem → Set
      TT cd Bt e₀ m₀ = Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′
             → (stepsS P N (vstate frm bl cd e₀ m₀ st) ≡ vstate frm bl Bt e′ m′ st)
             × (∀ y → y < flds → e′ y ≡ e₀ y) × (∀ {j} → j ∈ readsF tst [] → e′ (flds + j) ≡ just (Hw j)) × Kept m₀ m′
             × (∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m₀) f j)
             × Tr N (vstate frm bl cd e₀ m₀ st)

      tt-of : ∀ {e₀ m₀ l₀ l₁ B′ c c′ ts′ g′} → TS.TOut (readsF tst []) ts′ g′ l₀ l₁ B′ e₀ m₀ c c′
            → TT (ldsC x flds wC (readsF tst []) (seqI ts′ (brt g′ l₀ [] l₁ []))) B′ e₀ m₀
      tt-of O = TS.TOut.N O , TS.TOut.e′ O , TS.TOut.m′ O , TS.TOut.run O , TS.TOut.keepE O , TS.TOut.got O , TS.TOut.kept O , TS.TOut.stk O , TS.TOut.tr O

      -- ★ the test at any of its codes (the loop's; the root's, at names of its own), on to the node block or to `cutL′`
      module At′ (ts′ : List (VIns ℕ)) (g′ c c′ : ℕ) (tsE′ : svCE tst (envF flds) c ≡ just (ts′ , g′ ∷ [] , c′)) (tflc′ : flds + n ≤ c)
                 (cutL′ : ℕ) {Bc : VCode ℕ} (bc′ : blockAt bl cutL′ ≡ just (vblock [] Bc)) where
        testB : Bool → VCode ℕ
        testB b = ldsC x flds wC (readsF tst []) (seqI ts′ (way b g′ 2 cutL′))

        -- (the kept side, either way round)
        go-keep : ∀ (b : Bool) → ∀ {sd} → AtTag (σS ss) tst sd → sd ≡ b → ∀ (e₀ : Env) m₀ → e₀ x ≡ just (cellPtr ci) → TS.HeapO m₀
                → LocState.halted (Mem.loc m₀) ≡ false → TT (testB b) nodeC e₀ m₀
        go-keep true  (tag-inr mt) refl e₀ m₀ ex hO hm = tt-of (TS.test-run ss sym-ok tst mt sr town tpl c tsE′ tflc′ cutL′ 2 (sym bc′) (sym b2) e₀ m₀ ex hO hm)
        go-keep false (tag-inl mt) refl e₀ m₀ ex hO hm = tt-of (TS.test-run ss sym-ok tst mt sl town tpl c tsE′ tflc′ 2 cutL′ (sym b2) (sym bc′) e₀ m₀ ex hO hm)

        -- (the cut side, either way round)
        go-cut : ∀ (b : Bool) → ∀ {sd} → AtTag (σS ss) tst sd → sd ≡ Data.Bool.Base.not b → ∀ (e₀ : Env) m₀ → e₀ x ≡ just (cellPtr ci) → TS.HeapO m₀
               → LocState.halted (Mem.loc m₀) ≡ false → TT (testB b) Bc e₀ m₀
        go-cut true  (tag-inl mt) refl e₀ m₀ ex hO hm = tt-of (TS.test-run ss sym-ok tst mt sl town tpl c tsE′ tflc′ cutL′ 2 (sym bc′) (sym b2) e₀ m₀ ex hO hm)
        go-cut false (tag-inr mt) refl e₀ m₀ ex hO hm = tt-of (TS.test-run ss sym-ok tst mt sr town tpl c tsE′ tflc′ 2 cutL′ (sym b2) (sym bc′) e₀ m₀ ex hO hm)

      module AL = At′ ts g cT cT′ tsE tflc cutL bc

      kt-of : ∀ {Bt e₀ m₀} → TT testC Bt e₀ m₀ → KT Bt e₀ m₀ Hw
      kt-of (N′ , e′′ , m′′ , run′ , ke , gt , kp′ , sk , tr′) = record { N = N′ ; e′ = e′′ ; m′ = m′′ ; run = run′ ; keepE = ke ; got = gt ; kept = kp′ ; stk = sk ; tr = tr′ }

      test-kept : ∀ {sd} → AtTag (σS ss) tst sd → sd ≡ inr → ∀ (e₀ : Env) m₀ → e₀ x ≡ just (cellPtr ci) → TS.HeapO m₀
                → LocState.halted (Mem.loc m₀) ≡ false → KT nodeC e₀ m₀ Hw
      test-kept at sdk e₀ m₀ ex hO hm = kt-of (AL.go-keep inr at sdk e₀ m₀ ex hO hm)

      test-cut : ∀ {sd} → AtTag (σS ss) tst sd → sd ≡ Data.Bool.Base.not inr → ∀ (e₀ : Env) m₀ → e₀ x ≡ just (cellPtr ci) → TS.HeapO m₀
               → LocState.halted (Mem.loc m₀) ≡ false → KT cutB e₀ m₀ Hw
      test-cut at sdc e₀ m₀ ex hO hm = kt-of (AL.go-cut inr at sdc e₀ m₀ ex hO hm)

    -- (a child field after the node block: its source's word before it)
    ka-mv : ∀ {hp hp′ : Heap} {ci} qs′ ks′ → (∀ {q} → q ∈ qs′ → hp′ (cellLoc ci (cellOff wC q)) ≡ hp (cellLoc ci (cellOff wC (src q))))
          → KidsAt hp ci θ wC (map src qs′) ks′ → KidsAt hp′ ci θ wC qs′ ks′
    ka-mv []         []        e ka[]       = ka[]
    ka-mv (q ∷ qs′) (kv ∷ ks′) e (ka∷ w K) = ka∷ (trans (e (here refl)) w) (ka-mv qs′ ks′ (λ qm → e (there qm)) K)

    ka-at : ∀ {hp hp′ ci qs′ ks′} → (∀ k → hp′ (cellLoc ci k) ≡ hp (cellLoc ci k)) → KidsAt hp ci θ wC qs′ ks′ → KidsAt hp′ ci θ wC qs′ ks′
    ka-at q ka[]      = ka[]
    ka-at q (ka∷ w K) = ka∷ (trans (q _) w) (ka-at q K)

    ka-hd : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → hp (cellLoc ci (cellOff wC q)) ≡ just (treeW θ (proj₁ vn))
    ka-hd (ka∷ w K) = w

    ka-tl : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → KidsAt hp ci θ wC qs′ ks′
    ka-tl (ka∷ w K) = K

    utl : ∀ {a : ℕ} {xs} → Unique (a ∷ xs) → Unique xs
    utl (_ Data.List.Relation.Unary.AllPairs.∷ un) = un

    -- (a tree's cells among its list's)
    cs-in : ∀ {K kv j} → kv ∈ K → j ∈ cs (proj₁ kv) → j ∈ css K
    cs-in {kv ∷ K} (here refl) jm = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ jm
    cs-in {k ∷ K}  (there km)  jm = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (cs (proj₁ k)) (cs-in km jm)

    tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
    tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

    module At (θ′ : Id → ℕ) {B : LTy} (ansOf : MV T × ℕ → MV B) (ansW : MV T × ℕ → W) (Good : MV T × ℕ → Set)
              (Mn : Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning fmt ans bw {FS} U ncty wordOf ldConst fr P
                      C frm bl st θ hp₀ al₀ tst inr θ′ ansOf ansW Good)
              (a₀ : AllocState {FS}) (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
              (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) where
      open Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning Mn
      module OA = OR.At θ′ ansOf ansW Good Mn a₀ size csK
      open OA using (AnsV; HoleI; Out; RT; RL)
      module KW = HF {FS} U ncty wordOf ldConst fr P {G}

      w-nil′ : ∀ j o nv → ansW (mmu j (minl o) , nv) ≡ treeW θ (mmu j (minl o))
      w-nil′ j mone nv = w-nil j nv

      -- ★ two children with one word have one answer word (their blocks apart)
      apart : ∀ kv kv′ → (∀ {j j′} → j ∈ cs (proj₁ kv) → j′ ∈ cs (proj₁ kv′) → ¬ θ j ≡ θ j′)
            → treeW θ (proj₁ kv) ≡ treeW θ (proj₁ kv′) → ansW kv ≡ ansW kv′
      apart (mmu j (minl o) , n) (mmu j′ (minl o′) , n′) dj e = trans (w-nil′ j o n) (sym (w-nil′ j′ o′ n′))
      apart (mmu j (minl o) , n) (mmu j′ (minr pv′) , n′) dj ()
      apart (mmu j (minr pv) , n) (mmu j′ (minl o′) , n′) dj ()
      apart (mmu j (minr pv) , n) (mmu j′ (minr pv′) , n′) dj e = Data.Empty.⊥-elim (dj (here refl) (here refl) (ptr-ser e))

      ansW-ident : ∀ {K kv kv′} → kv ∈ K → kv′ ∈ K → Unique (map θ (css K)) → treeW θ (proj₁ kv) ≡ treeW θ (proj₁ kv′) → ansW kv ≡ ansW kv′
      ansW-ident (here refl) (here refl) un e = refl
      ansW-ident {k ∷ K} {kv′ = kv′} (here refl) (there m′) un e =
        apart k kv′ (λ jm jm′ → sep (map θ (cs (proj₁ k))) (mp θ (cs (proj₁ k)) (css K) un)
                                  (Data.List.Membership.Propositional.Properties.∈-map⁺ θ jm)
                                  (Data.List.Membership.Propositional.Properties.∈-map⁺ θ (cs-in m′ jm′))) e
      ansW-ident {k ∷ K} {kv} (there m) (here refl) un e =
        sym (apart k kv (λ jm jm′ → sep (map θ (cs (proj₁ k))) (mp θ (cs (proj₁ k)) (css K) un)
                                      (Data.List.Membership.Propositional.Properties.∈-map⁺ θ jm)
                                      (Data.List.Membership.Propositional.Properties.∈-map⁺ θ (cs-in m jm′))) (sym e))
      ansW-ident {k ∷ K} (there m) (there m′) un e = ansW-ident m m′ (uniqR (map θ (cs (proj₁ k))) (mp θ (cs (proj₁ k)) (css K) un)) e

      -- ★ a child field after the fill: the answer word of the child whose word stood at its source
      look : ∀ {h′ : Heap} {ci qs′ Wk′} → KW.KidsW h′ ci wC ansW qs′ Wk′ → KidsAt hp₀ ci θ wC (map src qs′) Wk′ → ∀ {q} → q ∈ qs′
           → Σ (MV T × ℕ) λ kv′ → kv′ ∈ Wk′ × (h′ (cellLoc ci (cellOff wC q)) ≡ just (ansW kv′))
                                × (hp₀ (cellLoc ci (cellOff wC (src q))) ≡ just (treeW θ (proj₁ kv′)))
      look (KW.kw∷ a K) (ka∷ w K′) (here refl) = _ , here refl , a , w
      look (KW.kw∷ a K) (ka∷ w K′) (there qm)  = let (kv′ , km , a′ , w′) = look K K′ qm in kv′ , there km , a′ , w′
