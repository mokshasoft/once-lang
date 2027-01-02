-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.LoopOwn — plan 0.159, the other tree walks W7: ★★ THE OWNED WALK'S LOOP, by fuel, as
-- the lent one's (`LoopLent.LL.Loop`): a tree's run from its block to the pop block adds its answer into the sum
-- (`run-tree`), the pending trees' each theirs (`run-list`); each node met is linked on (`NodeOwn.node-own`), so the
-- run leaves the nodes met (`Out.Wv`, a reordering of the tree's cells) a chain from the last met to the first
-- (`Visited.VS.Chain`), the heap the walk began at off their links (`HpV`), the link register the last met (`LW`). A
-- node's cells are apart from the nodes met before it (`Unique` of the blocks, through the walk's reorderings).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<ᵇ_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map; foldr)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-refl; ↭-trans; ↭-reflexive; ↭-prep)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)

module Once.LinCore.VCode.Arm.TreeWalk.LoopOwn (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Bt; Kone; _⊕f_; Sig)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vpop; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (sumW)
open import Once.LinCore.VCode.Arm.TreeWalk.TermsRun fmt ans bw using (accT; module TS)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (Vals)
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (wordMonoid; op-normed)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.NodeOwn
import Once.CCC.Codegen.AllocExpandChain
import Data.Unit.Base
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; module VS; uniq-↭; uniq-l; uniq-hd)
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.LoopSum
open import Once.LinCore.VCode.Arm.TreeWalk.LoopSum fmt ans bw using (swap3; accT-sum; accT-normed)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

private
  module M = CommutativeMonoid (wordMonoid plus) using (identityʳ; identityˡ; sym; trans; ∙-congʳ; ∙-congˡ)
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm; ++⁺ʳ; ++⁺ˡ; map⁺; shift)

  -- (the reorderings the walk makes of its cells)
  sw : ∀ (xs ys zs : List Id) → xs ++ (ys ++ zs) ↭ ys ++ (xs ++ zs)
  sw xs ys zs = ↭-trans (↭-reflexive (sym (Data.List.Properties.++-assoc xs ys zs)))
                 (↭-trans (PP′.++⁺ʳ zs (PP′.++-comm xs ys)) (↭-reflexive (Data.List.Properties.++-assoc ys xs zs)))

  -- the node met, its first child's cells (`A`), the others' (`B`), the nodes met before (`V`)
  perm1 : ∀ (i : Id) A B V → i ∷ ((A ++ B) ++ V) ↭ (A ++ (i ∷ V)) ++ B
  perm1 i A B V =
    ↭-trans (↭-prep i (↭-reflexive (Data.List.Properties.++-assoc A B V)))
     (↭-trans (↭-prep i (PP′.++⁺ˡ A (PP′.++-comm B V)))
      (↭-trans (↭-sym (PP′.shift i A (V ++ B))) (↭-reflexive (sym (Data.List.Properties.++-assoc A (i ∷ V) B)))))

  perm2 : ∀ (i : Id) A B V C W → C ↭ B → W ↭ A → i ∷ ((A ++ B) ++ V) ↭ C ++ (W ++ (i ∷ V))
  perm2 i A B V C W pc pw =
    ↭-trans (perm1 i A B V) (↭-trans (PP′.++-comm (A ++ (i ∷ V)) B)
      (↭-sym (↭-trans (PP′.++⁺ʳ (W ++ (i ∷ V)) pc) (PP′.++⁺ˡ B (PP′.++⁺ʳ (i ∷ V) pw)))))

  perm3 : ∀ (i : Id) A B C W W₂ → W₂ ↭ C → C ↭ B → W ↭ A → W₂ ++ (W ++ (i ∷ [])) ↭ i ∷ (A ++ B)
  perm3 i A B C W W₂ p2 pc pw =
    ↭-trans (PP′.++⁺ʳ (W ++ (i ∷ [])) (↭-trans p2 pc))
     (↭-trans (PP′.++⁺ˡ B (PP′.++⁺ʳ (i ∷ []) pw))
      (↭-trans (PP′.++-comm B (A ++ (i ∷ [])))
       (↭-trans (↭-reflexive (Data.List.Properties.++-assoc A (i ∷ []) B)) (PP′.shift i A B))))

  -- a pending tree's cells (`A`), the rest's (`B`)
  perm4 : ∀ (A B V : List Id) → (A ++ B) ++ V ↭ (A ++ V) ++ B
  perm4 A B V = ↭-trans (↭-reflexive (Data.List.Properties.++-assoc A B V))
                 (↭-trans (PP′.++⁺ˡ A (PP′.++-comm B V)) (↭-reflexive (sym (Data.List.Properties.++-assoc A V B))))

  perm5 : ∀ (A B V W : List Id) → W ↭ A → (A ++ B) ++ V ↭ B ++ (W ++ V)
  perm5 A B V W pw = ↭-trans (↭-reflexive (Data.List.Properties.++-assoc A B V))
                      (↭-trans (sw A B V) (PP′.++⁺ˡ B (PP′.++⁺ʳ V (↭-sym pw))))

  perm6 : ∀ (A B W W₂ : List Id) → W₂ ↭ B → W ↭ A → W₂ ++ W ↭ A ++ B
  perm6 A B W W₂ p2 pw = ↭-trans (PP′.++⁺ʳ W p2) (↭-trans (PP′.++⁺ˡ B pw) (PP′.++-comm B A))

  -- (the first met, at the end: over variables)
  fst-node : ∀ (A B : List Id) i {cs′ L : List Id} {c : Id} → i ∷ L ≡ c ∷ cs′ → A ++ (B ++ i ∷ []) ≡ (A ++ B) ++ c ∷ []
  fst-node A B i q = trans (sym (Data.List.Properties.++-assoc A B (i ∷ []))) (cong (λ c′ → (A ++ B) ++ c′ ∷ []) (Data.List.Properties.∷-injectiveˡ q))

  fst-list : ∀ (A B ws : List Id) j {cs′ L : List Id} {c : Id} → B ≡ ws ++ j ∷ [] → j ∷ L ≡ c ∷ cs′ → A ++ B ≡ (A ++ ws) ++ c ∷ []
  fst-list A B ws j b q = trans (cong (A ++_) b) (fst-node A ws j q)

  -- the blocks apart, through a reordering, and of a part
  uniq-perm : ∀ (θ : Id → ℕ) {X Y : List Id} → Unique (map θ X) → X ↭ Y → Unique (map θ Y)
  uniq-perm θ u p = uniq-↭ u (PP′.map⁺ θ p)

  uniq-sub : ∀ (θ : Id → ℕ) {X} (Y Z : List Id) → Unique (map θ X) → X ↭ Y ++ Z → Unique (map θ Y)
  uniq-sub θ Y Z u p = uniq-l (map θ Y) (map θ Z) (subst Unique (Data.List.Properties.map-++ θ Y Z) (uniq-perm θ u p))

module LO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc; At)
  open VRelW {FS} U wordOf using (VV; place; vv-len; vmuC; vcons)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-+)
  open Lowering U ncty using (module TreeSumCode; module TreeNames; module TreeRead; noLeaf; cellOff)
  open VS {FS} U wordOf using (Chain; HpV; LW; lw-of; LinkTo; chain-cons; hpV-cons)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (lnk-frame)

  -- (a chain read through a heap equal everywhere)
  chain-eq : ∀ θ {h h′ : HeapLocation → Maybe W} V → (∀ hl → h′ hl ≡ h hl) → Chain θ h V → Chain θ h′ V
  chain-eq θ []      q c = c
  chain-eq θ {h} {h′} (i ∷ V) q c = lnk-frame h h′ (θ i) (map θ V) (θ (VS.lastV {FS} U wordOf i V)) (λ b _ → q _) c

  -- the owned walk's labels at a base `b` (`TreeRead.D′`): its node, pop and end blocks
  hLo pLo eLo : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ
  hLo x wC p qs b = TreeRead.D′.headL true x wC p qs [] noLeaf (TreeNames.acc x ∷ []) b
  pLo x wC p qs b = TreeRead.D′.popL true x wC p qs [] noLeaf (TreeNames.acc x ∷ []) b
  eLo x wC p qs b = TreeRead.D′.endL true x wC p qs [] noLeaf (TreeNames.acc x ∷ []) b

  -- ★ a node's terms' run at a carried part `Ac` (`Loop`'s `tsR`): from the node's own words (`H`, at the layer's symbols)
  TsRun : ∀ {G : LF} (es : List SV) (x wC p : ℕ) (qs : List ℕ) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (nodeC : VCode ℕ)
          (Ac : ⟦ int ⟧b → Env → Set) (b : ℕ) → Set
  TsRun {G} es x wC p qs frm bl st nodeC Ac b =
    ∀ (ci : Id) (H : ℕ → W) (ss : Syms)
      → (∀ {k b h} → (k , (b , h)) ∈ ss → Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM.OwnF fmt ans bw {FS} U ncty wordOf ldConst fr P (kidsOf G 0) (proj₂ (layIn G 0)) k → H k ≡ wordOf {b} h)
      → ∀ {ts} → Vals (σS ss) es ts → ∀ (e₀ : Env) m {A} → e₀ x ≡ just (cellPtr ci) → Ac A e₀
      → (∀ {j} → Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM.OwnF fmt ans bw {FS} U ncty wordOf ldConst fr P (kidsOf G 0) (proj₂ (layIn G 0)) j
           → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j)) ≡ just (H j))
      → LocState.halted (Mem.loc m) ≡ false
      → TS.Out.TsOut {FS} U ncty wordOf ldConst fr P frm bl st x nodeC (TreeRead.D′.nextC true x wC p qs [] noLeaf (TreeNames.acc x ∷ []) b) e₀ m (Ac (accT ts A))

  module Loop {G : LF} (fG : Flat G) {es : List SV} (SS : SM.SumSem fG es)
              (x wC p : ℕ) (qs : List ℕ) (kE : p ∷ qs ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
              (wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC) (offP : cellOff wC p ≡ suc p)
              (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (nodeC endC : VCode ℕ) (b : ℕ)
              (b1 : blockAt bl (hLo x wC p qs b) ≡ just (vblock [] nodeC))
              (b2 : blockAt bl (pLo x wC p qs b) ≡ just (vblock [] (vpop x ⨾ brt x (eLo x wC p qs b) [] (hLo x wC p qs b) [])))
              (b3 : blockAt bl (eLo x wC p qs b) ≡ just (vblock [] endC))
              (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) (a₀ : AllocState {FS}) (M₀ : ℕ → Bool)
              (live : ∀ y → AllocState.freed al₀ y ≡ false → M₀ y ≡ false)
              (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
              (csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.SumSem.kidsN SS pv nv))
              -- the carried part (`NodeOwn.NO.Node`'s) and the node's terms' run at it (the sum's `TermsRun.terms-run`
              -- at the accumulator; a walk with no terms `terms-nil`)
              (Ac : ⟦ int ⟧b → Env → Set) (ac-x : ∀ {A} e w → Ac A e → Ac A (set e x w)) (ac-l : ∀ {A} e w → Ac A e → Ac A (set e (TreeNames.l x) w))
              (tsR : TsRun {G} es x wC p qs frm bl st nodeC Ac b) where
    open TreeNames x using (acc; flds; l)
    open SM fG using (sz; szL; szs)
    open SlotsOf {G} using (T)
    open SM.SumSem SS using (ansW; kidsN; syms; node-sum; kids-len; sz-kids)
    open TCs fG using (cs; csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil; pushK; stkW; KidsAt; ka∷; ka[])
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
    open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘; pop-runH)
    open Once.LinCore.VCode.Arm.TreeWalk.LoopSum.LS fmt ans bw {FS} U ncty wordOf ldConst fr P fG SS
      using (szs-pushK; Nd; pushK-all; pushK-nd; S; nil-val; pushK-sum; node-val)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG (SM.layerOf fG SS) using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF.At fmt ans bw {FS} U ncty wordOf ldConst fr P fG (SM.layerOf fG SS) θ hp₀ al₀ wC nE using (module Node)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeOwn.NO.Node fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
           frm bl st x wC p qs Ac ac-x ac-l b using (NOut; module NOut; node-own)

    popC : VCode ℕ
    popC = vpop x ⨾ brt x (eLo x wC p qs b) [] (hLo x wC p qs b) []

    -- (x is not the sum, nor the link)
    acc≢x : ¬ acc ≡ x
    acc≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    l≢x : ¬ l ≡ x
    l≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.n<1+n x)

    -- (a node's cell is live: its size the layout's, never 0)
    cpos : 0 Data.Nat.< cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))))
    cpos = Data.Nat.Properties.m≤m⊔n 1 (wsz (LF∙ G (μt (Kone ⊕f G))))

    -- the pushed children's cells: the children's
    css-pushK : ∀ ks pend → css (pushK ks pend) ↭ css ks ++ css pend
    css-pushK []                           pend = ↭-refl
    css-pushK ((mmu j (minl _) , k) ∷ ks)  pend = css-pushK ks pend
    css-pushK ((mmu j (minr pv) , k) ∷ ks) pend =
      ↭-trans (css-pushK ks ((mmu j (minr pv) , k) ∷ pend))
       (↭-trans (sw (css ks) (cs (mmu j (minr pv))) (css pend)) (↭-reflexive (sym (Data.List.Properties.++-assoc (cs (mmu j (minr pv))) (css ks) (css pend)))))

    ------------------------------------------------------------------------
    -- ★★ The loop
    ------------------------------------------------------------------------

    -- ★ what a run from a block to the pop block gives: the answer `a` added into the sum, the cells `Cs` met (`Wv`, in
    -- the order met, the last first) and linked on
    record Out (cd : VCode ℕ) (e₀ : Env) (m : Mem) (A a : Word) (rs : List W) (V Cs : List Id) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        A′    : Word
        Wv    : List Id
        run   : stepsS P N (vstate frm bl cd e₀ m st) ≡ vstate frm bl popC e′ m′ st
        accE  : Ac A′ e′
        val   : norm A′ ≡ norm (a ⊕ A)
        nrm   : norm A′ ≡ A′
        wv    : Wv ↭ Cs
        -- the first met: the first cell (a tree's root)
        first : ∀ {c cs′} → Cs ≡ c ∷ cs′ → Σ (List Id) λ ws → Wv ≡ ws ++ (c ∷ [])
        lE    : LW θ (Wv ++ V) (e′ l)
        hpV   : HpV θ hp₀ (Wv ++ V) (LocState.heapMem (Mem.loc m′))
        chain : Chain θ (LocState.heapMem (Mem.loc m′)) (Wv ++ V)
        stk   : Stk a₀ M₀ rs m′
        log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
        tr    : Tr N (vstate frm bl cd e₀ m st)

    tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
    tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

    ka-hd : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → hp (cellLoc ci (cellOff wC q)) ≡ just (treeW θ (proj₁ vn))
    ka-hd (ka∷ h K) = h

    ka-tl : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → KidsAt hp ci θ wC qs′ ks′
    ka-tl (ka∷ h K) = K

    -- (children's words, at a heap read the same at the node's cell)
    ka-at : ∀ {hp hp′ ci qs′ ks′} → (∀ k → hp′ (cellLoc ci k) ≡ hp (cellLoc ci k)) → KidsAt hp ci θ wC qs′ ks′ → KidsAt hp′ ci θ wC qs′ ks′
    ka-at q ka[]      = ka[]
    ka-at q (ka∷ h K) = ka∷ (trans (q _) h) (ka-at q K)

    -- (the new node's link: the last met)
    link-to : ∀ {h : HeapLocation → Maybe W} i V {mw} (lw : LW θ V mw) → h (heap-loc (mkHeapRef (θ i)) 0) ≡ just (proj₁ (lw-of θ V lw)) → LinkTo θ h i V
    link-to i []      lw q = Data.Unit.Base.tt
    link-to i (j ∷ V) lw q = q

    -- the runs, as types (a run below a bound, of a tree and of pending trees)
    RT : ℕ → Set
    RT f = ∀ (vn : MV T × ℕ) → sz (proj₁ vn) ≤ f → TV θ hp₀ al₀ vn → ∀ (e₀ : Env) m A rs V → Unique (map θ (cs (proj₁ vn) ++ V))
         → e₀ x ≡ just (treeW θ (proj₁ vn)) → Ac A e₀ → norm A ≡ A → LW θ V (e₀ l)
         → HpV θ hp₀ V (LocState.heapMem (Mem.loc m)) → Chain θ (LocState.heapMem (Mem.loc m)) V → Stk a₀ M₀ rs m
         → Out (if isNil (proj₁ vn) then popC else nodeC) e₀ m A (ansW vn) rs V (cs (proj₁ vn))

    RL : ℕ → List (MV T × ℕ) → Set
    RL f L = ∀ rs → szs L ≤ f → All (TV θ hp₀ al₀) L → All Nd L → ∀ (e₀ : Env) m A V → Unique (map θ (css L ++ V))
           → Ac A e₀ → norm A ≡ A → LW θ V (e₀ l)
           → HpV θ hp₀ V (LocState.heapMem (Mem.loc m)) → Chain θ (LocState.heapMem (Mem.loc m)) V → Stk a₀ M₀ (stkW θ L ++ rs) m
           → Out popC e₀ m A (S L) rs V (css L)

    -- ★ a node's run: its block (linked on), its first child's run, its pushed children's
    node-body : ∀ f i (pv : MV (LF∙ G T)) nv {wp} → VV (θ , hp₀ , al₀) pv wp → At hp₀ (place θ i) 0 (ordW wp)
              → VRelW.LiveB {FS} U wordOf al₀ (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
              → szL fG pv ≤ f → ∀ (e₀ : Env) m A rs V → Unique (map θ (cs (mmu i (minr pv)) ++ V))
              → e₀ x ≡ just (cellPtr (place θ i)) → Ac A e₀ → norm A ≡ A → LW θ V (e₀ l)
              → HpV θ hp₀ V (LocState.heapMem (Mem.loc m)) → Chain θ (LocState.heapMem (Mem.loc m)) V → Stk a₀ M₀ rs m
              → ∀ kp kq → kidsN pv nv ≡ kp ∷ kq → RT f → (∀ L → RL f L)
              → Out nodeC e₀ m A (ansW (mmu i (minr pv) , nv)) rs V (cs (mmu i (minr pv)))
    node-body f i pv nv {wp} vvp at lb le e₀ m A rs V U0 ex ea nA lw hv ch St kp kq kN rt rl = record
      { N = NN ; e′ = Out.e′ IH2 ; m′ = Out.m′ IH2 ; A′ = Out.A′ IH2 ; Wv = Wv ; run = RUN ; accE = Out.accE IH2 ; val = VAL
      ; nrm = Out.nrm IH2 ; wv = WV ; first = FST ; lE = subst (λ V′ → LW θ V′ (Out.e′ IH2 l)) EQ (Out.lE IH2)
      ; hpV = subst (λ V′ → HpV θ hp₀ V′ (LocState.heapMem (Mem.loc (Out.m′ IH2)))) EQ (Out.hpV IH2)
      ; chain = subst (Chain θ (LocState.heapMem (Mem.loc (Out.m′ IH2)))) EQ (Out.chain IH2)
      ; stk = Out.stk IH2 ; log = trans (Out.log IH2) (trans (Out.log IH1) (NOut.log O)) ; tr = TR }
      where
        module ND = Node vvp at (trans (vv-len vvp) wlen) nv using (H; ci; hO; kids-at; sym-ok)
        NS = node-sum i pv nv
        ws : List Word
        ws = proj₁ NS
        KAll = ND.kids-at p qs kE (kids-len pv nv)
        KA : KidsAt hp₀ ND.ci θ wC (p ∷ qs) (kp ∷ kq)
        KA = subst (KidsAt hp₀ ND.ci θ wC (p ∷ qs)) kN (proj₁ KAll)
        AL : All (TV θ hp₀ al₀) (kp ∷ kq)
        AL = subst (All (TV θ hp₀ al₀)) kN (proj₂ KAll)
        -- the cells: the node's, its first child's, the others'
        CK : csL fG pv ≡ cs (proj₁ kp) ++ css kq
        CK = trans (csK pv nv) (cong css kN)
        U0′ : Unique (map θ (i ∷ ((cs (proj₁ kp) ++ css kq) ++ V)))
        U0′ = subst (λ c → Unique (map θ (i ∷ (c ++ V)))) CK U0
        -- the node not met before: its cell read as the walk began
        NI : All (λ b → ¬ θ i ≡ b) (map θ V)
        NI = Data.List.Relation.Unary.All.Properties.++⁻ʳ (map θ (csL fG pv))
               (subst (All (λ b → ¬ θ i ≡ b)) (Data.List.Properties.map-++ θ (csL fG pv) V) (uniq-hd U0))
        HM : ∀ k → LocState.heapMem (Mem.loc m) (cellLoc ND.ci k) ≡ hp₀ (cellLoc ND.ci k)
        HM k = hv (cellLoc ND.ci k) (Data.List.Relation.Unary.All.map {P = λ b → ¬ θ i ≡ b} {Q = λ b → ¬ cellLoc ND.ci k ≡ heap-loc (mkHeapRef b) 0}
                 (λ {b} n q → n (cong (ref-of {FS}) q)) NI)
        LWv = lw-of θ V lw
        O : NOut nodeC e₀ m popC nodeC (proj₁ kp) θ ws A a₀ M₀ (stkW θ (pushK kq []) ++ rs) ND.ci (proj₁ LWv)
        O = node-own ND.ci popC nodeC b1 b2 e₀ m θ [] rs kq (proj₁ kp)
              (tsR ND.ci ND.H (syms pv nv) ND.sym-ok (proj₁ (proj₂ NS)) e₀ m ex ea (λ ow → trans (HM _) (ND.hO ow)) (Stk.hlt St))
              ex (proj₂ LWv)
              (ka-at HM (ka-tl KA)) (trans (HM _) (ka-hd KA)) offP
              (live (θ i) (proj₁ lb)) (subst (0 Data.Nat.<_) (sym (trans (size (θ i)) (proj₁ (proj₂ lb)))) cpos) St
        m₁ : Mem
        m₁ = NOut.m′ O
        V₁ : List Id
        V₁ = i ∷ V
        HV1 : HpV θ hp₀ V₁ (LocState.heapMem (Mem.loc m₁))
        HV1 = hpV-cons θ hp₀ (LocState.heapMem (Mem.loc m)) (LocState.heapMem (Mem.loc m₁)) i V hv (NOut.hpO O)
        CH1 : Chain θ (LocState.heapMem (Mem.loc m₁)) V₁
        CH1 = chain-cons θ (LocState.heapMem (Mem.loc m)) (LocState.heapMem (Mem.loc m₁)) i V ch
                (λ b mb → NOut.hpO O _ (λ q → Data.List.Relation.Unary.All.lookup NI mb (cong (ref-of {FS}) q)))
                (link-to i V lw (NOut.hpW O))
        LE : sz (proj₁ kp) + szs kq ≤ f
        LE = subst (_≤ f) (trans (sz-kids pv nv) (cong szs kN)) le
        U1 : Unique (map θ (cs (proj₁ kp) ++ V₁))
        U1 = uniq-sub θ (cs (proj₁ kp) ++ V₁) (css kq) U0′ (perm1 i (cs (proj₁ kp)) (css kq) V)
        IH1 : Out (if isNil (proj₁ kp) then popC else nodeC) (NOut.e′ O) m₁ (accT ws A) (ansW kp) (stkW θ (pushK kq []) ++ rs) V₁ (cs (proj₁ kp))
        IH1 = rt kp (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz (proj₁ kp)) (szs kq)) LE)
                (Data.List.Relation.Unary.All.head AL) (NOut.e′ O) m₁ (accT ws A) (stkW θ (pushK kq []) ++ rs) V₁ U1
                (NOut.xE O) (NOut.accE O) (accT-normed ws A nA) (NOut.lE O) HV1 CH1 (NOut.stk O)
        L : List (MV T × ℕ)
        L = pushK kq []
        V₂ : List Id
        V₂ = Out.Wv IH1 ++ V₁
        PK : css L ↭ css kq
        PK = ↭-trans (css-pushK kq []) (↭-reflexive (Data.List.Properties.++-identityʳ (css kq)))
        U2 : Unique (map θ (css L ++ V₂))
        U2 = uniq-perm θ U0′ (perm2 i (cs (proj₁ kp)) (css kq) V (css L) (Out.Wv IH1) PK (Out.wv IH1))
        IH2 : Out popC (Out.e′ IH1) (Out.m′ IH1) (Out.A′ IH1) (S L) rs V₂ (css L)
        IH2 = rl L rs
                (subst (_≤ f) (sym (trans (szs-pushK kq []) (Data.Nat.Properties.+-identityʳ (szs kq))))
                       (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs kq) (sz (proj₁ kp))) LE))
                (pushK-all kq [] (Data.List.Relation.Unary.All.tail AL) []) (pushK-nd kq [] [])
                (Out.e′ IH1) (Out.m′ IH1) (Out.A′ IH1) V₂ U2 (Out.accE IH1) (Out.nrm IH1) (Out.lE IH1) (Out.hpV IH1) (Out.chain IH1) (Out.stk IH1)
        Wv : List Id
        Wv = Out.Wv IH2 ++ (Out.Wv IH1 ++ (i ∷ []))
        EQ : Out.Wv IH2 ++ V₂ ≡ Wv ++ V
        EQ = sym (trans (Data.List.Properties.++-assoc (Out.Wv IH2) (Out.Wv IH1 ++ (i ∷ [])) V)
                        (cong (Out.Wv IH2 ++_) (Data.List.Properties.++-assoc (Out.Wv IH1) (i ∷ []) V)))
        FST : ∀ {c cs′} → i ∷ csL fG pv ≡ c ∷ cs′ → Σ (List Id) λ ws → Wv ≡ ws ++ (c ∷ [])
        FST q = Out.Wv IH2 ++ Out.Wv IH1 , fst-node (Out.Wv IH2) (Out.Wv IH1) i q
        WV : Wv ↭ cs (mmu i (minr pv))
        WV = ↭-trans (perm3 i (cs (proj₁ kp)) (css kq) (css L) (Out.Wv IH1) (Out.Wv IH2) (Out.wv IH2) PK (Out.wv IH1))
                     (↭-reflexive (cong (i ∷_) (sym CK)))
        σ₀ σ₁ σ₂ σ₃ : VState
        σ₀ = vstate frm bl nodeC e₀ m st
        σ₁ = vstate frm bl (if isNil (proj₁ kp) then popC else nodeC) (NOut.e′ O) m₁ st
        σ₂ = vstate frm bl popC (Out.e′ IH1) (Out.m′ IH1) st
        σ₃ = vstate frm bl popC (Out.e′ IH2) (Out.m′ IH2) st
        NN : ℕ
        NN = NOut.N O + (Out.N IH1 + Out.N IH2)
        RUN : stepsS P NN σ₀ ≡ σ₃
        RUN = steps-∘ (NOut.N O) (Out.N IH1 + Out.N IH2) σ₀ σ₁ σ₃ (NOut.run O)
                (steps-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ σ₃ (Out.run IH1) (Out.run IH2))
        TR : Tr NN σ₀
        TR = tr-∘ (NOut.N O) (Out.N IH1 + Out.N IH2) σ₀ σ₁ (NOut.run O) (NOut.tr O)
               (tr-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ (Out.run IH1) (Out.tr IH1) (Out.tr IH2))
        hL : norm (S L) ≡ norm (S kq)
        hL = M.trans (pushK-sum kq []) (M.identityʳ (S kq))
        ansE : norm (ansW (mmu i (minr pv) , nv)) ≡ norm (sumW ws ⊕ (ansW kp ⊕ S kq))
        ansE = trans (proj₂ (proj₂ NS)) (cong (λ l′ → norm (sumW ws ⊕ S l′)) kN)
        VAL : norm (Out.A′ IH2) ≡ norm (ansW (mmu i (minr pv) , nv) ⊕ A)
        VAL = M.trans (node-val {ansW kp} {S kq} {sumW ws} {A} {accT ws A} {Out.A′ IH1} {Out.A′ IH2} {L} hL (accT-sum ws A) (Out.val IH1) (Out.val IH2))
                      (M.∙-congʳ (M.sym ansE))

    -- ★ a pending tree's run: popped, then walked
    list-body : ∀ f j (pv : MV (LF∙ G T)) nv L rs → sz (mmu j (minr pv)) + szs L ≤ f → TV θ hp₀ al₀ (mmu j (minr pv) , nv)
              → All (TV θ hp₀ al₀) L → All Nd L → ∀ (e₀ : Env) m A V → Unique (map θ (css ((mmu j (minr pv) , nv) ∷ L) ++ V))
              → Ac A e₀ → norm A ≡ A → LW θ V (e₀ l)
              → HpV θ hp₀ V (LocState.heapMem (Mem.loc m)) → Chain θ (LocState.heapMem (Mem.loc m)) V
              → Stk a₀ M₀ (stkW θ ((mmu j (minr pv) , nv) ∷ L) ++ rs) m
              → RT f → RL f L → Out popC e₀ m A (S ((mmu j (minr pv) , nv) ∷ L)) rs V (css ((mmu j (minr pv) , nv) ∷ L))
    list-body f j pv nv L rs le tv tvs nds e₀ m A V U0 ea nA lw hv ch St rt rl = record
      { N = 2 + (Out.N IH1 + Out.N IH2) ; e′ = Out.e′ IH2 ; m′ = Out.m′ IH2 ; A′ = Out.A′ IH2 ; Wv = Wv ; run = RUN ; accE = Out.accE IH2
      ; val = VAL ; nrm = Out.nrm IH2 ; wv = perm6 (cs v) (css L) (Out.Wv IH1) (Out.Wv IH2) (Out.wv IH2) (Out.wv IH1) ; first = FST
      ; lE = subst (λ V′ → LW θ V′ (Out.e′ IH2 l)) EQ (Out.lE IH2)
      ; hpV = subst (λ V′ → HpV θ hp₀ V′ (LocState.heapMem (Mem.loc (Out.m′ IH2)))) EQ (Out.hpV IH2)
      ; chain = subst (Chain θ (LocState.heapMem (Mem.loc (Out.m′ IH2)))) EQ (Out.chain IH2)
      ; stk = Out.stk IH2 ; log = trans (Out.log IH2) (trans (Out.log IH1) (Same.s-log SM₁)) ; tr = TR }
      where
        v : MV T
        v = mmu j (minr pv)
        w : W
        w = treeW θ v
        PR = pop-runH frm bl st x (eLo x wC p qs b) (hLo x wC p qs b) endC nodeC b3 b1 e₀ m {a₀} {M₀} {w} {stkW θ L ++ rs} {false} St (tag-tree θ v)
        SM₁ = proj₁ (proj₂ (proj₂ PR))
        e₁ : Env
        e₁ = set e₀ x w
        m₁ : Mem
        m₁ = popM m
        HS : ∀ hl → LocState.heapMem (Mem.loc m₁) hl ≡ LocState.heapMem (Mem.loc m) hl
        HS hl = Same.s-heap SM₁ hl
        U1 : Unique (map θ (cs v ++ V))
        U1 = uniq-sub θ (cs v ++ V) (css L) U0 (perm4 (cs v) (css L) V)
        IH1 : Out nodeC e₁ m₁ A (ansW (v , nv)) (stkW θ L ++ rs) V (cs v)
        IH1 = rt (v , nv) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz v) (szs L)) le) tv e₁ m₁ A (stkW θ L ++ rs) V U1
                (set-hit e₀ x w) (ac-x e₀ w ea) nA (subst (LW θ V) (sym (set-miss e₀ x w l l≢x)) lw)
                (λ hl a → trans (HS hl) (hv hl a)) (chain-eq θ V HS ch) (proj₁ (proj₂ PR))
        V₁ : List Id
        V₁ = Out.Wv IH1 ++ V
        U2 : Unique (map θ (css L ++ V₁))
        U2 = uniq-perm θ U0 (perm5 (cs v) (css L) V (Out.Wv IH1) (Out.wv IH1))
        IH2 : Out popC (Out.e′ IH1) (Out.m′ IH1) (Out.A′ IH1) (S L) rs V₁ (css L)
        IH2 = rl rs (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs L) (sz v)) le) tvs nds
                (Out.e′ IH1) (Out.m′ IH1) (Out.A′ IH1) V₁ U2 (Out.accE IH1) (Out.nrm IH1) (Out.lE IH1) (Out.hpV IH1) (Out.chain IH1) (Out.stk IH1)
        Wv : List Id
        Wv = Out.Wv IH2 ++ Out.Wv IH1
        EQ : Out.Wv IH2 ++ V₁ ≡ Wv ++ V
        EQ = sym (Data.List.Properties.++-assoc (Out.Wv IH2) (Out.Wv IH1) V)
        W1 = Out.first IH1 refl
        FST : ∀ {c cs′} → j ∷ (csL fG pv ++ css L) ≡ c ∷ cs′ → Σ (List Id) λ ws → Wv ≡ ws ++ (c ∷ [])
        FST q = Out.Wv IH2 ++ proj₁ W1 , fst-list (Out.Wv IH2) (Out.Wv IH1) (proj₁ W1) j (proj₂ W1) q
        σ₀ σ₁ σ₂ σ₃ : VState
        σ₀ = vstate frm bl popC e₀ m st
        σ₁ = vstate frm bl nodeC e₁ m₁ st
        σ₂ = vstate frm bl popC (Out.e′ IH1) (Out.m′ IH1) st
        σ₃ = vstate frm bl popC (Out.e′ IH2) (Out.m′ IH2) st
        RUN : stepsS P (2 + (Out.N IH1 + Out.N IH2)) σ₀ ≡ σ₃
        RUN = steps-∘ 2 (Out.N IH1 + Out.N IH2) σ₀ σ₁ σ₃ (proj₁ PR) (steps-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ σ₃ (Out.run IH1) (Out.run IH2))
        TR : Tr (2 + (Out.N IH1 + Out.N IH2)) σ₀
        TR = tr-∘ 2 (Out.N IH1 + Out.N IH2) σ₀ σ₁ (proj₁ PR) (proj₂ (proj₂ (proj₂ PR)))
               (tr-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ (Out.run IH1) (Out.tr IH1) (Out.tr IH2))
        VAL : norm (Out.A′ IH2) ≡ norm ((ansW (v , nv) ⊕ S L) ⊕ A)
        VAL = M.trans (Out.val IH2) (M.trans (M.∙-congˡ {S L} (Out.val IH1)) (swap3 (S L) (ansW (v , nv)) A))

    -- ★★ THE LOOP: by fuel, the cases' bodies above (the recursion only here)
    run-tree : ∀ f → RT f
    node-case : ∀ f i (pv : MV (LF∙ G T)) nv {wp} → VV (θ , hp₀ , al₀) pv wp → At hp₀ (place θ i) 0 (ordW wp)
              → VRelW.LiveB {FS} U wordOf al₀ (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
              → szL fG pv ≤ f → ∀ (e₀ : Env) m A rs V → Unique (map θ (cs (mmu i (minr pv)) ++ V))
              → e₀ x ≡ just (cellPtr (place θ i)) → Ac A e₀ → norm A ≡ A → LW θ V (e₀ l)
              → HpV θ hp₀ V (LocState.heapMem (Mem.loc m)) → Chain θ (LocState.heapMem (Mem.loc m)) V → Stk a₀ M₀ rs m
              → ∀ ks′ → kidsN pv nv ≡ ks′ → Out nodeC e₀ m A (ansW (mmu i (minr pv) , nv)) rs V (cs (mmu i (minr pv)))
    run-list : ∀ f L → RL f L

    run-tree f (mmu j (minl mone) , nv) le tv e₀ m A rs V U ex ea nA lw hv ch St = record
      { N = 0 ; e′ = e₀ ; m′ = m ; A′ = A ; Wv = [] ; run = refl ; accE = ea ; val = nil-val j nv A ; nrm = nA ; wv = ↭-refl ; first = λ ()
      ; lE = lw ; hpV = hv ; chain = ch ; stk = St ; log = refl ; tr = tr-0 }
    run-tree zero    (mmu i (minr pv) , nv) () tv
    run-tree (suc f) (mmu i (minr pv) , nv) (s≤s le) (vcons vvp at lb) e₀ m A rs V U ex ea nA lw hv ch St =
      node-case f i pv nv vvp at lb le e₀ m A rs V U ex ea nA lw hv ch St (kidsN pv nv) refl
    run-tree (suc f) (mmu i (minr pv) , nv) le (vmuC () _ _ _)

    node-case f i pv nv vvp at lb le e₀ m A rs V U ex ea nA lw hv ch St [] kN =
      Data.Empty.⊥-elim (zero-suc (trans (sym (cong length kN)) (trans (sym (kids-len pv nv)) (sym (cong length kE)))))
      where
        zero-suc : ∀ {k} → 0 ≡ suc k → Data.Empty.⊥
        zero-suc ()
    node-case f i pv nv vvp at lb le e₀ m A rs V U ex ea nA lw hv ch St (kp ∷ kq) kN =
      node-body f i pv nv vvp at lb le e₀ m A rs V U ex ea nA lw hv ch St kp kq kN (run-tree f) (run-list f)

    run-list f [] rs le tvs nds e₀ m A V U ea nA lw hv ch St = record
      { N = 0 ; e′ = e₀ ; m′ = m ; A′ = A ; Wv = [] ; run = refl ; accE = ea ; val = M.sym (M.identityˡ A) ; nrm = nA ; wv = ↭-refl ; first = λ ()
      ; lE = lw ; hpV = hv ; chain = ch ; stk = St ; log = refl ; tr = tr-0 }
    run-list f ((mmu j (minl mone) , nv) ∷ L) rs le tvs (() ∷ nds)
    run-list f ((mmu j (minr pv) , nv) ∷ L) rs le (tv ∷ tvs) (nd ∷ nds) e₀ m A V U ea nA lw hv ch St =
      list-body f j pv nv L rs le tv tvs nds e₀ m A V U ea nA lw hv ch St (run-tree f) (run-list f L)
