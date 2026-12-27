-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopySetup — plan 0.159, the other tree walks, map B33: ★ THE LENT COPY'S LOOP, ITS
-- FIXED FACTS. The node block's parts (`CCode`: the copy's words `ws` as `intoCopy` lowers them, the children's fields
-- apart and in the cell) and the function's blocks at a call (`CSetup`); the order the copies are allocated in (`AOT`,
-- `AOL`: a node, its first child's tree, then the pushed children's trees as they are popped), so a tree's copies are
-- the blocks of its run (`ao-rng`); what a node's copy means (`CMeaning`, `CopyNode` proves it): the words written, the
-- children's fields, the children's answers, the answer's node.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (wks; wks-↭)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.CopySetup (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vst; vaddr; vbumpt; vpop; brt; jmp; _⨾_; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng; rng-in; in-rng)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts
import Once.LinCore.VCode.Arm.TreeWrite.CopyWaits
import Once.LinCore.VCode.Arm.TreeWrite.CopyWord

private
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties

  -- (a run's blocks within another's)
  rng-sub : ∀ {N k N′ k′ b} → N′ ≤ N → N + k ≤ N′ + k′ → b ∈ rng N k → b ∈ rng N′ k′
  rng-sub {N} {k} {N′} {k′} le1 le2 m = let (lo , hi) = rng-in N k m in in-rng N′ k′ (Data.Nat.Properties.≤-trans le1 lo) (Data.Nat.Properties.<-≤-trans hi le2)

module CSU {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc; At)
  open VRelW {FS} U wordOf using (VV; place; vv-len; LiveB)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; blockAt)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC)
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite)

  -- ★ the loop's fixed facts: the node block's parts
  record CCode : Set₁ where
    field
      lok   : LitOK
      oV    : OpC
      {G}   : LF
      fG    : Flat G
      LS    : SM.LayerSem fG
      x wC p : ℕ
      qs    : List ℕ
      fs    : List SV
      kE    : p ∷ qs ≡ kidsOf G 0
      nE    : proj₂ (layIn G 0) ≡ wC
      wlen  : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC
      popL takeL endL : ℕ
      ws    : List (ℕ × SV)
      is    : List (VIns ℕ)
      cc c″ : ℕ
      cpE   : TreeWrite.intoCopy x wC p qs fs [] ws cc ≡ just (is , c″)
      flc   : TreeNames.flds x + proj₂ (layIn G 0) ≤ cc
      kU    : Unique (p ∷ qs)
      perm  : map (TreeWrite.src x wC p qs fs) (p ∷ qs) ↭ p ∷ qs
      kB    : ∀ {q} → q ∈ p ∷ qs → cellOff wC q < wC
      wB    : ∀ {j e} → (j , e) ∈ ws → cellOff wC j < wC

  -- the node block's last part: the first child's hole and word, the branch on it
  stepOf : CCode → VCode ℕ
  stepOf C = vaddr (TreeNames.d x) (TreeNames.acc x) (cellOff wC p) ⨾ vld x x (cellOff wC (TreeWrite.src x wC p qs fs p)) ⨾ brt x popL [] 1 []
    where open CCode C

  -- ★ at a call: the function's blocks at its frame and stack
  record CSetup (C : CCode) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) : Set where
    open CCode C
    open TreeNames x using (t; acc; d)
    field
      bp : blockAt bl popL ≡ just (vblock [] (vst d 0 x ⨾ vpop d ⨾ brt d endL [] takeL []))
      bt : blockAt bl takeL ≡ just (vblock [] (vld x d 0 ⨾ jmp 1 []))
      b1 : blockAt bl 1 ≡ just (vblock [] (vbumpt acc wC ⨾ vst d 0 acc ⨾ jmp 2 []))
      b2 : blockAt bl 2 ≡ just (vblock [] (seqI is (Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW.Wait.wts fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                                                    frm bl st x acc t wC (stepOf C) (TreeWrite.src x wC p qs fs) 3 qs)))
      wb : Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW.Wait.WB fmt ans bw {FS} U ncty wordOf ldConst fr P {G} frm bl st x acc t wC (stepOf C) (TreeWrite.src x wC p qs fs) 3 qs

  module Loop {C : CCode} {frm : ℕ} {bl : List (VBlock ℕ)} {st : List Susp} (S : CSetup C frm bl st)
              (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open CCode C
    open CSetup S
    open SM fG using (sz; szL; szs; szs-↭)
    open SlotsOf {G} using (T)
    open SM.LayerSem LS using (kidsN; syms; kids-len; sz-kids)
    open TCs fG using (cs; csL; css; css-↭)

    -- ★ the walked children: copy slot q's child the walked node's at field `src q`
    src : ℕ → ℕ
    src = TreeWrite.src x wC p qs fs

    wk : List (MV T × ℕ) → List (MV T × ℕ)
    wk = wks (p ∷ qs) (map src (p ∷ qs))

    wk-↭ : ∀ pv nv → wk (kidsN pv nv) ↭ kidsN pv nv
    wk-↭ pv nv = wks-↭ p qs (map src (p ∷ qs)) (kidsN pv nv) kU (trans (cong length kE) (kids-len pv nv)) perm
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil; pushK; KidsAt)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV; n; ks)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF.At fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS θ hp₀ al₀ wC nE using (module Node)
    open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (css-pushK; szs-pushK)

    -- ★ a node's words, and its copy's writes at the copy's cell `c`
    module NodeAt {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) (nv : ℕ) (c : Id) where
      module ND = Node vvp at (trans (vv-len vvp) wlen) nv
      module CO = Once.LinCore.VCode.Arm.TreeWrite.CopyWord.CR.Copy fmt ans bw {FS} U ncty wordOf ldConst fr P
                    lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ND.ci ND.H (syms pv nv) ND.sym-ok c

    -- ★ the order the copies are allocated in, from block `N`: a node, its first child's tree, the pushed children's
    data AOT (φ : Id → ℕ) : ℕ → MV T × ℕ → Set
    data AOL (φ : Id → ℕ) : ℕ → List (MV T × ℕ) → Set

    data AOT φ where
      ao-nil  : ∀ {N j nv} → AOT φ N (mmu j (minl mone) , nv)
      ao-node : ∀ {N i pv nv kp kq} → φ i ≡ N → wk (kidsN pv nv) ≡ kp ∷ kq → AOT φ (suc N) kp → AOL φ (suc N + sz (proj₁ kp)) (pushK kq [])
              → AOT φ N (mmu i (minr pv) , nv)

    data AOL φ where
      ao[] : ∀ {N} → AOL φ N []
      ao∷  : ∀ {N vn L} → AOT φ N vn → AOL φ (N + sz (proj₁ vn)) L → AOL φ N (vn ∷ L)

    -- ★ so a tree's copies are the blocks of its run
    module Range (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) (φ : Id → ℕ) where
      ao-rng : ∀ {N vn j} → AOT φ N vn → j ∈ cs (proj₁ vn) → φ j ∈ rng N (sz (proj₁ vn))
      aoL-rng : ∀ {N L j} → AOL φ N L → j ∈ css L → φ j ∈ rng N (szs L)

      ao-rng ao-nil ()
      ao-rng {N} {mmu i (minr pv) , nv} (ao-node {kp = kp} {kq} e kN A AL) (here refl) = subst (λ z → z ∈ rng N (suc (szL fG pv))) (sym e) (here refl)
      ao-rng {N} {mmu i (minr pv) , nv} {j} (ao-node {kp = kp} {kq} e kN A AL) (there m) = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (cs (proj₁ kp)) m′)
        where
          SZ : szL fG pv ≡ sz (proj₁ kp) + szs kq
          SZ = trans (sz-kids pv nv) (trans (szs-↭ (↭-sym (wk-↭ pv nv))) (cong szs kN))
          m′ : j ∈ cs (proj₁ kp) ++ css kq
          m′ = PP′.∈-resp-↭ (↭-trans (↭-reflexive (csK pv nv)) (↭-trans (css-↭ (↭-sym (wk-↭ pv nv))) (↭-reflexive (cong css kN)))) m
          by : (j ∈ cs (proj₁ kp)) ⊎ (j ∈ css kq) → φ j ∈ rng N (suc (szL fG pv))
          by (inj₁ a) = rng-sub (Data.Nat.Properties.n≤1+n N)
                          (subst (_≤ N + suc (szL fG pv)) refl
                            (Data.Nat.Properties.≤-trans (s≤s (Data.Nat.Properties.+-monoʳ-≤ N (subst (sz (proj₁ kp) ≤_) (sym SZ) (Data.Nat.Properties.m≤m+n (sz (proj₁ kp)) (szs kq)))))
                               (Data.Nat.Properties.≤-reflexive (sym (Data.Nat.Properties.+-suc N (szL fG pv))))))
                          (ao-rng A a)
          by (inj₂ b) = rng-sub (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n N) (Data.Nat.Properties.m≤m+n (suc N) (sz (proj₁ kp))))
                          (Data.Nat.Properties.≤-reflexive EQ)
                          (aoL-rng AL (PP′.∈-resp-↭ (↭-sym (↭-trans (css-pushK kq []) (↭-reflexive (Data.List.Properties.++-identityʳ (css kq))))) b))
            where
              EQ : suc N + sz (proj₁ kp) + szs (pushK kq []) ≡ N + suc (szL fG pv)
              EQ = trans (cong (λ z → suc N + sz (proj₁ kp) + z) (trans (szs-pushK kq []) (Data.Nat.Properties.+-identityʳ (szs kq))))
                     (trans (cong suc (Data.Nat.Properties.+-assoc N (sz (proj₁ kp)) (szs kq)))
                            (trans (cong (λ z → suc (N + z)) (sym SZ)) (sym (Data.Nat.Properties.+-suc N (szL fG pv)))))

      aoL-rng ao[] ()
      aoL-rng {N} {vn ∷ L} {j} (ao∷ A AL) m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (cs (proj₁ vn)) m)
        where
          by : (j ∈ cs (proj₁ vn)) ⊎ (j ∈ css L) → φ j ∈ rng N (sz (proj₁ vn) + szs L)
          by (inj₁ a) = rng-sub Data.Nat.Properties.≤-refl (Data.Nat.Properties.+-monoʳ-≤ N (Data.Nat.Properties.m≤m+n (sz (proj₁ vn)) (szs L))) (ao-rng A a)
          by (inj₂ b) = rng-sub (Data.Nat.Properties.m≤m+n N (sz (proj₁ vn))) (Data.Nat.Properties.≤-reflexive (Data.Nat.Properties.+-assoc N (sz (proj₁ vn)) (szs L))) (aoL-rng AL b)

    -- ★ what a node's copy means (`CopyNode` proves it), at subtrees `Good`, the answer's cells placed by `φ`, live at `alF`
    record CMeaning {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (alF : AllocState {FS}) : Set where
      field
        mc-ok    : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv c → NodeAt.CO.CWOk vvp at nv c ws
        mc-nil   : ∀ j nv h → Good (mmu j (minl mone) , nv) → VV (φ , h , alF) (ansOf (mmu j (minl mone) , nv)) (treeW φ (mmu j (minl mone)) ∷ [])
        mc-node  : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv (h H₀ : HeapLocation → Maybe W)
                 → Good (mmu i (minr pv) , nv)
                 → (∀ k → (∀ {q} → q ∈ p ∷ qs → ¬ k ≡ cellOff wC q)
                        → h (cellLoc (place φ i) k) ≡ NodeAt.CO.wrC vvp at nv (place φ i) H₀ (NodeAt.CO.cwrs vvp at nv (place φ i) (mc-ok vvp at nv (place φ i))) (cellLoc (place φ i) k))
                 → KidsAt h (place φ i) φ wC (p ∷ qs) (wk (kidsN pv nv))
                 → All (λ kv → VV (φ , h , alF) (ansOf kv) (treeW φ (proj₁ kv) ∷ [])) (kidsN pv nv)
                 → LiveB alF (φ i) wC
                 → VV (φ , h , alF) (ansOf (mmu i (minr pv) , nv)) (treeW φ (mmu i (minr pv)) ∷ [])
        mc-kids  : ∀ i pv nv → Good (mmu i (minr pv) , nv) → All Good (kidsN pv nv)
        mc-cells : ∀ vn → Good vn → ∀ j → 1 ≤ cnt (ansOf vn) j → 1 ≤ φ j → φ j ∈ map φ (cs (proj₁ vn))
