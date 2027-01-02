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
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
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
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; sep; uniqR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng; rng-in; in-rng)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts
import Once.LinCore.VCode.Arm.TreeWrite.CopyWaits
import Once.LinCore.VCode.Arm.TreeWrite.HoleFill
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.TreeWrite.CopyWord

private
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)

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
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)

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
      -- (the walked node's fields already in registers as the node block starts: a prune's test's; the map's none)
      have  : List ℕ
      hvO   : ∀ {k} → k ∈ have → OwnF (kidsOf G 0) (proj₂ (layIn G 0)) k
      cpE   : TreeWrite.intoCopy x wC p qs fs have ws cc ≡ just (is , c″)
      flc   : TreeNames.flds x + proj₂ (layIn G 0) ≤ cc
      kU    : Unique (p ∷ qs)
      perm  : map (TreeWrite.src x wC p qs fs) (p ∷ qs) ↭ p ∷ qs
      kB    : ∀ {q} → q ∈ p ∷ qs → cellOff wC q < wC
      wB    : ∀ {j e} → (j , e) ∈ ws → cellOff wC j < wC
      -- the nodes copied (a prune's kept ones; the map's every node), the code a node is visited at (block 1: the map's
      -- head, a prune's test), the head's block, the node block's, the first waiting child's
      keep  : Id → MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → Bool
      visitC : VCode ℕ
      headL nodeL waitL : ℕ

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
      b1 : blockAt bl 1 ≡ just (vblock [] visitC)
      bh : blockAt bl headL ≡ just (vblock [] (vbumpt acc wC ⨾ vst d 0 acc ⨾ jmp nodeL []))
      b2 : blockAt bl nodeL ≡ just (vblock [] (seqI is (Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW.Wait.wts fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                                                    frm bl st x acc t wC (stepOf C) (TreeWrite.src x wC p qs fs) waitL qs)))
      wb : Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW.Wait.WB fmt ans bw {FS} U ncty wordOf ldConst fr P {G} frm bl st x acc t wC (stepOf C) (TreeWrite.src x wC p qs fs) waitL qs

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
    open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (css-pushK; szs-pushK; pushK-mem)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleFill.HF fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (KidsW)

    -- ★ a node's words, and its copy's writes at the copy's cell `c`
    module NodeAt {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) (nv : ℕ) (c : Id) where
      module ND = Node vvp at (trans (vv-len vvp) wlen) nv using (ci; H; hO; sym-ok; kids-at)
      module CO = Once.LinCore.VCode.Arm.TreeWrite.CopyWord.CR.Copy fmt ans bw {FS} U ncty wordOf ldConst fr P
                    lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ND.ci ND.H (syms pv nv) ND.sym-ok c using (CWOk; c[]; c∷; cwrs; wrC; wrC-miss)

    -- ★ the order the copies are allocated in, from block `N`, `K` of them: a kept node, its first child's tree, the
    -- pushed children's; a cut node none
    data AOT (φ : Id → ℕ) : ℕ → MV T × ℕ → ℕ → Set
    data AOL (φ : Id → ℕ) : ℕ → List (MV T × ℕ) → ℕ → Set

    data AOT φ where
      ao-nil  : ∀ {N j nv} → AOT φ N (mmu j (minl mone) , nv) 0
      ao-node : ∀ {N i pv nv kp kq K₁ K₂} → keep i pv nv ≡ true → φ i ≡ N → wk (kidsN pv nv) ≡ kp ∷ kq → AOT φ (suc N) kp K₁
              → AOL φ (suc N + K₁) (pushK kq []) K₂ → AOT φ N (mmu i (minr pv) , nv) (suc (K₁ + K₂))
      ao-cut  : ∀ {N i pv nv} → keep i pv nv ≡ false → AOT φ N (mmu i (minr pv) , nv) 0

    data AOL φ where
      ao[] : ∀ {N} → AOL φ N [] 0
      ao∷  : ∀ {N vn L K₁ K₂} → AOT φ N vn K₁ → AOL φ (N + K₁) L K₂ → AOL φ N (vn ∷ L) (K₁ + K₂)

    -- ★ the nodes a tree's run copies: kept ones, below kept ones
    data KIn (j : Id) : MV T × ℕ → Set where
      kin-here : ∀ {pv nv} → keep j pv nv ≡ true → KIn j (mmu j (minr pv) , nv)
      kin-kid  : ∀ {i pv nv kv} → keep i pv nv ≡ true → kv ∈ kidsN pv nv → KIn j kv → KIn j (mmu i (minr pv) , nv)

    -- (a kept-path node: a node)
    kin-nd : ∀ {j kv} → KIn j kv → isNil (proj₁ kv) ≡ false
    kin-nd (kin-here _)    = refl
    kin-nd (kin-kid _ _ _) = refl

    private
      f≢t : false ≡ true → Data.Empty.⊥
      f≢t ()

      kin-cut : ∀ {j i pv nv} → keep i pv nv ≡ false → KIn j (mmu i (minr pv) , nv) → Data.Empty.⊥
      kin-cut {nv = nv} k (kin-here k′)    = f≢t (trans (sym k) k′)
      kin-cut           k (kin-kid k′ _ _) = f≢t (trans (sym k) k′)

    -- (a child's size within its siblings')
    szs-mem : ∀ ks {kv} → kv ∈ ks → sz (proj₁ kv) ≤ szs ks
    szs-mem (kv ∷ ks) (here refl) = Data.Nat.Properties.m≤m+n (sz (proj₁ kv)) (szs ks)
    szs-mem (kv ∷ ks) (there m)   = Data.Nat.Properties.≤-trans (szs-mem ks m) (Data.Nat.Properties.m≤n+m (szs ks) (sz (proj₁ kv)))

    -- (every node kept: the copied nodes a tree's ids, the answer word the tree's)
    module AllKept (aK : ∀ i pv nv → keep i pv nv ≡ true) (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) where
      private
        css-mem : ∀ ks {j} → j ∈ css ks → Σ (MV T × ℕ) λ kv → kv ∈ ks × j ∈ cs (proj₁ kv)
        css-mem (kv ∷ ks) {j} m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (cs (proj₁ kv)) m)
          where
            by : j ∈ cs (proj₁ kv) ⊎ j ∈ css ks → Σ (MV T × ℕ) λ kv′ → kv′ ∈ kv ∷ ks × j ∈ cs (proj₁ kv′)
            by (inj₁ jm) = kv , here refl , jm
            by (inj₂ jm) = let (kv′ , km , jm′) = css-mem ks jm in kv′ , there km , jm′


      kin-all : ∀ f vn → sz (proj₁ vn) ≤ f → ∀ {j} → j ∈ cs (proj₁ vn) → KIn j vn
      kin-all f       (mmu i (minl _) , nv)  le      ()
      kin-all zero    (mmu i (minr pv) , nv) ()      m
      kin-all (suc f) (mmu i (minr pv) , nv) (s≤s le) (here refl) = kin-here (aK i pv nv)
      kin-all (suc f) (mmu i (minr pv) , nv) (s≤s le) (there m)   =
        let (kv , km , jm) = css-mem (kidsN pv nv) (subst (_ ∈_) (csK pv nv) m)
        in kin-kid (aK i pv nv) km (kin-all f kv (Data.Nat.Properties.≤-trans (szs-mem (kidsN pv nv) km) (subst (_≤ f) (sz-kids pv nv) le)) jm)

    -- ★ so a tree's copies are the blocks of its run
    module Range (φ : Id → ℕ) where
      ao-rng : ∀ {N vn K j} → AOT φ N vn K → KIn j vn → φ j ∈ rng N K
      aoL-rng : ∀ {N L K j kv} → AOL φ N L K → kv ∈ L → KIn j kv → φ j ∈ rng N K

      ao-rng ao-nil ()
      ao-rng (ao-cut k) ki = Data.Empty.⊥-elim (kin-cut k ki)
      ao-rng {N} (ao-node {K₁ = K₁} {K₂} k e kN A AL) (kin-here _) = subst (λ z → z ∈ rng N (suc (K₁ + K₂))) (sym e) (here refl)
      ao-rng {N} {mmu i (minr pv) , nv} (ao-node {kp = kp} {kq} {K₁} {K₂} k e kN A AL) (kin-kid _ km ki) =
        by (subst (_ ∈_) kN (PP′.∈-resp-↭ (↭-sym (wk-↭ pv nv)) km))
        where
          by : _ ∈ kp ∷ kq → _ ∈ rng N (suc (K₁ + K₂))
          by (here refl) = rng-sub (Data.Nat.Properties.n≤1+n N)
                             (Data.Nat.Properties.≤-trans (s≤s (Data.Nat.Properties.+-monoʳ-≤ N (Data.Nat.Properties.m≤m+n K₁ K₂)))
                                                          (Data.Nat.Properties.≤-reflexive (sym (Data.Nat.Properties.+-suc N (K₁ + K₂)))))
                             (ao-rng A ki)
          by (there m) = rng-sub (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n N) (Data.Nat.Properties.m≤m+n (suc N) K₁))
                           (Data.Nat.Properties.≤-reflexive (trans (cong suc (Data.Nat.Properties.+-assoc N K₁ K₂)) (sym (Data.Nat.Properties.+-suc N (K₁ + K₂)))))
                           (aoL-rng AL (pushK-mem kq [] m (kin-nd ki)) ki)

      aoL-rng ao[] () ki
      aoL-rng {N} (ao∷ {K₁ = K₁} {K₂} A AL) (here refl) ki = rng-sub Data.Nat.Properties.≤-refl (Data.Nat.Properties.+-monoʳ-≤ N (Data.Nat.Properties.m≤m+n K₁ K₂)) (ao-rng A ki)
      aoL-rng {N} (ao∷ {K₁ = K₁} {K₂} A AL) (there m)   ki = rng-sub (Data.Nat.Properties.m≤m+n N K₁) (Data.Nat.Properties.≤-reflexive (Data.Nat.Properties.+-assoc N K₁ K₂)) (aoL-rng AL m ki)

    -- ★ a tree's answer word: a cut node's the null
    ansW : (Id → ℕ) → MV T × ℕ → W
    ansW φ (mmu i (minr pv) , nv) = if keep i pv nv then treeW φ (mmu i (minr pv)) else treeW φ (mmu i (minl mone))
    ansW φ (mmu j (minl a) , nv) = treeW φ (mmu j (minl a))

    ansW-keep : ∀ φ {i pv nv} → keep i pv nv ≡ true → ansW φ (mmu i (minr pv) , nv) ≡ treeW φ (mmu i (minr pv))
    ansW-keep φ {i} {pv} k = cong (λ b → if b then treeW φ (mmu i (minr pv)) else treeW φ (mmu i (minl mone))) k

    ansW-cut : ∀ φ {i pv nv} → keep i pv nv ≡ false → ansW φ (mmu i (minr pv) , nv) ≡ treeW φ (mmu i (minl mone))
    ansW-cut φ {i} {pv} k = cong (λ b → if b then treeW φ (mmu i (minr pv)) else treeW φ (mmu i (minl mone))) k

    ansW-all : (∀ i pv nv → keep i pv nv ≡ true) → ∀ φ vn → ansW φ vn ≡ treeW φ (proj₁ vn)
    ansW-all aK φ (mmu i (minr pv) , nv) = ansW-keep φ (aK i pv nv)
    ansW-all aK φ (mmu j (minl o) , nv)  = refl

    -- ★ two children of one tree, its cells apart, have one answer word (a nil's word its own, a node's cells its own)
    ansW-ident : ∀ φ {K kv kv′} → kv ∈ K → kv′ ∈ K → Unique (css K) → proj₁ kv ≡ proj₁ kv′ → ansW φ kv ≡ ansW φ kv′
    ansW-ident φ {K} {kv} {kv′} m m′ un e = go m m′ un
      where
        cs-in : ∀ {L k j} → k ∈ L → j ∈ cs (proj₁ k) → j ∈ css L
        cs-in {k ∷ L} (here refl) jm = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ jm
        cs-in {k ∷ L} (there km)  jm = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (cs (proj₁ k)) (cs-in km jm)
        apart : ∀ (a b : MV T × ℕ) → (∀ {j j′} → j ∈ cs (proj₁ a) → j′ ∈ cs (proj₁ b) → ¬ j ≡ j′) → proj₁ a ≡ proj₁ b → ansW φ a ≡ ansW φ b
        apart (mmu j (minl o) , n) (_ , n′) dj refl = refl
        apart (mmu j (minr pv) , n) (_ , n′) dj refl = Data.Empty.⊥-elim (dj (here refl) (here refl) refl)
        go : ∀ {L} → kv ∈ L → kv′ ∈ L → Unique (css L) → ansW φ kv ≡ ansW φ kv′
        go (here refl) (here refl) u = refl
        go {k ∷ L} (here refl) (there m₂) u = apart kv kv′ (λ jm jm′ → sep (cs (proj₁ k)) u jm (cs-in m₂ jm′)) e
        go {k ∷ L} (there m₁) (here refl) u = sym (apart kv′ kv (λ jm jm′ → sep (cs (proj₁ k)) u jm (cs-in m₁ jm′)) (sym e))
        go {k ∷ L} (there m₁) (there m₂) u = go m₁ m₂ (uniqR (cs (proj₁ k)) u)

    -- ★ what a node's copy means (`CopyNode` proves it), at subtrees `Good`, the answer's cells placed by `φ`, live at `alF`
    record CMeaning {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (alF : AllocState {FS}) : Set where
      field
        mc-ok    : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv c → keep i pv nv ≡ true → NodeAt.CO.CWOk vvp at nv c ws
        mc-nil   : ∀ j nv h → Good (mmu j (minl mone) , nv) → VV (φ , h , alF) (ansOf (mmu j (minl mone) , nv)) (treeW φ (mmu j (minl mone)) ∷ [])
        mc-cut   : ∀ i pv nv h → keep i pv nv ≡ false → Good (mmu i (minr pv) , nv)
                 → VV (φ , h , alF) (ansOf (mmu i (minr pv) , nv)) (treeW φ (mmu i (minl mone)) ∷ [])
        mc-node  : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv (h H₀ : HeapLocation → Maybe W)
                 → (kk : keep i pv nv ≡ true) → Good (mmu i (minr pv) , nv)
                 → (∀ k → (∀ {q} → q ∈ p ∷ qs → ¬ k ≡ cellOff wC q)
                        → h (cellLoc (place φ i) k) ≡ NodeAt.CO.wrC vvp at nv (place φ i) H₀ (NodeAt.CO.cwrs vvp at nv (place φ i) (mc-ok vvp at nv (place φ i) kk)) (cellLoc (place φ i) k))
                 → KidsW h (place φ i) wC (ansW φ) (p ∷ qs) (wk (kidsN pv nv))
                 → All (λ kv → VV (φ , h , alF) (ansOf kv) (ansW φ kv ∷ [])) (kidsN pv nv)
                 → LiveB alF (φ i) wC
                 → VV (φ , h , alF) (ansOf (mmu i (minr pv) , nv)) (treeW φ (mmu i (minr pv)) ∷ [])
        mc-kids  : ∀ i pv nv → keep i pv nv ≡ true → Good (mmu i (minr pv) , nv) → All Good (kidsN pv nv)
        mc-cells : ∀ vn → Good vn → ∀ j → 1 ≤ cnt (ansOf vn) j → 1 ≤ φ j → KIn j vn
