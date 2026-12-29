-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.NodeCopy — plan 0.159, the other tree walks, map B29: ★ THE LENT COPY'S NODE BLOCK
-- RUN. Its code at a node (`Lowering.TreeWrite.copyFun`'s node block, read in place by `CopyCode`): the node's words
-- into its copy (`CopyWrites.copy-run`), the waiting children's words into the copy's fields and the nodes' holes
-- pushed (`CopyWaits.waits-run`), the first child's hole taken (`h`, the copy's field), the child loaded into `x`, the
-- branch: to the pop block where it is nil, to the head block where it is a node (`node-copy`). As
-- `NodeMap.NM.Node.node-map` for the owned map, the walked node only read, the heap written at the copy alone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; pred; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
import Data.Bool.ListAction
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)
import Once.Memory.HeapAddress
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)

module Once.LinCore.VCode.Arm.TreeWrite.NodeCopy (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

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
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.TreeWrite.CopyWaits
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.CopyWord
import Once.LinCore.VCode.Arm.TreeWrite.CopyWrites

module NC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ld-step; ldM; LitOK; ltb; wh-miss)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr; vaddr-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; step+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; enterN)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; isNil; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; hpOf; Pend; stkH)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (module Wait)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+)
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite)

  -- `popL`/`headL` the pop and head blocks, `waitL` the first push block
  module Node (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (n : ℕ) (ks : List ℕ) (popL headL waitL : ℕ) where
    open TreeNames x using (t; flds; acc; d)
    open TreeWrite x wC p qs fs using (intoCopy; off; src)

    stepC : VCode ℕ
    stepC = vaddr d acc (cellOff wC p) ⨾ vld x x (cellOff wC (src p)) ⨾ brt x popL [] headL []

    open Wait frm bl st x acc t wC stepC src using (wts; WB; WOut; module WOut; waits-run; pushH; wrQ; ka-wr; ka-eq)

    -- (the walk's names apart)
    x≢t : ¬ x ≡ t
    x≢t = Data.Nat.Properties.m≢1+n+m x {2}
    m≢t : ¬ acc ≡ t
    m≢t q = Data.Nat.Properties.m≢1+n+m x {0} (sym (cong (λ z → pred (pred (pred z))) q))
    d≢x : ¬ d ≡ x
    d≢x q = Data.Nat.Properties.m≢1+n+m x {4} (sym q)

    -- ★ what the node block's run gives
    record NOut (cd : VCode ℕ) (e₀ : Env) (m₀ : Mem) (popC headC : VCode ℕ) (vp : MV T) (θ : Id → ℕ) (c : Id)
                (a₀ : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (H′ : Heap) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl cd e₀ m₀ st) ≡ vstate frm bl (if isNil vp then popC else headC) e′ m′ st
        xE    : e′ x ≡ just (treeW θ vp)
        hE    : e′ d ≡ just (addrPtr c (cellOff wC p))
        heap  : ∀ l → hpOf m′ l ≡ H′ l
        log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        stk   : Stk a₀ M rs m′
        tr    : Tr N (vstate frm bl cd e₀ m₀ st)

    private
      size-enterN : ∀ k (a : AllocState {FS}) y → AllocState.block-size (enterN k a) y ≡ AllocState.block-size a y
      size-enterN zero    a y = refl
      size-enterN (suc k) a y = size-enterN k a y

      bs-of : ∀ {a₀ M rs mm} → Stk a₀ M rs mm → ∀ y → AllocState.block-size (Mem.alloc mm) y ≡ AllocState.block-size a₀ y
      bs-of {a₀} {M} {rs} S y = trans (cong (λ a → AllocState.block-size a y) (Stk.al S)) (size-enterN (Data.List.length rs) a₀ y)

      fr-of : ∀ {a₀ M rs mm} → Stk a₀ M rs mm → ∀ y → AllocState.freed (Mem.alloc mm) y ≡ M y
      fr-of S y = cong (λ a → AllocState.freed a y) (Stk.al S)

      ser-ne : ∀ {c ci : Id} {o k} → ¬ serial c ≡ serial ci → ¬ cellLoc c o ≡ cellLoc ci k
      ser-ne ne eq = ne (cong (λ l → Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref l)) eq)

    -- (the walked node's words, read at a heap that agrees on its cell)
    ka-at : ∀ {hp hp′ : Heap} {ci θ qs′ ks′} → (∀ k → hp′ (cellLoc ci k) ≡ hp (cellLoc ci k)) → KidsAt hp ci θ wC qs′ ks′ → KidsAt hp′ ci θ wC qs′ ks′
    ka-at q ka[] = ka[]
    ka-at q (ka∷ h K) = ka∷ (trans (q _) h) (ka-at q K)

    -- the copy's writes miss the walked node
    wrQ-miss : ∀ c θ qs′ ks′ (hp : Heap) {ci : Id} {k} → ¬ serial c ≡ serial ci → wrQ c θ qs′ ks′ hp (cellLoc ci k) ≡ hp (cellLoc ci k)
    wrQ-miss c θ []         ks′             hp ne = refl
    wrQ-miss c θ (q ∷ qs′) []               hp ne = refl
    wrQ-miss c θ (q ∷ qs′) ((v , nv) ∷ ks′) hp {ci} {k} ne =
      trans (wrQ-miss c θ qs′ ks′ (Once.CCC.Machine.SMCore.MemOps.writeHeapMem {FS} hp (cellLoc c (cellOff wC q)) (treeW θ v)) {ci} {k} ne) (wh-miss hp (cellLoc c (cellOff wC q)) (treeW θ v) (cellLoc ci k) (ser-ne {c} {ci} {cellOff wC q} {k} ne))

    -- ★★ THE NODE BLOCK'S RUN
    node-copy : ∀ (ci : Id) (H : ℕ → W) (ss : Syms) (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h) (c : Id)
              → let open Once.LinCore.VCode.Arm.TreeWrite.CopyWrites.CR.Copy fmt ans bw {FS} U ncty wordOf ldConst fr P
                           lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H ss sym-ok c using (module CW) in
                ∀ have ws (ok : CW.CWOk ws) cc {is c″} → intoCopy have ws cc ≡ just (is , c″) → flds + n ≤ cc
              → (∀ {k} → k ∈ have → OwnF ks n k)
              → WB waitL qs → ∀ (popC headC : VCode ℕ) → blockAt bl popL ≡ just (vblock [] popC) → blockAt bl headL ≡ just (vblock [] headC)
              → ∀ (e₀ : Env) m θ {a₀ M} base kidsQ vp → e₀ x ≡ just (cellPtr ci) → e₀ acc ≡ just (cellPtr c) → CW.FA have e₀ → ¬ serial c ≡ serial ci
              → (∀ {k} → OwnF ks n k → hpOf m (cellLoc ci (off k)) ≡ just (H k))
              → M (serial c) ≡ false
              → (∀ {j e} → (j , e) ∈ ws → off j < AllocState.block-size a₀ (serial c))
              → (∀ {q} → q ∈ qs → off q < AllocState.block-size a₀ (serial c)) → off p < AllocState.block-size a₀ (serial c)
              → KidsAt (hpOf m) ci θ wC (map src qs) kidsQ → hpOf m (cellLoc ci (off (src p))) ≡ just (treeW θ vp)
              → Stk a₀ M base m
              → NOut (seqI is (wts waitL qs)) e₀ m popC headC vp θ c a₀ M (stkH (pushH c qs kidsQ []) ++ base)
                     (wrQ c θ qs kidsQ (CW.wrC (hpOf m) (CW.cwrs ok)))
    node-copy ci H ss sym-ok c have ws ok cc {is} {c″} eqI flc hv wb popC headC bp bh e₀ m θ {a₀} {M} base kidsQ vp ex em fa nc hw live bnd bndQ bndP KA hp S = record
      { N = CO.COut.N O1 + (WOut.N O2 + 3) ; e′ = e₄ ; m′ = m₄
      ; run = RUN ; xE = set-hit e₃ x w
      ; hE = trans (set-miss e₃ x w d d≢x) (set-hit e₂ d (addrPtr c (off p)))
      ; heap = λ l → trans (WOut.heap O2 l) (Wait.wrQ-cong frm bl st x acc t wC stepC src c θ qs kidsQ (CO.COut.heap O1) l)
      ; log = trans (WOut.log O2) (CO.COut.log O1)
      ; stk = stk-same (WOut.stk O2) refl (λ _ _ → refl) (Stk.hlt (WOut.stk O2))
      ; tr = TR }
      where
        module CO = Once.LinCore.VCode.Arm.TreeWrite.CopyWrites.CR.Copy fmt ans bw {FS} U ncty wordOf ldConst fr P
                      lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ci H ss sym-ok c
        O1 = CO.copy-run have ws ok cc eqI flc hv (wts waitL qs) e₀ m ex em fa hw nc
               (trans (fr-of S (serial c)) live) (λ mem → subst (off _ <_) (sym (bs-of S (serial c))) (bnd mem)) (Stk.hlt S)
        e₁ = CO.COut.e′ O1
        m₁ = CO.COut.m′ O1
        xlt : x < flds
        xlt = Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5})
        accl : acc < flds
        accl = Data.Nat.Properties.+-monoˡ-< x {4} {6} (Data.Nat.Properties.<-trans (Data.Nat.Properties.n<1+n 4) (Data.Nat.Properties.n<1+n 5))
        ex₁ : e₁ x ≡ just (cellPtr ci)
        ex₁ = trans (CO.COut.keepE O1 x xlt) ex
        em₁ : e₁ acc ≡ just (cellPtr c)
        em₁ = trans (CO.COut.keepE O1 acc accl) em
        -- the copy's words miss the walked node
        hci : ∀ k → hpOf m₁ (cellLoc ci k) ≡ hpOf m (cellLoc ci k)
        hci k = trans (CO.COut.heap O1 _) (CO.CW.wrC-miss (hpOf m) (CO.CW.cwrs ok) (cellLoc ci k) (λ {j} → ser-ne {c} {ci} {off j} {k} nc))
        S₁ : Stk a₀ M (stkH [] ++ base) m₁
        S₁ = stk-same S (CO.COut.al O1) (CO.COut.stk O1) (CO.COut.hlt O1)
        O2 : WOut waitL qs e₁ m₁ a₀ M θ c kidsQ [] base
        O2 = waits-run waitL qs wb ci c θ kidsQ e₁ [] base m₁ x≢t m≢t ex₁ em₁ nc live bndQ (ka-at hci KA) S₁
        e₂ = WOut.e′ O2
        m₂ = WOut.m′ O2
        S₂ = WOut.stk O2
        ex₂ : e₂ x ≡ just (cellPtr ci)
        ex₂ = trans (WOut.keepE O2 x x≢t) ex₁
        em₂ : e₂ acc ≡ just (cellPtr c)
        em₂ = trans (WOut.keepE O2 acc m≢t) em₁
        w : W
        w = treeW θ vp
        a = addrPtr c (off p)
        e₃ = set e₂ d a
        m₃ = ldM m₂ (cellPtr c) a
        hp₂ : hpOf m₂ (cellLoc ci (off (src p))) ≡ just w
        hp₂ = trans (WOut.heap O2 _) (trans (wrQ-miss c θ qs kidsQ (hpOf m₁) {ci} {off (src p)} nc) (trans (hci _) hp))
        ex₃ : e₃ x ≡ just (cellPtr ci)
        ex₃ = trans (set-miss e₂ d a x (λ q → d≢x (sym q))) ex₂
        e₄ = set e₃ x w
        m₄ = ldM m₃ (cellPtr ci) w
        σ₀ σ₂ σ₃ σ₄ σ₅ σ₆ : VState
        σ₀ = vstate frm bl (seqI is (wts waitL qs)) e₀ m st
        σ₂ = vstate frm bl (wts waitL qs) e₁ m₁ st
        σ₃ = vstate frm bl stepC e₂ m₂ st
        σ₄ = vstate frm bl (vld x x (cellOff wC (src p)) ⨾ brt x popL [] headL []) e₃ m₃ st
        σ₅ = vstate frm bl (brt x popL [] headL []) e₄ m₄ st
        σ₆ = vstate frm bl (if isNil vp then popC else headC) e₄ m₄ st
        L3 : stepS P σ₃ ≡ σ₄
        L3 = vaddr-step frm bl (vld x x (cellOff wC (src p)) ⨾ brt x popL [] headL []) st d acc c (off p) e₂ m₂ em₂
               (ltb (off p) _ (subst (off p <_) (sym (bs-of S₂ (serial c))) bndP)) (Stk.hlt S₂)
        L4 : stepS P σ₄ ≡ σ₅
        L4 = ld-step frm bl (brt x popL [] headL []) st x x (cellOff wC (src p)) ci e₃ m₃ ex₃ hp₂ (Stk.hlt S₂)
        jmp-if : ∀ b → (if b then jumpS σ₅ popL [] else jumpS σ₅ headL []) ≡ vstate frm bl (if b then popC else headC) e₄ m₄ st
        jmp-if true  = jump-eq σ₅ popL [] bp refl
        jmp-if false = jump-eq σ₅ headL [] bh refl
        R4 : stepsS P 3 σ₃ ≡ σ₆
        R4 = step+ 2 σ₃ σ₄ L3 (step+ 1 σ₄ σ₅ L4 (step+ 0 σ₅ σ₆ (trans (brt-step frm bl st x popL [] headL [] e₄ m₄ (set-hit e₃ x w) (tag-tree θ vp) (Stk.hlt S₂)) (jmp-if (isNil vp))) refl))
        T4 : Tr 3 σ₃
        T6 : Tr 1 σ₅
        T6 = tr-step {0} {σ₅} (λ _ → Data.Unit.Base.tt) (λ _ ())
        T5 : Tr 2 σ₄
        T5 = tr-step {1} {σ₄} (λ _ → Data.Unit.Base.tt) (subst (Tr 1) (sym L4) T6)
        T4 = tr-step {2} {σ₃} (λ _ → Data.Unit.Base.tt) (subst (Tr 2) (sym L3) T5)
        RUN : stepsS P (CO.COut.N O1 + (WOut.N O2 + 3)) σ₀ ≡ σ₆
        RUN = steps-∘ (CO.COut.N O1) (WOut.N O2 + 3) σ₀ σ₂ σ₆ (CO.COut.run O1) (steps-∘ (WOut.N O2) 3 σ₂ σ₃ σ₆ (WOut.run O2) R4)
        TR : Tr (CO.COut.N O1 + (WOut.N O2 + 3)) σ₀
        TR = tr-+ (CO.COut.tr O1) (subst (Tr (WOut.N O2 + 3)) (sym (CO.COut.run O1)) (tr-+ (WOut.tr O2) (subst (Tr 3) (sym (WOut.run O2)) T4)))
