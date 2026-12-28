-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FnWalk — plan 0.159, the other tree walks, drop D3: ★★ THE OWNED WALK'S BODY (the sum's,
-- `FnOwn`; a tree's free's), over its carried part, its node's terms' run, its entry and its answer's names; as the sum's, run end to
-- end: the sum's start, the root's word kept under the walk's stop (`vpush x ⨾ vtag l null ⨾ vpush l`, block 0), the
-- walk (`LoopOwn.LO.Loop.run-tree`: each node met linked to the one before), the stop popped, the root's word popped into
-- `r`, the chain from the last met (`l`) to the root freed (`vfreec l r wC`, `Free.FR.freeLnk`), the sum returned: the
-- tree's cells freed, every other word as the call found it (`ChainFree.CF.freed-walk`). As `FnLent.FL.Fn.lent-body`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Integer.Base using (+_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; SV-Tag)

module Once.LinCore.VCode.Arm.TreeWalk.FnWalk (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Bt; Kone; _⊕f_; Sig; lit)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vlit; vtag; vpush; vpop; vfreec; jmp; brt; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (module CS)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (wordMonoid; norm-norm)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.LoopOwn
import Once.LinCore.VCode.Arm.TreeWalk.TermsRun
import Once.LinCore.VCode.Arm.TreeWalk.Free
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.CCC.Codegen.AllocExpandChain
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; module VS)
import Once.LinCore.VCode.Arm.TreeWalk.Call
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Trace.Residue

private
  module M = CommutativeMonoid (wordMonoid plus)

  -- two words in range, the same in range: the same
  exact : ∀ {a b : Word} → norm a ≡ a → norm b ≡ b → norm a ≡ norm b → a ≡ b
  exact na nb e = trans (sym na) (trans e nb)

module FW {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM; pushM; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (place)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; lit-step; tag-step; outM; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Freed; Cells; module Cells; brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (Stk; module Stk; stk-push; stk-pop; out-pop; pop-step; same-pop; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.TreeWalk.Call.TWC fmt ans bw {FS} U ncty wordOf ldConst fr P using (BodyRun)
  open Once.LinCore.VCode.Arm.TreeWalk.Free.FR fmt ans bw {FS} U ncty wordOf ldConst fr P using (freeLnk)
  open Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF fmt ans bw {FS} U ncty wordOf ldConst fr P using (ser-map; cs-tids; cells-↭; freed-walk)
  open VS {FS} U wordOf using (LW; Chain; ends)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk; lnk-frame)
  open Lowering U ncty using (module TreeSumCode; module TreeNames; cellOff)
  open CS U ncty using (sumF)

  -- (runs and traces composed over state variables: no step is computed)
  tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
  tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

  tr2 : ∀ (σ τ : VState) → stepS P σ ≡ τ → VResR σ → VResR τ → Tr 2 σ
  tr2 σ τ q a b′ = tr-step a (subst (Tr 1) (sym q) (tr-step b′ tr-0))

  r2 : ∀ (σ τ υ : VState) → stepS P σ ≡ τ → stepS P τ ≡ υ → stepsS P 2 σ ≡ υ
  r2 σ τ υ a b′ = step+ 1 σ τ a (step+ 0 τ υ b′ refl)


  -- ★ the owned walk's entry: from the body's entry to the root's test, the carried part holding the start `A₀`, the
  -- registers but the accumulator kept, the memory but its output kept (the sum's: the literal 0; the free's: none)
  EntryRun : (F : VFun ℕ) (st : List Susp) (x : ℕ) (a₀ : AllocState {FS}) (M₀ : ℕ → Bool) (Ac : ⟦ int ⟧b → Env → Set) (A₀ : Word) → Set
  EntryRun F st x a₀ M₀ Ac A₀ = ∀ (eP : Env) mE → Stk a₀ M₀ [] mE →
    Σ ℕ λ k → Σ Env λ e₁ → Σ Mem λ m₁ →
      stepsS P k (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st) ≡ vstate (fr F) (VFun.blocks F) (brt x 4 [] 0 []) e₁ m₁ st
      × Tr k (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st)
      × (∀ y → ¬ y ≡ TreeNames.acc x → e₁ y ≡ eP y) × Ac A₀ e₁ × Stk a₀ M₀ [] m₁
      × (∀ hl → LocState.heapMem (Mem.loc m₁) hl ≡ LocState.heapMem (Mem.loc mE) hl) × Mem.alloc m₁ ≡ Mem.alloc mE
      × LocState.ev-log (Mem.loc m₁) ≡ LocState.ev-log (Mem.loc mE)

  -- ★ the owned walk's body run: from the entry to `ret rs`, `Ac A` after, the cells freed
  WalkRun : (F : VFun ℕ) (rs : List ℕ) → List Susp → Env → Mem → (Env → Set) → List Id → Set
  WalkRun F rs st eP mE H is =
    Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st)
                                          ≡ vstate (fr F) (VFun.blocks F) (ret rs) e′ m′ st
      × H e′ × Freed mE m′ is × Tr N (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st)

  -- ★★ THE OWNED WALK'S FUNCTION (`Lowering.TreeRead`'s blocks, owned): over its carried part (`Ac`), its node's
  -- terms' run (`tsR`), its entry (`entR`) and its answer's names (`rs`): the sum's (`Fn`, below), a tree's free's
  module Walk {G : LF} (fG : Flat G) {es : List SV} (SS : SM.SumSem fG es)
            (x wC p : ℕ) (qs : List ℕ) (kE : p ∷ qs ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
            (wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC) (offP : cellOff wC p ≡ suc p)
            (F : VFun ℕ) (nodeC : VCode ℕ) (rs : List ℕ)
            (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vpush x ⨾ vtag (TreeNames.l x) nullTag ⨾ vpush (TreeNames.l x) ⨾ jmp 1 [])))
            (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] nodeC))
            (b2 : blockAt (VFun.blocks F) 2 ≡ just (vblock [] (vpop x ⨾ brt x 3 [] 1 [])))
            (b3 : blockAt (VFun.blocks F) 3 ≡ just (vblock [] (vpop (TreeNames.r x) ⨾ vfreec (TreeNames.l x) (TreeNames.r x) wC ⨾ ret rs)))
            (b4 : blockAt (VFun.blocks F) 4 ≡ just (vblock [] (ret rs)))
            (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS})
            (st : List Susp) (a₀ : AllocState {FS}) (M₀ : ℕ → Bool)
            (live : ∀ y → AllocState.freed al₀ y ≡ false → M₀ y ≡ false)
            (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
            (csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.SumSem.kidsN SS pv nv))
            (Ac : ⟦ int ⟧b → Env → Set) (ac-set : ∀ {A} e y w → ¬ y ≡ TreeNames.acc x → Ac A e → Ac A (set e y w))
            (tsR : Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO.TsRun fmt ans bw {FS} U ncty wordOf ldConst fr P {G} es x wC p qs (fr F) (VFun.blocks F) st nodeC Ac 0)
            (entR : EntryRun F st x a₀ M₀ Ac (lit {int} (+ 0))) where
    open TreeNames x using (acc; t; l; r)
    open SM fG using (sz)
    open SlotsOf {G} using (T)
    open SM.SumSem SS using (ansW; ans-normed; nil-zero)
    open TCs fG using (cs)
    open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree; steps-∘; pop-run)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG (SM.layerOf fG SS) using (TV)

    frm : ℕ
    frm = fr F

    bl : List (VBlock ℕ)
    bl = VFun.blocks F

    endC : VCode ℕ
    endC = vpop r ⨾ vfreec l r wC ⨾ ret rs


    -- (the names apart)
    acc≢x : ¬ acc ≡ x
    acc≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    x≢l : ¬ x ≡ l
    x≢l q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n x)

    l≢r : ¬ l ≡ r
    l≢r q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n (suc x))

    l≢x : ¬ l ≡ x
    l≢x q = x≢l (sym q)

    acc≢l : ¬ acc ≡ l
    acc≢l q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.+-monoˡ-< x {1} {4} (Data.Nat.s≤s (Data.Nat.s≤s Data.Nat.z≤n)))

    acc≢r : ¬ acc ≡ r
    acc≢r q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.+-monoˡ-< x {2} {4} (Data.Nat.s≤s (Data.Nat.s≤s (Data.Nat.s≤s Data.Nat.z≤n))))

    open Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO.Loop fmt ans bw {FS} U ncty wordOf ldConst fr P
           fG SS x wC p qs kE nE wlen offP frm bl st nodeC endC 0 b1 b2 b3 θ hp₀ al₀ a₀ M₀ live size csK Ac (λ e w → ac-set e x w (λ q → acc≢x (sym q))) (λ e w → ac-set e l w (λ q → acc≢l (sym q))) tsR
           using (run-tree; Out; module Out; popC)

    -- the sum's start: the literal 0
    A₀ : Word
    A₀ = lit {int} (+ 0)

    id0 : ∀ a → norm (a ⊕ A₀) ≡ norm a
    id0 a = M.identityʳ a

    run-at : ∀ {N : ℕ} (σ σ′ τ : VState) → σ ≡ σ′ → stepsS P N σ′ ≡ τ → stepsS P N σ ≡ τ
    run-at σ σ′ τ refl r′ = r′

    tr-at : ∀ {N : ℕ} (σ σ′ : VState) → σ ≡ σ′ → Tr N σ′ → Tr N σ
    tr-at σ σ′ refl r′ = r′

    -- (the loop's end, the pop block's code: over variables)
    at-pop : ∀ {N} (σ : VState) e m → stepsS P N σ ≡ vstate frm bl popC e m st
           → stepsS P N σ ≡ vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st
    at-pop σ e m q = q

    -- ★ THE END, over the walk's registers and memory: the stop popped, the root's word popped into `r`, the chain from
    -- the last met (`b`) to the root (`t`) freed, the sum returned
    record EOut (e : Env) (m : Mem) (b : Id) (is : List Id) : Set where
      field
        e′   : Env
        m₉   : Mem
        m′   : Mem
        run  : stepsS P (2 + 2) (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st) ≡ vstate frm bl (ret rs) e′ m′ st
        tr   : Tr (2 + 2) (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st)
        hold : ∀ {A} → Ac A e → Ac A e′
        hp9  : ∀ hl → LocState.heapMem (Mem.loc m₉) hl ≡ LocState.heapMem (Mem.loc m) hl
        al9  : Mem.alloc m₉ ≡ record a₀ { freed = M₀ }
        log9 : LocState.ev-log (Mem.loc m₉) ≡ LocState.ev-log (Mem.loc m)
        fd   : Freed m₉ m′ (b ∷ is)

    end-run : ∀ (e : Env) (m : Mem) (b t : Id) is → Stk a₀ M₀ (SV-Tag nullTag ∷ cellPtr t ∷ []) m
            → e l ≡ just (cellPtr b)
            → Lnk (LocState.heapMem (Mem.loc m)) (serial b) (Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P is) (serial t)
            → Cells wC (record a₀ { freed = M₀ }) (b ∷ is) → EOut e m b is
    end-run e m b t is S el lk C = record
      { e′ = e₉ ; m₉ = m₉ ; m′ = proj₁ FL
      ; run = RC
      ; tr = tr-∘ 2 2 (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st) (vstate frm bl (if true then endC else nodeC) (set e x (SV-Tag nullTag)) (popM m) st) RA (proj₂ (proj₂ (proj₂ PR))) (tr2 (vstate frm bl (if true then endC else nodeC) (set e x (SV-Tag nullTag)) (popM m) st) (vstate frm bl (vfreec l r wC ⨾ ret rs) e₉ m₉ st) L9 (λ _ → tt) (λ _ → tt))
      ; hold = λ h → ac-set e₈ r _ (λ q → acc≢r (sym q)) (ac-set e x _ (λ q → acc≢x (sym q)) h)
      ; hp9 = H9 ; al9 = Stk.al S₉
      ; log9 = trans (Same.s-log (same-pop m₈ S₈)) (Same.s-log (proj₁ (proj₂ (proj₂ PR))))
      ; fd = proj₂ (proj₂ FL) }
      where
        PR = pop-run frm bl st x endC nodeC b3 b1 e m {a₀} {M₀} {SV-Tag nullTag} {cellPtr t ∷ []} {true} S refl
        e₈ : Env
        e₈ = set e x (SV-Tag nullTag)
        m₈ : Mem
        m₈ = popM m
        S₈ : Stk a₀ M₀ (cellPtr t ∷ []) m₈
        S₈ = proj₁ (proj₂ PR)
        m₉ : Mem
        m₉ = popM m₈
        e₉ : Env
        e₉ = set e₈ r (outOf (popM m₈))
        S₉ : Stk a₀ M₀ [] m₉
        S₉ = stk-pop m₈ S₈
        H9 : ∀ hl → LocState.heapMem (Mem.loc m₉) hl ≡ LocState.heapMem (Mem.loc m) hl
        H9 hl = trans (Same.s-heap (same-pop m₈ S₈) hl) (Same.s-heap (proj₁ (proj₂ (proj₂ PR))) hl)
        EL : e₉ l ≡ just (cellPtr b)
        EL = trans (set-miss e₈ r _ l l≢r) (trans (set-miss e x _ l l≢x) el)
        ER : e₉ r ≡ just (cellPtr t)
        ER = trans (set-hit e₈ r (outOf (popM m₈))) (cong just (out-pop m₈ S₈))
        FL : Σ Mem λ m′ → (stepS P (vstate frm bl (vfreec l r wC ⨾ ret rs) e₉ m₉ st) ≡ vstate frm bl (ret rs) e₉ m′ st) × Freed m₉ m′ (b ∷ is)
        FL = freeLnk frm bl st wC l r (ret rs) e₉ m₉ b is t EL ER
               (lnk-frame (LocState.heapMem (Mem.loc m)) (LocState.heapMem (Mem.loc m₉)) (serial b) _ (serial t) (λ y _ → H9 _) lk)
               (subst (λ a → Cells wC a (b ∷ is)) (sym (Stk.al S₉)) C) (Stk.hlt S₉)
        σ₁₀ : VState
        σ₁₀ = vstate frm bl (ret rs) e₉ (proj₁ FL) st
        L9 : stepS P (vstate frm bl (if true then endC else nodeC) (set e x (SV-Tag nullTag)) (popM m) st) ≡ (vstate frm bl (vfreec l r wC ⨾ ret rs) e₉ m₉ st)
        L9 = pop-step frm bl (vfreec l r wC ⨾ ret rs) st r e₈ m₈ (Stk.hlt S₈)
        RA : stepsS P 2 (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st) ≡ (vstate frm bl (if true then endC else nodeC) (set e x (SV-Tag nullTag)) (popM m) st)
        RA = proj₁ PR
        RB : stepsS P 2 (vstate frm bl (if true then endC else nodeC) (set e x (SV-Tag nullTag)) (popM m) st) ≡ σ₁₀
        RB = r2 (vstate frm bl (if true then endC else nodeC) (set e x (SV-Tag nullTag)) (popM m) st) (vstate frm bl (vfreec l r wC ⨾ ret rs) e₉ m₉ st) σ₁₀ L9 (proj₁ (proj₂ FL))
        RC : stepsS P (2 + 2) (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st) ≡ σ₁₀
        RC = steps-∘ 2 2 (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st) (vstate frm bl (if true then endC else nodeC) (set e x (SV-Tag nullTag)) (popM m) st) σ₁₀ RA RB

    -- (the walk's order of the cells, the tree's)
    perm-w : ∀ v (Wv : List Id) → Wv ↭ cs v → Wv ++ [] ↭ tids v
    perm-w v Wv p = ↭-trans (↭-reflexive (Data.List.Properties.++-identityʳ Wv)) (↭-trans p (↭-reflexive (cs-tids fG v)))

    -- (the cells' blocks apart, as the walk takes them)
    uniq-w : ∀ v → Unique (Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P (map (place θ) (tids v)))
           → Unique (map θ (cs v ++ []))
    uniq-w v u = subst Unique (trans (ser-map θ (tids v)) (cong (map θ) (trans (sym (cs-tids fG v)) (sym (Data.List.Properties.++-identityʳ (cs v)))))) u

    -- (off the met cells' links: off the cells)
    off-w : ∀ v (Wv : List Id) → Wv ↭ cs v → ∀ hl
          → All (λ b → ¬ ref-of {FS} hl ≡ b) (Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P (map (place θ) (tids v)))
          → All (λ b → ¬ hl ≡ Once.Memory.HeapAddress.heap-loc (Once.Memory.HeapAddress.mkHeapRef b) 0) (map θ (Wv ++ []))
    off-w v Wv p hl a =
      Data.List.Relation.Unary.All.map (λ n q → n (cong (ref-of {FS}) q))
        (PP′.All-resp-↭ (PP′.map⁺ θ (↭-sym (perm-w v Wv p))) (subst (All (λ b → ¬ ref-of {FS} hl ≡ b)) (ser-map θ (tids v)) a))
      where module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties

    -- ★★ THE BODY'S RUN
    walk-body : ∀ (vn : MV T × ℕ) → TV θ hp₀ al₀ vn → ∀ (eP : Env) mE → eP x ≡ just (treeW θ (proj₁ vn))
              → (∀ hl → LocState.heapMem (Mem.loc mE) hl ≡ hp₀ hl) → Stk a₀ M₀ [] mE → Mem.alloc mE ≡ record a₀ { freed = M₀ }
              → Cells wC (Mem.alloc mE) (map (place θ) (tids (proj₁ vn)))
              → WalkRun F rs st eP mE (Ac (ansW vn)) (map (place θ) (tids (proj₁ vn)))
    walk-body (mmu i (minl mone) , n) tv eP mE ex hp S alE CE = go (entR eP mE S)
      where
        v₀ : MV T
        v₀ = mmu i (minl mone)
        go : _ → WalkRun F rs st eP mE (Ac (ansW (v₀ , n))) (map (place θ) (tids v₀))
        go (k , e₁ , m₁ , R1 , T1 , K1 , H1 , S₁ , HP1 , AL1 , LG1) =
          (k + 1) , e₁ , m₁ , steps-∘ k 1 σ₀ σ₁ σ₂ R1 (step+ 0 σ₁ σ₂ L2 refl) , subst (λ a → Ac a e₁) (sym (nil-zero i n)) H1
          , record { f-miss = λ hl _ → HP1 hl ; f-hit = λ _ () ; f-M = M₀ ; f-al = trans AL1 (trans alE (cong (λ a → record a { freed = M₀ }) (sym alE)))
                   ; f-M-miss = λ y _ → cong (λ a → AllocState.freed a y) (sym alE) ; f-hlt = Stk.hlt S₁ ; f-log = LG1 }
          , tr-∘ k 1 σ₀ σ₁ R1 T1 (tr-step (λ _ → tt) tr-0)
          where
            σ₀ σ₁ σ₂ : VState
            σ₀ = vstate frm bl (VFun.entry F) eP mE st
            σ₁ = vstate frm bl (brt x 4 [] 0 []) e₁ m₁ st
            σ₂ = vstate frm bl (ret rs) e₁ m₁ st
            L2 : stepS P σ₁ ≡ σ₂
            L2 = trans (brt-step frm bl st x 4 [] 0 [] e₁ m₁ (trans (K1 x (λ q → acc≢x (sym q))) ex) (tag-tree θ v₀) (Stk.hlt S₁))
                       (jump-eq σ₁ 4 [] b4 refl)
    walk-body (mmu i (minr pv) , n) tv eP mE ex hp S alE CE = go (entR eP mE S)
      where
       v₁ : MV T
       v₁ = mmu i (minr pv)
       go : _ → WalkRun F rs st eP mE (Ac (ansW (v₁ , n))) (map (place θ) (tids v₁))
       go (k , e₁ , m₁ , R1 , T1 , K1 , H1 , S₁ , HP1 , AL1 , LG1) =
        NN , (EOut.e′ EN) , (EOut.m′ EN) , RUN , ACC , FD , TR
        where
        v : MV T
        v = mmu i (minr pv)
        rootW : W
        rootW = cellPtr (place θ i)
        null : W
        null = SV-Tag nullTag
        m₂ : Mem
        m₂ = pushM rootW m₁
        e₃ : Env
        e₃ = set e₁ l null
        m₃ : Mem
        m₃ = tagM m₂ nullTag
        m₄ : Mem
        m₄ = pushM null m₃
        S₂ : Stk a₀ M₀ (rootW ∷ []) m₂
        S₂ = stk-push rootW S₁
        S₃ : Stk a₀ M₀ (rootW ∷ []) m₃
        S₃ = stk-same S₂ refl (λ f k → refl) (Stk.hlt S₂)
        S₄ : Stk a₀ M₀ (null ∷ rootW ∷ []) m₄
        S₄ = stk-push null S₃
        ex₁ : e₁ x ≡ just rootW
        ex₁ = trans (K1 x (λ q → acc≢x (sym q))) ex
        ex₃ : e₃ x ≡ just rootW
        ex₃ = trans (set-miss e₁ l _ x x≢l) ex₁
        ea₃ : Ac A₀ e₃
        ea₃ = ac-set e₁ l null (λ q → acc≢l (sym q)) H1
        O : Out nodeC e₃ m₄ A₀ (ansW (v , n)) (null ∷ rootW ∷ []) [] (cs v)
        O = run-tree (sz v) (v , n) Data.Nat.Properties.≤-refl tv e₃ m₄ A₀ (null ∷ rootW ∷ []) [] (uniq-w v (Cells.c-uniq CE))
              ex₃ ea₃ (norm-norm 0) (null , set-hit e₁ l null) (λ hl _ → trans (HP1 hl) (hp hl)) tt S₄
        -- the walk's chain: from the last met to the root
        FST = Out.first O {i} {TCs.csL fG fG pv} refl
        WQ : Out.Wv O ++ [] ≡ proj₁ FST ++ i ∷ []
        WQ = trans (Data.List.Properties.++-identityʳ (Out.Wv O)) (proj₂ FST)
        E = ends θ {(LocState.heapMem (Mem.loc (Out.m′ O)))} {Out.e′ O l} (proj₁ FST) i (subst (λ V′ → LW θ V′ (Out.e′ O l)) WQ (Out.lE O)) (subst (Chain θ (LocState.heapMem (Mem.loc (Out.m′ O)))) WQ (Out.chain O))
        LK : Lnk (LocState.heapMem (Mem.loc (Out.m′ O))) (θ (proj₁ E)) (Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P (map (place θ) (proj₁ (proj₂ E)))) (θ i)
        LK = subst (λ zs → Lnk (LocState.heapMem (Mem.loc (Out.m′ O))) (θ (proj₁ E)) zs (θ i)) (sym (ser-map θ (proj₁ (proj₂ E)))) (proj₂ (proj₂ (proj₂ (proj₂ E))))
        -- the cells, in the walk's order
        WT : (proj₁ E) ∷ (proj₁ (proj₂ E)) ↭ tids v
        WT = ↭-trans (↭-reflexive (trans (proj₁ (proj₂ (proj₂ E))) (sym WQ))) (perm-w v (Out.Wv O) (Out.wv O))
        P1 : Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P (map (place θ) (tids v))
             ↭ Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P (map (place θ) ((proj₁ E) ∷ (proj₁ (proj₂ E))))
        P1 = subst₂ _↭_ (sym (ser-map θ (tids v))) (sym (ser-map θ ((proj₁ E) ∷ (proj₁ (proj₂ E)))))
               (Data.List.Relation.Binary.Permutation.Propositional.Properties.map⁺ θ (↭-sym WT))
        EN : EOut (Out.e′ O) (Out.m′ O) (place θ (proj₁ E)) (map (place θ) (proj₁ (proj₂ E)))
        EN = end-run (Out.e′ O) (Out.m′ O) (place θ (proj₁ E)) (place θ i) (map (place θ) (proj₁ (proj₂ E))) (Out.stk O) (proj₁ (proj₂ (proj₂ (proj₂ E)))) LK
               (subst (λ a → Cells wC a (map (place θ) ((proj₁ E) ∷ (proj₁ (proj₂ E))))) alE (cells-↭ CE P1))
        -- ★ the tree's cells freed, the rest as the call found it
        FD : Freed mE (EOut.m′ EN) (map (place θ) (tids v))
        FD = freed-walk (EOut.fd EN) (↭-sym P1)
               (λ hl a → trans (EOut.hp9 EN hl) (trans (Out.hpV O hl (off-w v (Out.Wv O) (Out.wv O) hl a)) (sym (hp hl))))
               (trans (EOut.al9 EN) (sym alE)) (trans (EOut.log9 EN) (trans (Out.log O) LG1))
        σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ σ₁₀ : VState
        σ₀ = vstate frm bl (VFun.entry F) eP mE st
        σ₁ = vstate frm bl (brt x 4 [] 0 []) e₁ m₁ st
        σ₂ = vstate frm bl (vpush x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp 1 []) e₁ m₁ st
        σ₃ = vstate frm bl (vtag l nullTag ⨾ vpush l ⨾ jmp 1 []) e₁ m₂ st
        σ₄ = vstate frm bl (vpush l ⨾ jmp 1 []) e₃ m₃ st
        σ₅ = vstate frm bl (jmp 1 []) e₃ m₄ st
        σ₆ = vstate frm bl nodeC e₃ m₄ st
        σ₁₀ = vstate frm bl (ret rs) (EOut.e′ EN) (EOut.m′ EN) st
        L2 : stepS P σ₁ ≡ σ₂
        L2 = trans (brt-step frm bl st x 4 [] 0 [] e₁ m₁ ex₁ (tag-tree θ v) (Stk.hlt S₁)) (jump-eq σ₁ 0 [] b0 refl)
        L3 : stepS P σ₂ ≡ σ₃
        L3 = push-step frm bl (vtag l nullTag ⨾ vpush l ⨾ jmp 1 []) st x e₁ m₁ ex₁ (Stk.hlt S₁)
        L4 : stepS P σ₃ ≡ σ₄
        L4 = tag-step frm bl (vpush l ⨾ jmp 1 []) st l nullTag e₁ m₂ (Stk.hlt S₂)
        L5 : stepS P σ₄ ≡ σ₅
        L5 = push-step frm bl (jmp 1 []) st l e₃ m₃ (set-hit e₁ l null) (Stk.hlt S₃)
        L6 : stepS P σ₅ ≡ σ₆
        L6 = jmp-step frm bl st 1 [] e₃ m₄ b1 refl (Stk.hlt S₄)
        R5 : stepsS P 5 σ₁ ≡ σ₆
        R5 = step+ 4 σ₁ σ₂ L2 (step+ 3 σ₂ σ₃ L3 (step+ 2 σ₃ σ₄ L4 (step+ 1 σ₄ σ₅ L5 (step+ 0 σ₅ σ₆ L6 refl))))
        T5 : Tr 5 σ₁
        T5 = tr-step (λ _ → tt) (subst (Tr 4) (sym L2) (tr-step (λ _ → tt)
               (subst (Tr 3) (sym L3) (tr-step (λ _ → tt) (subst (Tr 2) (sym L4) (tr-step (λ _ → tt)
               (subst (Tr 1) (sym L5) (tr-step (λ _ → tt) tr-0))))))))
        R6 : stepsS P (k + 5) σ₀ ≡ σ₆
        R6 = steps-∘ k 5 σ₀ σ₁ σ₆ R1 R5
        T6 : Tr (k + 5) σ₀
        T6 = tr-∘ k 5 σ₀ σ₁ R1 T1 T5
        NN : ℕ
        NN = (k + 5) + (Out.N O + (2 + 2))
        RUN : stepsS P NN σ₀ ≡ σ₁₀
        RUN = steps-∘ (k + 5) (Out.N O + (2 + 2)) σ₀ (vstate frm bl nodeC e₃ m₄ st) σ₁₀ R6 (steps-∘ (Out.N O) (2 + 2) (vstate frm bl nodeC e₃ m₄ st) (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) (Out.e′ O) (Out.m′ O) st) σ₁₀ (at-pop {Out.N O} (vstate frm bl nodeC e₃ m₄ st) (Out.e′ O) (Out.m′ O) (Out.run O)) (EOut.run EN))
        TR : Tr NN σ₀
        TR = tr-∘ (k + 5) (Out.N O + (2 + 2)) σ₀ (vstate frm bl nodeC e₃ m₄ st) R6 T6
               (tr-∘ (Out.N O) (2 + 2) (vstate frm bl nodeC e₃ m₄ st) (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) (Out.e′ O) (Out.m′ O) st) (at-pop {Out.N O} (vstate frm bl nodeC e₃ m₄ st) (Out.e′ O) (Out.m′ O) (Out.run O)) (Out.tr O) (EOut.tr EN))
        -- ★ the sum is the answer, exactly
        VAL : Out.A′ O ≡ ansW (v , n)
        VAL = exact (Out.nrm O) (ans-normed (v , n)) (M.trans (Out.val O) (id0 (ansW (v , n))))
        ACC : Ac (ansW (v , n)) (EOut.e′ EN)
        ACC = subst (λ a → Ac a (EOut.e′ EN)) VAL (EOut.hold EN (Out.accE O))

