-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.PruneFree — plan 0.159, the other tree walks, prune B E4b: ★★ A CUT TREE FREED IN
-- LINE (`Lowering.TreeWrite.Prune.F`: the owned walk `TreeRead.D′` at the prune's `freeL`). From its start block
-- (`vmov r x ⨾ vtag l null ⨾ vpush l ⨾ jmp` the walk's node block: the root in `r`, a null under the walk) over the
-- pending words `rs` the prune's loop has pushed, the walk (`LoopOwn.LO.Loop.run-tree` at base `b`, its carried part
-- the registers off `x` and `l`: `r` and the loop's own kept), the null popped (`NodeLent.pop-runH`), the chain from
-- the last met to the root freed (`Free.FR.freeLnk`), on to the loop's pop block `popL₀`. As `FnWalk.FW.Walk`'s node
-- case for a function's free, but entered with the root moved into `r` and left by a jump.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; SV-Tag)

module Once.LinCore.VCode.Arm.TreeWalk.PruneFree (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minr; wsz; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vtag; vpush; vpop; vmov; vfreec; jmp; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (norm-norm)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; norm)
open import Once.LinCore.VCode.Arm.TreeWalk.FnFree fmt ans bw using (freeSem)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (v[])
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; module VS)
import Once.LinCore.VCode.Arm.Monoid.Loop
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
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Trace.Residue

module PF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM; pushM; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (place)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Freed; Cells; module Cells; jmp-step; step+; mov-step; kept-refl)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (Stk; module Stk; stk-push; stk-pop; stk-mid; pop-step; same-pop; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.TreeWalk.Free.FR fmt ans bw {FS} U ncty wordOf ldConst fr P using (freeLnk)
  open Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF fmt ans bw {FS} U ncty wordOf ldConst fr P using (ser-map; cs-tids; cells-↭; freed-walk)
  open VS {FS} U wordOf using (LW; Chain; ends)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk; lnk-frame)
  open Lowering U ncty using (module TreeNames; module TreeRead; cellOff; noLeaf)
  open Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO fmt ans bw {FS} U ncty wordOf ldConst fr P using (hLo; pLo; eLo; TsRun)

  tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
  tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

  -- ★ the registers off `x` and `l` as at `e₃`: the in-line free's carried part
  KeepOff : ℕ → Env → Env → Set
  KeepOff x e₃ e = ∀ y → ¬ y ≡ x → ¬ y ≡ TreeNames.l x → e y ≡ e₃ y

  -- ★★ THE IN-LINE FREE, at the cut tree's node `v`
  module At {G : LF} (fG : Flat G)
            (x wC p : ℕ) (qs : List ℕ) (kE : p ∷ qs ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
            (wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC) (offP : cellOff wC p ≡ suc p)
            (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (b popL₀ : ℕ)
            (b0 : blockAt bl b ≡ just (vblock [] (vmov (TreeNames.r x) x ⨾ vtag (TreeNames.l x) nullTag ⨾ vpush (TreeNames.l x) ⨾ jmp (hLo x wC p qs b) [])))
            (b1 : blockAt bl (hLo x wC p qs b) ≡ just (vblock [] (TreeRead.D′.nextC true x wC p qs [] noLeaf [] b)))
            (b2 : blockAt bl (pLo x wC p qs b) ≡ just (vblock [] (vpop x ⨾ brt x (eLo x wC p qs b) [] (hLo x wC p qs b) [])))
            (b3 : blockAt bl (eLo x wC p qs b) ≡ just (vblock [] (vfreec (TreeNames.l x) (TreeNames.r x) wC ⨾ jmp popL₀ [])))
            where
    open TreeNames x using (acc; t; l; r)
    open SM fG using (sz)
    open SlotsOf {G} using (T)

    nodeC endC startC : VCode ℕ
    nodeC  = TreeRead.D′.nextC true x wC p qs [] noLeaf [] b
    endC   = vfreec l r wC ⨾ jmp popL₀ []
    startC = vmov r x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp (hLo x wC p qs b) []

    -- (the walk's names apart: `x`, its link `l`, the root's `r`)
    x≢l : ¬ x ≡ l
    x≢l q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n x)

    l≢r : ¬ l ≡ r
    l≢r q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n (suc x))

    x≢r : ¬ x ≡ r
    x≢r q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n<1+n x) (Data.Nat.Properties.n≤1+n (suc x)))

    -- ★ the walk at the cut: over the heap `hp₀` and the allocation the cut finds, its carried part the registers off
    -- `x` and `l` as after the start (`e₃`)
    module Run (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) (a₀ : AllocState {FS}) (M₀ : ℕ → Bool)
               (live : ∀ y → AllocState.freed al₀ y ≡ false → M₀ y ≡ false)
               (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
               (csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.SumSem.kidsN (freeSem fG) pv nv))
               (e₀ : Env) (w₀ : W) where
      null : W
      null = SV-Tag nullTag

      -- (after the start: the root's word in `r`, a null link)
      e₁ e₃ : Env
      e₁ = set e₀ r w₀
      e₃ = set e₁ l null

      ac-x : ∀ {A : ⟦ int ⟧b} e w → KeepOff x e₃ e → KeepOff x e₃ (set e x w)
      ac-x e w k y nx nl = trans (set-miss e x w y nx) (k y nx nl)

      ac-l : ∀ {A : ⟦ int ⟧b} e w → KeepOff x e₃ e → KeepOff x e₃ (set e l w)
      ac-l e w k y nx nl = trans (set-miss e l w y nl) (k y nx nl)

      tsR : TsRun {G} [] x wC p qs frm bl st nodeC (λ _ → KeepOff x e₃) b
      tsR ci H ss sym-ok v[] e₁ m ex ea hO hm′ = record
        { N = 0 ; e′ = e₁ ; m′ = m ; run = refl ; hold = ea ; keepE = λ _ _ _ → refl ; kept = kept-refl m hm′ ; stk = λ _ _ → refl ; tr = λ _ () }

      open Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO.Loop fmt ans bw {FS} U ncty wordOf ldConst fr P
             fG (freeSem fG) x wC p qs kE nE wlen offP frm bl st nodeC endC b b1 b2 b3 θ hp₀ al₀ a₀ M₀ live size csK
             (λ _ → KeepOff x e₃) (λ {A} → ac-x {A}) (λ {A} → ac-l {A}) tsR
        using (run-tree; Out; module Out; popC)

      open TCs fG using (cs)
      open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids)
      open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
      open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (steps-∘; pop-runH)
      open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG (SM.layerOf fG (freeSem fG)) using (TV)
      open Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.Walked fmt ans bw {FS} U ncty wordOf ldConst fr P fG θ using (perm-w; uniq-w; off-w)

      -- ★ what the in-line free gives: on to the loop's pop, the cut tree's cells freed, the pending words kept, every
      -- register off `x`, `l` and `r` as it found them
      record FOut (rs : List W) (m₀ : Mem) (v : MV T) : Set where
        field
          N    : ℕ
          e′   : Env
          m′   : Mem
          run  : stepsS P N (vstate frm bl startC e₀ m₀ st) ≡ vstate frm bl (jmp popL₀ []) e′ m′ st
          tr   : Tr N (vstate frm bl startC e₀ m₀ st)
          keep : ∀ y → ¬ y ≡ x → ¬ y ≡ l → ¬ y ≡ r → e′ y ≡ e₀ y
          fd   : Freed m₀ m′ (map (place θ) (tids v))
          stk  : Stk a₀ (Freed.f-M fd) rs m′

      -- ★★ THE IN-LINE FREE'S RUN, at the cut node
      free-at : ∀ i (pv : MV (LF∙ G T)) n → TV θ hp₀ al₀ (mmu i (minr pv) , n) → ∀ m₀ rs
              → e₀ x ≡ just w₀ → w₀ ≡ treeW θ (mmu i (minr pv)) → (∀ hl → LocState.heapMem (Mem.loc m₀) hl ≡ hp₀ hl)
              → Stk a₀ M₀ rs m₀ → Cells wC (Mem.alloc m₀) (map (place θ) (tids (mmu i (minr pv)))) → FOut rs m₀ (mmu i (minr pv))
      free-at i pv n tv m₀ rs ex wq hp S₀ CE = record
        { N = NN ; e′ = e₈ ; m′ = m₉ ; run = RUN ; tr = TR ; keep = KP ; fd = FD
        ; stk = stk-mid (Freed.f-M FD′) S₈ (Freed.f-al FD′) (λ g j _ → proj₂ (proj₂ (proj₂ FL)) g j) (Freed.f-hlt FD′) }
        where
        v : MV T
        v = mmu i (minr pv)
        m₃ m₄ : Mem
        m₃ = tagM m₀ nullTag
        m₄ = pushM null m₃
        S₃ : Stk a₀ M₀ rs m₃
        S₃ = stk-same S₀ refl (λ f k → refl) (Stk.hlt S₀)
        S₄ : Stk a₀ M₀ (null ∷ rs) m₄
        S₄ = stk-push null S₃
        ex₃ : e₃ x ≡ just (treeW θ v)
        ex₃ = trans (set-miss e₁ l null x x≢l) (trans (set-miss e₀ r w₀ x x≢r) (trans ex (cong just wq)))
        O : Out nodeC e₃ m₄ (norm 0) (norm 0) (null ∷ rs) [] (cs v)
        O = run-tree (sz v) (v , n) Data.Nat.Properties.≤-refl tv e₃ m₄ (norm 0) (null ∷ rs) [] (uniq-w v (Cells.c-uniq CE))
              ex₃ (λ _ _ _ → refl) (norm-norm 0) (null , set-hit e₁ l null) (λ hl _ → hp hl) tt S₄
        FST = Out.first O {i} {TCs.csL fG fG pv} refl
        WQ : Out.Wv O ++ [] ≡ proj₁ FST ++ i ∷ []
        WQ = trans (Data.List.Properties.++-identityʳ (Out.Wv O)) (proj₂ FST)
        E = ends θ {(LocState.heapMem (Mem.loc (Out.m′ O)))} {Out.e′ O l} (proj₁ FST) i (subst (λ V′ → LW θ V′ (Out.e′ O l)) WQ (Out.lE O)) (subst (Chain θ (LocState.heapMem (Mem.loc (Out.m′ O)))) WQ (Out.chain O))
        bE : Id
        bE = place θ (proj₁ E)
        isE : List Id
        isE = map (place θ) (proj₁ (proj₂ E))
        LK : Lnk (LocState.heapMem (Mem.loc (Out.m′ O))) (θ (proj₁ E)) (Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P isE) (θ i)
        LK = subst (λ zs → Lnk (LocState.heapMem (Mem.loc (Out.m′ O))) (θ (proj₁ E)) zs (θ i)) (sym (ser-map θ (proj₁ (proj₂ E)))) (proj₂ (proj₂ (proj₂ (proj₂ E))))
        WT : (proj₁ E) ∷ (proj₁ (proj₂ E)) ↭ tids v
        WT = ↭-trans (↭-reflexive (trans (proj₁ (proj₂ (proj₂ E))) (sym WQ))) (perm-w v (Out.Wv O) (Out.wv O))
        P1 : Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P (map (place θ) (tids v))
             ↭ Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr P (bE ∷ isE)
        P1 = subst₂ _↭_ (sym (ser-map θ (tids v))) (sym (ser-map θ ((proj₁ E) ∷ (proj₁ (proj₂ E)))))
               (Data.List.Relation.Binary.Permutation.Propositional.Properties.map⁺ θ (↭-sym WT))
        -- the null popped
        PR = pop-runH frm bl st x (eLo x wC p qs b) (hLo x wC p qs b) endC nodeC b3 b1 (Out.e′ O) (Out.m′ O) {a₀} {M₀} {null} {rs} {true} (Out.stk O) refl
        e₈ : Env
        e₈ = set (Out.e′ O) x null
        m₈ : Mem
        m₈ = popM (Out.m′ O)
        S₈ : Stk a₀ M₀ rs m₈
        S₈ = proj₁ (proj₂ PR)
        H8 : ∀ hl → LocState.heapMem (Mem.loc m₈) hl ≡ LocState.heapMem (Mem.loc (Out.m′ O)) hl
        H8 hl = Same.s-heap (proj₁ (proj₂ (proj₂ PR))) hl
        EL : e₈ l ≡ just (cellPtr bE)
        EL = trans (set-miss (Out.e′ O) x null l (λ q → x≢l (sym q))) (proj₁ (proj₂ (proj₂ (proj₂ E))))
        ER : e₈ r ≡ just (cellPtr (place θ i))
        ER = trans (set-miss (Out.e′ O) x null r (λ q → x≢r (sym q)))
               (trans (Out.accE O r (λ q → x≢r (sym q)) (λ q → l≢r (sym q)))
                 (trans (set-miss e₁ l null r (λ q → l≢r (sym q))) (trans (set-hit e₀ r w₀) (cong just wq))))
        AL8 : Mem.alloc m₈ ≡ Mem.alloc m₀
        AL8 = trans (Stk.al S₈) (sym (Stk.al S₀))
        FL = freeLnk frm bl st wC l r (jmp popL₀ []) e₈ m₈ bE isE (place θ i) EL ER
               (lnk-frame (LocState.heapMem (Mem.loc (Out.m′ O))) (LocState.heapMem (Mem.loc m₈)) (θ (proj₁ E)) _ (θ i) (λ y _ → H8 _) LK)
               (subst (λ a → Cells wC a (bE ∷ isE)) (sym AL8) (cells-↭ CE P1)) (Stk.hlt S₈)
        m₉ : Mem
        m₉ = proj₁ FL
        FD′ : Freed m₈ m₉ (bE ∷ isE)
        FD′ = proj₁ (proj₂ (proj₂ FL))
        -- ★ the cut tree's cells freed, the rest as the free found it
        FD : Freed m₀ m₉ (map (place θ) (tids v))
        FD = freed-walk FD′ (↭-sym P1)
               (λ hl a → trans (H8 hl) (trans (Out.hpV O hl (off-w v (Out.Wv O) (Out.wv O) hl a)) (sym (hp hl))))
               AL8 (trans (Same.s-log (proj₁ (proj₂ (proj₂ PR)))) (Out.log O))
        KP : ∀ y → ¬ y ≡ x → ¬ y ≡ l → ¬ y ≡ r → e₈ y ≡ e₀ y
        KP y nx nl nr = trans (set-miss (Out.e′ O) x null y nx) (trans (Out.accE O y nx nl) (trans (set-miss e₁ l null y nl) (set-miss e₀ r w₀ y nr)))
        σ₀ σ₁ σ₂ σ₃ σ₄ σP σQ σE : VState
        σ₀ = vstate frm bl startC e₀ m₀ st
        σ₁ = vstate frm bl (vtag l nullTag ⨾ vpush l ⨾ jmp (hLo x wC p qs b) []) e₁ m₀ st
        σ₂ = vstate frm bl (vpush l ⨾ jmp (hLo x wC p qs b) []) e₃ m₃ st
        σ₃ = vstate frm bl (jmp (hLo x wC p qs b) []) e₃ m₄ st
        σ₄ = vstate frm bl nodeC e₃ m₄ st
        σP = vstate frm bl popC (Out.e′ O) (Out.m′ O) st
        σQ = vstate frm bl endC e₈ m₈ st
        σE = vstate frm bl (jmp popL₀ []) e₈ m₉ st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = mov-step frm bl (vtag l nullTag ⨾ vpush l ⨾ jmp (hLo x wC p qs b) []) st r x e₀ m₀ ex (Stk.hlt S₀)
        L2 : stepS P σ₁ ≡ σ₂
        L2 = tag-step frm bl (vpush l ⨾ jmp (hLo x wC p qs b) []) st l nullTag e₁ m₀ (Stk.hlt S₀)
        L3 : stepS P σ₂ ≡ σ₃
        L3 = push-step frm bl (jmp (hLo x wC p qs b) []) st l e₃ m₃ (set-hit e₁ l null) (Stk.hlt S₃)
        L4 : stepS P σ₃ ≡ σ₄
        L4 = jmp-step frm bl st (hLo x wC p qs b) [] e₃ m₄ b1 refl (Stk.hlt S₄)
        R4 : stepsS P 4 σ₀ ≡ σ₄
        R4 = step+ 3 σ₀ σ₁ L1 (step+ 2 σ₁ σ₂ L2 (step+ 1 σ₂ σ₃ L3 (step+ 0 σ₃ σ₄ L4 refl)))
        T4 : Tr 4 σ₀
        T4 = tr-step (λ _ → tt) (subst (Tr 3) (sym L1) (tr-step (λ _ → tt)
               (subst (Tr 2) (sym L2) (tr-step (λ _ → tt) (subst (Tr 1) (sym L3) (tr-step (λ _ → tt) tr-0))))))
        RP : stepsS P (Out.N O) σ₄ ≡ σP
        RP = Out.run O
        RQ : stepsS P 2 σP ≡ σQ
        RQ = proj₁ PR
        RE : stepsS P 1 σQ ≡ σE
        RE = step+ 0 σQ σE (proj₁ (proj₂ FL)) refl
        NN : ℕ
        NN = 4 + (Out.N O + (2 + 1))
        RUN : stepsS P NN σ₀ ≡ σE
        RUN = steps-∘ 4 (Out.N O + (2 + 1)) σ₀ σ₄ σE R4 (steps-∘ (Out.N O) (2 + 1) σ₄ σP σE RP (steps-∘ 2 1 σP σQ σE RQ RE))
        TR : Tr NN σ₀
        TR = tr-∘ 4 (Out.N O + (2 + 1)) σ₀ σ₄ R4 T4 (tr-∘ (Out.N O) (2 + 1) σ₄ σP RP (Out.tr O)
               (tr-∘ 2 1 σP σQ RQ (proj₂ (proj₂ (proj₂ PR))) (tr-step (λ _ → tt) tr-0)))
