-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.TreeBody — plan 0.159, FLATTEN B F3(c,d): ★★ THE TREE ACCUMULATOR WALK'S BODY, at any
-- take block (`Lowering.AccWalkCode.fn`'s tree case). From the entry (`brt x 4 [] 0 []`) to `ret acc`: at nil the end
-- block (`vfits`); at a node block 0 pushes the null marker and enters the node block, the loop runs
-- (`Walk.TreeLoop.TL.Loop.Run.Sep.run-tree`), the marker is popped (its tag test true) and the end block run. The heap
-- gains the fresh cells, the allocator bumped a cell each, both off the blocks the walk frees (`BOut`); the lent
-- instance (`Lent`: no take frees) the lent rev's end, the allocator `alK` itself.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; [])
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.Any using (here; there)
import Data.Sum.Base
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; SV-Tag)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Arm.Walk.TreeBody (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (_⊗f_; Kb; Idf)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair; mbase; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vld; vst; vmov; vbumpt; vpush; vpop; vtag; vfits; vfreec;
  brt; jmp; ret; vcall; _⨾_; module Step; module Machine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Walk.TreeTake
import Once.LinCore.VCode.Arm.Walk.TreeLoop
import Once.LinCore.VCode.Trace.Residue

module TB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open VRelW {FS} U wordOf using (VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; pushM; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; Susp; enterM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM; fits-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same; stk-push)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; steps-∘; pop-runH)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {Idf ⊗f (Kb int ⊗f Idf)} using (treeW; tag-tree)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (hd; pushH; lastF; alK; alK-upd)
  open Once.LinCore.VCode.Arm.Walk.TreeLoop.TL fmt ans bw {FS} U ncty wordOf ldConst fr P using (wT)
  open Once.LinCore.VCode.Arm.Walk.TreeTake.TT fmt ans bw {FS} U ncty wordOf ldConst fr P using (T; Heap; cellLink; wordsT; pushH-cong; same-push; tr-then; tr-∘; C8; C9; module Blocks)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0)

  -- ★ the body's run: from the entry to `ret acc`, the heap and the marks off the blocks freed (`FBv`)
  record BOut (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x acc : ℕ) (FBv : List ℕ) (eP : Env) (mE : Mem) (y : W) (hs : List W) : Set where
    field
      N    : ℕ
      e′   : Env
      m′   : Mem
      run  : stepsS P N (vstate frm bl (brt x 4 [] 0 []) eP mE st) ≡ vstate frm bl (ret (acc ∷ [])) e′ m′ st
      accE : e′ acc ≡ just (lastF (AllocState.next-heap-ref (Mem.alloc mE)) y hs)
      heap : ∀ l → All (λ b → ¬ ref-of {FS} l ≡ b) FBv → LocState.heapMem (Mem.loc m′) l ≡ pushH (LocState.heapMem (Mem.loc mE)) (AllocState.next-heap-ref (Mem.alloc mE)) y hs l
      M′   : ℕ → Data.Bool.Base.Bool
      mOff : ∀ b → All (λ b′ → ¬ b ≡ b′) FBv → M′ b ≡ AllocState.freed (Mem.alloc mE) b
      mNo  : FBv ≡ [] → M′ ≡ AllocState.freed (Mem.alloc mE)
      al   : Mem.alloc m′ ≡ record (alK hs (Mem.alloc mE)) { freed = M′ }
      hlt  : LocState.halted (Mem.loc m′) ≡ false
      log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mE)
      tr   : Tr N (vstate frm bl (brt x 4 [] 0 []) eP mE st)

  -- the node blocks in the walk's order, at θ alone
  NBo : (Id → ℕ) → MV T → List ℕ
  NBo θ (mmu i (minl _))                      = []
  NBo θ (mmu i (minr (mpair l (mpair _ r)))) = NBo θ r ++ θ i ∷ NBo θ l

  -- the tree's cells' blocks in the order of its ids (`Recursion.Cells.TC.tids`: a node, its left, its right)
  STo : (Id → ℕ) → MV T → List ℕ
  STo θ (mmu i (minl _))                      = []
  STo θ (mmu i (minr (mpair l (mpair _ r)))) = θ i ∷ STo θ l ++ STo θ r

  nb-st : ∀ θ v {b} → b Data.List.Membership.Propositional.∈ NBo θ v → b Data.List.Membership.Propositional.∈ STo θ v
  nb-st θ (mmu i (minl _)) ()
  nb-st θ (mmu i (minr (mpair l (mpair _ r)))) {b} q = go (Data.List.Membership.Propositional.Properties.∈-++⁻ (NBo θ r) q)
    where
      go : b Data.List.Membership.Propositional.∈ NBo θ r Data.Sum.Base.⊎ b Data.List.Membership.Propositional.∈ θ i ∷ NBo θ l
         → b Data.List.Membership.Propositional.∈ θ i ∷ STo θ l ++ STo θ r
      go (Data.Sum.Base.inj₁ q′)         = there (Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (STo θ l) (nb-st θ r q′))
      go (Data.Sum.Base.inj₂ (here e))   = here e
      go (Data.Sum.Base.inj₂ (there q′)) = there (Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (nb-st θ l q′))

  -- a list apart split: both halves apart, and each of the first off the second
  uniq-++ : ∀ (xs : List ℕ) {ys} → Unique (xs ++ ys) → Unique xs × Unique ys × All (λ a → All (λ b → ¬ a ≡ b) ys) xs
  uniq-++ []       u = Data.List.Relation.Unary.AllPairs.[] , u , []
  uniq-++ (a ∷ xs) (ha Data.List.Relation.Unary.AllPairs.∷ u) =
    let (ux , uy , d) = uniq-++ xs u
        (h1 , h2) = Data.List.Relation.Unary.All.Properties.++⁻ xs ha
    in (h1 Data.List.Relation.Unary.AllPairs.∷ ux) , uy , (h2 Data.List.Relation.Unary.All.∷ d)

  module Body (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t m h acc : ℕ)
              (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
              (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t) (d-xt : ¬ x ≡ t)
              (b0 : blockAt bl 0 ≡ just (vblock [] (vtag t 0 ⨾ vpush t ⨾ jmp 1 [])))
              (b1 : blockAt bl 1 ≡ just (vblock [] (vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 [])))
              (b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 4 [] 3 [])))
              (b4 : blockAt bl 4 ≡ just (vblock [] (vfits ⨾ ret (acc ∷ []))))
              (K3 : VCode ℕ) (C : ℕ) (b3 : blockAt bl 3 ≡ just (vblock [] K3))
              (FN : Id → List ℕ) (fn-sub : ∀ ci b → b ∈ FN ci → b ≡ serial ci)
              (take : ∀ θ (hp : Heap) (al : AllocState {FS}) → Once.LinCore.VCode.Arm.Walk.TreeLoop.TL.Loop.TakeT fmt ans bw {FS} U ncty wordOf ldConst fr P
                        frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at (vfits ⨾ ret (acc ∷ [])) b1 b2 b4 θ hp al K3 C FN)
              (Sp : (Id → ℕ) → MV T → Set)
              (sep-node : ∀ θ (hp : Heap) (al : AllocState {FS}) → Once.LinCore.VCode.Arm.Walk.TreeLoop.TL.Loop.Run.SepNode fmt ans bw {FS} U ncty wordOf ldConst fr P
                            frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at (vfits ⨾ ret (acc ∷ [])) b1 b2 b4 θ hp al K3 C b3 FN fn-sub (take θ hp al) (Sp θ)) where

    endC nodeC : VCode ℕ
    endC  = vfits ⨾ ret (acc ∷ [])
    nodeC = vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 []

    module LP (θ : Id → ℕ) (hp : Heap) (al : AllocState {FS}) =
      Once.LinCore.VCode.Arm.Walk.TreeLoop.TL.Loop fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x t m h acc
        d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at endC b1 b2 b4 θ hp al

    -- the blocks a tree's walk frees
    FBt : (Id → ℕ) → Mem → MV T → List ℕ
    FBt θ m₀ v = LP.Run.FB θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀) K3 C b3 FN fn-sub (take θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀)) v

    -- ★★ the body, at the tree's view in the caller's heap
    body : ∀ (θ : Id → ℕ) (m₀ : Mem) (v : MV T) {wsv} → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v wsv → Sp θ v
         → ∀ (eP : Env) {y} → eP x ≡ just (treeW θ v) → eP acc ≡ just y
         → (∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false)
         → LocState.halted (Mem.loc m₀) ≡ false
         → BOut frm bl st x acc (FBt θ m₀ v) eP (enterM (frm) m₀) y (wordsT v)
    body θ m₀ (mmu i (minl mone)) vv sp eP {y} ex ea fz hm = record
      { N = suc (suc zero) ; e′ = eP ; m′ = mE ; run = RN ; accE = ea ; heap = λ _ _ → refl ; M′ = AllocState.freed (Mem.alloc mE)
      ; mOff = λ _ _ → refl ; mNo = λ _ → refl ; al = refl ; hlt = hm ; log = refl ; tr = TRN }
      where
        mE = enterM frm m₀
        σ0 = vstate frm bl (brt x 4 [] 0 []) eP mE st
        σ1 = vstate frm bl endC eP mE st
        σ2 = vstate frm bl (ret (acc ∷ [])) eP mE st
        B0 : stepS P σ0 ≡ σ1
        B0 = trans (brt-step frm bl st x 4 [] 0 [] eP mE ex (tag-tree θ (mmu i (minl mone))) hm) (jump-eq σ0 4 [] b4 refl)
        F0 : stepS P σ1 ≡ σ2
        F0 = fits-step frm bl (ret (acc ∷ [])) st eP mE hm
        RN : stepsS P (suc (suc zero)) σ0 ≡ σ2
        RN = step+ (suc zero) σ0 σ1 B0 (step+ zero σ1 σ2 F0 refl)
        TRN : Tr (suc (suc zero)) σ0
        TRN = tr-then B0 (λ _ → Data.Unit.Base.tt) (tr-then F0 (λ _ → Data.Unit.Base.tt) tr-0)
    body θ m₀ (mmu i (minr p)) vv sp eP {y} ex ea fz hm = record
      { N = suc (suc (suc (suc zero))) + (Out.N O + (2 + 1)) ; e′ = e5 ; m′ = m5 ; run = RUN ; accE = ACC ; heap = HP
      ; M′ = Out.M′ O ; mOff = Out.mOff O ; mNo = Out.mNo O ; al = Stk.al S5 ; hlt = Stk.hlt S5 ; log = LOG ; tr = TRB }
      where
        v = mmu i (minr p)
        mE = enterM frm m₀
        aE = Mem.alloc mE
        M = AllocState.freed aE
        nx = AllocState.next-heap-ref aE
        hs = wordsT v
        hp₀ = LocState.heapMem (Mem.loc m₀)
        open LP θ hp₀ (Mem.alloc m₀) using (nb-free)
        open LP.Run θ hp₀ (Mem.alloc m₀) K3 C b3 FN fn-sub (take θ hp₀ (Mem.alloc m₀)) using (Out; module Out)
        open LP.Run.Sep θ hp₀ (Mem.alloc m₀) K3 C b3 FN fn-sub (take θ hp₀ (Mem.alloc m₀)) (Sp θ) (sep-node θ hp₀ (Mem.alloc m₀)) using (run-tree)
        -- the entry, block 0: the null marker pushed, the node block entered
        K0 = vtag t 0 ⨾ vpush t ⨾ jmp 1 []
        e1 = set eP t (SV-Tag 0)
        m1 = tagM mE 0
        m2 = pushM (SV-Tag 0) m1
        σ0 = vstate frm bl (brt x 4 [] 0 []) eP mE st
        σa = vstate frm bl K0 eP mE st
        σb = vstate frm bl (vpush t ⨾ jmp 1 []) e1 m1 st
        σc = vstate frm bl (jmp 1 []) e1 m2 st
        σN = vstate frm bl nodeC e1 m2 st
        S1 : Stk aE M [] m1
        S1 = record { al = refl ; sf = Data.Unit.Base.tt ; hlt = hm }
        S2 : Stk aE M (SV-Tag 0 ∷ []) m2
        S2 = stk-push (SV-Tag 0) S1
        B0 : stepS P σ0 ≡ σa
        B0 = trans (brt-step frm bl st x 4 [] 0 [] eP mE ex (tag-tree θ v) hm) (jump-eq σ0 0 [] b0 refl)
        T1 : stepS P σa ≡ σb
        T1 = tag-step frm bl (vpush t ⨾ jmp 1 []) st t 0 eP mE hm
        P1 : stepS P σb ≡ σc
        P1 = push-step frm bl (jmp 1 []) st t e1 m1 (set-hit eP t (SV-Tag 0)) hm
        J1 : stepS P σc ≡ σN
        J1 = jmp-step frm bl st 1 [] e1 m2 b1 refl (Stk.hlt S2)
        PFX : stepsS P (suc (suc (suc (suc zero)))) σ0 ≡ σN
        PFX = step+ (suc (suc (suc zero))) σ0 σa B0 (step+ (suc (suc zero)) σa σb T1 (step+ (suc zero) σb σc P1 (step+ zero σc σN J1 refl)))
        TP : Tr (suc (suc (suc (suc zero)))) σ0
        TP = tr-then B0 (λ _ → Data.Unit.Base.tt) (tr-then T1 (λ _ → Data.Unit.Base.tt) (tr-then P1 (λ _ → Data.Unit.Base.tt)
               (tr-then J1 (λ _ → Data.Unit.Base.tt) tr-0)))
        -- the loop
        H2 : ∀ l → LocState.heapMem (Mem.loc m2) l ≡ LocState.heapMem (Mem.loc mE) l
        H2 l = Same.s-heap (same-push (SV-Tag 0) m1) l
        O : Out nodeC e1 m2 aE M (SV-Tag 0 ∷ []) y hs v
        O = run-tree v vv e1 m2 aE M (SV-Tag 0 ∷ []) y (trans (set-miss eP t (SV-Tag 0) x d-xt) ex) (trans (set-miss eP t (SV-Tag 0) acc d-at) ea)
              S2 Data.Nat.Properties.≤-refl fz (λ l _ → H2 l) (λ _ _ → refl) (nb-free v vv) sp
        -- the marker popped, the end block
        PR = pop-runH frm bl st x 4 3 endC K3 b4 b3 (Out.e′ O) (Out.m′ O) (Out.stk O) refl
        e5 = set (Out.e′ O) x (SV-Tag 0)
        m5 = popM (Out.m′ O)
        S5 : Stk (alK hs aE) (Out.M′ O) [] m5
        S5 = proj₁ (proj₂ PR)
        SP = proj₁ (proj₂ (proj₂ PR))
        σP = vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O) (Out.m′ O) st
        σ5 = vstate frm bl endC e5 m5 st
        σE = vstate frm bl (ret (acc ∷ [])) e5 m5 st
        FT : stepS P σ5 ≡ σE
        FT = fits-step frm bl (ret (acc ∷ [])) st e5 m5 (Stk.hlt S5)
        RUN : stepsS P (suc (suc (suc (suc zero))) + (Out.N O + (2 + 1))) σ0 ≡ σE
        RUN = steps-∘ (suc (suc (suc (suc zero)))) (Out.N O + (2 + 1)) σ0 σN σE PFX
                (steps-∘ (Out.N O) (2 + 1) σN σP σE (Out.run O)
                   (steps-∘ 2 1 σP σ5 σE (proj₁ PR) (step+ zero σ5 σE FT refl)))
        TRB : Tr (suc (suc (suc (suc zero))) + (Out.N O + (2 + 1))) σ0
        TRB = tr-∘ (suc (suc (suc (suc zero)))) (Out.N O + (2 + 1)) σ0 σN PFX TP
                (tr-∘ (Out.N O) (2 + 1) σN σP (Out.run O) (Out.tr O)
                   (tr-∘ 2 1 σP σ5 (proj₁ PR) (proj₂ (proj₂ (proj₂ PR))) (tr-then FT (λ _ → Data.Unit.Base.tt) tr-0)))
        ACC : e5 acc ≡ just (lastF nx y hs)
        ACC = trans (set-miss (Out.e′ O) x (SV-Tag 0) acc d-ax) (Out.accE O)
        HP : ∀ l → All (λ b → ¬ ref-of {FS} l ≡ b) (FBt θ m₀ v) → LocState.heapMem (Mem.loc m5) l ≡ pushH (LocState.heapMem (Mem.loc mE)) nx y hs l
        HP l q = trans (Same.s-heap SP l) (trans (Out.heap O l q) (pushH-cong (LocState.heapMem (Mem.loc m2)) (LocState.heapMem (Mem.loc mE)) nx y hs H2 l))
        LOG : LocState.ev-log (Mem.loc m5) ≡ LocState.ev-log (Mem.loc mE)
        LOG = trans (Same.s-log SP) (trans (Out.log O) (Same.s-log (same-push (SV-Tag 0) m1)))

  -- ★ the lent instance: the lent take, no take frees, nothing to keep apart; the allocator `alK` itself

  module Lent (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t m h acc : ℕ)
              (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
              (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t) (d-xt : ¬ x ≡ t)
              (b0 : blockAt bl 0 ≡ just (vblock [] (vtag t 0 ⨾ vpush t ⨾ jmp 1 [])))
              (b1 : blockAt bl 1 ≡ just (vblock [] (vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 [])))
              (b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 4 [] 3 [])))
              (b3 : blockAt bl 3 ≡ just (vblock [] (vbumpt m 2 ⨾ vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m
                                                    ⨾ vld t x hd ⨾ vmov x t ⨾ brt x 2 [] 1 [])))
              (b4 : blockAt bl 4 ≡ just (vblock [] (vfits ⨾ ret (acc ∷ [])))) where
    takeL : ∀ θ (hp : Heap) (al : AllocState {FS}) → Once.LinCore.VCode.Arm.Walk.TreeLoop.TL.Loop.TakeT fmt ans bw {FS} U ncty wordOf ldConst fr P
              frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at (vfits ⨾ ret (acc ∷ [])) b1 b2 b4 θ hp al
              (vbumpt m 2 ⨾ vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m ⨾ vld t x hd ⨾ vmov x t ⨾ brt x 2 [] 1 []) C8 (λ _ → [])
    takeL θ hp al e mm a M rs ci wv v ex ea S fzm lt hw hl _ _ =
      Blocks.Take.take-run frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at b1 b2 θ b3 e mm a M rs ci wv v ex ea S fzm lt hw hl

    module LPL (θ : Id → ℕ) (hp : Heap) (al : AllocState {FS}) =
      Once.LinCore.VCode.Arm.Walk.TreeLoop.TL.Loop.Run fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x t m h acc
        d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at (vfits ⨾ ret (acc ∷ [])) b1 b2 b4 θ hp al _ C8 b3 (λ _ → []) (λ _ _ ()) (takeL θ hp al)

    fb-nil : ∀ θ hp al v → LPL.FB θ hp al v ≡ []
    fb-nil θ hp al (mmu i (minl _))                      = refl
    fb-nil θ hp al (mmu i (minr (mpair l (mpair _ r)))) = cong₂ _++_ (fb-nil θ hp al r) (fb-nil θ hp al l)

    sepL : ∀ θ hp al → LPL.SepNode θ hp al (λ _ → ⊤)
    sepL θ hp al i l w r _ = tt , tt
      , Data.List.Relation.Unary.All.tabulate (λ _ → subst (All _) (sym (fb-nil θ hp al r)) [])
      , Data.List.Relation.Unary.All.tabulate (λ _ → [])

    module BL = Body frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt b0 b1 b2 b4 _ C8 b3 (λ _ → []) (λ _ _ ()) takeL (λ _ _ → ⊤) sepL
    open BL using (body; FBt)

    -- the lent body's allocator: `alK` itself
    al-lent : ∀ θ m₀ v {eP mE y} (B : BOut frm bl st x acc (FBt θ m₀ v) eP mE y (wordsT v)) → Mem.alloc (BOut.m′ B) ≡ alK (wordsT v) (Mem.alloc mE)
    al-lent θ m₀ v {mE = mE} B = trans (BOut.al B)
      (trans (cong (λ M′ → record (alK (wordsT v) (Mem.alloc mE)) { freed = M′ }) (BOut.mNo B (fb-nil θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀) v)))
        (alK-upd (wordsT v) (Mem.alloc mE)))

  -- ★ the owned instance: the take frees the node's own block, the walk's node blocks apart (`Unique`)
  module Owned (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t m h acc : ℕ)
               (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
               (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t) (d-xt : ¬ x ≡ t) (pw : 0 Data.Nat.< wT)
               (b0 : blockAt bl 0 ≡ just (vblock [] (vtag t 0 ⨾ vpush t ⨾ jmp 1 [])))
               (b1 : blockAt bl 1 ≡ just (vblock [] (vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 [])))
               (b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 4 [] 3 [])))
               (b3 : blockAt bl 3 ≡ just (vblock [] (vbumpt m 2 ⨾ vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m
                                                     ⨾ vld t x hd ⨾ vfreec x x wT ⨾ vmov x t ⨾ brt x 2 [] 1 [])))
               (b4 : blockAt bl 4 ≡ just (vblock [] (vfits ⨾ ret (acc ∷ [])))) where
    FNo : Id → List ℕ
    FNo ci = serial ci ∷ []

    fn-subO : ∀ ci b → b Data.List.Membership.Propositional.∈ FNo ci → b ≡ serial ci
    fn-subO ci b (here e) = e
    fn-subO ci b (there ())

    takeO : ∀ θ (hp : Heap) (al : AllocState {FS}) → Once.LinCore.VCode.Arm.Walk.TreeLoop.TL.Loop.TakeT fmt ans bw {FS} U ncty wordOf ldConst fr P
              frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at (vfits ⨾ ret (acc ∷ [])) b1 b2 b4 θ hp al
              (vbumpt m 2 ⨾ vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m ⨾ vld t x hd ⨾ vfreec x x wT ⨾ vmov x t ⨾ brt x 2 [] 1 []) C9 FNo
    takeO θ hp al =
      Blocks.TakeO.take-runO frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at b1 b2 θ wT pw d-xt b3

    -- the loop's node blocks
    NBL : (Id → ℕ) → Heap → AllocState {FS} → MV T → List ℕ
    NBL θ hp al = Once.LinCore.VCode.Arm.Walk.TreeLoop.TL.Loop.NB fmt ans bw {FS} U ncty wordOf ldConst fr P
                    frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at (vfits ⨾ ret (acc ∷ [])) b1 b2 b4 θ hp al

    nb-eq : ∀ θ (hp : Heap) (al : AllocState {FS}) v → NBL θ hp al v ≡ NBo θ v
    nb-eq θ hp al (mmu i (minl _))                      = refl
    nb-eq θ hp al (mmu i (minr (mpair l (mpair _ r)))) = cong₂ (λ a c → a ++ θ i ∷ c) (nb-eq θ hp al r) (nb-eq θ hp al l)

    SpO : (Id → ℕ) → MV T → Set
    SpO θ v = Unique (STo θ v)

    module LPO (θ : Id → ℕ) (hp : Heap) (al : AllocState {FS}) =
      Once.LinCore.VCode.Arm.Walk.TreeLoop.TL.Loop.Run fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x t m h acc
        d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at (vfits ⨾ ret (acc ∷ [])) b1 b2 b4 θ hp al _ C9 b3 FNo fn-subO (takeO θ hp al)

    -- a block the walk frees, one of the tree's cells
    fb-in : ∀ θ hp al v b → b Data.List.Membership.Propositional.∈ LPO.FB θ hp al v → b Data.List.Membership.Propositional.∈ STo θ v
    fb-in θ hp al v b mb = nb-st θ v (subst (b Data.List.Membership.Propositional.∈_) (nb-eq θ hp al v) (LPO.fb-sub θ hp al v b mb))

    sepO : ∀ θ hp al → LPO.SepNode θ hp al (SpO θ)
    sepO θ hp al i l w r u = ur , ul
      , Data.List.Relation.Unary.All.tabulate (λ {b} mb → Data.List.Relation.Unary.All.tabulate λ {b′} mb′ e → apartR b b′ mb (nb-st θ r (subst (b′ Data.List.Membership.Propositional.∈_) (nb-eq θ hp al r) (LPO.fb-sub θ hp al r b′ mb′))) e)
      , Data.List.Relation.Unary.All.tabulate (λ {b} mb → Data.List.Relation.Unary.All.tabulate λ {b′} mb′ e →
          Data.List.Relation.Unary.All.lookup hi (Data.List.Membership.Propositional.Properties.∈-++⁺ˡ (nb-st θ l (subst (b Data.List.Membership.Propositional.∈_) (nb-eq θ hp al l) mb))) (sym (trans e (fn-subO (0 , θ i) b′ mb′))))
      where
        hi = Data.List.Relation.Unary.AllPairs.head u
        sp = uniq-++ (STo θ l) (Data.List.Relation.Unary.AllPairs.tail u)
        ul = proj₁ sp
        ur = proj₁ (proj₂ sp)
        d = proj₂ (proj₂ sp)
        -- the right child's frees off the node and the left child
        apartR : ∀ b b′ → b Data.List.Membership.Propositional.∈ θ i ∷ NBL θ hp al l → b′ Data.List.Membership.Propositional.∈ STo θ r → ¬ b ≡ b′
        apartR b b′ (here e) mr e′ = Data.List.Relation.Unary.All.lookup hi (Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (STo θ l) mr) (trans (sym e) e′)
        apartR b b′ (there ml) mr e′ = Data.List.Relation.Unary.All.lookup (Data.List.Relation.Unary.All.lookup d (nb-st θ l (subst (b Data.List.Membership.Propositional.∈_) (nb-eq θ hp al l) ml))) mr e′

    module BO = Body frm bl st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt b0 b1 b2 b4 _ C9 b3 FNo fn-subO takeO SpO sepO
