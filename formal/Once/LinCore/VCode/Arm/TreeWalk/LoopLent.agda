-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.LoopLent — plan 0.159, the other tree walks W6: ★★ THE LENT TREE SUM'S LOOP.
-- The lent walk (`Lowering.TreeSumCode own = false`) over a tree related at a fixed reader (the heap never written):
-- from the node block with a tree in `x` (or the pop block, at nil), the walk reaches the pop block with the stack
-- as it was and the tree's answer added into the sum (`run-tree`); from the pop block with pending trees on the stack,
-- it reaches it again with them taken off and their answers added (`run-list`). By fuel over the trees' node counts
-- (`sz`), a node's run is its block's (`NodeLent.node-lent`, at its facts `NodeFacts`), its first child's, and its
-- pushed children's; a tree's answer the node's sum (`NodeSum.node-sum`, `nil-zero`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<ᵇ_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)

module Once.LinCore.VCode.Arm.TreeWalk.LoopLent (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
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
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (sumW)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (layInSyms)
open import Once.LinCore.VCode.Arm.TreeWalk.TermsRun fmt ans bw using (accT)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (kidIdx; kidAdds)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (SumInv; module SumInv; module WS)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FK)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (wordMonoid)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

private
  module M = CommutativeMonoid (wordMonoid plus)

  -- x ⊕ (y ⊕ z) ≈ (y ⊕ x) ⊕ z
  swap3 : ∀ x y z → norm (x ⊕ (y ⊕ z)) ≡ norm ((y ⊕ x) ⊕ z)
  swap3 x y z = M.trans (M.sym (M.assoc x y z)) (M.∙-congʳ (M.comm x y))

  -- ★ the sum's terms taken in one by one: their sum added
  accT-sum : ∀ ts a → norm (accT ts a) ≡ norm (sumW ts ⊕ a)
  accT-sum []       a = M.sym (M.identityˡ a)
  accT-sum (t ∷ ts) a = M.trans (accT-sum ts (t ⊕ a)) (M.trans (swap3 (sumW ts) t a) (M.∙-congʳ (M.∙-congˡ {t} M.refl)))

module LL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; place; vv-len; vmuC; vcons)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; Same; module Same; same-refl; same-trans)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-+)
  open Lowering U ncty using (module TreeSumCode; module TreeNames)

  module Loop (lok : LitOK) (oV : OpC) {Γ} (ds : Defs Γ) {E : LTy} {G : LF} (pa : SrcPath)
              (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)) (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true)
              {z c : SV} (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
              (nodeT : normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c) (e : MV E)
              {s : Sig} {es : List SV} (SI : SumInv (kidsOf G 0) (proj₂ (layIn G 0)) z c s es)
              (kidV : kidIdx (kidAdds (kidsOf G 0) c) ≡ just (kidsOf G 0)) (addA : isAdd s ≡ true) (plE : all plainE es ≡ true)
              (x wC p : ℕ) (qs : List ℕ) (kE : p ∷ qs ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
              (wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC)
              (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (nodeC endC : VCode ℕ) {c″ : ℕ}
              (tcE : TreeSumCode.terms false x wC p qs s es (TreeNames.flds x + wC) (λ _ → TreeSumCode.D.nextC false x wC p qs s)
                     ≡ just (nodeC , c″))
              (b1 : blockAt bl 1 ≡ just (vblock [] nodeC)) (b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 3 [] 1 [])))
              (b3 : blockAt bl 3 ≡ just (vblock [] endC))
              (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) (a₀ : AllocState {FS}) (M₀ : ℕ → Bool) where
    open TreeNames x using (acc; flds)
    open WS ds pa alg fG kids nilS nodeT e using (T; ansF; cntF; ansW; node-sum; nil-zero)
    open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG ansF cntF e using (mapY; mapN; kidsN)
    open FK fG ansF cntF e using (kids-len)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil; pushK; stkW; KidsAt; ka∷)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree; steps-∘; pop-run)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG ansF cntF e using (TV; ka-eq)
    module NFA = Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF.At fmt ans bw {FS} U ncty wordOf ldConst fr P fG ansF cntF e θ hp₀ al₀ wC nE
    module NLN = Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL.Node fmt ans bw {FS} U ncty wordOf ldConst fr P {G} lok (λ {s′} {x′} {y₀} → oV {s′} {x′} {y₀})
                   frm bl st x wC p qs s addA (proj₂ (layIn G 0)) (kidsOf G 0)

    popC : VCode ℕ
    popC = vpop x ⨾ brt x 3 [] 1 []

    -- (x is not the sum)
    acc≢x : ¬ acc ≡ x
    acc≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    ------------------------------------------------------------------------
    -- 1. The measure: a tree's nodes
    ------------------------------------------------------------------------

    sz : MV T → ℕ
    szL : ∀ {H} → Flat H → MV (LF∙ H T) → ℕ
    sz (mmu i (minl _)) = 0
    sz (mmu i (minr pv)) = suc (szL fG pv)
    szL f-id v = sz v
    szL f-one _ = 0
    szL f-b _ = 0
    szL (f-pair fa fb) (mpair u w) = szL fa u + szL fb w

    szs : List (MV T × ℕ) → ℕ
    szs = foldr (λ vn k → sz (proj₁ vn) + k) 0

    szs-++ : ∀ as bs → szs (as ++ bs) ≡ szs as + szs bs
    szs-++ []       bs = refl
    szs-++ (a ∷ as) bs = trans (cong (sz (proj₁ a) +_) (szs-++ as bs)) (sym (Data.Nat.Properties.+-assoc (sz (proj₁ a)) (szs as) (szs bs)))

    -- a node's nodes below: its children's
    szL-kids : ∀ {H} (fH : Flat H) (u : MV (LF∙ H T)) k → szL fH u ≡ szs (kidsN fH u k)
    szL-kids f-id v k = sym (Data.Nat.Properties.+-identityʳ (sz v))
    szL-kids f-one u k = refl
    szL-kids f-b u k = refl
    szL-kids (f-pair fa fb) (mpair u w) k =
      trans (cong₂ _+_ (szL-kids fa u k) (szL-kids fb w (mapN fa u k))) (sym (szs-++ (kidsN fa u k) (kidsN fb w (mapN fa u k))))

    -- the pushed children: the nodes among them
    szs-pushK : ∀ ks pend → szs (pushK ks pend) ≡ szs ks + szs pend
    szs-pushK []                           pend = refl
    szs-pushK ((mmu j (minl _) , k) ∷ ks)  pend = szs-pushK ks pend
    szs-pushK ((mmu j (minr pv) , k) ∷ ks) pend =
      trans (szs-pushK ks ((mmu j (minr pv) , k) ∷ pend))
            (trans (sym (Data.Nat.Properties.+-assoc (szs ks) (sz (mmu j (minr pv))) (szs pend)))
                   (cong (_+ szs pend) (Data.Nat.Properties.+-comm (szs ks) (sz (mmu j (minr pv))))))

    Nd : MV T × ℕ → Set
    Nd vn = isNil (proj₁ vn) ≡ false

    pushK-all : ∀ {Q : MV T × ℕ → Set} ks pend → All Q ks → All Q pend → All Q (pushK ks pend)
    pushK-all []                           pend []       qp = qp
    pushK-all ((mmu j (minl _) , k) ∷ ks)  pend (q ∷ qk) qp = pushK-all ks pend qk qp
    pushK-all ((mmu j (minr pv) , k) ∷ ks) pend (q ∷ qk) qp = pushK-all ks _ qk (q ∷ qp)

    pushK-nd : ∀ ks pend → All Nd pend → All Nd (pushK ks pend)
    pushK-nd []                           pend qp = qp
    pushK-nd ((mmu j (minl _) , k) ∷ ks)  pend qp = pushK-nd ks pend qp
    pushK-nd ((mmu j (minr pv) , k) ∷ ks) pend qp = pushK-nd ks _ (refl ∷ qp)

    ------------------------------------------------------------------------
    -- 2. The answers' sums
    ------------------------------------------------------------------------

    S : List (MV T × ℕ) → Word
    S l = sumW (map ansW l)

    nil-val : ∀ j k A → norm A ≡ norm (ansW (mmu j (minl mone) , k) ⊕ A)
    nil-val j k A = sym (trans (cong (λ a → norm (a ⊕ A)) (nil-zero (SumInv.zero0 SI) j k)) (M.identityˡ A))

    pushK-sum : ∀ ks pend → norm (S (pushK ks pend)) ≡ norm (S ks ⊕ S pend)
    pushK-sum []                              pend = M.sym (M.identityˡ (S pend))
    pushK-sum ((mmu j (minl mone) , k) ∷ ks)  pend =
      M.trans (pushK-sum ks pend) (M.∙-congʳ (M.sym (M.trans (M.∙-congʳ (cong norm (nil-zero (SumInv.zero0 SI) j k))) (M.identityˡ (S ks)))))
    pushK-sum ((mmu j (minr pv) , k) ∷ ks)    pend =
      M.trans (pushK-sum ks ((mmu j (minr pv) , k) ∷ pend)) (swap3 (S ks) (ansW (mmu j (minr pv) , k)) (S pend))

    -- a node's: its terms, its first child's, then its pushed children's
    node-val : ∀ {a sk sw A A₁ A₂ A₃ L} → norm (S L) ≡ norm sk → norm A₁ ≡ norm (sw ⊕ A) → norm A₂ ≡ norm (a ⊕ A₁)
             → norm A₃ ≡ norm (S L ⊕ A₂) → norm A₃ ≡ norm ((sw ⊕ (a ⊕ sk)) ⊕ A)
    node-val {a} {sk} {sw} {A} {A₁} {A₂} {A₃} {L} hL h1 h2 h3 =
      M.trans h3 (M.trans (M.∙-cong hL (M.trans h2 (M.∙-congˡ {a} h1)))
        (M.trans (swap3 sk a (sw ⊕ A)) (M.trans (M.sym (M.assoc (a ⊕ sk) sw A)) (M.∙-congʳ (M.comm (a ⊕ sk) sw)))))

    ------------------------------------------------------------------------
    -- 3. ★★ The loop
    ------------------------------------------------------------------------

    HpE : Mem → Set
    HpE m = ∀ l → LocState.heapMem (Mem.loc m) l ≡ hp₀ l

    -- ★ what a run from a block to the pop block gives: the answer `a` added into the sum
    record Out (cd : VCode ℕ) (e₀ : Env) (m : Mem) (A a : Word) (rs : List W) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        A′   : Word
        run  : stepsS P N (vstate frm bl cd e₀ m st) ≡ vstate frm bl popC e′ m′ st
        accE : e′ acc ≡ just (wordOf {int} A′)
        val  : norm A′ ≡ norm (a ⊕ A)
        hpE  : HpE m′
        stk  : Stk a₀ M₀ rs m′
        same : Same m m′
        tr   : Tr N (vstate frm bl cd e₀ m st)

    tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
    tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

    ka-hd : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → hp (Rel.cellLoc {FS} U wordOf ci (Lowering.cellOff U ncty wC q)) ≡ just (treeW θ (proj₁ vn))
    ka-hd (ka∷ h K) = h

    ka-tl : ∀ {hp ci q qs′ vn ks′} → KidsAt hp ci θ wC (q ∷ qs′) (vn ∷ ks′) → KidsAt hp ci θ wC qs′ ks′
    ka-tl (ka∷ h K) = K

    -- the runs, as types (a run below a bound, of a tree and of pending trees)
    RT : ℕ → Set
    RT f = ∀ (vn : MV T × ℕ) → sz (proj₁ vn) ≤ f → TV θ hp₀ al₀ vn → ∀ (e₀ : Env) m A rs
         → e₀ x ≡ just (treeW θ (proj₁ vn)) → e₀ acc ≡ just (wordOf {int} A) → HpE m → Stk a₀ M₀ rs m
         → Out (if isNil (proj₁ vn) then popC else nodeC) e₀ m A (ansW vn) rs

    RL : ℕ → List (MV T × ℕ) → Set
    RL f L = ∀ rs → szs L ≤ f → All (TV θ hp₀ al₀) L → All Nd L → ∀ (e₀ : Env) m A
           → e₀ acc ≡ just (wordOf {int} A) → HpE m → Stk a₀ M₀ (stkW θ L ++ rs) m
           → Out popC e₀ m A (S L) rs

    -- ★ a node's run: its block, its first child's run, its pushed children's
    node-body : ∀ f i (pv : MV (LF∙ G T)) nv {wp} → VV (θ , hp₀ , al₀) pv wp → At hp₀ (place θ i) 0 (ordW wp)
              → szL fG pv ≤ f → ∀ (e₀ : Env) m A rs
              → e₀ x ≡ just (cellPtr (place θ i)) → e₀ acc ≡ just (wordOf {int} A) → HpE m → Stk a₀ M₀ rs m
              → ∀ kp kq → kidsN fG pv nv ≡ kp ∷ kq → RT f → (∀ L → RL f L) → Out nodeC e₀ m A (ansW (mmu i (minr pv) , nv)) rs
    node-body f i pv nv {wp} vvp at le e₀ m A rs ex ea hp St kp kq kN rt rl = record
      { N = NN ; e′ = Out.e′ IH2 ; m′ = Out.m′ IH2 ; A′ = Out.A′ IH2 ; run = RUN ; accE = Out.accE IH2 ; val = VAL
      ; hpE = Out.hpE IH2 ; stk = Out.stk IH2 ; same = same-trans (NLN.NOut.same O) (same-trans (Out.same IH1) (Out.same IH2)) ; tr = TR }
      where
        module ND = NFA.Node vvp at (trans (vv-len vvp) wlen) nv
        NS = node-sum SI kidV i pv nv
        ws : List Word
        ws = proj₁ NS
        KAll = ND.kids-at p qs kE (kids-len fG 0 pv nv)
        KA : KidsAt hp₀ ND.ci θ wC (p ∷ qs) (kp ∷ kq)
        KA = subst (KidsAt hp₀ ND.ci θ wC (p ∷ qs)) kN (proj₁ KAll)
        AL : All (TV θ hp₀ al₀) (kp ∷ kq)
        AL = subst (All (TV θ hp₀ al₀)) kN (proj₂ KAll)
        hm : ∀ l → LocState.heapMem (Mem.loc m) l ≡ hp₀ l
        hm = hp
        O : NLN.NOut nodeC e₀ m popC nodeC (proj₁ kp) θ ws A a₀ M₀ (stkW θ (pushK kq []) ++ rs)
        O = NLN.node-lent ND.ci ND.H (layInSyms fG 0 (mapY fG pv nv)) ND.sym-ok
              es (proj₁ (proj₂ NS)) (SumInv.owns SI) plE (flds + wC) tcE
              (subst (λ k → flds + k Data.Nat.≤ flds + wC) (sym nE) Data.Nat.Properties.≤-refl)
              popC nodeC b1 b2 e₀ m θ [] rs kq (proj₁ kp) ex ea (λ ow → trans (hm _) (ND.hO ow))
              (ka-eq hm (ka-tl KA)) (trans (hm _) (ka-hd KA)) St
        LE : sz (proj₁ kp) + szs kq ≤ f
        LE = subst (_≤ f) (trans (szL-kids fG pv nv) (cong szs kN)) le
        hp1 : HpE (NLN.NOut.m′ O)
        hp1 l = trans (Same.s-heap (NLN.NOut.same O) l) (hm l)
        IH1 : Out (if isNil (proj₁ kp) then popC else nodeC) (NLN.NOut.e′ O) (NLN.NOut.m′ O) (accT ws A) (ansW kp) (stkW θ (pushK kq []) ++ rs)
        IH1 = rt kp (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz (proj₁ kp)) (szs kq)) LE)
                (Data.List.Relation.Unary.All.head AL) (NLN.NOut.e′ O) (NLN.NOut.m′ O) (accT ws A) (stkW θ (pushK kq []) ++ rs)
                (NLN.NOut.xE O) (NLN.NOut.accE O) hp1 (NLN.NOut.stk O)
        L : List (MV T × ℕ)
        L = pushK kq []
        IH2 : Out popC (Out.e′ IH1) (Out.m′ IH1) (Out.A′ IH1) (S L) rs
        IH2 = rl L rs
                (subst (_≤ f) (sym (trans (szs-pushK kq []) (Data.Nat.Properties.+-identityʳ (szs kq))))
                       (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs kq) (sz (proj₁ kp))) LE))
                (pushK-all kq [] (Data.List.Relation.Unary.All.tail AL) []) (pushK-nd kq [] [])
                (Out.e′ IH1) (Out.m′ IH1) (Out.A′ IH1) (Out.accE IH1) (Out.hpE IH1) (Out.stk IH1)
        σ₀ σ₁ σ₂ σ₃ : VState
        σ₀ = vstate frm bl nodeC e₀ m st
        σ₁ = vstate frm bl (if isNil (proj₁ kp) then popC else nodeC) (NLN.NOut.e′ O) (NLN.NOut.m′ O) st
        σ₂ = vstate frm bl popC (Out.e′ IH1) (Out.m′ IH1) st
        σ₃ = vstate frm bl popC (Out.e′ IH2) (Out.m′ IH2) st
        NN : ℕ
        NN = NLN.NOut.N O + (Out.N IH1 + Out.N IH2)
        RUN : stepsS P NN σ₀ ≡ σ₃
        RUN = steps-∘ (NLN.NOut.N O) (Out.N IH1 + Out.N IH2) σ₀ σ₁ σ₃ (NLN.NOut.run O)
                (steps-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ σ₃ (Out.run IH1) (Out.run IH2))
        TR : Tr NN σ₀
        TR = tr-∘ (NLN.NOut.N O) (Out.N IH1 + Out.N IH2) σ₀ σ₁ (NLN.NOut.run O) (NLN.NOut.tr O)
               (tr-∘ (Out.N IH1) (Out.N IH2) σ₁ σ₂ (Out.run IH1) (Out.tr IH1) (Out.tr IH2))
        hL : norm (S L) ≡ norm (S kq)
        hL = M.trans (pushK-sum kq []) (M.identityʳ (S kq))
        ansE : norm (ansW (mmu i (minr pv) , nv)) ≡ norm (sumW ws ⊕ (ansW kp ⊕ S kq))
        ansE = trans (proj₂ (proj₂ NS)) (cong (λ l → norm (sumW ws ⊕ S l)) kN)
        VAL : norm (Out.A′ IH2) ≡ norm (ansW (mmu i (minr pv) , nv) ⊕ A)
        VAL = M.trans (node-val {ansW kp} {S kq} {sumW ws} {A} {accT ws A} {Out.A′ IH1} {Out.A′ IH2} {L} hL (accT-sum ws A) (Out.val IH1) (Out.val IH2))
                      (M.∙-congʳ (M.sym ansE))


    -- ★ a pending tree's run: popped, then walked
    list-body : ∀ f j (pv : MV (LF∙ G T)) nv L rs → sz (mmu j (minr pv)) + szs L ≤ f → TV θ hp₀ al₀ (mmu j (minr pv) , nv)
              → All (TV θ hp₀ al₀) L → All Nd L → ∀ (e₀ : Env) m A
              → e₀ acc ≡ just (wordOf {int} A) → HpE m → Stk a₀ M₀ (stkW θ ((mmu j (minr pv) , nv) ∷ L) ++ rs) m
              → RT f → RL f L → Out popC e₀ m A (S ((mmu j (minr pv) , nv) ∷ L)) rs
    list-body f j pv nv L rs le tv tvs nds e₀ m A ea hp St rt rl = record
      { N = 2 + (Out.N IH1 + Out.N IH2) ; e′ = Out.e′ IH2 ; m′ = Out.m′ IH2 ; A′ = Out.A′ IH2 ; run = RUN ; accE = Out.accE IH2
      ; val = VAL ; hpE = Out.hpE IH2 ; stk = Out.stk IH2 ; same = same-trans (proj₁ (proj₂ (proj₂ PR))) (same-trans (Out.same IH1) (Out.same IH2))
      ; tr = TR }
      where
        v : MV T
        v = mmu j (minr pv)
        w : W
        w = treeW θ v
        PR = pop-run frm bl st x endC nodeC b3 b1 e₀ m {a₀} {M₀} {w} {stkW θ L ++ rs} {false} St (tag-tree θ v)
        e₁ : Env
        e₁ = set e₀ x w
        m₁ : Mem
        m₁ = popM m
        hp1 : HpE m₁
        hp1 l = trans (Same.s-heap (proj₁ (proj₂ (proj₂ PR))) l) (hp l)
        IH1 : Out nodeC e₁ m₁ A (ansW (v , nv)) (stkW θ L ++ rs)
        IH1 = rt (v , nv) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (sz v) (szs L)) le) tv e₁ m₁ A (stkW θ L ++ rs)
                (set-hit e₀ x w) (trans (set-miss e₀ x w acc acc≢x) ea) hp1 (proj₁ (proj₂ PR))
        IH2 : Out popC (Out.e′ IH1) (Out.m′ IH1) (Out.A′ IH1) (S L) rs
        IH2 = rl rs (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (szs L) (sz v)) le) tvs nds
                (Out.e′ IH1) (Out.m′ IH1) (Out.A′ IH1) (Out.accE IH1) (Out.hpE IH1) (Out.stk IH1)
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
              → szL fG pv ≤ f → ∀ (e₀ : Env) m A rs
              → e₀ x ≡ just (cellPtr (place θ i)) → e₀ acc ≡ just (wordOf {int} A) → HpE m → Stk a₀ M₀ rs m
              → ∀ ks′ → kidsN fG pv nv ≡ ks′ → Out nodeC e₀ m A (ansW (mmu i (minr pv) , nv)) rs
    run-list : ∀ f L → RL f L

    run-tree f (mmu j (minl mone) , nv) le tv e₀ m A rs ex ea hp St = record
      { N = 0 ; e′ = e₀ ; m′ = m ; A′ = A ; run = refl ; accE = ea ; val = nil-val j nv A ; hpE = hp ; stk = St
      ; same = same-refl m ; tr = tr-0 }
    run-tree zero    (mmu i (minr pv) , nv) () tv
    run-tree (suc f) (mmu i (minr pv) , nv) (s≤s le) (vcons vvp at lb) e₀ m A rs ex ea hp St =
      node-case f i pv nv vvp at le e₀ m A rs ex ea hp St (kidsN fG pv nv) refl
    run-tree (suc f) (mmu i (minr pv) , nv) le (vmuC () _ _ _)

    node-case f i pv nv vvp at le e₀ m A rs ex ea hp St [] kN =
      Data.Empty.⊥-elim (zero-suc (trans (sym (cong length kN)) (trans (sym (kids-len fG 0 pv nv)) (sym (cong length kE)))))
      where
        zero-suc : ∀ {k} → 0 ≡ suc k → Data.Empty.⊥
        zero-suc ()
    node-case f i pv nv vvp at le e₀ m A rs ex ea hp St (kp ∷ kq) kN =
      node-body f i pv nv vvp at le e₀ m A rs ex ea hp St kp kq kN (run-tree f) (run-list f)

    run-list f [] rs le tvs nds e₀ m A ea hp St = record
      { N = 0 ; e′ = e₀ ; m′ = m ; A′ = A ; run = refl ; accE = ea ; val = M.sym (M.identityˡ A) ; hpE = hp ; stk = St
      ; same = same-refl m ; tr = tr-0 }
    run-list f ((mmu j (minl mone) , nv) ∷ L) rs le tvs (() ∷ nds)
    run-list f ((mmu j (minr pv) , nv) ∷ L) rs le (tv ∷ tvs) (nd ∷ nds) e₀ m A ea hp St =
      list-body f j pv nv L rs le tv tvs nds e₀ m A ea hp St (run-tree f) (run-list f L)
