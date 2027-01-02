-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.NodeSum — plan 0.159, the other tree walks W6: ★ A NODE'S SUM, ITS OWN TERMS' AND
-- ITS CHILDREN'S ANSWERS. Where the reader read a node's normal form as a sum (`sumOf`: `sum-inv`) whose child addends
-- are the layer's children in order (`CoverSum.kidV`), the walk's run at a node (`TreeWalk.CoreRun.walk-node-mt`) is the
-- sum of the words its terms stand for (at the layer's symbols, `Vals`) and of its children's answers, each at the
-- counter the run's map gives it (`NodeVal.NVG.kidsN`): `node-sum`. The layer's symbols are numbered apart
-- (`li-uniq`), so a child's symbol stands for its answer alone (`kid-vals`).
------------------------------------------------------------------------

open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_; _<ᵇ_; s≤s; z≤n)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using (List; []; _∷_; _++_; length; filterᵇ; map)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int)

module Once.LinCore.VCode.Arm.TreeWalk.NodeSum (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; Idf; Kb; _⊕f_; _⊗f_; Sig)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-unit; sv-inl; sv-inr; sv-var; sv-lit)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-var; m-lit; m-inl; m-unit; Out; module Out; normal-sound)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; tsum; sumOf; layIn; kidsOf; addends; addOf; isKid; isVar; isZero; own)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mmu; minr; minl; mone; mpair)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; Syms; σS; noS; module InductionG)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (module NVG)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (layInSyms; mt-layIn; walk-run; walk-node-mt)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (sumW; Vals; v[]; v∷; add-val; pick; vals-pick; sum-pick; top-normed)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (kidIdx; kidAdds)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (wordMonoid; norm-norm)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)

private
  module M = CommutativeMonoid (wordMonoid plus) using (trans)

  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true  e = refl
  ∧-l false ()

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true  e = e
  ∧-r false ()

------------------------------------------------------------------------
-- 1. What the reader's sum checked
------------------------------------------------------------------------

record SumInv (ks : List ℕ) (n : ℕ) (z c : SV) (s : Sig) (es : List SV) : Set where
  field
    addE : addOf c ≡ just s
    esE  : es ≡ filterᵇ (λ v → not (isKid ks v)) (addends c)
    zero0 : isZero z ≡ true
    owns : all (own ks n) es ≡ true

sum-inv : ∀ ks n z c {s es} → sumOf ks n z c ≡ just (tsum s es) → SumInv ks n z c s es
sum-inv ks n z c {s} {es} e = go (addOf c) refl e
  where
    FS : List SV
    FS = filterᵇ (λ v → not (isKid ks v)) (addends c)
    B : Bool
    B = isZero z ∧ all (λ k → length (filterᵇ (isVar k) (addends c)) ≡ᵇ 1) ks ∧ all (own ks n) FS
    BODY : Sig → Maybe TreeFold
    BODY s′ = if B then just (tsum s′ FS) else nothing
    fin : ∀ {s′} b → B ≡ b → (if b then just (tsum s′ FS) else nothing) ≡ just (tsum s es) → addOf c ≡ just s′ → SumInv ks n z c s es
    fin true  q refl a = record { addE = a ; esE = refl ; zero0 = ∧-l (isZero z) q ; owns = ∧-r _ (∧-r (isZero z) q) }
    fin false q () a
    go : ∀ m → addOf c ≡ m → (m >>= BODY) ≡ just (tsum s es) → SumInv ks n z c s es
    go (just s′) a e′ = fin B refl e′ a
    go nothing   a ()

-- the child addends, read as fields, are those fields' variables
kidIdx-inv : ∀ xs {ks} → kidIdx xs ≡ just ks → xs ≡ map sv-var ks
kidIdx-inv [] refl = refl
kidIdx-inv (sv-var i ∷ xs) {ks} e = by (kidIdx xs) refl e
  where
    by : ∀ m → kidIdx xs ≡ m → Data.Maybe.Base.map (i ∷_) m ≡ just ks → sv-var i ∷ xs ≡ map sv-var ks
    by (just ks′) q refl = cong (sv-var i ∷_) (kidIdx-inv xs q)
    by nothing    q ()
kidIdx-inv (sv-unit ∷ xs) ()
kidIdx-inv (sv-inl _ ∷ xs) ()
kidIdx-inv (sv-inr _ ∷ xs) ()

------------------------------------------------------------------------
-- 2. The layer's symbols, numbered apart
------------------------------------------------------------------------

-- the layer's numbers grow
li-up : ∀ {H} (fH : Flat H) i → (y : MV (LF∙ H (Bt int))) → i ≤ proj₂ (layIn H i)
li-up f-id i y = Data.Nat.Properties.n≤1+n i
li-up f-one i y = Data.Nat.Properties.≤-refl
li-up f-b i y = Data.Nat.Properties.n≤1+n i
li-up (f-pair {G₂} {H₂} fc fd) i (mpair u w) = Data.Nat.Properties.≤-trans (li-up fc i u) (li-up fd (proj₂ (layIn G₂ i)) w)

-- a field's symbol is among the layer's numbers
li-range : ∀ {H} (fH : Flat H) i (y : MV (LF∙ H (Bt int))) {k bh} → (k , bh) ∈ layInSyms fH i y → (i ≤ k) × (k < proj₂ (layIn H i))
li-range f-id i (mbase h) (here refl) = Data.Nat.Properties.≤-refl , Data.Nat.Properties.≤-refl
li-range f-one i y ()
li-range f-b i (mbase h) (here refl) = Data.Nat.Properties.≤-refl , Data.Nat.Properties.≤-refl
li-range (f-pair {G₁} {H₁} fa fb) i (mpair x y) {k} {bh} m = by (∈-++⁻ (layInSyms fa i x) m)
  where
    j = proj₂ (layIn G₁ i)
    by : ((k , bh) ∈ layInSyms fa i x) ⊎ ((k , bh) ∈ layInSyms fb j y) → (i ≤ k) × (k < proj₂ (layIn H₁ j))
    by (inj₁ a) = proj₁ (li-range fa i x a) , Data.Nat.Properties.<-≤-trans (proj₂ (li-range fa i x a)) (li-up fb j y)
    by (inj₂ b) = Data.Nat.Properties.≤-trans (li-up fa i x) (proj₁ (li-range fb j y b)) , proj₂ (li-range fb j y b)

-- ★ one symbol, one meaning
li-uniq : ∀ {H} (fH : Flat H) i (y : MV (LF∙ H (Bt int))) {k bh bh′} → (k , bh) ∈ layInSyms fH i y → (k , bh′) ∈ layInSyms fH i y → bh ≡ bh′
li-uniq f-id i (mbase h) (here refl) (here refl) = refl
li-uniq f-one i y () _
li-uniq f-b i (mbase h) (here refl) (here refl) = refl
li-uniq (f-pair {G₁} fa fb) i (mpair x y) {k} {bh} {bh′} m m′ = by (∈-++⁻ (layInSyms fa i x) m) (∈-++⁻ (layInSyms fa i x) m′)
  where
    j = proj₂ (layIn G₁ i)
    apart : ∀ {c d} → (k , c) ∈ layInSyms fa i x → (k , d) ∈ layInSyms fb j y → ⊥
    apart a b = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans (proj₂ (li-range fa i x a)) (proj₁ (li-range fb j y b)))
    by : ((k , bh) ∈ layInSyms fa i x) ⊎ ((k , bh) ∈ layInSyms fb j y) → ((k , bh′) ∈ layInSyms fa i x) ⊎ ((k , bh′) ∈ layInSyms fb j y) → bh ≡ bh′
    by (inj₁ a) (inj₁ a′) = li-uniq fa i x a a′
    by (inj₂ b) (inj₂ b′) = li-uniq fb j y b b′
    by (inj₁ a) (inj₂ b′) = ⊥-elim (apart a b′)
    by (inj₂ b) (inj₁ a′) = ⊥-elim (apart a′ b)

------------------------------------------------------------------------
-- 3. ★ The walk's run at a node: its terms' sum and its children's answers
------------------------------------------------------------------------

-- ★ over any fold's answer and counter at a tree, where nil's normal form stands for nil's answer and a node's for the
-- node's, at the layer's symbols (the owned walk's: `WS`; the lent one's: `SumLent`)
module WG {E G} (fG : Flat G) (ansF : MV E → MV (μt (Kone ⊕f G)) → ℕ → MV (Bt int))
          (cntF : MV E → MV (μt (Kone ⊕f G)) → ℕ → ℕ) (e : MV E) {z c : SV}
          (nil-mtG : ∀ j n → Mt (σS []) z (Bt int) (ansF e (mmu j (minl mone)) n))
          (node-mtG : ∀ i p n → Mt (σS (layInSyms fG 0 (NVG.mapY fG ansF cntF e fG p n))) c (Bt int) (ansF e (mmu i (minr p)) n)) where

  T = μt (Kone ⊕f G)

  open NVG fG ansF cntF e using (mapY; mapN; kidsN)

  -- a child's answer's word
  ansW : MV T × ℕ → Word
  ansW (v , n) = er (ansF e v n)

  private
    mb-view : ∀ {b} (y : MV (Bt b)) → Σ ⟦ b ⟧b λ h → y ≡ mbase h
    mb-view (mbase h) = h , refl

    pair₂ : ∀ {b} {a a′ : ⟦ b ⟧b} → _≡_ {A = Σ Base ⟦_⟧b} (b , a) (b , a′) → a ≡ a′
    pair₂ refl = refl

    vals-++ : ∀ {σ} as bs {us} → Vals σ (as ++ bs) us → Σ (List Word) λ u₁ → Σ (List Word) λ u₂ → (us ≡ u₁ ++ u₂) × Vals σ as u₁ × Vals σ bs u₂
    vals-++ []       bs V          = [] , _ , refl , v[] , V
    vals-++ (a ∷ as) bs (v∷ {x = x} m V) =
      let (u₁ , u₂ , eq , V₁ , V₂) = vals-++ as bs V in er x ∷ u₁ , u₂ , cong (er x ∷_) eq , v∷ m V₁ , V₂

  -- ★ the children's variables stand for their answers
  kid-vals : ∀ {H} (fH : Flat H) i (x : MV (LF∙ H T)) n {ss us}
           → (∀ {q} → q ∈ layInSyms fH i (mapY fH x n) → q ∈ ss) → (∀ {k bh bh′} → (k , bh) ∈ ss → (k , bh′) ∈ ss → bh ≡ bh′)
           → Vals (σS ss) (map sv-var (kidsOf H i)) us → us ≡ map ansW (kidsN fH x n)
  kid-vals f-id i v n {ss} sub uq (v∷ {x = x′} (m-var (_ , bh , mem , at)) v[]) = cong (_∷ []) (go (mb-view (ansF e v n)))
    where
      go : Σ ⟦ int ⟧b (λ h → ansF e v n ≡ mbase h) → er x′ ≡ er (ansF e v n)
      go (h , eq) =
        let mem′ = sub (subst (λ y → (i , (int , h)) ∈ layInSyms f-id i y) (sym eq) (here refl))
        in trans (pair₂ (trans at (uq mem mem′))) (sym (cong er eq))
  kid-vals f-one i x n sub uq v[] = refl
  kid-vals f-b i x n sub uq v[] = refl
  kid-vals (f-pair {G₁} {H₁} fa fb) i (mpair x y) n {ss} sub uq V =
    let j = proj₂ (layIn G₁ i)
        V′ = subst (λ l → Vals (σS ss) l _) (Data.List.Properties.map-++ sv-var (kidsOf G₁ i) (kidsOf H₁ j)) V
        (u₁ , u₂ , eq , V₁ , V₂) = vals-++ (map sv-var (kidsOf G₁ i)) (map sv-var (kidsOf H₁ j)) V′
        e₁ = kid-vals fa i x n (λ m → sub (∈-++⁺ˡ m)) uq V₁
        e₂ = kid-vals fb j y (mapN fa x n) (λ m → sub (∈-++⁺ʳ (layInSyms fa i (mapY fa x n)) m)) uq V₂
    in trans eq (trans (cong₂ _++_ e₁ e₂) (sym (Data.List.Properties.map-++ ansW (kidsN fa x n) (kidsN fb y (mapN fa x n)))))

  -- ★★ A NODE'S ANSWER: the sum of what its terms stand for (at the layer's symbols) and of its children's answers
  node-sum : ∀ {s es} → SumInv (kidsOf G 0) (proj₂ (layIn G 0)) z c s es → kidIdx (kidAdds (kidsOf G 0) c) ≡ just (kidsOf G 0)
           → ∀ i p n → Σ (List Word) λ ws → Vals (σS (layInSyms fG 0 (mapY fG p n))) es ws
                        × norm (er (ansF e (mmu i (minr p)) n)) ≡ norm (sumW ws ⊕ sumW (map ansW (kidsN fG p n)))
  node-sum {s} {es} SI kidV i p n =
    pick (λ a → not (isKid ks a)) (addends c) vs , VO
    , M.trans ev (M.trans SP (cong (λ u → norm (sumW (pick (λ a → not (isKid ks a)) (addends c) vs) ⊕ sumW u)) EK))
    where
      ks = kidsOf G 0
      ss = layInSyms fG 0 (mapY fG p n)
      MT : Mt (σS ss) c (Bt int) (ansF e (mmu i (minr p)) n)
      MT = node-mtG i p n
      AV = add-val c MT
      vs = proj₁ AV
      V = proj₁ (proj₂ AV)
      ev = proj₂ (proj₂ AV)
      SP = sum-pick (isKid ks) V
      VO : Vals (σS ss) es (pick (λ a → not (isKid ks a)) (addends c) vs)
      VO = subst (λ l → Vals (σS ss) l (pick (λ a → not (isKid ks a)) (addends c) vs)) (sym (SumInv.esE SI)) (vals-pick (λ a → not (isKid ks a)) V)
      VK : Vals (σS ss) (map sv-var ks) (pick (isKid ks) (addends c) vs)
      VK = subst (λ l → Vals (σS ss) l (pick (isKid ks) (addends c) vs)) (kidIdx-inv (kidAdds ks c) kidV) (vals-pick (isKid ks) V)
      EK : pick (isKid ks) (addends c) vs ≡ map ansW (kidsN fG p n)
      EK = kid-vals fG 0 p n (λ m → m) (li-uniq fG 0 (mapY fG p n)) VK

  -- ★ nil's answer: the sum's unit, where nil's normal form is the literal 0 (`isZero`)
  nil-zero : isZero z ≡ true → ∀ j n → er (ansF e (mmu j (minl mone)) n) ≡ norm 0
  nil-zero iz j n = lit0 z iz (nil-mtG j n)
    where
      lit0 : ∀ z′ → isZero z′ ≡ true → ∀ {w : MV (Bt int)} → Mt (σS []) z′ (Bt int) w → er w ≡ norm 0
      lit0 (sv-lit {int} (+ zero)) refl m-lit = refl

  -- ★ a tree's answer is a word in range: nil's the literal 0, a node's an add's (`top-normed`)
  ans-normed : ∀ {s es} → SumInv (kidsOf G 0) (proj₂ (layIn G 0)) z c s es → ∀ v n → norm (er (ansF e v n)) ≡ er (ansF e v n)
  ans-normed SI (mmu j (minl mone)) n =
    trans (cong norm (nil-zero (SumInv.zero0 SI) j n)) (trans (norm-norm 0) (sym (nil-zero (SumInv.zero0 SI) j n)))
  ans-normed SI (mmu i (minr p)) n = top-normed c (SumInv.addE SI) (node-mtG i p n)

-- ★ the owned walk's (`CoreRun.walk-run`)
module WS {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
          (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
          (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
          (nodeT : normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
          (e : MV E) where

  T = μt (Kone ⊕f G)

  -- the walk's answer and counter at a tree
  ansF : MV E → MV T → ℕ → MV (Bt int)
  ansF e′ v n = RecOut.w (walk-run ds pa alg fG kids nilS nodeT e′ v n)

  cntF : MV E → MV T → ℕ → ℕ
  cntF e′ v n = RecOut.n′ (walk-run ds pa alg fG kids nilS nodeT e′ v n)

  open NVG fG ansF cntF e using (mapY; mapN)

  module IG = InductionG ds pa alg fG kids nilS (proj₁ (layIn G 0)) (layInSyms fG 0) (λ y → mt-layIn fG 0 y (layInSyms fG 0 y) (λ m → m)) nodeT e using (mapL; module MapOut)

  -- the run's map: the layer of the children's answers, at the counters
  map-eqG : ∀ {H} (fH : Flat H) (x : MV (LF∙ H T)) n → (mapY fH x n ≡ IG.MapOut.y (IG.mapL fH x n)) × (mapN fH x n ≡ IG.MapOut.n′ (IG.mapL fH x n))
  map-eqG f-id x n = refl , refl
  map-eqG f-one x n = refl , refl
  map-eqG f-b x n = refl , refl
  map-eqG (f-pair fa fb) (mpair x y) n =
    let ea = map-eqG fa x n
        eb = map-eqG fb y (mapN fa x n)
    in cong₂ mpair (proj₁ ea) (trans (proj₁ eb) (cong (λ m → IG.MapOut.y (IG.mapL fb y m)) (proj₂ ea)))
       , trans (proj₂ eb) (cong (λ m → IG.MapOut.n′ (IG.mapL fb y m)) (proj₂ ea))

  nil-mtW : ∀ j n → Mt (σS []) z (Bt int) (ansF e (mmu j (minl mone)) n)
  nil-mtW j n = Out.mt (normal-sound {σS []} (noS []) alg n nilS (env-mt e) (m-inl m-unit))

  node-mtW : ∀ i p n → Mt (σS (layInSyms fG 0 (mapY fG p n))) c (Bt int) (ansF e (mmu i (minr p)) n)
  node-mtW i p n = subst (λ y → Mt (σS (layInSyms fG 0 y)) c (Bt int) (ansF e (mmu i (minr p)) n)) (sym (proj₁ (map-eqG fG p n)))
                         (walk-node-mt ds pa alg fG kids nilS nodeT e i p n)
