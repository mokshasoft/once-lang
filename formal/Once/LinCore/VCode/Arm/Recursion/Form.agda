-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Form — plan 0.159 arm 2 B (R4b): ★ WHAT THE RECURSION'S BLOCK IS. At a fold the
-- recursion takes (`VCode.Compile.Lower.recOn`), its block's function is the recursion's wrapper (`block-rec`); where
-- the recursion gives code (`recForm ≡ just fs`) and the answer is an `Int`, that code is `TreeRecCode.foldFun`'s
-- (`shape`): its parameters the environment's words then the tree's, its entry the tree's test, its node block the call
-- of the node's function `nameR j`, its nil block nil's words' code and its return (`Shape`, what
-- `Arm.Recursion.FoldFun.FF.Run` takes).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_; _<ᵇ_; _<_; _≤_; _∸_)
import Data.Nat.Properties
import Data.List.Properties
open import Data.Bool.ListAction using (any)
import Data.Bool.ListAction
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; not; T)
open import Data.List.Base using (List; []; _∷_; _++_; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.Recursion.Form (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; LTy; _⊗t_; shapeF; lentOn)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Image.Machine fmt bw using (kfold; kbfold)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Lower fmt bw using (nameOf; nameR)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VIns; _⨾_; vcall; ret; brt; vld)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; pureSig; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Recursion; module Recursion; recursion; recursion?; module Layer; straight; Answer; rets; pick; picked; picked-pick; pickParts; pick-cs)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf; layIn; treeFold?; kidsOf)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (Verdict; general; forward-monoid; store-map)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; recOn; recGate; genOf; verdictOf; cellW; muLay; treeOf)
open import Once.CCC.Label using (e-fn)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)

private
  bind-inv : ∀ {X Y : Set} (m : Maybe X) {k : X → Maybe Y} {y} → (m >>= k) ≡ just y → Σ X λ x → m ≡ just x
  bind-inv (just x) q = x , refl
  bind-inv nothing ()

  bind-k : ∀ {X Y : Set} (m : Maybe X) {x} {k : X → Maybe Y} {y} → m ≡ just x → (m >>= k) ≡ just y → k x ≡ just y
  bind-k (just x) refl q = q

  map-inv : ∀ {X Y : Set} {f : X → Y} (m : Maybe X) {y} → map f m ≡ just y → Σ X λ x → m ≡ just x × f x ≡ y
  map-inv (just x) refl = x , refl , refl
  map-inv nothing ()

  if-m : ∀ {X : Set} b {m : Maybe X} {y} → (if b then m else nothing) ≡ just y → m ≡ just y
  if-m true  q = q
  if-m false ()

  gate-m : ∀ {X : Set} {b} {m : Maybe X} {y} → b ≡ true → (if b then m else nothing) ≡ just y → m ≡ just y
  gate-m refl q = q

  if-just : ∀ {X : Set} b {x y : X} → (if b then just x else nothing) ≡ just y → x ≡ y
  if-just true  refl = refl
  if-just false ()

  just-inj : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  if-cond : ∀ {X : Set} b {x y : X} → (if b then just x else nothing) ≡ just y → b ≡ true
  if-cond true  _ = refl
  if-cond false ()

  ∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧₁ true  e = refl
  ∧₁ false ()

  -- (plan 0.159 arm 5 B0) the recursion takes no written list: the list write's gate is shut where its is open
  gate-off : ∀ {X : Set} t (m : Maybe X) r → t ∧ (Data.Maybe.Base.is-nothing m ∧ r) ≡ true → t ∧ Data.Maybe.Base.is-just m ≡ false
  gate-off false m        r ()
  gate-off true  (just x) r ()
  gate-off true  nothing  r e = refl

  ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧₂ true  e = e
  ∧₂ false ()

  -- (the other tree walks B0) the recursion's gate shuts a walk's
  walk-off : ∀ {X : Set} (m : Maybe X) r → Data.Maybe.Base.is-nothing m ∧ r ≡ true → Data.Maybe.Base.is-just m ≡ false
  walk-off (just x) r ()
  walk-off nothing  r e = refl

module FM (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (blockFun; armOr; lentArmOr; recWrap; recForm; listOr; listArm?; listArm-off; lentListArm-off; lentListArm?; walkArm-off; lentWalkArm-off; treeRecursion; treeAt; treeFields; lowBlock; module TreeRecCode; module TreeRecFun; seqI; Code; svCE; mkFun; readsF; cellOff)
  open import Once.LinCore.Image.Universe fmt bw using (module In)
  open In U using (CIn)
  open import Once.LinCore.Image.Machine fmt bw using (blockᴵ)

  -- a straight expression at no symbol reads no field
  readsF-st : ∀ e r → straight 0 e ≡ true → readsF e r ≡ r
  readsF-st (sv-var i)    r ()
  readsF-st (sv-lit _)    r _ = refl
  readsF-st (sv-pair a b) r q = trans (cong (readsF b) (readsF-st a r (∧₁ (straight 0 a) q))) (readsF-st b r (∧₂ (straight 0 a) q))
  readsF-st (sv-op s a)   r q = readsF-st a r (∧₂ (pureSig s) q)
  readsF-st sv-unit       r ()
  readsF-st (sv-inl _)    r ()
  readsF-st (sv-inr _)    r ()
  readsF-st sv-hidden     r ()
  readsF-st (sv-lam1 _ _ _)  r ()
  readsF-st (sv-lamω _ _ _)  r ()
  readsF-st (sv-lamωᶜ _ _ _) r ()
  readsF-st (sv-ct _)     r ()
  readsF-st (sv-in _)     r ()
  readsF-st (sv-cond _ _ _) r ()
  readsF-st (sv-app _ _)  r ()

  -- ★ a fold the recursion takes: its block's function is the recursion's wrapper
  block-rec : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) (ev : CIn (blockᴵ (kfold {at = pa} ds′ F alg)))
            → recOn (kfold {at = pa} ds′ F alg) ≡ true
            → blockFun j (kfold {at = pa} ds′ F alg) ev
              ≡ recWrap j (recForm true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F A alg) (lowBlock j (kfold {at = pa} ds′ F alg) ev)
  block-rec j ds′ F {E} {A} {pa} alg ev e = go (verdictOf (kfold {at = pa} ds′ F alg)) refl (∧₁ (genOf (verdictOf (kfold {at = pa} ds′ F alg))) e)
    where
      go : ∀ m → verdictOf (kfold {at = pa} ds′ F alg) ≡ m → genOf m ≡ true
         → armOr ds′ j F alg ev (verdictOf (kfold {at = pa} ds′ F alg))
           ≡ recWrap j (recForm true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F A alg) (lowBlock j (kfold {at = pa} ds′ F alg) ev)
      go (just (general r))        q _ =
        trans (cong (armOr ds′ j F alg ev) q)
         (trans (cong (λ w → recWrap j (recForm true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F A alg) (listOr j w (listOr j (listArm? ds′ j F alg) (lowBlock j (kfold {at = pa} ds′ F alg) ev))))
                      (walkArm-off ds′ j F alg (walk-off (treeFold? ds′ F alg) _ (∧₂ (genOf (verdictOf (kfold {at = pa} ds′ F alg))) e))))
              (cong (λ l → recWrap j (recForm true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F A alg) (listOr j l (lowBlock j (kfold {at = pa} ds′ F alg) ev)))
                    (listArm-off ds′ j F alg (gate-off _ (listWrite? ds′ F alg) _ (∧₂ (genOf (verdictOf (kfold {at = pa} ds′ F alg))) e)))))
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()

  -- ★ (L1) …and a lent fold's: the wrapper of the lent recursion (`recForm false`, the tree's word the first parameter)
  block-recB : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
               (ev : CIn (blockᴵ (kbfold {at = pa} ds′ F p alg)))
             → recOn (kbfold {at = pa} ds′ F p alg) ≡ true
             → blockFun j (kbfold {at = pa} ds′ F p alg) ev
               ≡ recWrap j (recForm false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ F A alg) (lowBlock j (kbfold {at = pa} ds′ F p alg) ev)
  block-recB j ds′ F {E} {A} {pa} p alg ev e = go (verdictOf (kbfold {at = pa} ds′ F p alg)) refl (∧₁ (genOf (verdictOf (kbfold {at = pa} ds′ F p alg))) e)
    where
      go : ∀ m → verdictOf (kbfold {at = pa} ds′ F p alg) ≡ m → genOf m ≡ true
         → lentArmOr ds′ j F p alg ev (verdictOf (kbfold {at = pa} ds′ F p alg))
           ≡ recWrap j (recForm false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ F A alg) (lowBlock j (kbfold {at = pa} ds′ F p alg) ev)
      go (just (general r))        q _ =
        trans (cong (lentArmOr ds′ j F p alg ev) q)
         (trans (cong (λ w → recWrap j (recForm false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ F A alg) (listOr j w (listOr j (lentListArm? ds′ j F alg) (lowBlock j (kbfold {at = pa} ds′ F p alg) ev))))
                      (lentWalkArm-off ds′ j F alg (walk-off (treeFold? ds′ F alg) _ (∧₂ (genOf (verdictOf (kbfold {at = pa} ds′ F p alg))) e))))
              (cong (λ l → recWrap j (recForm false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ F A alg) (listOr j l (lowBlock j (kbfold {at = pa} ds′ F p alg) ev)))
                    (lentListArm-off ds′ j F alg (gate-off _ (listWrite? ds′ F alg) _ (∧₂ (genOf (verdictOf (kbfold {at = pa} ds′ F p alg))) e)))))
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()

  -- ★ the wrapper's code, what `FoldFun.FF.Run` takes; nil's code its normal form's (`zS`, read by the recogniser:
  -- straight, at no symbol) at names below `zFr` (`zB`)
  -- (L1) generic in the mode (`own`), the environment's width (`wE`: owned the algebra's, lent the lent pair's
  -- second part's) and the parameters (`ps`: owned the environment's names then the tree's, lent the tree's first)
  -- (a node's expressions, by the answer form: `rets` its one word, a pick its sides and test, `pickParts`' order)
  nodesOf : Answer → SV → List SV
  nodesOf rets c              = c ∷ []
  nodesOf pick (sv-cond c a b) = a ∷ b ∷ c ∷ []
  {-# CATCHALL #-}
  nodesOf pick _              = []

  record ShapeT {Γ′} (tl : Answer) (own : Bool) (wE : ℕ) (ps : List ℕ) (ds′ : Defs Γ′) (F : LF) {E X} (alg : Tm Γ′ E X (Bt int)) (j : ℕ) (fs : List (VFun ℕ)) : Set where
    field
      o g′  : VFun ℕ
      efs   : fs ≡ o ∷ g′ ∷ []
      aN zr : ℕ
      zc    : List (VIns ℕ)
      eP    : VFun.params o ≡ ps
      eE    : VFun.entry o ≡ brt wE 1 [] 0 []
      eB    : VFun.blocks o ≡ vblock [] (vcall (nameR j) (wE ∷ []) (aN ∷ []) ⨾ ret (aN ∷ [])) ∷ vblock [] (seqI zc (ret (zr ∷ []))) ∷ []
      zS    : SV
      zN    : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just zS
      zEn   : ℕ → Maybe ℕ
      zFr zFr′ : ℕ
      zB    : ∀ {k x} → zEn k ≡ just x → x < zFr
      zCE   : svCE zS zEn zFr ≡ just (zc , zr ∷ [] , zFr′)
      -- the node's function: the layer, the node's normal form (the recogniser's), the tree's fields, its code
      G′    : LF
      eG    : layerOf F ≡ just G′
      cS    : SV
      cN    : normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G′ 0 (proj₂ (layIn G′ 0))))) ≡ just cS
      tp    : ℕ
      tqs   : List ℕ
      eT    : treeOf F ≡ just (tp , tqs)
      eg    : TreeRecFun.nodeFun own wE (cellW (muLay F) (wsz (LF∙ F (μt F)))) 1 (tp ∷ Data.List.Base.reverse tqs) (nameR j) (zS ∷ []) (nodesOf tl cS) tl ≡ just g′

  -- (`rets`: the shape every arm's proof reads)
  ShapeG : ∀ {Γ′} (own : Bool) (wE : ℕ) (ps : List ℕ) (ds′ : Defs Γ′) (F : LF) {E X} (alg : Tm Γ′ E X (Bt int)) (j : ℕ) (fs : List (VFun ℕ)) → Set
  ShapeG own wE ps ds′ F alg j fs = ShapeT rets own wE ps ds′ F alg j fs

  -- (what the recogniser read is a pick: a node's answer one word of two by a test, plan 0.159's height (b); its code
  -- the recursion's with a branch at the end, its proof owed (the decisions take it as uncovered))
  Picked : ∀ {Γ′} (ds′ : Defs Γ′) (F : LF) {E X A} (alg : Tm Γ′ E X A) → Set
  Picked ds′ F alg = Σ Recursion λ r → (recursion? ds′ F alg ≡ just r) × (Recursion.given r ≡ pick)

  private
    rets≢pick : rets ≡ pick → ⊥
    rets≢pick ()

    -- (the recogniser's straight read, where it gave a `rets`: its other way gives a pick, or nothing)
    rets-if : ∀ b {x : Recursion} {e y} → (∀ {r} → e ≡ just r → Recursion.given r ≡ pick) → Recursion.given y ≡ rets
            → (if b then just x else e) ≡ just y → (if b then just x else nothing) ≡ just y
    rets-if true  ok gy q = q
    rets-if false ok gy q = ⊥-elim (rets≢pick (trans (sym gy) (ok q)))

    else-pick : ∀ b m w zs cs {r} → (if b then picked m w zs cs else nothing) ≡ just r → Recursion.given r ≡ pick
    else-pick true  m w zs cs q = picked-pick m w zs cs q
    else-pick false m w zs cs ()

  -- ★★ an `Int` answer's recursion, where it gives code: the code's shape (or it is a pick)
  shapeG : ∀ own wE ps j {Γ′} (ds′ : Defs Γ′) F {E X} (alg : Tm Γ′ E X (Bt int)) {fs}
         → recGate ds′ F alg ≡ true → recForm own j wE ps ds′ F (Bt int) alg ≡ just fs
         → ShapeG own wE ps ds′ F alg j fs ⊎ ShapeT pick own wE ps ds′ F alg j fs
  shapeG own wE ps j ds′ F {E} alg {fs} gt q =
    let qR = gate-m gt q
    in byRec (recursion? ds′ F alg) refl qR
    where
      -- what the recogniser read, at an `Int` answer: the width 1, one nil word
      Read : Answer → ℕ → List SV → List SV → Set
      Read tl w zs cs = Σ SV λ z → (w ≡ 1) × (zs ≡ z ∷ []) × (straight 0 z ≡ true) × (normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
                   × Σ LF λ G → (layerOf F ≡ just G) × Σ SV λ c → (cs ≡ nodesOf tl c) × (normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G 0 (proj₂ (layIn G 0))))) ≡ just c)

      readR : ∀ {w zs cs} → recursion? ds′ F alg ≡ just (recursion w zs cs rets) → Read rets w zs cs
      readR {w} {zs} {cs} er =
        let (G , eG) = bind-inv (layerOf F) er
            q₁ = bind-k (layerOf F) eG er
            (z , ez) = bind-inv (normal ds′ alg (envOf E) (sv-inl sv-unit)) q₁
            q₂ = bind-k (normal ds′ alg (envOf E) (sv-inl sv-unit)) ez q₁
            (c , ec) = bind-inv (normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G 0 (proj₂ (layIn G 0)))))) q₂
            q₃ = rets-if _ (else-pick (Data.Bool.ListAction.all (straight 0) (z ∷ [])) (proj₂ (layIn G 0) + Data.List.Base.length (kidsOf G 0) * 1) 1 (z ∷ []) (c ∷ [])) refl
                   (bind-k (normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G 0 (proj₂ (layIn G 0)))))) ec q₂)
        in z , proj₁ (rec-eq (if-just _ q₃)) , proj₁ (proj₂ (rec-eq (if-just _ q₃))) , ∧₁ (straight 0 z) (∧₁ (straight 0 z ∧ true) (if-cond _ q₃)) , ez
           , G , eG , c , proj₂ (proj₂ (rec-eq (if-just _ q₃))) , ec
        where
          rec-eq : ∀ {z c} → recursion 1 (z ∷ []) (c ∷ []) rets ≡ recursion w zs cs rets → (w ≡ 1) × (zs ≡ z ∷ []) × (cs ≡ c ∷ [])
          rec-eq refl = refl , refl , refl

      -- (a pick: the straight read failed, the pick's did)
      readP : ∀ {w zs cs} → recursion? ds′ F alg ≡ just (recursion w zs cs pick) → Read pick w zs cs
      readP {w} {zs} {cs} er =
        let (G , eG) = bind-inv (layerOf F) er
            q₁ = bind-k (layerOf F) eG er
            (z , ez) = bind-inv (normal ds′ alg (envOf E) (sv-inl sv-unit)) q₁
            q₂ = bind-k (normal ds′ alg (envOf E) (sv-inl sv-unit)) ez q₁
            (c , ec) = bind-inv (normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G 0 (proj₂ (layIn G 0)))))) q₂
            q₃ = bind-k (normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G 0 (proj₂ (layIn G 0)))))) ec q₂
            m = proj₂ (layIn G 0) + Data.List.Base.length (kidsOf G 0) * 1
            q₄ = not-rets (Data.Bool.ListAction.all (straight 0) (z ∷ []) ∧ Data.Bool.ListAction.all (straight m) (c ∷ [])) q₃
            (st , q₅) = if-pk (Data.Bool.ListAction.all (straight 0) (z ∷ [])) q₄
            ((a , b , c′) , ep , er′) = map-inv (pickParts m 1 (c ∷ [])) q₅
            (e1 , e2 , e3) = rec-eq er′
            ecs = pick-cs m 1 (c ∷ []) ep
        in z , e1 , e2 , ∧₁ (straight 0 z) st , ez , G , eG , c
           , trans e3 (cong (nodesOf pick) (sym (hd ecs)))
           , ec
        where
          not-rets : ∀ b {w′ u v e} → (if b then just (recursion w′ u v rets) else e) ≡ just (recursion w zs cs pick) → e ≡ just (recursion w zs cs pick)
          not-rets true  ()
          not-rets false q = q
          if-pk : ∀ b {m′ : Maybe Recursion} → (if b then m′ else nothing) ≡ just (recursion w zs cs pick) → (b ≡ true) × (m′ ≡ just (recursion w zs cs pick))
          if-pk true  q = refl , q
          if-pk false ()
          rec-eq : ∀ {z a b c′} → recursion 1 (z ∷ []) (a ∷ b ∷ c′ ∷ []) pick ≡ recursion w zs cs pick
                 → (w ≡ 1) × (zs ≡ z ∷ []) × (cs ≡ a ∷ b ∷ c′ ∷ [])
          rec-eq refl = refl , refl , refl
          hd : ∀ {x y : SV} → x ∷ [] ≡ y ∷ [] → x ≡ y
          hd refl = refl

      byW : ∀ tl {w zs cs} → Read tl w zs cs → treeRecursion own j wE ps F (just (recursion w zs cs tl)) ≡ just fs → ShapeT tl own wE ps ds′ F alg j fs
      byRec : ∀ m → recursion? ds′ F alg ≡ m → treeRecursion own j wE ps F m ≡ just fs → ShapeG own wE ps ds′ F alg j fs ⊎ ShapeT pick own wE ps ds′ F alg j fs
      byRec (just (recursion w zs cs pick)) er qt = inj₂ (byW pick (readP er) qt)
      byRec (just (recursion w zs cs rets)) er qt = inj₁ (byW rets (readR er) qt)
      byRec nothing er ()

      byW tl (z , refl , refl , st , nz , G , eG , c , refl , nc) qt′ = byTree (treeOf F) refl qt′
        where
          wC = cellW (muLay F) (wsz (LF∙ F (μt F)))

          byTree : ∀ t → treeOf F ≡ t → treeAt own j wE ps F 1 (z ∷ []) (nodesOf tl c) tl wC (treeOf F) ≡ just fs → ShapeT tl own wE ps ds′ F alg j fs
          byTree (just (p , qs)) et qa = byFns (if-m (treeFields F ≡ᵇ wC) (subst (λ t′ → treeAt own j wE ps F 1 (z ∷ []) (nodesOf tl c) tl wC t′ ≡ just fs) et qa))
            where
              module TR = TreeRecCode own wE wC 1 (p ∷ Data.List.Base.reverse qs) (nameR j) (z ∷ []) (nodesOf tl c)
              module TRF = TreeRecFun own wE wC 1 (p ∷ Data.List.Base.reverse qs) (nameR j) (z ∷ []) (nodesOf tl c) tl

              -- (nil's expression reads no field: its words' code is its own)
              sinkL-nil : ∀ is → TR.sinkL [] is ≡ is
              sinkL-nil []       = refl
              sinkL-nil (i ∷ is) = cong (i ∷_) (sinkL-nil is)

              new-nil : TR.newOf [] z ≡ []
              new-nil = cong (Data.List.Base.filterᵇ (λ i → (i <ᵇ TR.a₀) ∧ not (any (i ≡ᵇ_) []))) (readsF-st z [] st)

              -- the names nil's code reads: below the fresh ones
              envB : ∀ {v x} → TR.env TR.sym [] v ≡ just x → x < TR.sym + TR.b₀
              envB {v} {x} q′ = byA (v <ᵇ TR.a₀) refl q′
                where
                  ab : TR.a₀ ≤ TR.b₀
                  ab = Data.Nat.Properties.m≤m+n TR.a₀ _
                  byB : ∀ t → (v <ᵇ TR.b₀) ≡ t → (if t then just (TR.sym + v) else TR.heldAt [] (v ∸ TR.b₀)) ≡ just x → x < TR.sym + TR.b₀
                  byB true  eb refl = Data.Nat.Properties.+-monoʳ-< TR.sym (Data.Nat.Properties.<ᵇ⇒< v TR.b₀ (subst T (sym eb) tt))
                  byB false eb ()
                  byA : ∀ t → (v <ᵇ TR.a₀) ≡ t → (if t then just (TR.sym + v) else (if v <ᵇ TR.b₀ then just (TR.sym + v) else TR.heldAt [] (v ∸ TR.b₀))) ≡ just x
                      → x < TR.sym + TR.b₀
                  byA true  ea refl = Data.Nat.Properties.+-monoʳ-< TR.sym
                                        (Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.<ᵇ⇒< v TR.a₀ (subst T (sym ea) tt)) ab)
                  byA false ea q″ = byB (v <ᵇ TR.b₀) refl q″

              ld : ℕ → VIns ℕ
              ld i = vld (TR.sym + i) wE (cellOff wC i)

              byZ : ∀ mc → svCE z (TR.env TR.sym []) (TR.sym + TR.b₀) ≡ mc → ∀ zz → TR.words TR.sym [] [] (z ∷ []) (TR.sym + TR.b₀) ≡ just zz
                  → ∀ o g′ → TRF.nodeFun ≡ just g′ → fs ≡ o ∷ g′ ∷ [] → ps ≡ VFun.params o → brt wE 1 [] 0 [] ≡ VFun.entry o
                  → vblock [] (vcall (nameR j) (wE ∷ []) (TR.ans 0) ⨾ ret (TR.ans 0)) ∷ vblock [] (seqI (proj₁ zz) (ret (proj₁ (proj₂ zz)))) ∷ [] ≡ VFun.blocks o
                  → ShapeT tl own wE ps ds′ F alg j fs
              byZ (just (is , (v ∷ []) , fr′)) ec zz ez o g′ eg efs eP eE eB = record
                { o = o ; g′ = g′ ; efs = efs ; aN = TR.sym + (wC + 0 * 1 + 0) ; zr = v ; zc = is
                ; eP = sym eP ; eE = sym eE
                ; eB = trans (sym eB) (cong₂ (λ c r → vblock [] (vcall (nameR j) (wE ∷ []) (TR.ans 0) ⨾ ret (TR.ans 0)) ∷ vblock [] (seqI c (ret r)) ∷ []) zcE zrE)
                ; zS = z ; zN = nz ; zEn = TR.env TR.sym [] ; zFr = TR.sym + TR.b₀ ; zFr′ = fr′ ; zB = envB ; zCE = ec
                ; G′ = G ; eG = eG ; cS = c ; cN = nc ; tp = p ; tqs = qs ; eT = et ; eg = eg }
                where
                  ezz = just-inj (trans (sym ez) (cong (TR.oneW TR.sym [] [] z []) ec))
                  zcE : proj₁ zz ≡ is
                  zcE = trans (cong proj₁ ezz)
                          (trans (cong (λ l → TR.sinkL (Data.List.Base.map ld l) is ++ []) new-nil)
                                 (trans (cong (_++ []) (sinkL-nil is)) (Data.List.Properties.++-identityʳ is)))
                  zrE : proj₁ (proj₂ zz) ≡ v ∷ []
                  zrE = cong (λ y → proj₁ (proj₂ y)) ezz
              byZ nothing ec zz ez o g′ eg efs eP eE eB = absurd (trans (sym ez) (cong (TR.oneW TR.sym [] [] z []) ec))
                where absurd : just zz ≡ nothing → ShapeT tl own wE ps ds′ F alg j fs
                      absurd ()
              byZ (just (is , [] , fr′)) ec zz ez o g′ eg efs eP eE eB = absurd (trans (sym ez) (cong (TR.oneW TR.sym [] [] z []) ec))
                where absurd : just zz ≡ nothing → ShapeT tl own wE ps ds′ F alg j fs
                      absurd ()
              byZ (just (is , (v ∷ u ∷ us) , fr′)) ec zz ez o g′ eg efs eP eE eB = absurd (trans (sym ez) (cong (TR.oneW TR.sym [] [] z []) ec))
                where absurd : just zz ≡ nothing → ShapeT tl own wE ps ds′ F alg j fs
                      absurd ()

              byFns : TRF.fns j ps ≡ just fs → ShapeT tl own wE ps ds′ F alg j fs
              byFns qf =
                let (o , eo) = bind-inv (TR.foldFun j ps) qf
                    (g′ , eg , efs) = map-inv TRF.nodeFun (bind-k (TR.foldFun j ps) eo qf)
                    (zz , ez , ezo) = map-inv (TR.words TR.sym [] [] (z ∷ []) (TR.sym + TR.b₀)) eo
                in byZ (svCE z (TR.env TR.sym []) (TR.sym + TR.b₀)) refl zz ez o g′ eg (sym efs)
                       (cong VFun.params ezo) (cong VFun.entry ezo) (cong VFun.blocks ezo)
          byTree nothing et qa = absurd (subst (λ t′ → treeAt own j wE ps F 1 (z ∷ []) (nodesOf tl c) tl wC t′ ≡ just fs) et qa)
            where absurd : nothing ≡ just fs → ShapeT tl own wE ps ds′ F alg j fs
                  absurd ()


  -- the owned fold's: the environment's names, then the tree's
  Shape : ∀ {Γ′} (ds′ : Defs Γ′) (F : LF) {E X} (alg : Tm Γ′ E X (Bt int)) (j : ℕ) (fs : List (VFun ℕ)) → Set
  Shape ds′ F {E} alg j fs = ShapeG true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F alg j fs

  module Shape = ShapeT

  -- ★★ an `Int` answer's recursion, where it gives code: the code's shape
  shape : ∀ j {Γ′} (ds′ : Defs Γ′) F {E X} (alg : Tm Γ′ E X (Bt int)) {fs}
        → recGate ds′ F alg ≡ true → recForm true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F (Bt int) alg ≡ just fs
        → Shape ds′ F alg j fs ⊎ ShapeT pick true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F alg j fs
  shape j ds′ F {E} alg gt q = shapeG true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) j ds′ F alg gt q
