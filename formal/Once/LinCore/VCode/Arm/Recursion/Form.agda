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

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.Recursion.Form (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; LTy)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Image.Machine fmt bw using (kfold)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Lower fmt bw using (nameOf; nameR)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VIns; _⨾_; vcall; ret; brt)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Recursion; recursion; recursion?; module Layer)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf; layIn)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (Verdict; general; forward-monoid; store-map)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; recOn; recGate; genOf; verdictOf; cellW; muLay; treeOf)
open import Once.CCC.Label using (e-fn)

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

  ∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧₁ true  e = refl
  ∧₁ false ()

  ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧₂ true  e = e
  ∧₂ false ()

module FM (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (blockFun; armOr; recWrap; recForm; treeRecursion; treeAt; treeFields; lowBlock; module TreeRecCode; seqI; Code; svCE; mkFun)
  open import Once.LinCore.Image.Universe fmt bw using (module In)
  open In U using (CIn)
  open import Once.LinCore.Image.Machine fmt bw using (blockᴵ)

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
      go (just (general r))        q _ = cong (armOr ds′ j F alg ev) q
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()

  -- ★ the wrapper's code, what `FoldFun.FF.Run` takes
  record Shape (j wE : ℕ) (fs : List (VFun ℕ)) : Set where
    field
      o g′  : VFun ℕ
      efs   : fs ≡ o ∷ g′ ∷ []
      aN zr : ℕ
      zc    : List (VIns ℕ)
      eP    : VFun.params o ≡ upTo wE ++ wE ∷ []
      eE    : VFun.entry o ≡ brt wE 1 [] 0 []
      eB    : VFun.blocks o ≡ vblock [] (vcall (nameR j) (wE ∷ []) (aN ∷ []) ⨾ ret (aN ∷ [])) ∷ vblock [] (seqI zc (ret (zr ∷ []))) ∷ []

  -- ★★ an `Int` answer's recursion, where it gives code: the code's shape
  shape : ∀ j {Γ′} (ds′ : Defs Γ′) F {E X} (alg : Tm Γ′ E X (Bt int)) {fs}
        → recGate ds′ F alg ≡ true → recForm true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F (Bt int) alg ≡ just fs
        → Shape j (wsz E) fs
  shape j ds′ F {E} alg {fs} gt q =
    let qR = gate-m gt q
    in byRec (recursion? ds′ F alg) refl qR
    where
      wE = wsz E
      ps = upTo wE ++ wE ∷ []

      -- what the recogniser read, at an `Int` answer: the width 1, one nil word
      readR : ∀ {w zs cs} → recursion? ds′ F alg ≡ just (recursion w zs cs) → Σ SV λ z → (w ≡ 1) × (zs ≡ z ∷ [])
      readR {w} {zs} {cs} er =
        let (G , eG) = bind-inv (layerOf F) er
            q₁ = bind-k (layerOf F) eG er
            (z , ez) = bind-inv (normal ds′ alg (envOf E) (sv-inl sv-unit)) q₁
            q₂ = bind-k (normal ds′ alg (envOf E) (sv-inl sv-unit)) ez q₁
            (c , ec) = bind-inv (normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G 0 (proj₂ (layIn G 0)))))) q₂
            q₃ = bind-k (normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G 0 (proj₂ (layIn G 0)))))) ec q₂
        in z , rec-eq (if-just _ q₃)
        where
          rec-eq : ∀ {z c} → recursion 1 (z ∷ []) (c ∷ []) ≡ recursion w zs cs → (w ≡ 1) × (zs ≡ z ∷ [])
          rec-eq refl = refl , refl

      byRec : ∀ m → recursion? ds′ F alg ≡ m → treeRecursion true j wE ps F m ≡ just fs → Shape j wE fs
      byRec (just (recursion w zs cs)) er qt = byW (readR er) qt
        where
          byW : Σ SV (λ z → (w ≡ 1) × (zs ≡ z ∷ [])) → treeRecursion true j wE ps F (just (recursion w zs cs)) ≡ just fs → Shape j wE fs
          byW (z , refl , refl) qt′ = byTree (treeOf F) refl qt′
            where
              wC = cellW (muLay F) (wsz (LF∙ F (μt F)))

              byTree : ∀ t → treeOf F ≡ t → treeAt true j wE ps F 1 (z ∷ []) cs wC (treeOf F) ≡ just fs → Shape j wE fs
              byTree (just (p , qs)) et qa = byFns (if-m (treeFields F ≡ᵇ wC) (subst (λ t′ → treeAt true j wE ps F 1 (z ∷ []) cs wC t′ ≡ just fs) et qa))
                where
                  module TR = TreeRecCode true wE wC 1 (p ∷ Data.List.Base.reverse qs) (nameR j) (z ∷ []) cs

                  -- an expression's words' code at one expression: one name
                  words-one : ∀ fb hs have e fr {zz} → TR.words fb hs have (e ∷ []) fr ≡ just zz → Σ ℕ λ zr → proj₁ (proj₂ zz) ≡ zr ∷ []
                  words-one fb hs have e fr {zz} qw = go (svCE e (TR.env fb hs) fr) refl qw
                    where
                      go : ∀ mc → svCE e (TR.env fb hs) fr ≡ mc → TR.words fb hs have (e ∷ []) fr ≡ just zz → Σ ℕ λ zr → proj₁ (proj₂ zz) ≡ zr ∷ []
                      go (just (is , (v ∷ []) , fr′)) ec q′ = v , cong (λ y → proj₁ (proj₂ y)) (just-inj (trans (sym q′) (cong (TR.oneW fb hs have e []) ec)))
                      go nothing                     ec q′ = absurd (trans (sym q′) (cong (TR.oneW fb hs have e []) ec))
                        where absurd : just zz ≡ nothing → Σ ℕ λ zr → proj₁ (proj₂ zz) ≡ zr ∷ []
                              absurd ()
                      go (just (is , [] , fr′))       ec q′ = absurd (trans (sym q′) (cong (TR.oneW fb hs have e []) ec))
                        where absurd : just zz ≡ nothing → Σ ℕ λ zr → proj₁ (proj₂ zz) ≡ zr ∷ []
                              absurd ()
                      go (just (is , (v ∷ u ∷ us) , fr′)) ec q′ = absurd (trans (sym q′) (cong (TR.oneW fb hs have e []) ec))
                        where absurd : just zz ≡ nothing → Σ ℕ λ zr → proj₁ (proj₂ zz) ≡ zr ∷ []
                              absurd ()

                  byFns : TR.fns j ps ≡ just fs → Shape j wE fs
                  byFns qf =
                    let (o , eo) = bind-inv (TR.foldFun j ps) qf
                        (g′ , eg , efs) = map-inv TR.nodeFun (bind-k (TR.foldFun j ps) eo qf)
                        (zz , ez , ezo) = map-inv (TR.words TR.sym [] [] (z ∷ []) (TR.sym + TR.b₀)) eo
                        (zr , ezr) = words-one TR.sym [] [] z (TR.sym + TR.b₀) ez
                    in record
                      { o = o ; g′ = g′ ; efs = sym efs ; aN = TR.sym + (wC + 0 * 1 + 0) ; zr = zr ; zc = proj₁ zz
                      ; eP = sym (cong VFun.params ezo)
                      ; eE = sym (cong VFun.entry ezo)
                      ; eB = trans (sym (cong VFun.blocks ezo))
                               (cong (λ r → vblock [] (vcall (nameR j) (wE ∷ []) (TR.sym + (wC + 0 * 1 + 0) ∷ []) ⨾ ret (TR.sym + (wC + 0 * 1 + 0) ∷ []))
                                            ∷ vblock [] (seqI (proj₁ zz) (ret r)) ∷ []) ezr) }
              byTree nothing et qa = absurd (subst (λ t′ → treeAt true j wE ps F 1 (z ∷ []) cs wC t′ ≡ just fs) et qa)
                where absurd : nothing ≡ just fs → Shape j wE fs
                      absurd ()
      byRec nothing er ()
