-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.CoreRun — plan 0.159 arm 2 B (R3): ★ THE TREE RECURSION'S FOLD RUNS IN THE CORE, on
-- any tree. `Arm.Monoid.ImageRun.foldRun`'s form, by structural induction on the tree: where
-- `CoreOpt.Recognise.Recursion.recursion?` read the algebra (`RecInv`: the layer `1 + G`, `G` a product of words and
-- recursive fields, the answer words, its normal forms at nil and at a node of symbols), the fold's plain run (the
-- node freed first: `r-cata now`, the image's block's schedule, a tree's layer being no loop's) exists, showing
-- nothing, entering no loop. Each node's step is `CoreOpt.NormaliseSound.normal-sound` at the layer of symbols
-- (`Recursion.Layer.layer`), its symbols standing for the node's words and its children's answers' words (`syms`), each
-- child's run the hypothesis'. The run's value is `TreeR`'s: per node, what its normal form stands for — what the
-- machine's code (R4) computes.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.Recursion.CoreRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-inl; sv-inr; envOf; normal)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg₀; erAsg; Asg; NoFn; Mt; m-unit; m-pair; m-inl; m-inr; m-var; Out; module Out; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; RunMap; gives; go-on; fm-gives; er; ios; ios-++; now; r-cata;
  m-id; m-one; m-b; m-inl; m-inr; m-pair; RunMapB; r-bcata; b-id; b-one; b-b; b-inl; b-inr; b-pair)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain; PlainM; PlainMB)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds; roundsM; roundsMB)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Recursion; recursion; widthOf; answer; module Layer; recursion?)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf; layIn; kidsOf; flatL)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; rout; module RecOut; RecOutW; module RecOutW)

------------------------------------------------------------------------
-- 1. The answer is words; the layer a product of words and recursive fields
------------------------------------------------------------------------

data Words : LTy → Set where
  w-bt   : ∀ {b} → Words (Bt b)
  w-pair : ∀ {A B} → Words A → Words B → Words (A ⊗t B)

private
  bind-inv : ∀ {X Y : Set} (m : Maybe X) {k : X → Maybe Y} {y} → (m >>= k) ≡ just y → Σ X λ x → m ≡ just x
  bind-inv (just x) q = x , refl
  bind-inv nothing ()

  bind-k : ∀ {X Y : Set} (m : Maybe X) {x} {k : X → Maybe Y} {y} → m ≡ just x → (m >>= k) ≡ just y → k x ≡ just y
  bind-k (just x) refl q = q

  ∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧₁ true  e = refl
  ∧₁ false ()

  ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧₂ true  e = e
  ∧₂ false ()

words-of : ∀ A {w} → widthOf A ≡ just w → Words A
words-of (Bt b) e = w-bt
words-of (A ⊗t B) e =
  let (a , ea) = bind-inv (widthOf A) e
      (b , eb) = bind-inv (widthOf B) (bind-k (widthOf A) ea e)
  in w-pair (words-of A ea) (words-of B eb)
words-of One ()
words-of Zero ()
words-of (A ⊕t B) ()
words-of (Ct l X) ()
words-of (Fn k g A B) ()
words-of (Nu F) ()
words-of (μt F) ()

data Flat : LF → Set where
  f-id   : Flat Idf
  f-one  : Flat Kone
  f-b    : ∀ {b} → Flat (Kb b)
  f-pair : ∀ {G H} → Flat G → Flat H → Flat (G ⊗f H)

flat-of : ∀ G → flatL G ≡ true → Flat G
flat-of Idf e = f-id
flat-of Kone e = f-one
flat-of (Kb b) e = f-b
flat-of (G ⊗f H) e = f-pair (flat-of G (∧₁ (flatL G) e)) (flat-of H (∧₂ (flatL G) e))
flat-of Kzero ()
flat-of (Kμ G) ()
flat-of (G ⊕f H) ()

-- the layer `layerOf` reads: the sum of nil and `G`, `G` flat with at least two recursive fields
data Layered : LF → LF → Set where
  layered : ∀ {G} → Flat G → (1 <ᵇ length (kidsOf G 0)) ≡ true → Layered (Kone ⊕f G) G

layered-of : ∀ F {G} → layerOf F ≡ just G → Layered F G
layered-of (Kone ⊕f G) e = go (flatL G) (1 <ᵇ length (kidsOf G 0)) refl refl e
  where
    go : ∀ a b {G′} → flatL G ≡ a → (1 <ᵇ length (kidsOf G 0)) ≡ b → (if a ∧ b then just G else nothing) ≡ just G′
       → Layered (Kone ⊕f G) G′
    go true true ea eb refl = layered (flat-of G ea) eb
    go true false ea eb ()
    go false b ea eb ()
layered-of Idf ()
layered-of Kone ()
layered-of Kzero ()
layered-of (Kb b) ()
layered-of (Kμ G) ()
layered-of (G ⊗f H) ()
layered-of (Idf ⊕f G) ()
layered-of (Kzero ⊕f G) ()
layered-of (Kb b ⊕f G) ()
layered-of (Kμ H ⊕f G) ()
layered-of ((H ⊕f K) ⊕f G) ()
layered-of ((H ⊗f K) ⊕f G) ()

-- a layer of two or more recursive fields is no loop's: the plain fold frees its node first
pick-none : ∀ G → (1 <ᵇ length (kidsOf G 0)) ≡ true → foldPick (Kone ⊕f G) ≡ nothing
pick-none ((Kb b) ⊗f Idf) ()
pick-none Idf ()
pick-none Kone e = refl
pick-none Kzero e = refl
pick-none (Kb b) e = refl
pick-none (Kμ G) e = refl
pick-none (G ⊕f H) e = refl
pick-none (Idf ⊗f H) e = refl
pick-none (Kone ⊗f H) e = refl
pick-none (Kzero ⊗f H) e = refl
pick-none ((Kμ G) ⊗f H) e = refl
pick-none ((G ⊕f K) ⊗f H) e = refl
pick-none ((G ⊗f K) ⊗f H) e = refl
pick-none ((Kb b) ⊗f Kone) e = refl
pick-none ((Kb b) ⊗f Kzero) e = refl
pick-none ((Kb b) ⊗f (Kb c)) e = refl
pick-none ((Kb b) ⊗f (Kμ G)) e = refl
pick-none ((Kb b) ⊗f (G ⊕f H)) e = refl
pick-none ((Kb b) ⊗f (G ⊗f H)) e = refl

------------------------------------------------------------------------
-- 2. The symbols: what each stands for, a word
------------------------------------------------------------------------

Syms : Set
Syms = List (ℕ × Σ Base ⟦_⟧b)

-- (a symbol at a word's type stands for that word)
atW : ∀ {b} → ⟦ b ⟧b → (A : LTy) → ⟦ A ⟧ → Set
atW {b} h (Bt b′) d = _≡_ {A = Σ Base ⟦_⟧b} (b′ , d) (b , h)
{-# CATCHALL #-}
atW h _ _ = ⊥

σS₀ : Syms → Asg₀
σS₀ ss k A d = Σ ℕ λ _ → Σ (Σ Base ⟦_⟧b) λ bh → (k , bh) ∈ ss × atW (proj₂ bh) A d

σS : Syms → Asg
σS ss = erAsg (σS₀ ss)

noS : ∀ ss → NoFn (σS ss)
noS ss k (_ , _ , _ , ())

-- an answer's words, numbered from `a` as `Recursion.answer` numbers its symbols
ansSyms : ∀ {A} → Words A → ℕ → MV A → Syms
ansSyms {Bt b} w-bt a (mbase h) = (a , (b , h)) ∷ []
ansSyms {A ⊗t B} (w-pair wa wb) a (mpair x y) = ansSyms wa a x ++ ansSyms wb (proj₂ (answer A a)) y

-- a layer's words, its fields numbered from `i` and its children's answers' words from `a`, as `Layer.layer` numbers
layerSyms : ∀ {A} → Words A → ∀ {G} → Flat G → ℕ → ℕ → MV (LF∙ G A) → Syms
layerSyms wA f-id i a y = ansSyms wA a y
layerSyms wA f-one i a y = []
layerSyms wA (f-b {b}) i a (mbase h) = (i , (b , h)) ∷ []
layerSyms {A} wA (f-pair {G} {H} fg fh) i a (mpair x y) =
  layerSyms wA fg i a x ++ layerSyms wA fh (proj₁ (proj₂ (Layer.layer A G i a))) (proj₂ (proj₂ (Layer.layer A G i a))) y

private
  ⊆ˡ : ∀ {xs ys zs : Syms} → (∀ {e} → e ∈ xs ++ ys → e ∈ zs) → ∀ {e} → e ∈ xs → e ∈ zs
  ⊆ˡ {xs} {ys} s m = s (∈-++⁺ˡ m)

  ⊆ʳ : ∀ {xs ys zs : Syms} → (∀ {e} → e ∈ xs ++ ys → e ∈ zs) → ∀ {e} → e ∈ ys → e ∈ zs
  ⊆ʳ {xs} {ys} s m = s (∈-++⁺ʳ xs m)

-- ★ an answer's symbols stand for its words
mt-answer : ∀ {A} (wA : Words A) a (y : MV A) (ss : Syms) → (∀ {e} → e ∈ ansSyms wA a y → e ∈ ss)
          → Mt (σS ss) (proj₁ (answer A a)) A y
mt-answer {Bt b} w-bt a (mbase h) ss s = m-var (0 , (b , h) , s (here refl) , refl)
mt-answer {A ⊗t B} (w-pair wa wb) a (mpair x y) ss s =
  m-pair (mt-answer wa a x ss (⊆ˡ s)) (mt-answer wb (proj₂ (answer A a)) y ss (⊆ʳ {ansSyms wa a x} s))

-- ★ a layer's symbols stand for its words and its children's answers
mt-layer : ∀ {A} (wA : Words A) {G} (fG : Flat G) i a (y : MV (LF∙ G A)) (ss : Syms) → (∀ {e} → e ∈ layerSyms wA fG i a y → e ∈ ss)
         → Mt (σS ss) (proj₁ (Layer.layer A G i a)) (LF∙ G A) y
mt-layer wA f-id i a y ss s = mt-answer wA a y ss s
mt-layer wA f-one i a mone ss s = m-unit
mt-layer wA (f-b {b}) i a (mbase h) ss s = m-var (0 , (b , h) , s (here refl) , refl)
mt-layer {A} wA (f-pair {G} {H} fg fh) i a (mpair x y) ss s =
  m-pair (mt-layer wA fg i a x ss (⊆ˡ s))
         (mt-layer wA fh (proj₁ (proj₂ (Layer.layer A G i a))) (proj₂ (proj₂ (Layer.layer A G i a))) y ss (⊆ʳ {layerSyms wA fg i a x} s))

------------------------------------------------------------------------
-- 3. What the recogniser read
------------------------------------------------------------------------

-- the node's layer of symbols (`recursion?`'s second normal form's input)
nodeIn : (A : LTy) (G : LF) → SV
nodeIn A G = proj₁ (Layer.layer A G 0 (proj₂ (layIn G 0)))

record RecInv {Γ} (ds : Defs Γ) {E} (F : LF) {X A} (alg : Tm Γ E X A) : Set where
  constructor rinv
  field
    {G}   : LF
    L     : Layered F G
    wA    : Words A
    {z c} : SV
    nilS  : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z
    nodeS : normal ds alg (envOf E) (sv-inr (nodeIn A G)) ≡ just c

rec-inv : ∀ {Γ} (ds : Defs Γ) {E} F {X A} (alg : Tm Γ E X A) {r : Recursion} → recursion? ds F alg ≡ just r → RecInv ds F alg
rec-inv ds {E} F {A = A} alg q =
  let (G , eG) = bind-inv (layerOf F) q
      q₁ = bind-k (layerOf F) eG q
      (w , ew) = bind-inv (widthOf A) q₁
      q₂ = bind-k (widthOf A) ew q₁
      (z , ez) = bind-inv (normal ds alg (envOf E) (sv-inl sv-unit)) q₂
      q₃ = bind-k (normal ds alg (envOf E) (sv-inl sv-unit)) ez q₂
      (c , ec) = bind-inv (normal ds alg (envOf E) (sv-inr (nodeIn A G))) q₃
  in rinv (layered-of F eG) (words-of A ew) ez ec

------------------------------------------------------------------------
-- 4. ★★ The run, by structural induction on the tree
------------------------------------------------------------------------

-- (the other tree walks W6) GENERIC IN THE NODE'S INPUT: a layer of symbols `nodeX` standing for a layer's value at its
-- symbols `syms` (`mtX`); the recursion's is `nodeIn` (`Induction`, below), a tree walk's `treeFold?`'s own
-- (the other tree walks, map B) generic in the symbols' assignment `σ` too: a written tree's children's answers are
-- trees, not words (`Arm.TreeWrite.CoreRun`); `InductionG` (below) is it at words' symbols
module InductionA {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
                  (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
                  (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
                  (nodeX : SV) (σ : MV (LF∙ G A) → Asg) (noσ : ∀ y → NoFn (σ y)) (mtX : ∀ y → Mt (σ y) nodeX (LF∙ G A) y)
                  (nodeS : normal ds alg (envOf E) (sv-inr nodeX) ≡ just c)
                  (e : MV E) where

  F : LF
  F = Kone ⊕f G

  -- a layer's children folded: its map's run, showing nothing, plain, no round
  record MapOut (H : LF) (x : MV (LF∙ H (μt F))) (n : ℕ) : Set where
    constructor mout
    field
      {y}  : MV (LF∙ H A)
      {n′} : ℕ
      {t}  : Trace
      rm   : RunMap ds F alg e H x n (gives y n′) t
      nio  : ios t ≡ []
      pl   : PlainM rm
      r0   : roundsM rm ≡ 0

  a₀ : ℕ
  a₀ = proj₂ (layIn G 0)

  mutual
    fold : ∀ (v : MV (μt F)) n → RecOut ds pa alg e v n
    fold (mmu i (minl mone)) n =
      let o = normal-sound {σS []} (noS []) alg n nilS (env-mt e) (m-inl m-unit)
      in rout (r-cata now (m-inl (fm-gives m-one)) (go-on (Out.run o))) (Out.nio o) (pick-none G kids , tt , Out.pl o) (Out.r0 o)
    fold (mmu i (minr x)) n =
      let mo = mapL fG x n
          o  = normal-sound {σ (MapOut.y mo)} (noσ (MapOut.y mo)) alg (MapOut.n′ mo) nodeS (env-mt e) (m-inr (mtX (MapOut.y mo)))
      in rout (r-cata now (m-inr (fm-gives (MapOut.rm mo))) (go-on (Out.run o)))
              (nio-++ (MapOut.t mo) (Out.t o) (MapOut.nio mo) (Out.nio o)) (pick-none G kids , MapOut.pl mo , Out.pl o)
              (cong₂ _+_ (MapOut.r0 mo) (Out.r0 o))

    mapL : ∀ {H} → Flat H → (x : MV (LF∙ H (μt F))) (n : ℕ) → MapOut H x n
    mapL f-id x n = let r = fold x n in mout (m-id (RecOut.run r)) (RecOut.nio r) (RecOut.pl r) (RecOut.r0 r)
    mapL f-one x n = mout m-one refl tt refl
    mapL f-b x n = mout m-b refl tt refl
    mapL (f-pair fg fh) (mpair x x′) n =
      let m₁ = mapL fg x n
          m₂ = mapL fh x′ (MapOut.n′ m₁)
      in mout (m-pair (MapOut.rm m₁) (go-on (fm-gives (MapOut.rm m₂))))
              (nio-++ (MapOut.t m₁) (MapOut.t m₂) (MapOut.nio m₁) (MapOut.nio m₂)) (MapOut.pl m₁ , MapOut.pl m₂)
              (cong₂ _+_ (MapOut.r0 m₁) (MapOut.r0 m₂))

module InductionG {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
                  (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
                  (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
                  (nodeX : SV) (syms : MV (LF∙ G A) → Syms) (mtX : ∀ y → Mt (σS (syms y)) nodeX (LF∙ G A) y)
                  (nodeS : normal ds alg (envOf E) (sv-inr nodeX) ≡ just c)
                  (e : MV E)
  = InductionA ds pa alg fG kids nilS nodeX (λ y → σS (syms y)) (λ y → noS (syms y)) mtX nodeS e

-- ★★ the recursion's: the node's input `nodeIn`, its symbols the layer's (`layerSyms`, `mt-layer`)
module Induction {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
                 (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) (wA : Words A) {z c : SV}
                 (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
                 (nodeS : normal ds alg (envOf E) (sv-inr (nodeIn A G)) ≡ just c)
                 (e : MV E)
  = InductionG ds pa alg fG kids nilS (nodeIn A G) (layerSyms wA fG 0 (proj₂ (layIn G 0)))
               (λ y → mt-layer wA fG 0 (proj₂ (layIn G 0)) y (layerSyms wA fG 0 (proj₂ (layIn G 0)) y) (λ m → m)) nodeS e

-- ★★ (R3) a fold the recogniser read runs in the core, on any tree
rec-run : ∀ {Γ} (ds : Defs Γ) {E F A} (pa : SrcPath) (alg : Tm Γ E (LF∙ F A) A) → RecInv ds F alg
        → ∀ e v n → RecOut ds pa alg e v n
rec-run ds pa alg (rinv (layered fG kids) wA nilS nodeS) e = Induction.fold ds pa alg fG kids wA nilS nodeS e

-- ★ (R4d) nil's answer: what nil's normal form stands for, at no symbol
nil-mt : ∀ {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A) (I : RecInv ds (Kone ⊕f G) alg) e i n
       → Mt (σS []) (RecInv.z I) A (RecOut.w (rec-run ds pa alg I e (mmu {F = Kone ⊕f G} i (minl mone)) n))
nil-mt ds pa alg (rinv (layered fG kids) wA nilS nodeS) e i n = Out.mt (normal-sound {σS []} (noS []) alg n nilS (env-mt e) (m-inl m-unit))

------------------------------------------------------------------------
-- ★ (plan 0.159 arm 2 B, L1) THE LENT FOLD's run, on any tree: as `Induction`'s, the node read where it lies beside the
-- environment (`r-bcata`), its children folded lent, nothing freed. The algebra reads the layer of results at `shapeF`,
-- which a flat layer's symbols match structurally (`layerSymsS`, `mt-layerS`).
------------------------------------------------------------------------

layerSymsS : ∀ {A} → Words A → ∀ {G} → Flat G → ℕ → ℕ → MV (LF∙ (shapeF G) A) → Syms
layerSymsS wA f-id i a y = ansSyms wA a y
layerSymsS wA f-one i a y = []
layerSymsS wA (f-b {b}) i a (mbase h) = (i , (b , h)) ∷ []
layerSymsS {A} wA (f-pair {G} {H} fg fh) i a (mpair x y) =
  layerSymsS wA fg i a x ++ layerSymsS wA fh (proj₁ (proj₂ (Layer.layer A G i a))) (proj₂ (proj₂ (Layer.layer A G i a))) y

mt-layerS : ∀ {A} (wA : Words A) {G} (fG : Flat G) i a (y : MV (LF∙ (shapeF G) A)) (ss : Syms) → (∀ {e} → e ∈ layerSymsS wA fG i a y → e ∈ ss)
          → Mt (σS ss) (proj₁ (Layer.layer A G i a)) (LF∙ (shapeF G) A) y
mt-layerS wA f-id i a y ss s = mt-answer wA a y ss s
mt-layerS wA f-one i a mone ss s = m-unit
mt-layerS wA (f-b {b}) i a (mbase h) ss s = m-var (0 , (b , h) , s (here refl) , refl)
mt-layerS {A} wA (f-pair {G} {H} fg fh) i a (mpair x y) ss s =
  m-pair (mt-layerS wA fg i a x ss (⊆ˡ s))
         (mt-layerS wA fh (proj₁ (proj₂ (Layer.layer A G i a))) (proj₂ (proj₂ (Layer.layer A G i a))) y ss (⊆ʳ {layerSymsS wA fg i a x} s))

-- (the other tree walks W6) GENERIC IN THE NODE'S INPUT, as `InductionG`: the recursion's `InductionB` (below)
module InductionBG {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) {p : lentOn ≡ true}
                   (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) A) A)
                   (fG : Flat G) {z c : SV}
                   (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
                   (nodeX : SV) (syms : MV (LF∙ (shapeF G) A) → Syms) (mtX : ∀ y → Mt (σS (syms y)) nodeX (LF∙ (shapeF G) A) y)
                   (nodeS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr nodeX) ≡ just c)
                   (e : MV E) where
  F : LF
  F = Kone ⊕f G

  -- a layer's children folded lent: its map's run, showing nothing, plain, no round
  record MapOutB (H : LF) (x : MV (LF∙ H (μt F))) (n : ℕ) : Set where
    constructor moutB
    field
      {y}  : MV (LF∙ (shapeF H) A)
      {n′} : ℕ
      {t}  : Trace
      rm   : RunMapB ds F p alg e H x n (gives y n′) t
      nio  : ios t ≡ []
      pl   : PlainMB rm
      r0   : roundsMB rm ≡ 0

  a₀ : ℕ
  a₀ = proj₂ (layIn G 0)

  mutual
    foldB : ∀ (v : MV (μt F)) n → RecOutW ds pa (borrows p) alg (mpair v e) mone n
    foldB (mmu i (minl mone)) n =
      let o = normal-sound {σS []} (noS []) alg n nilS (env-mt (mpair (minl mone) e)) (m-inl m-unit)
      in rout (r-bcata (b-inl (fm-gives b-one)) (go-on (Out.run o))) (Out.nio o) (tt , Out.pl o) (Out.r0 o)
    foldB (mmu i (minr x)) n =
      let mo = mapLB fG x n
          ss = syms (MapOutB.y mo)
          o  = normal-sound {σS ss} (noS ss) alg (MapOutB.n′ mo) nodeS (env-mt (mpair (minr x) e)) (m-inr (mtX (MapOutB.y mo)))
      in rout (r-bcata (b-inr (fm-gives (MapOutB.rm mo))) (go-on (Out.run o)))
              (nio-++ (MapOutB.t mo) (Out.t o) (MapOutB.nio mo) (Out.nio o)) (MapOutB.pl mo , Out.pl o)
              (cong₂ _+_ (MapOutB.r0 mo) (Out.r0 o))

    mapLB : ∀ {H} → Flat H → (x : MV (LF∙ H (μt F))) (n : ℕ) → MapOutB H x n
    mapLB f-id x n = let r = foldB x n in moutB (b-id (RecOutW.run r)) (RecOutW.nio r) (RecOutW.pl r) (RecOutW.r0 r)
    mapLB f-one x n = moutB b-one refl tt refl
    mapLB f-b x n = moutB b-b refl tt refl
    mapLB (f-pair fg fh) (mpair x x′) n =
      let m₁ = mapLB fg x n
          m₂ = mapLB fh x′ (MapOutB.n′ m₁)
      in moutB (b-pair (MapOutB.rm m₁) (go-on (fm-gives (MapOutB.rm m₂))))
               (nio-++ (MapOutB.t m₁) (MapOutB.t m₂) (MapOutB.nio m₁) (MapOutB.nio m₂)) (MapOutB.pl m₁ , MapOutB.pl m₂)
               (cong₂ _+_ (MapOutB.r0 m₁) (MapOutB.r0 m₂))

module InductionB {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) {p : lentOn ≡ true}
                  (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) A) A)
                  (fG : Flat G) (wA : Words A) {z c : SV}
                  (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
                  (nodeS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn A G)) ≡ just c)
                  (e : MV E)
  = InductionBG ds pa {p} alg fG nilS (nodeIn A G) (layerSymsS wA fG 0 (proj₂ (layIn G 0)))
                (λ y → mt-layerS wA fG 0 (proj₂ (layIn G 0)) y (layerSymsS wA fG 0 (proj₂ (layIn G 0)) y) (λ m → m)) nodeS e

-- ★★ (R3, lent) the lent fold's run, where the recursion read its algebra
rec-runB : ∀ {Γ} (ds : Defs Γ) {E F A} (pa : SrcPath) {p : lentOn ≡ true} (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
         → RecInv ds F alg → ∀ e v n → RecOutW ds pa (borrows p) alg (mpair v e) mone n
rec-runB ds pa {p} alg (rinv (layered fG kids) wA nilS nodeS) e = InductionB.foldB ds pa {p} alg fG wA nilS nodeS e

-- …at the lent slot's value (the tree beside the environment) and the unit argument
-- (the other tree walks W6) any lent run, at the lent slot's value
atB : ∀ {Γ} {ds : Defs Γ} {E F A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
    → (∀ e v n → RecOutW ds pa (borrows p) alg (mpair v e) mone n) → ∀ (u : MV (μt F ⊗t E)) (a : MV One) n → RecOutW ds pa (borrows p) alg u a n
atB run (mpair v e) mone n = run e v n

runB-at : ∀ {Γ} (ds : Defs Γ) {E F A} (pa : SrcPath) {p : lentOn ≡ true} (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
        → RecInv ds F alg → ∀ (u : MV (μt F ⊗t E)) (a : MV One) n → RecOutW ds pa (borrows p) alg u a n
runB-at ds pa {p} alg I = atB (rec-runB ds pa {p} alg I)

-- ★ (L1) the lent fold's nil answer: nil's normal form's value at no symbol (as `nil-mt`)
nil-mtB : ∀ {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) {p : lentOn ≡ true}
          (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) A) A) (I : RecInv ds (Kone ⊕f G) alg) e i n
        → Mt (σS []) (RecInv.z I) A (RecOutW.w (rec-runB ds pa {p} alg I e (mmu {F = Kone ⊕f G} i (minl mone)) n))
nil-mtB ds pa alg (rinv (layered fG kids) wA nilS nodeS) e i n =
  Out.mt (normal-sound {σS []} (noS []) alg n nilS (env-mt (mpair (minl mone) e)) (m-inl m-unit))
