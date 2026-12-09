-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.SymbolicRun (was `SevSound`, T4b) — plan 0.159 R2b (D673 (a)): ★ THE SYMBOLIC RUN
-- IS SOUND. When `CoreOpt.Rewrite.sev` follows a term to a symbolic value, the core
-- runs the term on any value the symbolic input stands for, to a value the
-- symbolic output stands for, showing the world nothing (`ios t ≡ []`) and
-- with no reuse, cut or unanswered op (`Plain`). What a symbolic value
-- stands for (`Mt σ`): its structure, its variables per `σ` (on the erased
-- value, so a copy stands for the same), an int constant, and an op the
-- compiler owns (D676) on what its operand stands for.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Data.Sum.Base using (inj₁)
open import Data.List.Base using ([]; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; ret)
open import Once.LinCore.Core.FlatTypes using (Base; int; float)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; blockV; primV; emitsV; haltsV; ffiV; callsV)
open import Once.Denotation.DenotTrace using (sigOpSemT)

module Once.LinCore.CoreOpt.SymbolicRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-int; sv-op; sev; m1; m2;
  internalSem; pureSig)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mvF; copy; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; OpPath; p-ret; gives; go-on; fm-gives; er; ios; ios-++;
  ios-copy; ios-freeAll; copy-er; r-move; r-leaf; r-view; r-∘; r-⊗; r-lend; r-op;
  mv-id; mv-ρ; mv-ρ⁻; mv-λ; mv-λ⁻; mv-α; mv-α⁻; mv-swap; mv-inl; mv-inr; mv-dist₁; mv-dist₂; mv-const;
  lf-dup; lf-drop; lf-copy; vw-case₁; vw-case₂; vw-lift; vw-fst; vw-snd; vw-caseE₁; vw-caseE₂)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)

------------------------------------------------------------------------
-- 1. What a symbolic value stands for
------------------------------------------------------------------------

-- what each variable stands for, on erased values
Asg : Set₁
Asg = ℕ → (A : LTy) → ⟦ A ⟧ → Set

data Mt (σ : Asg) : SV → (A : LTy) → MV A → Set where
  m-unit : Mt σ sv-unit One mone
  m-pair : ∀ {a b A B x y} → Mt σ a A x → Mt σ b B y → Mt σ (sv-pair a b) (A ⊗t B) (mpair x y)
  m-inl  : ∀ {a A B x} → Mt σ a A x → Mt σ (sv-inl a) (A ⊕t B) (minl x)
  m-inr  : ∀ {b A B y} → Mt σ b B y → Mt σ (sv-inr b) (A ⊕t B) (minr y)
  m-var  : ∀ {k A v} → σ k A (er v) → Mt σ (sv-var k) A v
  m-int  : ∀ {z} → Mt σ (sv-int z) (Bt int) (mbase (lit z))
  -- the op's codomain as an equation: a split at a known type then leaves this case to `sev`
  m-op   : ∀ {s sx x y B} {w : MV B} (eB : ⌜ scod s ⌝ ≡ B) → Mt σ sx ⌜ sdom s ⌝ x
         → opF s (toF (sdom s) (er x)) ≡ ret y → er w ≡ er (subst MV eB (mvF (scod s) y)) → Mt σ (sv-op s sx) B w

-- ★ a copy stands for what its original stands for
Mt-copy : ∀ {σ s A} {v : MV A} → Mt σ s A v → ∀ n → Mt σ s A (proj₁ (copy v n))
Mt-copy m-unit n             = m-unit
Mt-copy (m-pair ma mb) n     = m-pair (Mt-copy ma n) (Mt-copy mb _)
Mt-copy (m-inl ma) n         = m-inl (Mt-copy ma n)
Mt-copy (m-inr mb) n         = m-inr (Mt-copy mb n)
Mt-copy {σ} {sv-var k} {A} {v} (m-var q) n = m-var (subst (σ k A) (sym (copy-er v n)) q)
Mt-copy m-int n              = m-int
Mt-copy {v = w} (m-op eB mx ey q) n = m-op eB mx ey (trans (copy-er w n) q)

------------------------------------------------------------------------
-- 2. Inverting the symbolic run's combinators
------------------------------------------------------------------------

bind-inv : ∀ {X Y : Set} (m : Maybe X) {k : X → Maybe Y} {y} → (m >>= k) ≡ just y → Σ X λ x → m ≡ just x × k x ≡ just y
bind-inv (just x) q = x , refl , q
bind-inv nothing ()

m2-inv : ∀ {X Y Z : Set} {h : X → Y → Z} (a : Maybe X) (b : Maybe Y) {z}
       → m2 h a b ≡ just z → Σ X λ x → Σ Y λ y → a ≡ just x × b ≡ just y × h x y ≡ z
m2-inv (just x) (just y) refl = x , y , refl , refl , refl
m2-inv (just x) nothing ()
m2-inv nothing b ()

m1-inv : ∀ {X Z : Set} {h : X → Z} (a : Maybe X) {z} → m1 h a ≡ just z → Σ X λ x → a ≡ just x × h x ≡ z
m1-inv (just x) refl = x , refl , refl
m1-inv nothing ()

if-inv : ∀ {X : Set} (b : Bool) {x y : X} → (if b then just x else nothing) ≡ just y → b ≡ true × x ≡ y
if-inv true refl = refl , refl
if-inv false ()

private
  -- ★ the compiler's own SigOp gives a value at once
  internal-ret : ∀ {A B Y} (si : SigOpInfo A B) (z : SigOpSem A B) (f : _ → Y) a
               → internalSem z ≡ true → Σ Y λ y → fmapT f (sigOpSemT fmt ans si z a) ≡ ret y
  internal-ret si (blockV e refl refl) f a q = _ , refl
  internal-ret si (primV p) f a q            = _ , refl
  internal-ret si (emitsV e) f a ()
  internal-ret si (haltsV e) f a ()
  internal-ret si ffiV f a ()
  internal-ret si callsV f a ()

op-ret : ∀ s x → pureSig s ≡ true → Σ _ λ y → opF s x ≡ ret y
op-ret s x q = internal-ret _ (SigOpInfo.sem (Sig.info s)) _ _ q

------------------------------------------------------------------------
-- 3. Soundness
------------------------------------------------------------------------

-- a run giving a value the symbolic output stands for, showing nothing, plain
record Out (σ : Asg) {Γ} (ds : Defs Γ) {E A B} (f : Tm Γ E A B) (e : MV E) (v : MV A) (n : ℕ) (sy : SV) : Set where
  constructor out
  field
    {w}  : MV B
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds f e v n (gives w n′) t
    mt   : Mt σ sy B w
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0     -- ★ D704: it enters no loop (`liter` has no symbolic run)

nio-++ : ∀ t₁ t₂ → ios t₁ ≡ [] → ios t₂ ≡ [] → ios (t₁ ++ t₂) ≡ []
nio-++ t₁ t₂ p q = trans (ios-++ t₁ t₂) (cong₂ _++_ p q)

mutual
  -- ★ a term the symbolic run follows runs, as the symbolic run says
  sound : ∀ {σ Γ} {ds : Defs Γ} {E A B} (f : Tm Γ E A B) {se sx sy} {e : MV E} {v : MV A} n
        → sev f se sx ≡ just sy → Mt σ se E e → Mt σ sx A v → Out σ ds f e v n sy
  sound lid n refl me mx = out (r-move mv-id) mx refl tt refl
  sound (f ∘l g) {se} {sx} n q me mx = seqO f g n me mx (bind-inv (sev g se sx) q)
  sound (f ⊗l g) {se} n q me (m-pair {a = a} {b} ma mb) = parO f g n me ma mb (m2-inv (sev f se a) (sev g se b) q)
  sound (f ⊗l g) n () me (m-var _)
  sound (f ⊗l g) n () me (m-op _ _ _ _)
  sound ρl n refl me (m-pair {y = mone} ma mb) = out (r-move mv-ρ) ma refl tt refl
  sound ρl n () me (m-var _)
  sound ρl n () me (m-op _ _ _ _)
  sound ρl⁻ n refl me mx = out (r-move mv-ρ⁻) (m-pair mx m-unit) refl tt refl
  sound lul n refl me (m-pair {x = mone} ma mb) = out (r-move mv-λ) mb refl tt refl
  sound lul n () me (m-var _)
  sound lul n () me (m-op _ _ _ _)
  sound lul⁻ n refl me mx = out (r-move mv-λ⁻) (m-pair m-unit mx) refl tt refl
  sound lassoc n refl me (m-pair (m-pair ma mb) mc) = out (r-move mv-α) (m-pair ma (m-pair mb mc)) refl tt refl
  sound lassoc n () me (m-pair (m-var _) mc)
  sound lassoc n () me (m-pair (m-op _ _ _ _) mc)
  sound lassoc n () me (m-var _)
  sound lassoc n () me (m-op _ _ _ _)
  sound lassoc⁻ n refl me (m-pair ma (m-pair mb mc)) = out (r-move mv-α⁻) (m-pair (m-pair ma mb) mc) refl tt refl
  sound lassoc⁻ n () me (m-pair ma (m-var _))
  sound lassoc⁻ n () me (m-pair ma (m-op _ _ _ _))
  sound lassoc⁻ n () me (m-var _)
  sound lassoc⁻ n () me (m-op _ _ _ _)
  sound lswap n refl me (m-pair ma mb) = out (r-move mv-swap) (m-pair mb ma) refl tt refl
  sound lswap n () me (m-var _)
  sound lswap n () me (m-op _ _ _ _)
  sound dup {v = v} n refl me mx = out (r-leaf lf-dup) (m-pair mx (Mt-copy mx n)) (ios-copy v n) tt refl
  sound drop {v = v} n refl me mx = out (r-leaf lf-drop) m-unit (ios-freeAll v) tt refl
  sound linl n refl me mx = out (r-move mv-inl) (m-inl mx) refl tt refl
  sound linr n refl me mx = out (r-move mv-inr) (m-inr mx) refl tt refl
  sound (lcase f g) n q me (m-inl ma) = let o = sound f n q me ma in
    out (r-view vw-case₁ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
  sound (lcase f g) n q me (m-inr mb) = let o = sound g n q me mb in
    out (r-view vw-case₂ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
  sound (lcase f g) n () me (m-var _)
  sound (lcase f g) n () me (m-op _ _ _ _)
  sound ldist n refl me (m-pair mx (m-inl ma)) = out (r-move mv-dist₁) (m-inl (m-pair mx ma)) refl tt refl
  sound ldist n refl me (m-pair mx (m-inr mb)) = out (r-move mv-dist₂) (m-inr (m-pair mx mb)) refl tt refl
  sound ldist n () me (m-pair mx (m-var _))
  sound ldist n () me (m-pair mx (m-op _ _ _ _))
  sound ldist n () me (m-var _)
  sound ldist n () me (m-op _ _ _ _)
  sound (lend b) {se} n q me (m-pair {a = sx} {sa} mx ma) = lendO b n me mx ma (m1-inv (sev b (sv-pair se sx) sa) q)
  sound (lend b) n () me (m-var _)
  sound (lend b) n () me (m-op _ _ _ _)
  sound (blift f) n q me mx = let o = sound f n q m-unit mx in
    out (r-view vw-lift (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
  sound (bfst f) n q (m-pair me₁ me₂) mx = let o = sound f n q me₁ mx in
    out (r-view vw-fst (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
  sound (bfst f) n () (m-var _) mx
  sound (bfst f) n () (m-op _ _ _ _) mx
  sound (bsnd f) n q (m-pair me₁ me₂) mx = let o = sound f n q me₂ mx in
    out (r-view vw-snd (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
  sound (bsnd f) n () (m-var _) mx
  sound (bsnd f) n () (m-op _ _ _ _) mx
  sound (bcaseE f g) n q (m-inl me₁) mx = let o = sound f n q me₁ mx in
    out (r-view vw-caseE₁ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
  sound (bcaseE f g) n q (m-inr me₂) mx = let o = sound g n q me₂ mx in
    out (r-view vw-caseE₂ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
  sound (bcaseE f g) n () (m-var _) mx
  sound (bcaseE f g) n () (m-op _ _ _ _) mx
  sound bcopy {e = e} {v = mone} n refl me mx = out (r-leaf lf-copy) (Mt-copy me n) (ios-copy e n) tt refl
  sound (lconst {b = int} z) {v = mone} n refl me mx = out (r-move mv-const) m-int refl tt refl
  sound (lconst {b = float} z) n () me mx
  sound (lop s) {sx = sx} n q me mx = opO s n mx (if-inv (pureSig s) q)
  sound lzero n () me mx
  sound lIn n () me mx
  sound lOutμ n () me mx
  sound (lcata F w alg) n () me mx
  sound (lclo F p) n () me mx
  sound (lapp p) n () me mx
  sound (bout f) n () me mx
  sound (bapp p) n () me mx
  sound (llam b γ) n () me mx
  sound (llamω b γ) n () me mx
  sound lev n () me mx
  sound bev n () me mx
  sound (llamωᶜ b γ) n () me mx
  sound levω n () me mx
  sound lunf n () me mx
  sound lout n () me mx
  sound (liter f β) n () me mx

  seqO : ∀ {σ Γ} {ds : Defs Γ} {E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) {se sx sy} {e : MV E} {v : MV A} n
       → Mt σ se E e → Mt σ sx A v → Σ SV (λ z → sev g se sx ≡ just z × sev f se z ≡ just sy) → Out σ ds (f ∘l g) e v n sy
  seqO f g n me mx (z , qg , qf) =
    let og = sound g n qg me mx
        of = sound f (Out.n′ og) qf me (Out.mt og)
    in out (r-∘ (Out.run og) (go-on (Out.run of))) (Out.mt of) (nio-++ (Out.t og) (Out.t of) (Out.nio og) (Out.nio of))
           (Out.pl og , Out.pl of) (cong₂ _+_ (Out.r0 og) (Out.r0 of))

  parO : ∀ {σ Γ} {ds : Defs Γ} {E A B C D} (f : Tm Γ E A B) (g : Tm Γ E C D) {se sa sc sy} {e : MV E} {a : MV A} {c : MV C} n
       → Mt σ se E e → Mt σ sa A a → Mt σ sc C c
       → Σ SV (λ ya → Σ SV λ yc → sev f se sa ≡ just ya × sev g se sc ≡ just yc × sv-pair ya yc ≡ sy)
       → Out σ ds (f ⊗l g) e (mpair a c) n sy
  parO f g n me ma mc (ya , yc , qa , qc , refl) =
    let oa = sound f n qa me ma
        oc = sound g (Out.n′ oa) qc me mc
    in out (r-⊗ (Out.run oa) (go-on (fm-gives (Out.run oc)))) (m-pair (Out.mt oa) (Out.mt oc))
           (nio-++ (Out.t oa) (Out.t oc) (Out.nio oa) (Out.nio oc)) (Out.pl oa , Out.pl oc)
           (cong₂ _+_ (Out.r0 oa) (Out.r0 oc))

  lendO : ∀ {σ Γ} {ds : Defs Γ} {E X A B} (b : Tm Γ (E ⊗t X) A B) {se sx sa sy} {e : MV E} {x : MV X} {a : MV A} n
        → Mt σ se E e → Mt σ sx X x → Mt σ sa A a
        → Σ SV (λ yb → sev b (sv-pair se sx) sa ≡ just yb × sv-pair sx yb ≡ sy)
        → Out σ ds (lend b) e (mpair x a) n sy
  lendO b n me mx ma (yb , qb , refl) =
    let o = sound b n qb (m-pair me mx) ma
    in out (r-lend (fm-gives (Out.run o))) (m-pair mx (Out.mt o)) (Out.nio o) (Out.pl o) (Out.r0 o)

  opO : ∀ {σ Γ} {ds : Defs Γ} s {E} {e : MV E} {sx sy} {x : MV ⌜ sdom s ⌝} n
      → Mt σ sx ⌜ sdom s ⌝ x → pureSig s ≡ true × sv-op s sx ≡ sy → Out σ ds (lop s) e x n sy
  opO s {x = x} n mx (pu , refl) =
    let (y , ey) = op-ret s (toF (sdom s) (er x)) pu
    in out (r-op (subst (λ tr → OpPath tr [] (inj₁ y)) (sym ey) p-ret)) (m-op refl mx ey refl) refl tt refl
