-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.NormaliseSound (was `SymbolicRun`, plan 0.159 R2b, D673 (a); T3b S3) — ★ THE
-- NORMALISER IS SOUND. When `CoreOpt.Normalise.nf` follows a term to a symbolic value, the core
-- runs the term on any value the symbolic input stands for, to a value the
-- symbolic output stands for, showing the world nothing (`ios t ≡ []`) and
-- with no reuse, cut or unanswered op (`Plain`). What a symbolic value
-- stands for (`Mt σ`): its structure, its variables per `σ` (on the erased
-- value, so a copy stands for the same), a literal, an op the compiler
-- owns (D676) on what its operand stands for, a node built, a conditional (the side its test's value takes),
-- anything (`sv-hidden`), and a closure of the very
-- body and table its machine value holds (`Lam`), on an environment its
-- environment stands for.
--
-- The symbols hold no function (`NoFn`), so a symbol is never called (`sv-app` has no meaning here: the
-- recognisers that read one prove their folds otherwise, `CoreOpt.AccLoopLaws`).
--
-- The proof follows the run: by the depth `nf` recurs on, then the term's generator (`sound-step`);
-- a closure or a label applied is the run's own call rule (`r-call`) on its body.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Agda.Builtin.Sigma using (fst; snd)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; ret)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; blockV; primV; emitsV; haltsV; ffiV; callsV)
open import Once.Denotation.DenotTrace using (sigOpSemT)

module Once.LinCore.CoreOpt.NormaliseSound
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op; sv-in; sv-cond; distV; distM; maybeF;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-app; internalSem; pureSig; Found; found; findBody; Fuelled; bindF; give; unread; nf; step; stepC; label1; labelω; cap; normal)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mct; mfn; mmu; c1; cω; cωᶜ; mvF; copy; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; OpPath; RB; returns; cmean; p-ret; gives; go-on; fm-gives; er; ios; ios-++;
  ios-copy; ios-freeAll; copy-er; r-move; r-leaf; r-view; r-call; r-∘; r-⊗; r-lend; r-op;
  mv-id; mv-ρ; mv-ρ⁻; mv-λ; mv-λ⁻; mv-α; mv-α⁻; mv-swap; mv-inl; mv-inr; mv-dist₁; mv-dist₂; mv-const; mv-clo;
  lf-dup; lf-drop; lf-In; lf-copy; lf-lam; lf-lamω; lf-lamωᶜ; cl-ev; cl-evω; cl-evωᶜ; cl-bev; cl-bevᶜ; cl-app; cl-bapp; vw-case₁; vw-case₂; vw-lift; vw-fst; vw-snd; vw-caseE₁; vw-caseE₂)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.Events.Total fmt ans bw using (_~_; ~one; ~pair; ~inl; ~inr; ~base; ~mu; ~ct; ~fn; ~nu; copy-~)

------------------------------------------------------------------------
-- 1. What a symbolic value stands for
------------------------------------------------------------------------

-- ★ the same value up to its cells' names stands for the same: its erasure (`Events.Total._~_`)
er-~ : ∀ {A} {v v′ : MV A} → v ~ v′ → er v ≡ er v′
er-~ ~one                         = refl
er-~ (~pair p q)                  = cong₂ _,_ (er-~ p) (er-~ q)
er-~ (~inl p)                     = cong inj₁ (er-~ p)
er-~ (~inr p)                     = cong inj₂ (er-~ p)
er-~ ~base                        = refl
er-~ (~mu {F} p)                  = cong (λ z → inμ (coh F (μt F) z)) (er-~ p)
er-~ (~ct p)                      = er-~ p
er-~ (~fn {c = c} p)              = cong (cmean c) (er-~ p)
er-~ (~nu {F} {S} p)              = cong (λ z → anaN F (cohc F S (fst z)) (snd z)) (er-~ p)

~-sym : ∀ {A} {v v′ : MV A} → v ~ v′ → v′ ~ v
~-sym ~one        = ~one
~-sym (~pair p q) = ~pair (~-sym p) (~-sym q)
~-sym (~inl p)    = ~inl (~-sym p)
~-sym (~inr p)    = ~inr (~-sym p)
~-sym ~base       = ~base
~-sym (~mu p)     = ~mu (~-sym p)
~-sym (~ct p)     = ~ct (~-sym p)
~-sym (~fn p)     = ~fn (~-sym p)
~-sym (~nu p)     = ~nu (~-sym p)

-- ★ what each variable stands for: values, the same up to their cells' names (plan 0.159 arm 3: a function's symbol
-- stands for a closure and its copies, whose calls it can then run; a word's, for its erasure, `erAsg`)
record Asg : Set₁ where
  constructor asg
  field
    at : ℕ → (A : LTy) → MV A → Set
    cl : ∀ {k A} {v v′ : MV A} → v′ ~ v → at k A v → at k A v′

-- …on erased values
Asg₀ : Set₁
Asg₀ = ℕ → (A : LTy) → ⟦ A ⟧ → Set

erAsg : Asg₀ → Asg
erAsg σ₀ = asg (λ k A v → σ₀ k A (er v)) (λ {k} {A} p q → subst (σ₀ k A) (sym (er-~ p)) q)

-- the symbols hold no function
NoFn : Asg → Set
NoFn σ = ∀ k {g A B f} → Asg.at σ k (Fn many g A B) f → ⊥

-- (plan 0.159 arm 3) a computation that returns `y` at once, showing nothing: what a called symbol's call gives
RetN : ∀ g {X : Set} → Mg g X → X → Set
RetN g m y = RB (block (up g m)) [] (returns y)

data Mt (σ : Asg) : SV → (A : LTy) → MV A → Set where
  m-unit : Mt σ sv-unit One mone
  m-pair : ∀ {a b A B x y} → Mt σ a A x → Mt σ b B y → Mt σ (sv-pair a b) (A ⊗t B) (mpair x y)
  m-inl  : ∀ {a A B x} → Mt σ a A x → Mt σ (sv-inl a) (A ⊕t B) (minl x)
  m-inr  : ∀ {b A B y} → Mt σ b B y → Mt σ (sv-inr b) (A ⊕t B) (minr y)
  m-var  : ∀ {k A v} → Asg.at σ k A v → Mt σ (sv-var k) A v
  m-hidden : ∀ {A v} → Mt σ sv-hidden A v
  m-lit  : ∀ {b} {z : Lit b} → Mt σ (sv-lit z) (Bt b) (mbase (lit z))
  -- the op's codomain as an equation: a split at a known type then leaves this case to `nf`
  m-op   : ∀ {s sx x y B} {w : MV B} (eB : ⌜ scod s ⌝ ≡ B) → Mt σ sx ⌜ sdom s ⌝ x
         → opF s (toF (sdom s) (er x)) ≡ ret y → er w ≡ er (subst MV eB (mvF (scod s) y)) → Mt σ (sv-op s sx) B w
  -- a closure: its value's code is the symbolic value's body, over its table
  m-lam1  : ∀ {Γ g X A B} {ds : Defs Γ} {b : LTm Γ (X ⊗t A) B} {γ : Gd g b} {sx i x} → Mt σ sx X x
          → Mt σ (sv-lam1 ds b sx) (Fn once g A B) (mfn i (c1 ds b γ) x)
  m-lamω  : ∀ {Γ g X A B} {ds : Defs Γ} {b : Tm Γ X A B} {γ : Gd g b} {sx i x} → Mt σ sx X x
          → Mt σ (sv-lamω ds b sx) (Fn many g A B) (mfn i (cω ds b γ) x)
  m-lamωᶜ : ∀ {Γ g X A B} {ds : Defs Γ} {b : LTm Γ (X ⊗t A) B} {γ : Gd g b} {sx i x} → Mt σ sx X x
          → Mt σ (sv-lamωᶜ ds b sx) (Fn many g A B) (mfn i (cωᶜ ds b γ) x)
  m-ct    : ∀ {l X sx x} → Mt σ sx X x → Mt σ (sv-ct sx) (Ct l X) (mct x)
  -- a node built
  m-in    : ∀ {F sx i x} → Mt σ sx (LF∙ F (μt F)) x → Mt σ (sv-in sx) (μt F) (mmu {F} i x)
  -- ★ a conditional: its test's value takes one side, and the value is that side's
  m-condˡ : ∀ {c a b C D A u} {v : MV A} → Mt σ c (C ⊕t D) (minl u) → Mt σ a A v → Mt σ (sv-cond c a b) A v
  m-condʳ : ∀ {c a b C D A u} {v : MV A} → Mt σ c (C ⊕t D) (minr u) → Mt σ b A v → Mt σ (sv-cond c a b) A v
  -- ★ (plan 0.159 arm 3) a symbol that is a function, called: what its meaning returns on what the argument stands for
  m-app   : ∀ {k g A B sa} {a : MV A} {w : MV B} {fv : MV (Fn many g A B)} → Asg.at σ k (Fn many g A B) fv → Mt σ sa A a
          → RetN g (er fv (er a)) (er w) → Mt σ (sv-app k sa) B w

-- ★ a copy stands for what its original stands for
Mt-copy : ∀ {σ s A} {v : MV A} → Mt σ s A v → ∀ n → Mt σ s A (proj₁ (copy v n))
Mt-copy m-unit n             = m-unit
Mt-copy (m-pair ma mb) n     = m-pair (Mt-copy ma n) (Mt-copy mb _)
Mt-copy (m-inl ma) n         = m-inl (Mt-copy ma n)
Mt-copy (m-inr mb) n         = m-inr (Mt-copy mb n)
Mt-copy {σ} {sv-var k} {A} {v} (m-var q) n = m-var (Asg.cl σ (copy-~ v n) q)
Mt-copy m-hidden n           = m-hidden
Mt-copy m-lit n              = m-lit
Mt-copy (m-in mx) n          = m-in (Mt-copy mx n)
Mt-copy (m-condˡ mc ma) n    = m-condˡ mc (Mt-copy ma n)
Mt-copy (m-condʳ mc mb) n    = m-condʳ mc (Mt-copy mb n)
Mt-copy (m-lam1 mx) n        = m-lam1 (Mt-copy mx n)
Mt-copy (m-lamω mx) n        = m-lamω (Mt-copy mx n)
Mt-copy (m-lamωᶜ mx) n       = m-lamωᶜ (Mt-copy mx n)
Mt-copy (m-ct mx) n          = m-ct (Mt-copy mx n)
Mt-copy {v = w} (m-op eB mx ey q) n = m-op eB mx ey (trans (copy-er w n) q)
Mt-copy {v = w} (m-app {g = g} {a = a} {fv = fv} f ma r) n = m-app f ma (subst (RetN g (er fv (er a))) (sym (copy-er w n)) r)

------------------------------------------------------------------------
-- 2. Inverting the symbolic run's combinators
------------------------------------------------------------------------

bind-inv : ∀ {X Y : Set} (m : Maybe X) {k : X → Maybe Y} {y} → (m >>= k) ≡ just y → Σ X λ x → m ≡ just x × k x ≡ just y
bind-inv (just x) q = x , refl , q
bind-inv nothing ()

-- a sequence that gave a result: each part's, and the steps left between them
bindF-inv : ∀ {X Y : Set} (m : Fuelled X) {k : X → Fuelled Y} {j j′ y} → bindF m k j ≡ just (j′ , y)
          → Σ X λ x → Σ ℕ λ j₁ → m j ≡ just (j₁ , x) × k x j₁ ≡ just (j′ , y)
bindF-inv m {j = j} q = let ((j₁ , x) , qm , qk) = bind-inv (m j) q in x , j₁ , qm , qk

Mt-≡ : ∀ {σ a b A} {v : MV A} → a ≡ b → Mt σ a A v → Mt σ b A v
Mt-≡ refl m = m

give-inv : ∀ {X : Set} {x y : X} {j j′} → give x j ≡ just (j′ , y) → j ≡ j′ × x ≡ y
give-inv refl = refl , refl

-- …and its result mapped
mapF-inv : ∀ {X Y : Set} (m : Fuelled X) {h : X → Y} {j j′ y} → bindF m (λ x → give (h x)) j ≡ just (j′ , y)
         → Σ X λ x → m j ≡ just (j′ , x) × h x ≡ y
mapF-inv m {j = j} q =
  let (x , j₁ , qm , qk) = bindF-inv m q
      (ej , ex) = give-inv qk
  in x , subst (λ i → m j ≡ just (i , x)) ej qm , ex

if-inv : ∀ {X : Set} (b : Bool) {x y : X} {j j′} → (if b then give x else unread) j ≡ just (j′ , y) → b ≡ true × x ≡ y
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

-- two runs in sequence, their results joined
both-inv : ∀ {X Y Z : Set} (m : Fuelled X) (m′ : Fuelled Y) {h : X → Y → Z} {j j′ z}
         → bindF m (λ x → bindF m′ λ y → give (h x y)) j ≡ just (j′ , z)
         → Σ X λ x → Σ Y λ y → Σ ℕ λ j₁ → m j ≡ just (j₁ , x) × m′ j₁ ≡ just (j′ , y) × h x y ≡ z
both-inv m m′ q =
  let (x , j₁ , qm , qk) = bindF-inv m q
      (y , qm′ , e) = mapF-inv m′ qk
  in x , y , j₁ , qm , qm′ , e

maybeF-inv : ∀ {X : Set} (m : Maybe X) {j j′ y} → maybeF m j ≡ just (j′ , y) → m ≡ just y
maybeF-inv (just x) refl = refl
maybeF-inv nothing  ()

-- ★ a distribution over a sum's value: the side the value is, the context beside it
distW : ∀ {X A B} → MV X → MV (A ⊕t B) → MV ((X ⊗t A) ⊕t (X ⊗t B))
distW x (minl u) = minl (mpair x u)
distW x (minr u) = minr (mpair x u)

distM-inv : ∀ {c y} ma mb → distM c ma mb ≡ just y → Σ SV λ a → Σ SV λ b → ma ≡ just a × mb ≡ just b × sv-cond c a b ≡ y
distM-inv (just a) (just b) refl = a , b , refl , refl , refl
distM-inv (just a) nothing  ()
distM-inv nothing  mb       ()

distV-mt : ∀ {σ sx X A B} {x : MV X} {w : MV (A ⊕t B)} sv {y} → distV sx sv ≡ just y → Mt σ sx X x → Mt σ sv (A ⊕t B) w
         → Mt σ y ((X ⊗t A) ⊕t (X ⊗t B)) (distW x w)
distV-mt _ refl mx (m-inl ma) = m-inl (m-pair mx ma)
distV-mt _ refl mx (m-inr mb) = m-inr (m-pair mx mb)
distV-mt {sx = sx} (sv-cond c a b) q mx (m-condˡ mc ma) =
  let (a′ , b′ , qa , qb , ey) = distM-inv (distV sx a) (distV sx b) q in Mt-≡ ey (m-condˡ mc (distV-mt a qa mx ma))
distV-mt {sx = sx} (sv-cond c a b) q mx (m-condʳ mc mb) =
  let (a′ , b′ , qa , qb , ey) = distM-inv (distV sx a) (distV sx b) q in Mt-≡ ey (m-condʳ mc (distV-mt b qb mx mb))
distV-mt _ () mx (m-var _)
distV-mt _ () mx m-hidden
distV-mt _ () mx (m-app _ _ _)
distV-mt _ () mx (m-op _ _ _ _)

distO : ∀ {σ Γ} {ds : Defs Γ} {E X A B sx sv sy} {e : MV E} {x : MV X} {w : MV (A ⊕t B)} {j j′} n
      → maybeF (distV sx sv) j ≡ just (j′ , sy) → Mt σ sx X x → Mt σ sv (A ⊕t B) w → Out σ ds ldist e (mpair x w) n sy
distO {sx = sx} {sv} {w = minl u} n q mx mv = out (r-move mv-dist₁) (distV-mt sv (maybeF-inv (distV sx sv) q) mx mv) refl tt refl
distO {sx = sx} {sv} {w = minr u} n q mx mv = out (r-move mv-dist₂) (distV-mt sv (maybeF-inv (distV sx sv) q) mx mv) refl tt refl

-- ★ (plan 0.159 arm 3) what a called symbol's call runs to: owned (`levω`) or lent (`bev`), on any argument its symbol
-- stands for (where the symbols hold no function, nothing: `no-apps`)
record Apps (σ : Asg) : Set₁ where
  field
    app-evω : ∀ {k g A B} {fv : MV (Fn many g A B)} → Asg.at σ k (Fn many g A B) fv → ∀ {sa} {a : MV A} → Mt σ sa A a
            → ∀ {Γ} {ds : Defs Γ} {E} (e : MV E) n → Out σ ds (levω {g = g} {E = E}) e (mpair fv a) n (sv-app k sa)
    app-bev : ∀ {k g A B} {fv : MV (Fn many g A B)} → Asg.at σ k (Fn many g A B) fv → ∀ {sa} {a : MV A} → Mt σ sa A a
            → ∀ {Γ} {ds : Defs Γ} n → Out σ ds (bev {g = g}) fv a n (sv-app k sa)

no-apps : ∀ {σ} → NoFn σ → Apps σ
no-apps nofn = record { app-evω = λ f ma e n → ⊥-elim (nofn _ f) ; app-bev = λ f ma n → ⊥-elim (nofn _ f) }

module Sound {σ : Asg} (apps : Apps σ) where
  mutual
    -- ★ a term the normaliser follows runs, as it says
    sound : ∀ d {Γ} {ds : Defs Γ} {E A B} (f : Tm Γ E A B) {se sx sy} {e : MV E} {v : MV A} {j j′} n
          → nf d ds f se sx j ≡ just (j′ , sy) → Mt σ se E e → Mt σ sx A v → Out σ ds f e v n sy
    sound zero    f n () me mx
    sound (suc d) f {j = zero} n () me mx
    sound (suc d) f {j = suc j} n q me mx = sound-stepC d f n q me mx

    -- on a conditional, the side its test's value takes; on anything else, the step
    sound-stepC : ∀ d {Γ} {ds : Defs Γ} {E A B} (f : Tm Γ E A B) {se sx sy} {e : MV E} {v : MV A} {j j′} n
                → stepC d ds f se sx j ≡ just (j′ , sy) → Mt σ se E e → Mt σ sx A v → Out σ ds f e v n sy
    sound-stepC d {ds = ds} f {se} n q me (m-condˡ {a = a} {b} mc ma) =
      let (ya , yb , j₁ , qa , qb , ey) = both-inv (nf d ds f se a) (nf d ds f se b) q
          o = sound d f n qa me ma in out (Out.run o) (Mt-≡ ey (m-condˡ mc (Out.mt o))) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-stepC d {ds = ds} f {se} n q me (m-condʳ {a = a} {b} mc mb) =
      let (ya , yb , j₁ , qa , qb , ey) = both-inv (nf d ds f se a) (nf d ds f se b) q
          o = sound d f n qb me mb in out (Out.run o) (Mt-≡ ey (m-condʳ mc (Out.mt o))) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-stepC d f n q me mx@m-unit = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-pair _ _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-inl _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-inr _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-var _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@m-hidden = sound-step d f n q me mx
    sound-stepC d f n q me mx@m-lit = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-op _ _ _ _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-lam1 _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-lamω _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-lamωᶜ _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-ct _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-in _) = sound-step d f n q me mx
    sound-stepC d f n q me mx@(m-app _ _ _) = sound-step d f n q me mx

    -- by the term's generator
    sound-step : ∀ d {Γ} {ds : Defs Γ} {E A B} (f : Tm Γ E A B) {se sx sy} {e : MV E} {v : MV A} {j j′} n
               → step d ds f se sx j ≡ just (j′ , sy) → Mt σ se E e → Mt σ sx A v → Out σ ds f e v n sy
    sound-step d lid n refl me mx = out (r-move mv-id) mx refl tt refl
    sound-step d {ds = ds} (f ∘l g) {se} {sx} n q me mx = seqO d f g n me mx (bindF-inv (nf d ds g se sx) q)
    sound-step d (f ⊗l g) n q me (m-pair ma mb) = parO d f g n me ma mb q
    sound-step d (f ⊗l g) n () me (m-var _)
    sound-step d (f ⊗l g) n () me (m-op _ _ _ _)
    sound-step d (f ⊗l g) n () me m-hidden
    sound-step d (f ⊗l g) n () me (m-app _ _ _)
    sound-step d (f ⊗l g) n () me (m-condˡ _ _)
    sound-step d (f ⊗l g) n () me (m-condʳ _ _)
    sound-step d ρl n refl me (m-pair {y = mone} ma mb) = out (r-move mv-ρ) ma refl tt refl
    sound-step d ρl n () me (m-var _)
    sound-step d ρl n () me (m-op _ _ _ _)
    sound-step d ρl n () me m-hidden
    sound-step d ρl n () me (m-app _ _ _)
    sound-step d ρl n () me (m-condˡ _ _)
    sound-step d ρl n () me (m-condʳ _ _)
    sound-step d ρl⁻ n refl me mx = out (r-move mv-ρ⁻) (m-pair mx m-unit) refl tt refl
    sound-step d lul n refl me (m-pair {x = mone} ma mb) = out (r-move mv-λ) mb refl tt refl
    sound-step d lul n () me (m-var _)
    sound-step d lul n () me (m-op _ _ _ _)
    sound-step d lul n () me m-hidden
    sound-step d lul n () me (m-app _ _ _)
    sound-step d lul n () me (m-condˡ _ _)
    sound-step d lul n () me (m-condʳ _ _)
    sound-step d lul⁻ n refl me mx = out (r-move mv-λ⁻) (m-pair m-unit mx) refl tt refl
    sound-step d lassoc n refl me (m-pair (m-pair ma mb) mc) = out (r-move mv-α) (m-pair ma (m-pair mb mc)) refl tt refl
    sound-step d lassoc n () me (m-pair (m-var _) mc)
    sound-step d lassoc n () me (m-pair (m-op _ _ _ _) mc)
    sound-step d lassoc n () me (m-pair m-hidden mc)
    sound-step d lassoc n () me (m-pair (m-app _ _ _) mc)
    sound-step d lassoc n () me (m-pair (m-condˡ _ _) mc)
    sound-step d lassoc n () me (m-pair (m-condʳ _ _) mc)
    sound-step d lassoc n () me (m-var _)
    sound-step d lassoc n () me (m-op _ _ _ _)
    sound-step d lassoc n () me m-hidden
    sound-step d lassoc n () me (m-app _ _ _)
    sound-step d lassoc n () me (m-condˡ _ _)
    sound-step d lassoc n () me (m-condʳ _ _)
    sound-step d lassoc⁻ n refl me (m-pair ma (m-pair mb mc)) = out (r-move mv-α⁻) (m-pair (m-pair ma mb) mc) refl tt refl
    sound-step d lassoc⁻ n () me (m-pair ma (m-var _))
    sound-step d lassoc⁻ n () me (m-pair ma (m-op _ _ _ _))
    sound-step d lassoc⁻ n () me (m-pair ma m-hidden)
    sound-step d lassoc⁻ n () me (m-pair ma (m-app _ _ _))
    sound-step d lassoc⁻ n () me (m-pair ma (m-condˡ _ _))
    sound-step d lassoc⁻ n () me (m-pair ma (m-condʳ _ _))
    sound-step d lassoc⁻ n () me (m-var _)
    sound-step d lassoc⁻ n () me (m-op _ _ _ _)
    sound-step d lassoc⁻ n () me m-hidden
    sound-step d lassoc⁻ n () me (m-app _ _ _)
    sound-step d lassoc⁻ n () me (m-condˡ _ _)
    sound-step d lassoc⁻ n () me (m-condʳ _ _)
    sound-step d lswap n refl me (m-pair ma mb) = out (r-move mv-swap) (m-pair mb ma) refl tt refl
    sound-step d lswap n () me (m-var _)
    sound-step d lswap n () me (m-op _ _ _ _)
    sound-step d lswap n () me m-hidden
    sound-step d lswap n () me (m-app _ _ _)
    sound-step d lswap n () me (m-condˡ _ _)
    sound-step d lswap n () me (m-condʳ _ _)
    sound-step d dup {v = v} n refl me mx = out (r-leaf lf-dup) (m-pair mx (Mt-copy mx n)) (ios-copy v n) tt refl
    sound-step d drop {v = v} n refl me mx = out (r-leaf lf-drop) m-unit (ios-freeAll v) tt refl
    sound-step d linl n refl me mx = out (r-move mv-inl) (m-inl mx) refl tt refl
    sound-step d linr n refl me mx = out (r-move mv-inr) (m-inr mx) refl tt refl
    sound-step d (lcase f g) n q me (m-inl ma) = let o = sound d f n q me ma in
      out (r-view vw-case₁ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d (lcase f g) n q me (m-inr mb) = let o = sound d g n q me mb in
      out (r-view vw-case₂ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d (lcase f g) n () me (m-var _)
    sound-step d (lcase f g) n q me mop@(m-op _ _ _ _) = testO d f g n q me mop
    sound-step d (lcase f g) n () me m-hidden
    sound-step d (lcase f g) n () me (m-app _ _ _)
    sound-step d (lcase f g) n () me (m-condˡ _ _)
    sound-step d (lcase f g) n () me (m-condʳ _ _)
    sound-step d ldist n refl me (m-pair mx (m-inl ma)) = out (r-move mv-dist₁) (m-inl (m-pair mx ma)) refl tt refl
    sound-step d ldist n refl me (m-pair mx (m-inr mb)) = out (r-move mv-dist₂) (m-inr (m-pair mx mb)) refl tt refl
    sound-step d ldist n () me (m-pair mx (m-var _))
    sound-step d ldist {v = mpair x (minl u)} n refl me (m-pair mx mop@(m-op _ _ _ _)) =
      out (r-move mv-dist₁) (m-condˡ mop (m-inl (m-pair mx m-hidden))) refl tt refl
    sound-step d ldist {v = mpair x (minr u)} n refl me (m-pair mx mop@(m-op _ _ _ _)) =
      out (r-move mv-dist₂) (m-condʳ mop (m-inr (m-pair mx m-hidden))) refl tt refl
    sound-step d ldist n () me (m-pair mx m-hidden)
    sound-step d ldist n () me (m-pair mx (m-app _ _ _))
    sound-step d ldist n q me (m-pair mx mc@(m-condˡ _ _)) = distO n q mx mc
    sound-step d ldist n q me (m-pair mx mc@(m-condʳ _ _)) = distO n q mx mc
    sound-step d ldist n () me (m-var _)
    sound-step d ldist n () me (m-op _ _ _ _)
    sound-step d ldist n () me m-hidden
    sound-step d ldist n () me (m-app _ _ _)
    sound-step d ldist n () me (m-condˡ _ _)
    sound-step d ldist n () me (m-condʳ _ _)
    sound-step d (lend b) n q me (m-pair mx ma) = lendO d b n me mx ma q
    sound-step d (lend b) n () me (m-var _)
    sound-step d (lend b) n () me (m-op _ _ _ _)
    sound-step d (lend b) n () me m-hidden
    sound-step d (lend b) n () me (m-app _ _ _)
    sound-step d (lend b) n () me (m-condˡ _ _)
    sound-step d (lend b) n () me (m-condʳ _ _)
    sound-step d (blift f) n q me mx = let o = sound d f n q m-unit mx in
      out (r-view vw-lift (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d (bfst f) n q (m-pair me₁ me₂) mx = let o = sound d f n q me₁ mx in
      out (r-view vw-fst (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d (bfst f) n () (m-var _) mx
    sound-step d (bfst f) n () (m-op _ _ _ _) mx
    sound-step d (bfst f) n () m-hidden mx
    sound-step d (bfst f) n () (m-app _ _ _) mx
    sound-step d (bfst f) n () (m-condˡ _ _) mx
    sound-step d (bfst f) n () (m-condʳ _ _) mx
    sound-step d (bsnd f) n q (m-pair me₁ me₂) mx = let o = sound d f n q me₂ mx in
      out (r-view vw-snd (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d (bsnd f) n () (m-var _) mx
    sound-step d (bsnd f) n () (m-op _ _ _ _) mx
    sound-step d (bsnd f) n () m-hidden mx
    sound-step d (bsnd f) n () (m-app _ _ _) mx
    sound-step d (bsnd f) n () (m-condˡ _ _) mx
    sound-step d (bsnd f) n () (m-condʳ _ _) mx
    sound-step d (bcaseE f g) n q (m-inl me₁) mx = let o = sound d f n q me₁ mx in
      out (r-view vw-caseE₁ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d (bcaseE f g) n q (m-inr me₂) mx = let o = sound d g n q me₂ mx in
      out (r-view vw-caseE₂ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d (bcaseE f g) n () (m-var _) mx
    sound-step d (bcaseE f g) n () (m-op _ _ _ _) mx
    sound-step d (bcaseE f g) n () m-hidden mx
    sound-step d (bcaseE f g) n () (m-app _ _ _) mx
    sound-step d (bcaseE f g) n () (m-condˡ _ _) mx
    sound-step d (bcaseE f g) n () (m-condʳ _ _) mx
    sound-step d bcopy {e = e} {v = mone} n refl me mx = out (r-leaf lf-copy) (Mt-copy me n) (ios-copy e n) tt refl
    sound-step d (lconst z) {v = mone} n refl me mx = out (r-move mv-const) m-lit refl tt refl
    sound-step d (lop s) {sx = sx} n q me mx = opO s n mx (if-inv (pureSig s) q)
    -- closures built
    sound-step d (llam b γ) n refl me mx = out (r-leaf lf-lam) (m-lam1 mx) refl tt refl
    sound-step d (llamω b γ) n refl me mx = out (r-leaf lf-lamω) (m-lamω mx) refl tt refl
    sound-step d (llamωᶜ b γ) n refl me mx = out (r-leaf lf-lamωᶜ) (m-lamωᶜ mx) refl tt refl
    sound-step d (lclo Idf p) n refl me mx = out (r-move mv-clo) (m-ct mx) refl tt refl
    sound-step d (lclo Kone p) n () me mx
    sound-step d (lclo Kzero p) n () me mx
    sound-step d (lclo (Kb b) p) n () me mx
    sound-step d (lclo (Kμ G) p) n () me mx
    sound-step d (lclo (G ⊕f H) p) n () me mx
    sound-step d (lclo (G ⊗f H) p) n () me mx
    -- closures applied: the run's own calls
    sound-step d lev n q me (m-pair (m-lam1 {b = b} mc) ma) = let o = sound d b n q m-unit (m-pair mc ma) in
      out (r-call cl-ev (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d lev n () me (m-pair (m-var _) ma)
    sound-step d lev n () me (m-pair (m-op _ _ _ _) ma)
    sound-step d lev n () me (m-pair m-hidden ma)
    sound-step d lev n () me (m-pair (m-app _ _ _) ma)
    sound-step d lev n () me (m-pair (m-condˡ _ _) ma)
    sound-step d lev n () me (m-pair (m-condʳ _ _) ma)
    sound-step d lev n () me (m-var _)
    sound-step d lev n () me (m-op _ _ _ _)
    sound-step d lev n () me m-hidden
    sound-step d lev n () me (m-app _ _ _)
    sound-step d lev n () me (m-condˡ _ _)
    sound-step d lev n () me (m-condʳ _ _)
    sound-step d levω n q me (m-pair (m-lamω {b = b} mc) ma) = let o = sound d (ownω b) n q m-unit (m-pair mc ma) in
      out (r-call cl-evω (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d levω n q me (m-pair (m-lamωᶜ {b = b} mc) ma) = let o = sound d b n q m-unit (m-pair mc ma) in
      out (r-call cl-evωᶜ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d levω {e = e} n refl me (m-pair (m-var f) ma) = Apps.app-evω apps f ma e n
    sound-step d levω n () me (m-pair (m-op _ _ _ _) ma)
    sound-step d levω n () me (m-pair m-hidden ma)
    sound-step d levω n () me (m-pair (m-app _ _ _) ma)
    sound-step d levω n () me (m-pair (m-condˡ _ _) ma)
    sound-step d levω n () me (m-pair (m-condʳ _ _) ma)
    sound-step d levω n () me (m-var _)
    sound-step d levω n () me (m-op _ _ _ _)
    sound-step d levω n () me m-hidden
    sound-step d levω n () me (m-app _ _ _)
    sound-step d levω n () me (m-condˡ _ _)
    sound-step d levω n () me (m-condʳ _ _)
    sound-step d bev n q (m-lamω {b = b} mc) mx = let o = sound d b n q mc mx in
      out (r-call cl-bev (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d bev n q (m-lamωᶜ {b = b} mc) mx = let o = sound d (cin b) n q mc mx in
      out (r-call cl-bevᶜ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)
    sound-step d bev n refl (m-var f) mx = Apps.app-bev apps f mx n
    sound-step d bev n () (m-op _ _ _ _) mx
    sound-step d bev n () m-hidden mx
    sound-step d bev n () (m-app _ _ _) mx
    sound-step d bev n () (m-condˡ _ _) mx
    sound-step d bev n () (m-condʳ _ _) mx
    sound-step d {ds = ds} (lapp p) n q me (m-pair (m-ct mc) ma) = label1O d p (findBody ds p) n q mc ma
    sound-step d (lapp p) n () me (m-pair (m-var _) ma)
    sound-step d (lapp p) n () me (m-pair (m-op _ _ _ _) ma)
    sound-step d (lapp p) n () me (m-pair m-hidden ma)
    sound-step d (lapp p) n () me (m-pair (m-app _ _ _) ma)
    sound-step d (lapp p) n () me (m-pair (m-condˡ _ _) ma)
    sound-step d (lapp p) n () me (m-pair (m-condʳ _ _) ma)
    sound-step d (lapp p) n () me (m-var _)
    sound-step d (lapp p) n () me (m-op _ _ _ _)
    sound-step d (lapp p) n () me m-hidden
    sound-step d (lapp p) n () me (m-app _ _ _)
    sound-step d (lapp p) n () me (m-condˡ _ _)
    sound-step d (lapp p) n () me (m-condʳ _ _)
    sound-step d {ds = ds} (bapp p) n q (m-ct mc) mx = labelωO d p (findBody ds p) n q mc mx
    sound-step d (bapp p) n () (m-var _) mx
    sound-step d (bapp p) n () (m-op _ _ _ _) mx
    sound-step d (bapp p) n () m-hidden mx
    sound-step d (bapp p) n () (m-app _ _ _) mx
    sound-step d (bapp p) n () (m-condˡ _ _) mx
    sound-step d (bapp p) n () (m-condʳ _ _) mx
    -- not followed
    sound-step d lzero n () me mx
    sound-step d lIn n refl me mx = out (r-leaf lf-In) (m-in mx) refl tt refl
    sound-step d lOutμ n () me mx
    sound-step d (lcata F w alg) n () me mx
    sound-step d (bout f) n () me mx
    sound-step d lunf n () me mx
    sound-step d lout n () me mx
    sound-step d (liter f β) n () me mx

    -- a case on a test: the arm its value takes, on a payload nothing is known of
    testO : ∀ d {Γ} {ds : Defs Γ} {E A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) {se s sx sy} {e : MV E} {v : MV (A ⊕t B)} {j j′} n
          → step d ds (lcase f g) se (sv-op s sx) j ≡ just (j′ , sy) → Mt σ se E e → Mt σ (sv-op s sx) (A ⊕t B) v → Out σ ds (lcase f g) e v n sy
    testO d {ds = ds} f g {se} {v = minl u} n q me mop =
      let (ya , yb , j₁ , qa , qb , ey) = both-inv (nf d ds f se sv-hidden) (nf d ds g se sv-hidden) q
          o = sound d f n qa me m-hidden in out (r-view vw-case₁ (Out.run o)) (Mt-≡ ey (m-condˡ mop (Out.mt o))) (Out.nio o) (Out.pl o) (Out.r0 o)
    testO d {ds = ds} f g {se} {v = minr u} n q me mop =
      let (ya , yb , j₁ , qa , qb , ey) = both-inv (nf d ds f se sv-hidden) (nf d ds g se sv-hidden) q
          o = sound d g n qb me m-hidden in out (r-view vw-case₂ (Out.run o)) (Mt-≡ ey (m-condʳ mop (Out.mt o))) (Out.nio o) (Out.pl o) (Out.r0 o)

    label1O : ∀ d {Γ} {ds : Defs Γ} {E l g X A B} (p : Γ ∋[ l ] sg once g X A B) (fb : Found ds p) {sx sa sy} {e : MV E} {x : MV X} {a : MV A} {j j′} n
            → label1 d fb sx sa j ≡ just (j′ , sy) → Mt σ sx X x → Mt σ sa A a → Out σ ds (lapp p) e (mpair (mct x) a) n sy
    label1O d p (found (b1 b γ) lk) n q mx ma = let o = sound d b n q m-unit (m-pair mx ma) in
      out (r-call (cl-app lk) (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)

    labelωO : ∀ d {Γ} {ds : Defs Γ} {l g X A B} (p : Γ ∋[ l ] sg many g X A B) (fb : Found ds p) {sx sa sy} {x : MV X} {a : MV A} {j j′} n
            → labelω d fb sx sa j ≡ just (j′ , sy) → Mt σ sx X x → Mt σ sa A a → Out σ ds (bapp p) (mct x) a n sy
    labelωO d p (found (bω b γ) lk) n q mx ma = let o = sound d b n q mx ma in
      out (r-call (cl-bapp lk) (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o)

    seqO : ∀ d {Γ} {ds : Defs Γ} {E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) {se sx sy} {e : MV E} {v : MV A} {j j′} n
         → Mt σ se E e → Mt σ sx A v
         → Σ SV (λ z → Σ ℕ λ j₁ → nf d ds g se sx j ≡ just (j₁ , z) × nf d ds f se z j₁ ≡ just (j′ , sy))
         → Out σ ds (f ∘l g) e v n sy
    seqO d f g n me mx (z , _ , qg , qf) =
      let og = sound d g n qg me mx
          of = sound d f (Out.n′ og) qf me (Out.mt og)
      in out (r-∘ (Out.run og) (go-on (Out.run of))) (Out.mt of) (nio-++ (Out.t og) (Out.t of) (Out.nio og) (Out.nio of))
             (Out.pl og , Out.pl of) (cong₂ _+_ (Out.r0 og) (Out.r0 of))

    parO : ∀ d {Γ} {ds : Defs Γ} {E A B C D} (f : Tm Γ E A B) (g : Tm Γ E C D) {se sa sc sy} {e : MV E} {a : MV A} {c : MV C} {j j′} n
         → Mt σ se E e → Mt σ sa A a → Mt σ sc C c
         → (bindF (nf d ds f se sa) λ ya → bindF (nf d ds g se sc) λ yc → give (sv-pair ya yc)) j ≡ just (j′ , sy)
         → Out σ ds (f ⊗l g) e (mpair a c) n sy
    parO d {ds = ds} f g {se} {sa} {sc} n me ma mc q =
      let (ya , _ , qa , q′) = bindF-inv (nf d ds f se sa) q
          (yc , qc , ey) = mapF-inv (nf d ds g se sc) q′
          oa = sound d f n qa me ma
          oc = sound d g (Out.n′ oa) qc me mc
      in out (r-⊗ (Out.run oa) (go-on (fm-gives (Out.run oc)))) (Mt-≡ ey (m-pair (Out.mt oa) (Out.mt oc)))
             (nio-++ (Out.t oa) (Out.t oc) (Out.nio oa) (Out.nio oc)) (Out.pl oa , Out.pl oc)
             (cong₂ _+_ (Out.r0 oa) (Out.r0 oc))

    lendO : ∀ d {Γ} {ds : Defs Γ} {E X A B} (b : Tm Γ (E ⊗t X) A B) {se sx sa sy} {e : MV E} {x : MV X} {a : MV A} {j j′} n
          → Mt σ se E e → Mt σ sx X x → Mt σ sa A a
          → bindF (nf d ds b (sv-pair se sx) sa) (λ yb → give (sv-pair sx yb)) j ≡ just (j′ , sy)
          → Out σ ds (lend b) e (mpair x a) n sy
    lendO d {ds = ds} b {se} {sx} {sa} n me mx ma q =
      let (yb , qb , ey) = mapF-inv (nf d ds b (sv-pair se sx) sa) q
          o = sound d b n qb (m-pair me mx) ma
      in out (r-lend (fm-gives (Out.run o))) (Mt-≡ ey (m-pair mx (Out.mt o))) (Out.nio o) (Out.pl o) (Out.r0 o)

    opO : ∀ {Γ} {ds : Defs Γ} s {E} {e : MV E} {sx sy} {x : MV ⌜ sdom s ⌝} n
        → Mt σ sx ⌜ sdom s ⌝ x → pureSig s ≡ true × sv-op s sx ≡ sy → Out σ ds (lop s) e x n sy
    opO s {x = x} n mx (pu , refl) =
      let (y , ey) = op-ret s (toF (sdom s) (er x)) pu
      in out (r-op (subst (λ tr → OpPath tr [] (inj₁ y)) (sym ey) p-ret)) (m-op refl mx ey refl) refl tt refl

-- ★★ the normaliser is sound, at its cap
-- (plan 0.159 arm 3) …its symbols' calls each run as `Apps` says
normal-soundA : ∀ {σ Γ} {ds : Defs Γ} → Apps σ → ∀ {E A B} (f : Tm Γ E A B) {se sx sy} {e : MV E} {v : MV A} n
              → normal ds f se sx ≡ just sy → Mt σ se E e → Mt σ sx A v → Out σ ds f e v n sy
normal-soundA {σ} {ds = ds} apps f {se} {sx} {sy} {e} {v} n q me mx = go (nf cap ds f se sx cap) refl q
  where
    go : ∀ m → nf cap ds f se sx cap ≡ m → map proj₂ m ≡ just sy → Out σ ds f e v n sy
    go (just (j′ , y)) qm refl = Sound.sound apps cap f n qm me mx
    go nothing qm ()

-- …its symbols holding no function
normal-sound : ∀ {σ Γ} {ds : Defs Γ} → NoFn σ → ∀ {E A B} (f : Tm Γ E A B) {se sx sy} {e : MV E} {v : MV A} n
             → normal ds f se sx ≡ just sy → Mt σ se E e → Mt σ sx A v → Out σ ds f e v n sy
normal-sound nofn = normal-soundA (no-apps nofn)
