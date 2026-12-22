-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Events.Semantics (was `Events`, T4b) — plan 0.146 A3: what the linear core does to MEMORY.
--
-- `Core.Meaning.Lᶜ` is a denotation with a cost count: values are Agda values,
-- and nothing is ever freed because nothing is ever allocated. Here a value is
-- laid out the way D402's two heaps lay it out, and a run emits the cell
-- events it causes:
--
--   * FLAT (no cell; a frame slot or registers): `One`, `⊗t`, `⊕t`, base
--     words, and (D424) a closure, which is its environment — (D425) a ν
--     among them, which is its seed.
--   * CELLS (the cell heap, one id each): a μ node; ★ (D428 part 3) a closure
--     of an arrow type: its code word and its environment.
--
-- `dup` copies every cell of its value (fresh ids); `drop` frees every cell of
-- its value; `lIn` allocates one cell; `lOutμ` frees one. Nothing else touches
-- the heap: moving data is not copying it. ★ A13 (D426): the lowering's own
-- TEMPORARIES (`r-tmp`) are events beside the cells, counted by size, not
-- cells of the run; `Temps` proves them freed and erasable.
--
-- The run is a RELATION (`Run ds`, over the program's label table): applying
-- a closure runs its label's body, which is not structurally smaller. The
-- relation is checked
-- against `Lᶜ` (`sound`: a run computes the denotation), and the memory
-- theorem (`exchange`) is about every run that exists.
--
-- Plan 0.146 A10/A11: ONE run relation, over the one term language. A run reads
-- a lent value `e` (nothing lent is `mone`), its trace holds the cell events
-- and the SigOp calls in order, and it ends in an `Outcome`: it gives a value,
-- or it stopped (a `Halts` SigOp, or the memory ran out). Each theorem is
-- proved once. The world chooses every answer (`r-op`: any `y`), so a run is
-- any run the world allows.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; cong₂)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Data.Product.Base using (_×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (true)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s)
open import Relation.Nullary.Decidable.Core using (Dec)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; ≤-trans; n≤1+n; m∸n≤m; m∸n+n≡m; ≤-antisym; m≤m+n; m≤n+m; <⇒≢)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; foldl)
open import Data.List.Properties using (foldl-++; ++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Once.LinCore.Events.FreeMonoid
  using (_≼_; []≼; ∷≼; Weave; w-[]; w-run; w-tmp; Along)
open import Once.LinCore.Events.FreeMonoid using (cmap-++; cmap-≼; cmap-weave; cmap-nil; foldl-weave; Along-++; Along-≼; Along-weave)
open import Relation.Nullary using (yes; no; ¬_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (subst; _≢_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.Spec.Word using (Carrier)
import Once.IR.Semantics.Value Carrier Carrier as Val
open import Once.LinCore.Core.FlatTypes using (Base; funit; fvoid; fw; _f*_; _f+_)

module Once.LinCore.Events.Semantics
  (fmt : TargetNum) (ans : FFIAnswers)
  -- ★ A12: how many words a base value takes (`Spec.ABI`: one on every target)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (funit; fvoid; fw; _f*_; _f+_; Base; Lit)
open import Once.IR.Semantics.Trace using (T; ret; call; halt; CallOp; HaltOp)
open import Once.IR.Semantics.Iterative using (T∞; return∞; bindBlock; iterBlock; iter∞)
open import Once.LinCore.CoreOpt.Rewrite fmt using (WalkV; wv-L; wv-N; wv-no; walkV)
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; travC; travS; Lg)
open import Once.LinCore.Events.Bisimilarity fmt ans using (≈-trans; Bl; ≈ret; ≈step; ≈call; ≈halt; module _≈_; ownω-≈)
open _≈_ using (block≈)
open import Once.LinCore.Core.GradeMeaning fmt ans using (blk-coh; obs-coh)
open import Once.LinCore.Image.TableFree fmt ans using (obs-den)
open import Once.LinCore.Core.Values fmt bw

-- ★ D424: every statement is over the program's label table `ds`
variable
  Γ  : Cx
  ds : Defs Γ

------------------------------------------------------------------------
-- 1. WHAT A MACHINE VALUE MEANS (D459: the values are `Values`').
------------------------------------------------------------------------

-- what a code means: the Spec's `⟦ A ⟧ → M π ⟦ B ⟧`, at an environment
cmean : ∀ {k g X A B} → Lam k g X A B → ⟦ X ⟧ → ⟦ A ⟧ → Mg g ⟦ B ⟧
cmean (c1 {g = g} ds b γ) x a = Lg ⟦ ds ⟧D g b γ tt (x , a)
cmean (cω {g = g} ds b γ) x a = Lg ⟦ ds ⟧D g b γ x a
cmean (cωᶜ {g = g} ds b₀ γ) x a = Lg ⟦ ds ⟧D g b₀ γ tt (x , a)

-- what a machine value means
er : ∀ {A} → MV A → ⟦ A ⟧
er mone              = tt
er (mpair a b)       = (er a , er b)
er (minl a)          = inj₁ (er a)
er (minr b)          = inj₂ (er b)
er (mbase x)         = x
er (mmu {F} i v)     = inμ (coh F (μt F) (er v))
er (mct x)           = er x
er (mfn i c x)       = cmean c (er x)
er (mnu {F} {S} i p) = anaN F (cohc F S (fst (er p))) (snd (er p))

------------------------------------------------------------------------
-- 3. THE RUN.
--
-- `Run ds f e v n o t`: `f`, reading the lent `e`, takes `v` from counter `n` to
-- the outcome `o`; `gives w n′`: the result `w`, the ids `n … n′-1` being the
-- fresh ones it allocated; `t` is the events, in order.
------------------------------------------------------------------------

-- why a run did not give a value
data Why : Set where
  halted    : Why     -- a `Halts` SigOp ended the program
  exhausted : Why     -- the memory ran out (D374)

data Outcome (B : LTy) : Set where
  gives : MV B → ℕ → Outcome B
  stop  : Why → Outcome B

-- ★ B1.2: a path through an op's contract block: its calls, each with the
-- answer the world gave, then a value (`inj₁`), or the end: a halt, or cut
-- where the world gave no answer (`inj₂`)
data OpPath {X : Set} : T X → Trace → X ⊎ Why → Set where
  p-ret  : ∀ {x} → OpPath (ret x) [] (inj₁ x)
  p-call : ∀ {o a k y t r} → OpPath (k y) t r → OpPath (call o a k) (io o a y ∷ t) r
  p-halt : ∀ {o a} → OpPath (halt o a) (stp o a ∷ []) (inj₂ halted)
  p-cut  : ∀ {b} → OpPath b [] (inj₂ exhausted)

-- ★ A13: what a run claims of its temporaries, by how it ended
TPost : ∀ {B} → Outcome B → Trace → Set
TPost (gives _ _) t = TBal t
TPost (stop _)    t = TLeg t

-- ★ OUTCOMES ARE A MONAD (exceptions: a value, or why it stopped); its bind
-- and map, AS RELATIONS between a first outcome and the whole one, with the
-- events after the first. A stop passes through, with no events.
data Then {B C : LTy} (K : MV B → ℕ → Outcome C → Trace → Set) : Outcome B → Outcome C → Trace → Set where
  go-on   : ∀ {u n o t} → K u n o t → Then K (gives u n) o t
  stopped : ∀ {y} → Then K (stop y) (stop y) []

-- D507: the late free of a fold's node — only once the fold has returned (a
-- run that stopped never reaches it)
lateFree : ∀ {B} → Id → Outcome B → Trace
lateFree i (gives _ _) = free i ∷ []
lateFree i (stop _)    = []

-- ★ D508: WHEN a fold frees its node — first (the plain fold), or after its
-- algebra step (D507, the fold loop: the node rewired on the way down, freed on
-- the way back). One rule, `r-cata w`; its events are `cataTrace w`. A new
-- schedule is a constructor here and its case in `cataTrace` (and in the few
-- lemmas below that read the trace), not a new rule.
data When : Set where
  now late : When

cataTrace : ∀ {B} → When → Id → Outcome B → Trace → Trace → Trace
cataTrace now  i o t₁ t₂ = free i ∷ (t₁ ++ t₂)
cataTrace late i o t₁ t₂ = (t₁ ++ t₂) ++ lateFree i o

data Fmap {B C : LTy} (f : MV B → MV C) (R : Outcome B → Trace → Set) : Outcome C → Trace → Set where
  fm-gives : ∀ {u n t} → R (gives u n) t → Fmap f R (gives (f u) n) t
  fm-stop  : ∀ {y t} → R (stop y) t → Fmap f R (stop y) t

-- ★ D508: THE MOVES — the generators that rearrange a value with no event and
-- no cell: the SMC's structure, the injections, distributivity, a closure's
-- tag (D424: no event; D425: likewise a ν's seeds), a constant (A15: a word).
-- One rule (`r-move`) runs them all, so a fact about runs states a move's case
-- once, from a fact about `Move`; the old rules' names are pattern synonyms.
data Move {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → MV A → MV B → Set where
  mv-id    : ∀ {E A} {v : MV A} → Move (lid {E = E}) v v
  mv-ρ     : ∀ {E A} {a : MV A} → Move (ρl {E = E}) (mpair a mone) a
  mv-ρ⁻    : ∀ {E A} {a : MV A} → Move (ρl⁻ {E = E}) a (mpair a mone)
  mv-λ     : ∀ {E A} {a : MV A} → Move (lul {E = E}) (mpair mone a) a
  mv-λ⁻    : ∀ {E A} {a : MV A} → Move (lul⁻ {E = E}) a (mpair mone a)
  mv-α     : ∀ {E A B C} {a : MV A} {b : MV B} {c : MV C}
           → Move (lassoc {E = E}) (mpair (mpair a b) c) (mpair a (mpair b c))
  mv-α⁻    : ∀ {E A B C} {a : MV A} {b : MV B} {c : MV C}
           → Move (lassoc⁻ {E = E}) (mpair a (mpair b c)) (mpair (mpair a b) c)
  mv-swap  : ∀ {E A B} {a : MV A} {b : MV B} → Move (lswap {E = E}) (mpair a b) (mpair b a)
  mv-inl   : ∀ {E A B} {a : MV A} → Move (linl {A = A} {B = B} {E = E}) a (minl a)
  mv-inr   : ∀ {E A B} {b : MV B} → Move (linr {A = A} {B = B} {E = E}) b (minr b)
  mv-dist₁ : ∀ {E X A B} {x : MV X} {a : MV A} → Move (ldist {B = B} {E = E}) (mpair x (minl a)) (minl (mpair x a))
  mv-dist₂ : ∀ {E X A B} {x : MV X} {b : MV B} → Move (ldist {A = A} {E = E}) (mpair x (minr b)) (minr (mpair x b))
  mv-clo   : ∀ {E F l k g X A B} {p : Γ ∋[ l ] sg k g X A B} {x : MV (LF∙ F X)} → Move (lclo F {E = E} p) x (tag F x)
  mv-const : ∀ {E b} {v : Lit b} → Move (lconst {E = E} v) mone (mbase (lit v))

-- ★ D508: THE LEAVES — the generators whose value and events are fixed by
-- what they are given, with no run inside: a copy (`dup`, a lent `copy`), a
-- drop, a cell built (a node, a closure, a ν) or opened (a node). One rule
-- (`r-leaf`); a fact about runs states a leaf's case once, from a fact about
-- `Leaf`. (A SigOp is no leaf: the world chooses its events.) D428 part 3:
-- a closure's cell holds its environment beside its code; a ν's (the final
-- coalgebra) its coalgebra and seed; D480's closure keeps its owned body.
data Leaf {Γ : Cx} (ds : Defs Γ) : ∀ {E A B} → Tm Γ E A B → MV E → MV A → ℕ → MV B → ℕ → Trace → Set where
  lf-dup   : ∀ {E A} {e : MV E} {v : MV A} {n}
           → Leaf ds dup e v n (mpair v (fst (copy v n))) (fst (snd (copy v n))) (snd (snd (copy v n)))
  lf-drop  : ∀ {E A} {e : MV E} {v : MV A} {n} → Leaf ds drop e v n mone n (freeAll v)
  lf-In    : ∀ {E F} {e : MV E} {v : MV (LF∙ F (μt F))} {n}
           → Leaf ds (lIn {F = F}) e v n (mmu (szμ F , n) v) (suc n) (alloc (szμ F , n) ∷ [])
  lf-Outμ  : ∀ {E F} {e : MV E} {v : MV (LF∙ F (μt F))} {i n} → Leaf ds (lOutμ {F = F}) e (mmu i v) n v n (free i ∷ [])
  lf-copy  : ∀ {E} {e : MV E} {n}
           → Leaf ds bcopy e mone n (fst (copy e n)) (fst (snd (copy e n))) (snd (snd (copy e n)))
  lf-lam   : ∀ {E g X A B} {b : Tm Γ One (X ⊗t A) B} {γ : Gd g b} {e : MV E} {x : MV X} {n}
           → Leaf ds (llam b γ) e x n (mfn (szc X , n) (c1 ds b γ) x) (suc n) (alloc (szc X , n) ∷ [])
  lf-lamω  : ∀ {E g X A B} {b : Tm Γ X A B} {γ : Gd g b} {e : MV E} {x : MV X} {n}
           → Leaf ds (llamω b γ) e x n (mfn (szc X , n) (cω ds b γ) x) (suc n) (alloc (szc X , n) ∷ [])
  lf-lamωᶜ : ∀ {E g X A B} {b₀ : Tm Γ One (X ⊗t A) B} {γ : Gd g b₀} {e : MV E} {x : MV X} {n}
           → Leaf ds (llamωᶜ b₀ γ) e x n (mfn (szc X , n) (cωᶜ ds b₀ γ) x) (suc n) (alloc (szc X , n) ∷ [])
  lf-unf   : ∀ {E F S} {e : MV E} {p : MV (Coalg F S ⊗t S)} {n}
           → Leaf ds (lunf {F = F} {S}) e p n (mnu (szν F S , n) p) (suc n) (alloc (szν F S , n) ∷ [])

-- ★ D508: THE VIEWS — a term that runs one of its own sub-terms, in the same
-- table, on a part of what it holds: a branch of a sum (the argument's, or the
-- lent environment's), a side of the lent pair, nothing lent, the contents of
-- a lent node (reading its cell: the only event, before the sub-run's). One
-- rule (`r-view`).
data View {Γ : Cx} : ∀ {E A B E′ A′} → Tm Γ E A B → MV E → MV A → Tm Γ E′ A′ B → MV E′ → MV A′ → Trace → Set where
  vw-case₁  : ∀ {E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} {e : MV E} {a} → View (lcase f g) e (minl a) f e a []
  vw-case₂  : ∀ {E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} {e : MV E} {b} → View (lcase f g) e (minr b) g e b []
  vw-lift   : ∀ {E A B} {f : LTm Γ A B} {e : MV E} {a} → View (blift f) e a f mone a []
  vw-fst    : ∀ {E₁ E₂ A B} {f : Tm Γ E₁ A B} {e₁ : MV E₁} {e₂ : MV E₂} {a} → View (bfst f) (mpair e₁ e₂) a f e₁ a []
  vw-snd    : ∀ {E₁ E₂ A B} {f : Tm Γ E₂ A B} {e₁ : MV E₁} {e₂ : MV E₂} {a} → View (bsnd f) (mpair e₁ e₂) a f e₂ a []
  vw-caseE₁ : ∀ {E₁ E₂ A B} {f : Tm Γ E₁ A B} {g : Tm Γ E₂ A B} {e : MV E₁} {a} → View (bcaseE f g) (minl e) a f e a []
  vw-caseE₂ : ∀ {E₁ E₂ A B} {f : Tm Γ E₁ A B} {g : Tm Γ E₂ A B} {e : MV E₂} {a} → View (bcaseE f g) (minr e) a g e a []
  vw-out    : ∀ {F A B} {f : Tm Γ (LF∙ F (μt F)) A B} {i v a} → View (bout {F = F} f) (mmu i v) a f v a (peek i ∷ [])

-- ★ D508: THE CALLS — a body run from a table (its label's prefix, or the one
-- a closure was built over) on the environment and argument it is handed: a
-- label applied (one-shot, or lent many-use), a closure applied (its cell
-- freed when owned, read when lent; D480's kept owned body), a ν observed (its
-- cell freed, `obsT` on the coalgebra and seed). One rule (`r-call`).
data Call {Γ : Cx} (ds : Defs Γ) : ∀ {E A B Δ E′ A′} → Tm Γ E A B → MV E → MV A → Defs Δ → Tm Δ E′ A′ B → MV E′ → MV A′ → Trace → Set where
  cl-app  : ∀ {E l g X A B Δ} {p : Γ ∋[ l ] sg once g X A B} {ds′ : Defs Δ} {b : LTm Δ (X ⊗t A) B} {γ : Gd g b} {e : MV E} {x a}
          → Look ds p ds′ (b1 b γ) → Call ds (lapp p) e (mpair (mct x) a) ds′ b mone (mpair x a) []
  cl-bapp : ∀ {l g X A B Δ} {p : Γ ∋[ l ] sg many g X A B} {ds′ : Defs Δ} {b : Tm Δ X A B} {γ : Gd g b} {x a}
          → Look ds p ds′ (bω b γ) → Call ds (bapp p) (mct x) a ds′ b x a []
  cl-ev   : ∀ {E g X A B Δ} {ds′ : Defs Δ} {b : Tm Δ One (X ⊗t A) B} {γ : Gd g b} {e : MV E} {i x a}
          → Call ds (lev {g = g}) e (mpair (mfn i (c1 ds′ b γ) x) a) ds′ b mone (mpair x a) (free i ∷ [])
  cl-bev  : ∀ {g X A B Δ} {ds′ : Defs Δ} {b : Tm Δ X A B} {γ : Gd g b} {i x a}
          → Call ds (bev {g = g}) (mfn i (cω ds′ b γ) x) a ds′ b x a (peek i ∷ [])
  cl-bevᶜ : ∀ {g X A B Δ} {ds′ : Defs Δ} {b₀ : Tm Δ One (X ⊗t A) B} {γ : Gd g b₀} {i x a}
          → Call ds (bev {g = g}) (mfn i (cωᶜ ds′ b₀ γ) x) a ds′ (cin b₀) x a (peek i ∷ [])
  cl-evωᶜ : ∀ {E g X A B Δ} {ds′ : Defs Δ} {b₀ : Tm Δ One (X ⊗t A) B} {γ : Gd g b₀} {e : MV E} {i x a}
          → Call ds (levω {g = g}) e (mpair (mfn i (cωᶜ ds′ b₀ γ) x) a) ds′ b₀ mone (mpair x a) (free i ∷ [])
  cl-evω  : ∀ {E g X A B Δ} {ds′ : Defs Δ} {b : Tm Δ X A B} {γ : Gd g b} {e : MV E} {i x a}
          → Call ds (levω {g = g}) e (mpair (mfn i (cω ds′ b γ) x) a) ds′ (ownω b) mone (mpair x a) (free i ∷ [])
  -- D512: a ν is observed at the EMPTY table (D442: its meaning is the same at any)
  cl-nout : ∀ {E F S} {e : MV E} {i} {p : MV (Coalg F S ⊗t S)}
          → Call ds (lout {F = F}) e (mnu i p) ε (obsT F S) mone p (free i ∷ [])

data Run {Γ : Cx} (ds : Defs Γ) : ∀ {E A B} → Tm Γ E A B → MV E → MV A → ℕ → Outcome B → Trace → Set

-- after a loop's round: done, or the loop again from the next state
data Next {Γ : Cx} (ds : Defs Γ) {E A B : LTy} (f : Tm Γ E A (B ⊕t A)) (φ : Blk f) (e : MV E)
  : MV (B ⊕t A) → ℕ → Outcome B → Trace → Set

-- folding the recursive positions of a layer (the `Idf` positions run the
-- fold; every other position moves)
data RunMap {Γ : Cx} (ds : Defs Γ) {E A : LTy} (F : LF) (alg : Tm Γ E (LF∙ F A) A) (e : MV E)
  : (G : LF) → MV (LF∙ G (μt F)) → ℕ → Outcome (LF∙ G A) → Trace → Set

-- ★ D520: folding the recursive positions of a LENT layer: each child folded lent (beside
-- `e`), every payload a unit (the algebra reads it through the lent node: no copy)
data RunMapB {Γ : Cx} (ds : Defs Γ) {E A : LTy} (F : LF) (p : lentOn ≡ true)
  (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) (e : MV E)
  : (G : LF) → MV (LF∙ G (μt F)) → ℕ → Outcome (LF∙ (shapeF G) A) → Trace → Set

data Run {Γ} ds where
  -- ★ D508: a MOVE (`Move`): a value rearranged, no event, no cell
  r-move  : ∀ {E A B} {f : Tm Γ E A B} {e : MV E} {v w n} → Move f v w → Run ds f e v n (gives w n) []
  -- ★ sequencing is the outcome monad's bind: `f` runs on what `g` gave
  r-∘     : ∀ {E A B C} {f : Tm Γ E B C} {g : Tm Γ E A B} {e v o₁ o n t₁ t₂}
          → Run ds g e v n o₁ t₁ → Then (Run ds f e) o₁ o t₂ → Run ds (f ∘l g) e v n o (t₁ ++ t₂)
  -- in parallel: `f` on the left, then `g` on the right, paired with it
  r-⊗     : ∀ {E A B C D} {f : Tm Γ E A B} {g : Tm Γ E C D} {e a c o₁ o n t₁ t₂}
          → Run ds f e a n o₁ t₁ → Then (λ a′ n₁ → Fmap (mpair a′) (Run ds g e c n₁)) o₁ o t₂
          → Run ds (f ⊗l g) e (mpair a c) n o (t₁ ++ t₂)
  -- ★ D508: a LEAF (`Leaf`): its value and events fixed by its input
  r-leaf  : ∀ {E A B} {f : Tm Γ E A B} {e : MV E} {v w n n′ t} → Leaf ds f e v n w n′ t → Run ds f e v n (gives w n′) t
  -- ★ D508: a VIEW (`View`): a sub-term run on a part, after the view's events
  r-view  : ∀ {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ o n t t₀}
          → View f e v g e′ v′ t₀ → Run ds g e′ v′ n o t → Run ds f e v n o (t₀ ++ t)
  -- ★ D508: a CALL (`Call`): a body run from its table, after the call's events
  r-call  : ∀ {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ o n t t₀}
          → Call ds f e v ds′ g e′ v′ t₀ → Run ds′ g e′ v′ n o t → Run ds f e v n o (t₀ ++ t)
  -- the fold folds the node's positions and runs the algebra, reading `e` at
  -- every layer; it frees the node when `w` says (D508: first, or — D505/D507,
  -- the fold loop — after its algebra step; during the fold the cell is then
  -- live and referenced by no value). The compiler picks.
  r-cata  : ∀ {E F A} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {i v o₁ o n t₁ t₂} {at} (w : When)
          → RunMap ds F alg e F v n o₁ t₁ → Then (Run ds alg e) o₁ o t₂
          → Run ds (lcata F {at = at} owns alg) e (mmu i v) n o (cataTrace w i o t₁ t₂)
  -- ★ A8, IN-PLACE REUSE: a fold that rebuilds each node with the same functor
  -- (`lIn ∘l g`) may keep the consumed node's cell for the rebuilt node — no
  -- `free i`, no fresh `alloc`. The other rule (`r-cata`) still applies; the
  -- compiler picks. During the fold, cell `i` is live and referenced by no value.
  r-cata-reuse : ∀ {E F} {g : Tm Γ E (LF∙ F (μt F)) (LF∙ F (μt F))} {e : MV E} {i v o₁ o n t₁ t₂} {at}
          → RunMap ds F (lIn ∘l g) e F v n o₁ t₁ → Then (λ u n₁ → Fmap (mmu i) (Run ds g e u n₁)) o₁ o t₂
          → Run ds (lcata F {at = at} owns (lIn ∘l g)) e (mmu i v) n o (t₁ ++ t₂)
  -- ★ D520, THE LENT FOLD: the node is read where it lies, beside `e`; the children are
  -- folded lent, the algebra reads `e` and the layer lent and owns only the results.
  -- Nothing is freed and nothing copied: its events are its algebra's.
  r-bcata : ∀ {E F A p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {i v o₁ o n t₁ t₂} {at}
          → RunMapB ds F p alg e F v n o₁ t₁ → Then (Run ds alg (mpair v e)) o₁ o t₂
          → Run ds (lcata F {at = at} (borrows p) alg) (mpair (mmu i v) e) mone n o (t₁ ++ t₂)
  -- A2: the scope lends `x` to the body, beside what was lent already; `x`
  -- comes back as it was
  r-lend  : ∀ {E X A B} {b : Tm Γ (E ⊗t X) A B} {e : MV E} {x : MV X} {a o n t}
          → Fmap (mpair x) (Run ds b (mpair e x) a n) o t → Run ds (lend b) e (mpair x a) n o t
  -- ★ A11, B1.2: a SigOp follows its contract's block (`opF`): its calls are
  -- events, each answered as the world chooses; it gives a flat value (no
  -- cell), or a halting op ends the run
  r-op    : ∀ {E} {s} {e : MV E} {x : MV ⌜ sdom s ⌝} {y n t}
          → OpPath (opF s (toF (sdom s) (er x))) t (inj₁ y)
          → Run ds (lop s) e x n (gives (mvF (scod s) y) n) t
  r-opend : ∀ {E} {s} {e : MV E} {x : MV ⌜ sdom s ⌝} {n t w}
          → OpPath (opF s (toF (sdom s) (er x))) t (inj₂ w)
          → Run ds (lop s) e x n (stop w) t
  -- ★ A11: the loop: a round, then what it says (`Next`)
  r-iter  : ∀ {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e a o₁ o n t₁ t₂}
          → Run ds f e a n o₁ t₁ → Then (Next ds f φ e) o₁ o t₂ → Run ds (liter f φ) e a n o (t₁ ++ t₂)
  -- ★ A11: the memory may run out before any term (D374; a server that never
  -- returns has no finished run to cut), or inside one, after a prefix of its
  -- events (a `dup` that copied part of its value)
  r-exh   : ∀ {E A B} {f : Tm Γ E A B} {e v n} → Run ds f e v n (stop exhausted) []
  r-cut   : ∀ {E A B} {f : Tm Γ E A B} {e v o n t t′}
          → Run ds f e v n o t → t′ ≼ t → Run ds f e v n (stop exhausted) t′
  -- ★ A13 (D426): the lowering of `f` may use temporaries of its own, woven
  -- into its events: all freed before it finishes, if it gives a value
  r-tmp   : ∀ {E A B} {f : Tm Γ E A B} {e v o n t ts t′}
          → Run ds f e v n o t → Weave tmp t ts t′ → TPost o (tmps ts) → Run ds f e v n o t′

data RunMap {Γ} ds {E} {A} F alg e where
  m-id   : ∀ {x o n t at} → Run ds (lcata F {at = at} owns alg) e x n o t → RunMap ds F alg e Idf x n o t
  m-one  : ∀ {x n} → RunMap ds F alg e Kone x n (gives x n) []
  m-b    : ∀ {b x n} → RunMap ds F alg e (Kb b) x n (gives x n) []
  m-μ    : ∀ {G x n} → RunMap ds F alg e (Kμ G) x n (gives x n) []
  m-inl  : ∀ {G H x o n t} → Fmap minl (RunMap ds F alg e G x n) o t → RunMap ds F alg e (G ⊕f H) (minl x) n o t
  m-inr  : ∀ {G H x o n t} → Fmap minr (RunMap ds F alg e H x n) o t → RunMap ds F alg e (G ⊕f H) (minr x) n o t
  m-pair : ∀ {G H x x′ o₁ o n t₁ t₂}
         → RunMap ds F alg e G x n o₁ t₁ → Then (λ y n₁ → Fmap (mpair y) (RunMap ds F alg e H x′ n₁)) o₁ o t₂
         → RunMap ds F alg e (G ⊗f H) (mpair x x′) n o (t₁ ++ t₂)

data RunMapB {Γ} ds {E} {A} F p alg e where
  b-id   : ∀ {x o n t at} → Run ds (lcata F {at = at} (borrows p) alg) (mpair x e) mone n o t → RunMapB ds F p alg e Idf x n o t
  b-one  : ∀ {x n} → RunMapB ds F p alg e Kone x n (gives mone n) []
  b-b    : ∀ {b x n} → RunMapB ds F p alg e (Kb b) x n (gives x n) []
  b-μ    : ∀ {G x n} → RunMapB ds F p alg e (Kμ G) x n (gives mone n) []
  b-inl  : ∀ {G H x o n t} → Fmap minl (RunMapB ds F p alg e G x n) o t → RunMapB ds F p alg e (G ⊕f H) (minl x) n o t
  b-inr  : ∀ {G H x o n t} → Fmap minr (RunMapB ds F p alg e H x n) o t → RunMapB ds F p alg e (G ⊕f H) (minr x) n o t
  b-pair : ∀ {G H x x′ o₁ o n t₁ t₂}
         → RunMapB ds F p alg e G x n o₁ t₁ → Then (λ y n₁ → Fmap (mpair y) (RunMapB ds F p alg e H x′ n₁)) o₁ o t₂
         → RunMapB ds F p alg e (G ⊗f H) (mpair x x′) n o (t₁ ++ t₂)

data Next {Γ} ds f φ e where
  done  : ∀ {b n} → Next ds f φ e (minl b) n (gives b n) []
  again : ∀ {a o n t} → Run ds (liter f φ) e a n o t → Next ds f φ e (minr a) n o t

-- the moves under their old rules' names (D508)
pattern r-id    = r-move mv-id
pattern r-ρ     = r-move mv-ρ
pattern r-ρ⁻    = r-move mv-ρ⁻
pattern r-λ     = r-move mv-λ
pattern r-λ⁻    = r-move mv-λ⁻
pattern r-α     = r-move mv-α
pattern r-α⁻    = r-move mv-α⁻
pattern r-swap  = r-move mv-swap
pattern r-inl   = r-move mv-inl
pattern r-inr   = r-move mv-inr
pattern r-dist₁ = r-move mv-dist₁
pattern r-dist₂ = r-move mv-dist₂
pattern r-clo   = r-move mv-clo
pattern r-const = r-move mv-const

-- the leaves, views and calls under their old rules' names (D508), each with
-- its old rule's hidden arguments in its order, so a run written against the
-- old rule reads the same
pattern r-dup {E} {A} {e} {v} {n} = r-leaf (lf-dup {E} {A} {e} {v} {n})
pattern r-drop {E} {A} {e} {v} {n} = r-leaf (lf-drop {E} {A} {e} {v} {n})
pattern r-In {E} {F} {e} {v} {n} = r-leaf (lf-In {E} {F} {e} {v} {n})
pattern r-Outμ {E} {F} {e} {v} {i} {n} = r-leaf (lf-Outμ {E} {F} {e} {v} {i} {n})
pattern r-copy {E} {e} {n} = r-leaf (lf-copy {E} {e} {n})
pattern r-lam {E} {g} {X} {A} {B} {b} {γ} {e} {x} {n} = r-leaf (lf-lam {E} {g} {X} {A} {B} {b} {γ} {e} {x} {n})
pattern r-lamω {E} {g} {X} {A} {B} {b} {γ} {e} {x} {n} = r-leaf (lf-lamω {E} {g} {X} {A} {B} {b} {γ} {e} {x} {n})
pattern r-lamωᶜ {E} {g} {X} {A} {B} {b₀} {γ} {e} {x} {n} = r-leaf (lf-lamωᶜ {E} {g} {X} {A} {B} {b₀} {γ} {e} {x} {n})
pattern r-unf {E} {F} {S} {e} {p} {n} = r-leaf (lf-unf {E} {F} {S} {e} {p} {n})

pattern r-case₁ {E} {A} {B} {C} {f} {g} {e} {a} {o} {n} {t} r =
  r-view {o = o} {n = n} {t = t} (vw-case₁ {E} {A} {B} {C} {f} {g} {e} {a}) r
pattern r-case₂ {E} {A} {B} {C} {f} {g} {e} {b} {o} {n} {t} r =
  r-view {o = o} {n = n} {t = t} (vw-case₂ {E} {A} {B} {C} {f} {g} {e} {b}) r
pattern r-lift {E} {A} {B} {f} {e} {a} {o} {n} {t} r =
  r-view {o = o} {n = n} {t = t} (vw-lift {E} {A} {B} {f} {e} {a}) r
pattern r-fst {E₁} {E₂} {A} {B} {f} {e₁} {e₂} {a} {o} {n} {t} r =
  r-view {o = o} {n = n} {t = t} (vw-fst {E₁} {E₂} {A} {B} {f} {e₁} {e₂} {a}) r
pattern r-snd {E₁} {E₂} {A} {B} {f} {e₁} {e₂} {a} {o} {n} {t} r =
  r-view {o = o} {n = n} {t = t} (vw-snd {E₁} {E₂} {A} {B} {f} {e₁} {e₂} {a}) r
pattern r-caseE₁ {E₁} {E₂} {A} {B} {f} {g} {e} {a} {o} {n} {t} r =
  r-view {o = o} {n = n} {t = t} (vw-caseE₁ {E₁} {E₂} {A} {B} {f} {g} {e} {a}) r
pattern r-caseE₂ {E₁} {E₂} {A} {B} {f} {g} {e} {a} {o} {n} {t} r =
  r-view {o = o} {n = n} {t = t} (vw-caseE₂ {E₁} {E₂} {A} {B} {f} {g} {e} {a}) r
pattern r-out {F} {A} {B} {f} {i} {v} {a} {o} {n} {t} r =
  r-view {o = o} {n = n} {t = t} (vw-out {F} {A} {B} {f} {i} {v} {a}) r

pattern r-app {E} {l} {g} {X} {A} {B} {Δ} {p} {ds′} {b} {γ} {e} {x} {a} {o} {n} {t} q r =
  r-call {o = o} {n = n} {t = t} (cl-app {E} {l} {g} {X} {A} {B} {Δ} {p} {ds′} {b} {γ} {e} {x} {a} q) r
pattern r-bapp {l} {g} {X} {A} {B} {Δ} {p} {ds′} {b} {γ} {x} {a} {o} {n} {t} q r =
  r-call {o = o} {n = n} {t = t} (cl-bapp {l} {g} {X} {A} {B} {Δ} {p} {ds′} {b} {γ} {x} {a} q) r
pattern r-ev {E} {g} {X} {A} {B} {Δ} {ds′} {b} {γ} {e} {i} {x} {a} {o} {n} {t} r =
  r-call {o = o} {n = n} {t = t} (cl-ev {E} {g} {X} {A} {B} {Δ} {ds′} {b} {γ} {e} {i} {x} {a}) r
pattern r-bev {g} {X} {A} {B} {Δ} {ds′} {b} {γ} {i} {x} {a} {o} {n} {t} r =
  r-call {o = o} {n = n} {t = t} (cl-bev {g} {X} {A} {B} {Δ} {ds′} {b} {γ} {i} {x} {a}) r
pattern r-bevᶜ {g} {X} {A} {B} {Δ} {ds′} {b₀} {γ} {i} {x} {a} {o} {n} {t} r =
  r-call {o = o} {n = n} {t = t} (cl-bevᶜ {g} {X} {A} {B} {Δ} {ds′} {b₀} {γ} {i} {x} {a}) r
pattern r-evωᶜ {E} {g} {X} {A} {B} {Δ} {ds′} {b₀} {γ} {e} {i} {x} {a} {o} {n} {t} r =
  r-call {o = o} {n = n} {t = t} (cl-evωᶜ {E} {g} {X} {A} {B} {Δ} {ds′} {b₀} {γ} {e} {i} {x} {a}) r
pattern r-evω {E} {g} {X} {A} {B} {Δ} {ds′} {b} {γ} {e} {i} {x} {a} {o} {n} {t} r =
  r-call {o = o} {n = n} {t = t} (cl-evω {E} {g} {X} {A} {B} {Δ} {ds′} {b} {γ} {e} {i} {x} {a}) r
pattern r-nout {E} {F} {S} {e} {i} {p} {o} {n} {t} r =
  r-call {o = o} {n = n} {t = t} (cl-nout {E} {F} {S} {e} {i} {p}) r

------------------------------------------------------------------------
-- 4. SOUNDNESS: a run is a path through the term's meaning.
--
-- `RB m p r`: following the SigOp answers in `p`, the computation `m` ends in
-- `r`: a value, or stopped. A run that ran out (`b-cut`) has followed a prefix.
------------------------------------------------------------------------

data Io : Set where
  io-call : (o : CallOp) → Val.⟦ CallOp.cdom o ⟧ → Val.⟦ CallOp.ccod o ⟧ → Io
  io-halt : (o : HaltOp) → Val.⟦ HaltOp.hdom o ⟧ → Io

-- what an event shows the world
ioOf : Ev → List Io
ioOf (alloc _)  = []
ioOf (free _)   = []
ioOf (peek _)   = []
ioOf (io s x y) = io-call s x y ∷ []
ioOf (stp s x)  = io-halt s x ∷ []
ioOf (tmp _)    = []

-- what a trace shows: the homomorphism of free monoids it lifts to
ios : Trace → List Io
ios = concatMap ioOf

ios-++ : ∀ t₁ t₂ → ios (t₁ ++ t₂) ≡ ios t₁ ++ ios t₂
ios-++ = cmap-++ ioOf

ios-≼ : ∀ {t′ t} → t′ ≼ t → ios t′ ≼ ios t
ios-≼ = cmap-≼ ioOf

-- ★ A13: the temporaries show nothing to the world
-- D507: a free at the end shows the world nothing
ios-late : ∀ {B} t i (o : Outcome B) → ios (t ++ lateFree i o) ≡ ios t
ios-late t i (gives _ _) = trans (ios-++ t (free i ∷ [])) (++-identityʳ (ios t))
ios-late t i (stop _)    = cong ios (++-identityʳ t)

-- D508: a fold's free shows the world nothing, whenever it is
ios-cata : ∀ {B} w i (o : Outcome B) t₁ t₂ → ios (cataTrace w i o t₁ t₂) ≡ ios (t₁ ++ t₂)
ios-cata now  i o t₁ t₂ = refl
ios-cata late i o t₁ t₂ = ios-late (t₁ ++ t₂) i o

ios-weave : ∀ {t ts t′} → Weave tmp t ts t′ → ios t′ ≡ ios t
ios-weave = cmap-weave ioOf (λ _ → refl)

-- a CELL event: all that `dup` and `drop` emit
data Mem : Ev → Set where
  m-alloc : ∀ {i} → Mem (alloc i)
  m-free  : ∀ {i} → Mem (free i)

mem-io : ∀ {x} → Mem x → ioOf x ≡ []
mem-io m-alloc = refl
mem-io m-free  = refl

-- (D513: a run of cell events — a copy's, a free's — shows the world nothing)
ios-mem : ∀ {t} → All Mem t → ios t ≡ []
ios-mem []       = refl
ios-mem (m ∷ ms) = trans (cong (_++ _) (mem-io m)) (ios-mem ms)

copy-mem : ∀ {A} (v : MV A) n → All Mem (snd (snd (copy v n)))
copy-mem mone n = []
copy-mem (mpair a b) n = ++⁺ (copy-mem a n) (copy-mem b (fst (snd (copy a n))))
copy-mem (minl a) n = copy-mem a n
copy-mem (minr b) n = copy-mem b n
copy-mem (mbase x) n = []
copy-mem (mmu i v) n = ++⁺ (copy-mem v n) (m-alloc ∷ [])
copy-mem (mct x) n = copy-mem x n
copy-mem (mfn i c x) n = ++⁺ (copy-mem x n) (m-alloc ∷ [])
copy-mem (mnu i p) n = ++⁺ (copy-mem p n) (m-alloc ∷ [])

freeAll-mem : ∀ {A} (v : MV A) → All Mem (freeAll v)
freeAll-mem mone        = []
freeAll-mem (mpair a b) = ++⁺ (freeAll-mem a) (freeAll-mem b)
freeAll-mem (minl a)    = freeAll-mem a
freeAll-mem (minr b)    = freeAll-mem b
freeAll-mem (mbase x)   = []
freeAll-mem (mmu i v)   = m-free ∷ freeAll-mem v
freeAll-mem (mct x)     = freeAll-mem x
freeAll-mem (mfn i c x) = m-free ∷ freeAll-mem x
freeAll-mem (mnu i p)   = m-free ∷ freeAll-mem p

ios-copy : ∀ {A} (v : MV A) n → ios (snd (snd (copy v n))) ≡ []
ios-copy v n = cmap-nil ioOf (All.map mem-io (copy-mem v n))

ios-freeAll : ∀ {A} (v : MV A) → ios (freeAll v) ≡ []
ios-freeAll v = cmap-nil ioOf (All.map mem-io (freeAll-mem v))

data Res (X : Set) : Set where
  returns : X → Res X
  ended   : Why → Res X

data RB {X : Set} : T (X ⊎ T∞ X) → List Io → Res X → Set where
  b-ret  : ∀ {x} → RB (ret (inj₁ x)) [] (returns x)
  b-next : ∀ {m p r} → RB (block m) p r → RB (ret (inj₂ m)) p r
  b-call : ∀ {s x k y p r} → RB (k y) p r → RB (call s x k) (io-call s x y ∷ p) r
  b-halt : ∀ {s x y} → RB (halt s x) (io-halt s x ∷ []) (ended y)
  b-cut  : ∀ {m} → RB m [] (ended exhausted)

-- the same answers, by an equation (D507)
rb-eq : ∀ {X} {m : T (X ⊎ T∞ X)} {p q : List Io} {r : Res X} → p ≡ q → RB m q r → RB m p r
rb-eq refl b = b

bind-ret : ∀ {X Y} {m : T (X ⊎ T∞ X)} {k : X → T∞ Y} {p₁ p₂ x r}
         → RB m p₁ (returns x) → RB (block (k x)) p₂ r → RB (bindBlock m k) (p₁ ++ p₂) r
bind-ret b-ret      q = q
bind-ret (b-next h) q = b-next (bind-ret h q)
bind-ret (b-call h) q = b-call (bind-ret h q)

bind-end : ∀ {X Y} {m : T (X ⊎ T∞ X)} {k : X → T∞ Y} {p y}
         → RB m p (ended y) → RB (bindBlock m k) p (ended y)
bind-end (b-next h) = b-next (bind-end h)
bind-end (b-call h) = b-call (bind-end h)
bind-end b-halt     = b-halt
bind-end b-cut      = b-cut

fmap-ret : ∀ {X Y} {f : X → Y} {m : T (X ⊎ T∞ X)} {p x}
         → RB m p (returns x) → RB (bindBlock m (λ z → return∞ (f z))) p (returns (f x))
fmap-ret b-ret      = b-ret
fmap-ret (b-next h) = b-next (fmap-ret h)
fmap-ret (b-call h) = b-call (fmap-ret h)

-- ★ B1.2: a path through an op's block is a path through its meaning
op-ret : ∀ {X Y} {f : X → Y} {b : T X} {t y}
       → OpPath b t (inj₁ y) → RB (embB (fmapT f b)) (ios t) (returns (f y))
op-ret p-ret      = b-ret
op-ret (p-call h) = b-call (op-ret h)

op-halt : ∀ {X Y} {f : X → Y} {b : T X} {t w}
        → OpPath b t (inj₂ w) → RB (embB (fmapT f b)) (ios t) (ended w)
op-halt (p-call h) = b-call (op-halt h)
op-halt p-halt     = b-halt
op-halt p-cut      = b-cut

iter-done : ∀ {A B : Set} {f : A → T∞ (B ⊎ A)} {m p b}
          → RB m p (returns (inj₁ b)) → RB (iterBlock f m) p (returns b)
iter-done b-ret      = b-ret
iter-done (b-next h) = b-next (iter-done h)
iter-done (b-call h) = b-call (iter-done h)

iter-next : ∀ {A B : Set} {f : A → T∞ (B ⊎ A)} {m p₁ p₂ a r}
          → RB m p₁ (returns (inj₂ a)) → RB (iterBlock f (block (f a))) p₂ r → RB (iterBlock f m) (p₁ ++ p₂) r
iter-next b-ret      q = b-next q
iter-next (b-next h) q = b-next (iter-next h q)
iter-next (b-call h) q = b-call (iter-next h q)

iter-end : ∀ {A B : Set} {f : A → T∞ (B ⊎ A)} {m p y}
         → RB m p (ended y) → RB (iterBlock f m) p (ended y)
iter-end (b-next h) = b-next (iter-end h)
iter-end (b-call h) = b-call (iter-end h)
iter-end b-halt     = b-halt
iter-end b-cut      = b-cut

-- ★ (AccLoop, decision (a)) a walk runs its rounds as `iter∞` does, its silent steps elsewhere (`Meaning.walkIterL`:
-- none between rounds); `RB` skips silent steps, so the two answer alike. One step each way, over any round's
-- block `m`, given that the continuation `k` and `iter∞` answer alike at every state; the walks by their list.
iter→bind : ∀ {A B : Set} {r : A → T∞ (B ⊎ A)} {k : A → T∞ B} (m : T ((B ⊎ A) ⊎ T∞ (B ⊎ A))) {p res}
          → (∀ a {p′ res′} → RB (block (iter∞ r a)) p′ res′ → RB (block (k a)) p′ res′)
          → RB (iterBlock r m) p res → RB (bindBlock m (next k)) p res
iter→bind (ret (inj₁ (inj₁ b))) h b-ret      = b-ret
iter→bind (ret (inj₁ (inj₁ b))) h b-cut      = b-cut
iter→bind (ret (inj₁ (inj₂ a))) h (b-next d) = h a d
iter→bind (ret (inj₁ (inj₂ a))) h b-cut      = b-cut
iter→bind (ret (inj₂ m))        h (b-next d) = b-next (iter→bind (block m) h d)
iter→bind (ret (inj₂ m))        h b-cut      = b-cut
iter→bind (call o x c)          h (b-call {y = y} d) = b-call (iter→bind (c y) h d)
iter→bind (call o x c)          h b-cut      = b-cut
iter→bind (halt o x)            h b-halt     = b-halt
iter→bind (halt o x)            h b-cut      = b-cut

bind→iter : ∀ {A B : Set} {r : A → T∞ (B ⊎ A)} {k : A → T∞ B} (m : T ((B ⊎ A) ⊎ T∞ (B ⊎ A))) {p res}
          → (∀ a {p′ res′} → RB (block (k a)) p′ res′ → RB (block (iter∞ r a)) p′ res′)
          → RB (bindBlock m (next k)) p res → RB (iterBlock r m) p res
bind→iter (ret (inj₁ (inj₁ b))) h b-ret      = b-ret
bind→iter (ret (inj₁ (inj₁ b))) h b-cut      = b-cut
bind→iter (ret (inj₁ (inj₂ a))) h d          = b-next (h a d)
bind→iter (ret (inj₂ m))        h (b-next d) = b-next (bind→iter (block m) h d)
bind→iter (ret (inj₂ m))        h b-cut      = b-cut
bind→iter (call o x c)          h (b-call {y = y} d) = b-call (bind→iter (c y) h d)
bind→iter (call o x c)          h b-cut      = b-cut
bind→iter (halt o x)            h b-halt     = b-halt
bind→iter (halt o x)            h b-cut      = b-cut

iter→walkL : ∀ {b} {S B : Set} {r} l (s : _ × S) {p res} → RB (block (iter∞ {B = B} r s)) p res → RB (block (walkIterL {b} l r s)) p res
iter→walkL {r = r} (inμ (inj₁ u))       s d = iter→bind (block (r s)) (λ a d′ → d′) d
iter→walkL {r = r} (inμ (inj₂ (h , t))) s d = iter→bind (block (r s)) (λ a d′ → iter→walkL t a d′) d

walk→iterL : ∀ {b} {S B : Set} {r} l (s : _ × S) {p res} → RB (block (walkIterL {b} {S} {B} l r s)) p res → RB (block (iter∞ r s)) p res
walk→iterL {r = r} (inμ (inj₁ u))       s d = bind→iter (block (r s)) (λ a d′ → d′) d
walk→iterL {r = r} (inμ (inj₂ (h , t))) s d = bind→iter (block (r s)) (λ a d′ → walk→iterL t a d′) d

iter→walkN : ∀ {S B : Set} {r} l (s : _ × S) {p res} → RB (block (iter∞ {B = B} r s)) p res → RB (block (walkIterN l r s)) p res
iter→walkN {r = r} (inμ (inj₁ u)) s d = iter→bind (block (r s)) (λ a d′ → d′) d
iter→walkN {r = r} (inμ (inj₂ t)) s d = iter→bind (block (r s)) (λ a d′ → iter→walkN t a d′) d

walk→iterN : ∀ {S B : Set} {r} l (s : _ × S) {p res} → RB (block (walkIterN {S} {B} l r s)) p res → RB (block (iter∞ r s)) p res
walk→iterN {r = r} (inμ (inj₁ u)) s d = bind→iter (block (r s)) (λ a d′ → d′) d
walk→iterN {r = r} (inμ (inj₂ t)) s d = bind→iter (block (r s)) (λ a d′ → walk→iterN t a d′) d

-- the loop's meaning (`Meaning.loopM`, by its round's evidence) answers as `iter∞` of its round
toLoop : ∀ {Γ E A B} {f : Tm Γ E A (B ⊕t A)} {β : Blk f} (w : WalkV β) (r : ⟦ A ⟧ → T∞ ⟦ B ⊕t A ⟧) v {p res}
       → RB (block (iter∞ r v)) p res → RB (block (loopM w r v)) p res
toLoop (wv-L βn βs) r (l , a) d = iter→walkL l (l , a) d
toLoop (wv-N βn βs) r (l , a) d = iter→walkN l (l , a) d
toLoop wv-no        r v       d = d

fromLoop : ∀ {Γ E A B} {f : Tm Γ E A (B ⊕t A)} {β : Blk f} (w : WalkV β) (r : ⟦ A ⟧ → T∞ ⟦ B ⊕t A ⟧) v {p res}
         → RB (block (loopM w r v)) p res → RB (block (iter∞ r v)) p res
fromLoop (wv-L βn βs) r (l , a) d = walk→iterL l (l , a) d
fromLoop (wv-N βn βs) r (l , a) d = walk→iterN l (l , a) d
fromLoop wv-no        r v       d = d

-- following a prefix of a path is running out on the way
cut-pre : ∀ {X} {m : T (X ⊎ T∞ X)} {p r} → RB m p r → ∀ {p′} → p′ ≼ p → RB m p′ (ended exhausted)
cut-pre b-ret      []≼      = b-cut
cut-pre (b-next h) q        = b-next (cut-pre h q)
cut-pre (b-call h) []≼      = b-cut
cut-pre (b-call h) (∷≼ q)   = b-call (cut-pre h q)
cut-pre b-halt     []≼      = b-cut
cut-pre b-halt     (∷≼ []≼) = b-halt
cut-pre b-cut      []≼      = b-cut


ret-eq : ∀ {X} {x y : X} {p : List Io} → x ≡ y → p ≡ [] → RB (ret (inj₁ y)) p (returns x)
ret-eq refl refl = b-ret

-- a path, followed by no more answers (after a stop, or at the end)
++[] : ∀ {X} {m : T (X ⊎ T∞ X)} {p r} → RB m p r → RB m (p ++ []) r
++[] {m = m} {p} {r} h = subst (λ q → RB m q r) (sym (++-identityʳ p)) h

-- a path through a computation is a path through every bisimilar one
RB-Bl : ∀ {X} {b b′ : T (X ⊎ T∞ X)} {p r} → Bl b b′ → RB b p r → RB b′ p r
RB-Bl ≈ret      b-ret      = b-ret
RB-Bl (≈step q) (b-next h) = b-next (RB-Bl (block≈ q) h)
RB-Bl (≈call f) (b-call h) = b-call (RB-Bl (f _) h)
RB-Bl ≈halt     b-halt     = b-halt
RB-Bl ≈ret      b-cut      = b-cut
RB-Bl (≈step _) b-cut      = b-cut
RB-Bl (≈call _) b-cut      = b-cut
RB-Bl ≈halt     b-cut      = b-cut

-- ★ a body at its grade: a path through its computation is a path through
-- its graded meaning (at `act`, the block, embedded: `Core.GradeMeaning.blk-coh`)
up-Lg : ∀ g {Δ} (ρ : Env Δ) {E A B} (b : Tm Δ E A B) (γ : Gd g b) e x {p r}
      → RB (block (Lᶜ ρ b e x)) p r → RB (block (up g (Lg ρ g b γ e x))) p r
up-Lg act ρ b γ e x h = RB-Bl (block≈ (blk-coh ρ γ e x)) h
up-Lg eff ρ b γ e x h = h


-- ★ D480: the lent run of a kept owned body is the owned body on the lent value
up-cin : ∀ g {Δ} (ρ : Env Δ) {X A B} (b₀ : Tm Δ One (X ⊗t A) B) (γ : Gd g b₀) x a {p r}
       → RB (block (up g (Lg ρ g (cin b₀) (cin-gd b₀ γ) x a))) p r → RB (block (up g (Lg ρ g b₀ γ tt (x , a)))) p r
up-cin act ρ b₀ γ x a h = h
up-cin eff ρ b₀ γ x a h = h

copy-er : ∀ {A} (v : MV A) n → er (fst (copy v n)) ≡ er v
copy-er mone         n = refl
copy-er (mpair a b)  n = cong₂ _,_ (copy-er a n) (copy-er b (fst (snd (copy a n))))
copy-er (minl a)     n = cong inj₁ (copy-er a n)
copy-er (minr b)     n = cong inj₂ (copy-er b n)
copy-er (mbase x)    n = refl
copy-er (mmu {F} i v) n = cong (λ x → inμ (coh F (μt F) x)) (copy-er v n)
copy-er (mct x)      n = copy-er x n
copy-er (mfn i c x)  n = cong (cmean c) (copy-er x n)
copy-er (mnu {F} {S} i p) n = cong (λ z → anaN F (cohc F S (fst z)) (snd z)) (copy-er p n)

-- a flat answer in memory means the answer
er-mvF : ∀ a (y : ⟦ a ⟧f) → er (mvF a y) ≡ fromF a y
er-mvF funit    y        = refl
er-mvF fvoid    ()
er-mvF (fw b)   y        = refl
er-mvF (a f* b) (x , y)  = cong₂ _,_ (er-mvF a x) (er-mvF b y)
er-mvF (a f+ b) (inj₁ x) = cong inj₁ (er-mvF a x)
er-mvF (a f+ b) (inj₂ y) = cong inj₂ (er-mvF b y)

-- `lOutμ ∘ lIn` round trip at the denotation: `coh⁻¹ ∘ coh` is the identity
coh⁻¹∘coh : ∀ F X (x : ⟦ LF∙ F X ⟧) → coh⁻¹ F X (coh F X x) ≡ x
coh⁻¹∘coh Idf      X x        = refl
coh⁻¹∘coh Kone     X x        = refl
coh⁻¹∘coh Kzero    X ()
coh⁻¹∘coh (Kb b)   X x        = refl
coh⁻¹∘coh (Kμ G)   X x        = refl
coh⁻¹∘coh (F ⊕f G) X (inj₁ x) = cong inj₁ (coh⁻¹∘coh F X x)
coh⁻¹∘coh (F ⊕f G) X (inj₂ y) = cong inj₂ (coh⁻¹∘coh G X y)
coh⁻¹∘coh (F ⊗f G) X (x , y)  = cong₂ _,_ (coh⁻¹∘coh F X x) (coh⁻¹∘coh G X y)

-- ★ D425: tagging the seeds of a layer means retyping them, nothing else
tag-er : ∀ {l X} F (x : MV (LF∙ F X)) → er (tag {l} F x) ≡ coh⁻¹ F (Ct l X) (coh F X (er x))
tag-er Idf      x            = refl
tag-er Kone     x            = refl
tag-er Kzero    ()
tag-er (Kb b)   x            = refl
tag-er (Kμ G)   x            = refl
tag-er (G ⊕f H) (minl x)     = cong inj₁ (tag-er G x)
tag-er (G ⊕f H) (minr x)     = cong inj₂ (tag-er H x)
tag-er (G ⊗f H) (mpair x x′) = cong₂ _,_ (tag-er G x) (tag-er H x′)

-- what an outcome means
erOver : ∀ {B} {Z : Set} → (MV B → Z) → Outcome B → Res Z
erOver f (gives w _) = returns (f w)
erOver f (stop y)    = ended y

erO : ∀ {B} → Outcome B → Res ⟦ B ⟧
erO = erOver er

sound-mapB : ∀ {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t} → RunMapB ds F p alg e G x n o t
          → RB (block (travS ⟦ ds ⟧D F G (λ w z → Lᶜ ⟦ ds ⟧D alg (coh⁻¹ F (μt F) w , er e) (coh⁻¹ (shapeF F) A z)) (coh G (μt F) (er x)))) (ios t)
               (erOver (λ y → coh (shapeF G) A (er y)) o)
sound-map : ∀ {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t} → RunMap ds F alg e G x n o t
          → RB (block (travC ⟦ ds ⟧D F G (λ z → Lᶜ ⟦ ds ⟧D alg (er e) (coh⁻¹ F A z)) (coh G (μt F) (er x)))) (ios t)
               (erOver (λ y → coh G A (er y)) o)

-- a run's two parts' shows, as the whole's
rb-++ : ∀ {X} {b : T (X ⊎ T∞ X)} {r : Res X} t₁ t₂ → RB b (ios t₁ ++ ios t₂) r → RB b (ios (t₁ ++ t₂)) r
rb-++ {b = b} {r} t₁ t₂ = subst (λ z → RB b z r) (sym (ios-++ t₁ t₂))

-- ★ D508: WHAT EACH KIND MEANS, stated once: a move or a leaf means its value
-- (no SigOp, no step); a view means its sub-term on the part it hands on. The
-- soundness theorems (`sound` here, `Events.BudgetSound.soundₖ` at each budget) are
-- read off these, so a new move, leaf or view adds its meaning here, once.
move-den : ∀ {E A B} {f : Tm Γ E A B} {e : MV E} {v w} → Move f v w → Lᶜ ⟦ ds ⟧D f (er e) (er v) ≡ return∞ (er w)
move-den mv-id = refl
move-den mv-ρ = refl
move-den mv-ρ⁻ = refl
move-den mv-λ = refl
move-den mv-λ⁻ = refl
move-den mv-α = refl
move-den mv-α⁻ = refl
move-den mv-swap = refl
move-den mv-inl = refl
move-den mv-dist₁ = refl
move-den mv-dist₂ = refl
move-den mv-inr = refl
move-den (mv-clo {F = F} {x = x}) = cong return∞ (sym (tag-er F x))
move-den mv-const = refl

leaf-den : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Leaf ds f e v n w n′ t → Lᶜ ⟦ ds ⟧D f (er e) (er v) ≡ return∞ (er w)
leaf-den (lf-dup {v = v} {n}) = cong (λ z → return∞ (er v , z)) (sym (copy-er v n))
leaf-den lf-drop = refl
leaf-den lf-In = refl
leaf-den (lf-Outμ {F = F} {v = v}) = cong return∞ (coh⁻¹∘coh F (μt F) (er v))
leaf-den (lf-copy {e = e} {n}) = cong return∞ (sym (copy-er e n))
leaf-den lf-lam = refl
leaf-den lf-lamω = refl
leaf-den lf-lamωᶜ = refl
leaf-den lf-unf = refl

view-den : ∀ {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀} → View f e v g e′ v′ t₀
         → Lᶜ ⟦ ds ⟧D f (er e) (er v) ≡ Lᶜ ⟦ ds ⟧D g (er e′) (er v′)
view-den vw-case₁ = refl
view-den vw-case₂ = refl
view-den vw-lift = refl
view-den vw-fst = refl
view-den vw-snd = refl
view-den vw-caseE₁ = refl
view-den vw-caseE₂ = refl
view-den (vw-out {F} {f = f} {v = v} {a}) = cong (λ z → Lᶜ _ f z (er a)) (coh⁻¹∘coh F (μt F) (er v))

-- a computation that is a value shows nothing and returns it
den-RB : ∀ {X} {m : T∞ X} {x : X} {p : List Io} → m ≡ return∞ x → p ≡ [] → RB (block m) p (returns x)
den-RB refl refl = b-ret

sound-call : ∀ {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀}
           → Call ds f e v ds′ g e′ v′ t₀
           → ∀ {o : Outcome B} {t} → RB (block (Lᶜ ⟦ ds′ ⟧D g (er e′) (er v′))) (ios t) (erO o)
           → RB (block (Lᶜ ⟦ ds ⟧D f (er e) (er v))) (ios (t₀ ++ t)) (erO o)
sound-call (cl-app {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a} q) {o} {t} rb =
  subst (λ m → RB (block (up g m)) (ios t) (erO o)) (sym (lookup-look q (er x) (er a)))
        (up-Lg g ⟦ ds′ ⟧D b γ tt (er x , er a) rb)
sound-call (cl-bapp {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a} q) {o} {t} rb =
  subst (λ m → RB (block (up g m)) (ios t) (erO o)) (sym (lookup-look q (er x) (er a)))
        (up-Lg g ⟦ ds′ ⟧D b γ (er x) (er a) rb)
sound-call (cl-ev {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a}) rb = up-Lg g ⟦ ds′ ⟧D b γ tt (er x , er a) rb
sound-call (cl-bev {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a}) rb = up-Lg g ⟦ ds′ ⟧D b γ (er x) (er a) rb
sound-call (cl-bevᶜ {g = g} {ds′ = ds′} {b₀ = b₀} {γ = γ} {x = x} {a = a}) rb =
  up-cin g ⟦ ds′ ⟧D b₀ γ (er x) (er a) (up-Lg g ⟦ ds′ ⟧D (cin b₀) (cin-gd b₀ γ) (er x) (er a) rb)
sound-call (cl-evωᶜ {g = g} {ds′ = ds′} {b₀ = b₀} {γ = γ} {x = x} {a = a}) rb = up-Lg g ⟦ ds′ ⟧D b₀ γ tt (er x , er a) rb
sound-call (cl-evω {g = g} {ds′ = ds′} {b = b} {γ = γ} {x = x} {a = a}) rb =
  up-Lg g ⟦ ds′ ⟧D b γ (er x) (er a) (RB-Bl (block≈ (ownω-≈ ⟦ ds′ ⟧D b (er x) (er a))) rb)
sound-call {ds = ds} (cl-nout {E = E} {F} {S} {e = e} {p = p}) rb =
  RB-Bl (block≈ (≈-trans (obs-den ⟦ ε ⟧D ⟦ ds ⟧D F S (er p)) (obs-coh ⟦ ds ⟧D F S (fst (er p)) (snd (er p)) {E} (er e)))) rb

-- ★ D508: a leaf shows the world nothing; nor does a view's or a call's own
-- prefix (a cell read or freed), so its run shows what its sub-run shows
leaf-ios : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Leaf ds f e v n w n′ t → ios t ≡ []
leaf-ios (lf-dup {v = v} {n}) = ios-copy v n
leaf-ios (lf-drop {v = v}) = ios-freeAll v
leaf-ios lf-In = refl
leaf-ios lf-Outμ = refl
leaf-ios (lf-copy {e = e} {n}) = ios-copy e n
leaf-ios lf-lam = refl
leaf-ios lf-lamω = refl
leaf-ios lf-lamωᶜ = refl
leaf-ios lf-unf = refl

view-quiet : ∀ {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀}
           → View f e v g e′ v′ t₀ → ios t₀ ≡ []
view-quiet vw-case₁ = refl
view-quiet vw-case₂ = refl
view-quiet vw-lift = refl
view-quiet vw-fst = refl
view-quiet vw-snd = refl
view-quiet vw-caseE₁ = refl
view-quiet vw-caseE₂ = refl
view-quiet vw-out = refl

call-quiet : ∀ {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀}
           → Call ds f e v ds′ g e′ v′ t₀ → ios t₀ ≡ []
call-quiet (cl-app _) = refl
call-quiet (cl-bapp _) = refl
call-quiet cl-ev = refl
call-quiet cl-bev = refl
call-quiet cl-bevᶜ = refl
call-quiet cl-evωᶜ = refl
call-quiet cl-evω = refl
call-quiet cl-nout = refl

-- a quiet prefix shows nothing in front of the rest
quiet-pre : ∀ t₀ t → ios t₀ ≡ [] → ios (t₀ ++ t) ≡ ios t
quiet-pre t₀ t q = trans (ios-++ t₀ t) (cong (_++ ios t) q)

view-ios : ∀ {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀}
         → View f e v g e′ v′ t₀ → ∀ t → ios (t₀ ++ t) ≡ ios t
view-ios {t₀ = t₀} vw t = quiet-pre t₀ t (view-quiet vw)

call-ios : ∀ {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀}
         → Call ds f e v ds′ g e′ v′ t₀ → ∀ t → ios (t₀ ++ t) ≡ ios t
call-ios {t₀ = t₀} c t = quiet-pre t₀ t (call-quiet c)

-- the soundness of a move, a leaf and a view, read off their meanings
sound-mv : ∀ {E A B} {f : Tm Γ E A B} {e : MV E} {v w} → Move f v w → RB (block (Lᶜ ⟦ ds ⟧D f (er e) (er v))) [] (erO (gives w 0))
sound-mv {e = e} π = den-RB (move-den {e = e} π) refl

sound-leaf : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Leaf ds f e v n w n′ t
           → RB (block (Lᶜ ⟦ ds ⟧D f (er e) (er v))) (ios t) (erO (gives w n′))
sound-leaf l = den-RB (leaf-den l) (leaf-ios l)

sound-view : ∀ {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀} → View f e v g e′ v′ t₀
           → ∀ {o : Outcome B} {t} → RB (block (Lᶜ ⟦ ds ⟧D g (er e′) (er v′))) (ios t) (erO o)
           → RB (block (Lᶜ ⟦ ds ⟧D f (er e) (er v))) (ios (t₀ ++ t)) (erO o)
sound-view {t₀ = t₀} vw {o} {t} rb =
  subst (λ m → RB (block m) (ios (t₀ ++ t)) (erO o)) (sym (view-den vw))
        (subst (λ p → RB _ p (erO o)) (sym (view-ios vw t)) rb)

sound : ∀ {E A B} {f : Tm Γ E A B} {e v o n t} → Run ds f e v n o t → RB (block (Lᶜ ⟦ ds ⟧D f (er e) (er v))) (ios t) (erO o)
sound (r-move {e = e} π) = sound-mv {e = e} π
sound (r-∘ {t₁ = t₁} {t₂} rg (go-on rf)) = rb-++ t₁ t₂ (bind-ret (sound rg) (sound rf))
sound (r-∘ {t₁ = t₁} {t₂} rg stopped)    = rb-++ t₁ t₂ (++[] (bind-end (sound rg)))
sound (r-⊗ {t₁ = t₁} {t₂} rf (go-on (fm-gives rg))) = rb-++ t₁ t₂ (bind-ret (sound rf) (fmap-ret (sound rg)))
sound (r-⊗ {t₁ = t₁} {t₂} rf (go-on (fm-stop rg)))  = rb-++ t₁ t₂ (bind-ret (sound rf) (bind-end (sound rg)))
sound (r-⊗ {t₁ = t₁} {t₂} rf stopped)              = rb-++ t₁ t₂ (++[] (bind-end (sound rf)))
sound (r-leaf l) = sound-leaf l
sound (r-view vw r) = sound-view vw (sound r)
sound (r-call c r) = sound-call c (sound r)
sound (r-cata {F = F} {A} {alg} {e} {i = i} {t₁ = t₁} {t₂} w rm (go-on {u = u} {o = o} ra)) =
  rb-eq (ios-cata w i o t₁ t₂)
    (rb-++ t₁ t₂ (bind-ret (sound-map rm)
             (subst (λ z → RB (block (Lᶜ _ alg (er e) z)) (ios t₂) (erO o)) (sym (coh⁻¹∘coh F A (er u))) (sound ra))))
sound (r-cata {i = i} {t₁ = t₁} w rm (stopped {y = y})) =
  rb-eq (ios-cata w i (stop y) t₁ []) (rb-++ t₁ [] (++[] (bind-end (sound-map rm))))
sound (r-cata-reuse {F = F} {g} {e} {t₁ = t₁} {t₂} rm (go-on {u = u} (fm-gives {u = u′} rg))) =
  rb-++ t₁ t₂ (bind-ret (sound-map rm)
           (subst (λ z → RB (block (Lᶜ _ (lIn ∘l g) (er e) z)) (ios t₂) (returns (inμ (coh F (μt F) (er u′)))))
                  (sym (coh⁻¹∘coh F (μt F) (er u)))
                  (fmap-ret {f = λ x → inμ (coh F (μt F) x)} (sound rg))))
sound (r-cata-reuse {F = F} {g} {e} {t₁ = t₁} {t₂} rm (go-on {u = u} (fm-stop {y = y} rg))) =
  rb-++ t₁ t₂ (bind-ret (sound-map rm)
           (subst (λ z → RB (block (Lᶜ _ (lIn ∘l g) (er e) z)) (ios t₂) (ended y))
                  (sym (coh⁻¹∘coh F (μt F) (er u)))
                  (bind-end (sound rg))))
sound (r-cata-reuse {t₁ = t₁} {t₂} rm stopped) = rb-++ t₁ t₂ (++[] (bind-end (sound-map rm)))
sound (r-bcata {F = F} {A} {alg = alg} {e} {v = v} {t₁ = t₁} {t₂} rm (go-on {u = u} {o = o} ra)) =
  rb-++ t₁ t₂ (bind-ret (sound-mapB rm)
    (subst (λ z → RB (block (Lᶜ _ alg z (coh⁻¹ (shapeF F) A (coh (shapeF F) A (er u))))) (ios t₂) (erO o))
           (sym (cong (_, er e) (coh⁻¹∘coh F (μt F) (er v))))
           (subst (λ z → RB (block (Lᶜ _ alg (er v , er e) z)) (ios t₂) (erO o))
                  (sym (coh⁻¹∘coh (shapeF F) A (er u))) (sound ra))))
sound (r-bcata {t₁ = t₁} rm stopped) = rb-++ t₁ [] (++[] (bind-end (sound-mapB rm)))
sound (r-lend (fm-gives r)) = fmap-ret (sound r)
sound (r-lend (fm-stop r))  = bind-end (sound r)
sound (r-op {s = s} {y = y} p) = subst (λ z → RB _ _ (returns z)) (sym (er-mvF (scod s) y)) (op-ret p)
sound (r-opend p) = op-halt p
sound (r-iter {f = f} {φ} {e} {a} {t₁ = t₁} {t₂} r (go-on done)) =
  rb-++ t₁ t₂ (++[] (toLoop (walkV φ) (Lᶜ _ f (er e)) (er a) (iter-done (sound r))))
sound (r-iter {f = f} {φ} {e} {a} {t₁ = t₁} {t₂} r (go-on (again rn))) =
  rb-++ t₁ t₂ (toLoop (walkV φ) (Lᶜ _ f (er e)) (er a) (iter-next (sound r) (fromLoop (walkV φ) (Lᶜ _ f (er e)) _ (sound rn))))
sound (r-iter {f = f} {φ} {e} {a} {t₁ = t₁} {t₂} r stopped) =
  rb-++ t₁ t₂ (++[] (toLoop (walkV φ) (Lᶜ _ f (er e)) (er a) (iter-end (sound r))))
sound r-exh = b-cut
sound (r-cut r q) = cut-pre (sound r) (ios-≼ q)
sound {f = f} {e = e} {v = v} {o = o} (r-tmp r w p) =
  subst (λ z → RB (block (Lᶜ _ f (er e) (er v))) z (erO o)) (sym (ios-weave w)) (sound r)

sound-map (m-id r)       = sound r
sound-map m-one          = b-ret
sound-map m-b            = b-ret
sound-map m-μ            = b-ret
sound-map (m-inl (fm-gives r)) = fmap-ret (sound-map r)
sound-map (m-inl (fm-stop r))  = bind-end (sound-map r)
sound-map (m-inr (fm-gives r)) = fmap-ret (sound-map r)
sound-map (m-inr (fm-stop r))  = bind-end (sound-map r)
sound-map (m-pair {t₁ = t₁} {t₂} r (go-on (fm-gives r′))) = rb-++ t₁ t₂ (bind-ret (sound-map r) (fmap-ret (sound-map r′)))
sound-map (m-pair {t₁ = t₁} {t₂} r (go-on (fm-stop r′)))  = rb-++ t₁ t₂ (bind-ret (sound-map r) (bind-end (sound-map r′)))
sound-map (m-pair {t₁ = t₁} {t₂} r stopped)              = rb-++ t₁ t₂ (++[] (bind-end (sound-map r)))

sound-mapB (b-id r)       = sound r
sound-mapB b-one          = b-ret
sound-mapB b-b            = b-ret
sound-mapB b-μ            = b-ret
sound-mapB (b-inl (fm-gives r)) = fmap-ret (sound-mapB r)
sound-mapB (b-inl (fm-stop r))  = bind-end (sound-mapB r)
sound-mapB (b-inr (fm-gives r)) = fmap-ret (sound-mapB r)
sound-mapB (b-inr (fm-stop r))  = bind-end (sound-mapB r)
sound-mapB (b-pair {t₁ = t₁} {t₂} r (go-on (fm-gives r′))) = rb-++ t₁ t₂ (bind-ret (sound-mapB r) (fmap-ret (sound-mapB r′)))
sound-mapB (b-pair {t₁ = t₁} {t₂} r (go-on (fm-stop r′)))  = rb-++ t₁ t₂ (bind-ret (sound-mapB r) (bind-end (sound-mapB r′)))
sound-mapB (b-pair {t₁ = t₁} {t₂} r stopped)              = rb-++ t₁ t₂ (++[] (bind-end (sound-mapB r)))

------------------------------------------------------------------------
-- 4½. ★ A12: SIZES ARE DECIDED BY THE TYPE.
--
-- `Sized v`: every cell of `v` is named with the size its type gives. A run
-- keeps it: from a sized input and lent value, every value it gives is sized.
-- So the machine knows a block's size from the type at the `free`, and it is
-- the size the block was allocated with (the `free` names the same block).
------------------------------------------------------------------------

sizedAt : PwAt
sizedAt = record { atμ  = λ F i P → fst i ≡ szμ F × P
                 ; atfn = λ {k} {g} {X} i c P → fst i ≡ szc X × P
                 ; atν  = λ F S i P → fst i ≡ szν F S × P
                 ; unμ  = λ (_ , p) → p ; unfn = λ (_ , p) → p ; unν = λ (_ , p) → p 
                 ; atb = λ _ → ⊤ ; atlit = λ _ → tt }

Sized : ∀ {A} → MV A → Set
Sized = Pw sizedAt

-- a copy is sized, whatever it copied: its cells are fresh, named by the type
copy-sized : ∀ {A} (v : MV A) n → Sized (fst (copy v n))
copy-sized mone n = tt
copy-sized (mpair a b) n = (copy-sized a n , copy-sized b (fst (snd (copy a n))))
copy-sized (minl a) n = copy-sized a n
copy-sized (minr b) n = copy-sized b n
copy-sized (mbase x) n = tt
copy-sized (mmu i v) n = (refl , copy-sized v n)
copy-sized (mct x) n = copy-sized x n
copy-sized (mfn i c x) n = (refl , copy-sized x n)
copy-sized (mnu i p) n = (refl , copy-sized p n)

mvF-sized : ∀ a (y : ⟦ a ⟧f) → Sized (mvF a y)
mvF-sized funit    y        = tt
mvF-sized fvoid    ()
mvF-sized (fw b)   y        = tt
mvF-sized (a f* b) (x , y)  = (mvF-sized a x , mvF-sized b y)
mvF-sized (a f+ b) (inj₁ x) = mvF-sized a x
mvF-sized (a f+ b) (inj₂ y) = mvF-sized b y

sized-map : ∀ {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n y n′ t}
          → RunMap ds F alg e G x n (gives y n′) t → Sized e → Sized x → Sized y
sized-mapB : ∀ {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n y n′ t}
           → RunMapB ds F p alg e G x n (gives y n′) t → Sized e → Sized x → Sized y

-- ★ D508: a move keeps every pointwise predicate
pw-mv : ∀ N {E A B} {f : Tm Γ E A B} {v w} → Move f v w → Pw N v → Pw N w
pw-mv N mv-id sv = sv
pw-mv N mv-ρ (sa , _) = sa
pw-mv N mv-ρ⁻ sa = (sa , tt)
pw-mv N mv-λ (_ , sa) = sa
pw-mv N mv-λ⁻ sa = (tt , sa)
pw-mv N mv-α ((sa , sb) , sc) = (sa , (sb , sc))
pw-mv N mv-α⁻ (sa , (sb , sc)) = ((sa , sb) , sc)
pw-mv N mv-swap (sa , sb) = (sb , sa)
pw-mv N mv-inl sv = sv
pw-mv N mv-dist₁ sv = sv
pw-mv N mv-dist₂ sv = sv
pw-mv N mv-inr sv = sv
pw-mv N (mv-clo {F = F} {x = x}) sv = pw-tag N F x sv
pw-mv N (mv-const {v = v}) sv = PwAt.atlit N v

-- ★ D508: a view or a call hands its sub-run parts of what it holds (a cell it
-- opens gives its contents, `PwAt.unμ`/`unfn`/`unν`), so it keeps every
-- pointwise predicate
pw-view : ∀ N {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀}
        → View f e v g e′ v′ t₀ → Pw N e → Pw N v → Pw N e′ × Pw N v′
pw-view N vw-case₁ se sv = se , sv
pw-view N vw-case₂ se sv = se , sv
pw-view N vw-lift se sv = tt , sv
pw-view N vw-fst (se₁ , _) sv = se₁ , sv
pw-view N vw-snd (_ , se₂) sv = se₂ , sv
pw-view N vw-caseE₁ se sv = se , sv
pw-view N vw-caseE₂ se sv = se , sv
pw-view N vw-out se sv = PwAt.unμ N se , sv

pw-call : ∀ N {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀}
        → Call ds f e v ds′ g e′ v′ t₀ → Pw N e → Pw N v → Pw N e′ × Pw N v′
pw-call N (cl-app _) se (sx , sa) = tt , (sx , sa)
pw-call N (cl-bapp _) sx sv = sx , sv
pw-call N cl-ev se (sf , sa) = tt , (PwAt.unfn N sf , sa)
pw-call N cl-bev sf sv = PwAt.unfn N sf , sv
pw-call N cl-bevᶜ sf sv = PwAt.unfn N sf , sv
pw-call N cl-evωᶜ se (sf , sa) = tt , (PwAt.unfn N sf , sa)
pw-call N cl-evω se (sf , sa) = tt , (PwAt.unfn N sf , sa)
pw-call N cl-nout se sp = tt , PwAt.unν N sp

sized-leaf : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Leaf ds f e v n w n′ t → Sized e → Sized v → Sized w
sized-leaf (lf-dup {v = v} {n}) se sv = (sv , copy-sized v n)
sized-leaf lf-drop se sv = tt
sized-leaf lf-In se sv = (refl , sv)
sized-leaf lf-Outμ se (_ , sv) = sv
sized-leaf (lf-copy {e = e} {n}) se sv = copy-sized e n
sized-leaf lf-lam se sv = (refl , sv)
sized-leaf lf-lamω se sv = (refl , sv)
sized-leaf lf-lamωᶜ se sv = (refl , sv)
sized-leaf lf-unf se sp = (refl , sp)

sized : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Run ds f e v n (gives w n′) t → Sized e → Sized v → Sized w
sized (r-move π) se sv = pw-mv sizedAt π sv
sized (r-∘ rg (go-on rf)) se sv = sized rf se (sized rg se sv)
sized (r-⊗ rf (go-on (fm-gives rg))) se (sa , sc) = (sized rf se sa , sized rg se sc)
sized (r-leaf l) se sv = sized-leaf l se sv
sized (r-view vw r) se sv = let (se′ , sv′) = pw-view sizedAt vw se sv in sized r se′ sv′
sized (r-call c r) se sv = let (se′ , sv′) = pw-call sizedAt c se sv in sized r se′ sv′
sized (r-cata w rm (go-on ra)) se (_ , sv) = sized ra se (sized-map rm se sv)
sized (r-cata-reuse rm (go-on (fm-gives rg))) se (p , sv) = (p , sized rg se (sized-map rm se sv))
sized (r-bcata rm (go-on ra)) ((_ , sv) , se) _ = sized ra (sv , se) (sized-mapB rm se sv)
sized (r-lend (fm-gives r)) se (sx , sa) = (sx , sized r (se , sx) sa)
sized (r-op {s = s} {y = y} _) se sv = mvF-sized (scod s) y
sized (r-iter r (go-on done)) se sv = sized r se sv
sized (r-iter r (go-on (again rn))) se sv = sized rn se (sized r se sv)
sized (r-tmp r w p) se sv = sized r se sv

sized-map (m-id r) se sx = sized r se sx
sized-map m-one se sx = sx
sized-map m-b se sx = sx
sized-map m-μ se sx = sx
sized-map (m-inl (fm-gives r)) se sx = sized-map r se sx
sized-map (m-inr (fm-gives r)) se sx = sized-map r se sx
sized-map (m-pair r (go-on (fm-gives r′))) se (sx , sx′) = (sized-map r se sx , sized-map r′ se sx′)

sized-mapB (b-id r) se sx = sized r (sx , se) tt
sized-mapB b-one se sx = tt
sized-mapB b-b se sx = sx
sized-mapB b-μ se sx = tt
sized-mapB (b-inl (fm-gives r)) se sx = sized-mapB r se sx
sized-mapB (b-inr (fm-gives r)) se sx = sized-mapB r se sx
sized-mapB (b-pair r (go-on (fm-gives r′))) se (sx , sx′) = (sized-mapB r se sx , sized-mapB r′ se sx′)

------------------------------------------------------------------------
-- 5. ★ THE MEMORY THEOREM (stage 2).
--
-- A heap counts, per id, the live cells with that id (a sound heap: 0 or 1).
-- `play t h` is the heap after the events `t`; `OK t h` says every event was
-- legal when it happened: an `alloc` of a dead id, a `free` of a live one (no
-- double free, no free of a stranger).
--
-- `exchange`: if the heap holds the input's cells (beside a frame `r`: the
-- cells of whatever else is live, which the run must not touch), every run's
-- events are legal, and afterwards the heap holds the OUTPUT's cells instead
-- of the input's, and nothing else changed. The frame is the separation-logic
-- frame rule; it is what makes `⊗l` compose.
--
-- `noleak`: a run of a whole program (`One → One`) from the empty heap ends
-- with the empty heap: every cell it allocated, it freed, exactly once.
------------------------------------------------------------------------

-- the arithmetic, local and small
private
  cancelˡ : ∀ c {a b} → c + a ≡ c + b → a ≡ b
  cancelˡ zero    e = e
  cancelˡ (suc c) e = cancelˡ c (cong (λ { zero → zero ; (suc x) → x }) e)

  cancelʳ : ∀ c {a b} → a + c ≡ b + c → a ≡ b
  cancelʳ c {a} {b} e = cancelˡ c (trans (comm c a) (trans e (comm b c)))
    where comm : ∀ x y → x + y ≡ y + x
          comm = solve-∀

  ≤-cancelˡ : ∀ c {a b} → c + a ≤ c + b → a ≤ b
  ≤-cancelˡ zero    le       = le
  ≤-cancelˡ (suc c) (s≤s le) = ≤-cancelˡ c le

  ≤-cancelʳ : ∀ c {a b} → a + c ≤ b + c → a ≤ b
  ≤-cancelʳ c {a} {b} le = ≤-cancelˡ c (subst (_≤ c + b) (comm a c) (subst (a + c ≤_) (comm b c) le))
    where comm : ∀ x y → x + y ≡ y + x
          comm = solve-∀

  ≤-+ʳ : ∀ {a b} c → a ≤ b → a + c ≤ b + c
  ≤-+ʳ {a} {b} c le = subst₂′ (comm c a) (comm c b) (≤-+ˡ c le)
    where comm : ∀ x y → x + y ≡ y + x
          comm = solve-∀
          ≤-+ˡ : ∀ {a b} c → a ≤ b → c + a ≤ c + b
          ≤-+ˡ zero    le = le
          ≤-+ˡ (suc c) le = s≤s (≤-+ˡ c le)
          subst₂′ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x ≤ y → x′ ≤ y′
          subst₂′ refl refl le = le

  -- `m + k ≤ n` gives `k ≤ n ∸ m`
  sub-le : ∀ m {k n} → m + k ≤ n → k ≤ n ∸ m
  sub-le zero    le = le
  sub-le (suc m) {n = suc n} (s≤s le) = sub-le m le

  +≡0ˡ : ∀ m n → m + n ≡ 0 → m ≡ 0
  +≡0ˡ zero n e = refl
  +≡0ʳ : ∀ m n → m + n ≡ 0 → n ≡ 0
  +≡0ʳ zero n e = e

  ≤0 : ∀ {m} → m ≤ 0 → m ≡ 0
  ≤0 z≤n = refl

δ : Id → Id → ℕ
δ i j = δd (i ≟ᵢ j)

δd-yes : ∀ {P : Set} → P → (d : Dec P) → δd d ≡ 1
δd-yes p (yes _) = refl
δd-yes p (no ¬p) = ⊥-elim (¬p p)

δd-no : ∀ {P : Set} → ¬ P → (d : Dec P) → δd d ≡ 0
δd-no ne (yes p) = ⊥-elim (ne p)
δd-no ne (no _)  = refl

δ-same : ∀ i → δ i i ≡ 1
δ-same i = δd-yes refl (i ≟ᵢ i)

δ-≢ : ∀ {i j} → i ≢ j → δ i j ≡ 0
δ-≢ {i} {j} ne = δd-no ne (i ≟ᵢ j)

-- a cell allocated at serial `n` is no block with a serial from `suc n` on
δ-fresh : ∀ {k n i} → suc n ≤ serial i → δ (k , n) i ≡ 0
δ-fresh lt = δ-≢ (λ e → <⇒≢ lt (cong snd e))

cnt : ∀ {A} → MV A → Id → ℕ
cnt mone         i = 0
cnt (mpair a b)  i = cnt a i + cnt b i
cnt (minl a)     i = cnt a i
cnt (minr b)     i = cnt b i
cnt (mbase x)    i = 0
cnt (mmu j v)    i = δ j i + cnt v i
cnt (mct x)      i = cnt x i
cnt (mfn j c x)  i = δ j i + cnt x i
cnt (mnu j p)    i = δ j i + cnt p i

-- ★ A12: a flat value has no cell
cnt-flat : ∀ a (x : MV ⌜ a ⌝) i → cnt x i ≡ 0
cnt-flat funit    mone        i = refl
cnt-flat fvoid    ()          i
cnt-flat (fw b)   (mbase x)   i = refl
cnt-flat (a f* b) (mpair x y) i = cong₂ _+_ (cnt-flat a x i) (cnt-flat b y i)
cnt-flat (a f+ b) (minl x)    i = cnt-flat a x i
cnt-flat (a f+ b) (minr y)    i = cnt-flat b y i

Heap : Set
Heap = Id → ℕ

step : Ev → Heap → Heap
step (alloc i) h j = h j + δ i j
step (free i)  h j = h j ∸ δ i j
step (peek i)  h j = h j
step (io _ _ _) h j = h j
step (stp _ _)  h j = h j
step (tmp _)    h j = h j     -- ★ A13: a temporary is not a cell of the run

-- a trace acts on the heap, an event at a time
play : Trace → Heap → Heap
play t h = foldl (λ g x → step x g) h t

-- what an event needs of the heap: a cell allocated is free, one freed or
-- read is live
okPre : Ev → Heap → Set
okPre (alloc i)  h = ∀ j → serial j ≡ serial i → h j ≡ 0   -- ★ D470: no live cell at its serial (one block per serial)
okPre (free i)   h = h i ≡ 1
okPre (peek i)   h = h i ≡ 1
okPre (io _ _ _) h = ⊤
okPre (stp _ _)  h = ⊤
okPre (tmp _)    h = ⊤

-- a legal trace: where the action is defined
OK : Trace → Heap → Set
OK = Along okPre (λ g x → step x g)

-- the laws, from the free monoid's (`Free`)
OK-≼ : ∀ {t′ t h} → t′ ≼ t → OK t h → OK t′ h
OK-≼ = Along-≼

play-++ : ∀ t₁ t₂ h → play (t₁ ++ t₂) h ≡ play t₂ (play t₁ h)
play-++ t₁ t₂ h = foldl-++ (λ g x → step x g) h t₁ t₂

-- ★ B1.2: an op's path touches no cell
op-OK : ∀ {X} {b : T X} {t r} → OpPath b t r → ∀ h → OK t h
op-OK p-ret      h = tt
op-OK (p-call q) h = (tt , op-OK q h)
op-OK p-halt     h = (tt , tt)
op-OK p-cut      h = tt

op-play : ∀ {X} {b : T X} {t r} → OpPath b t r → ∀ h → play t h ≡ h
op-play p-ret      h = refl
op-play (p-call q) h = op-play q h
op-play p-halt     h = refl
op-play p-cut      h = refl

OK-++ : ∀ t₁ t₂ h → OK t₁ h → OK t₂ (play t₁ h) → OK (t₁ ++ t₂) h
OK-++ = Along-++

-- ★ A13: the temporaries do not touch the run's cells
play-weave : ∀ {t ts t′} → Weave tmp t ts t′ → ∀ h → play t′ h ≡ play t h
play-weave = foldl-weave (λ g x → step x g) (λ _ _ → refl)

OK-weave : ∀ {t ts t′} → Weave tmp t ts t′ → ∀ h → OK t h → OK t′ h
OK-weave = Along-weave (λ _ _ → refl) (λ _ _ → tt)

-- legal events keep a heap sound
OK-le1 : ∀ t h → OK t h → (∀ i → h i ≤ 1) → ∀ i → play t h i ≤ 1
OK-le1 []            h ok        le = le
OK-le1 (alloc i ∷ t) h (p , ok) le = OK-le1 t _ ok le′
  where
    +0 : ∀ x → x + 0 ≡ x
    +0 = solve-∀
    at : ∀ j → (d : Dec (i ≡ j)) → h j + δd d ≤ 1
    at j (yes e) = subst (λ y → h y + 1 ≤ 1) e (subst (λ x → x + 1 ≤ 1) (sym (p i refl)) (s≤s z≤n))
    at j (no _)  = subst (_≤ 1) (sym (+0 (h j))) (le j)
    le′ : ∀ j → h j + δ i j ≤ 1
    le′ j = at j (i ≟ᵢ j)
OK-le1 (free i ∷ t)  h (p , ok) le = OK-le1 t _ ok (λ j → ≤-trans (m∸n≤m (h j) (δ i j)) (le j))
OK-le1 (peek i ∷ t)  h (p , ok) le = OK-le1 t _ ok le
OK-le1 (io _ _ _ ∷ t) h (_ , ok) le = OK-le1 t _ ok le
OK-le1 (stp _ _ ∷ t)  h (_ , ok) le = OK-le1 t _ ok le
OK-le1 (tmp _ ∷ t)    h (_ , ok) le = OK-le1 t _ ok le

-- ★ D471: the serials a trace frees (its blocks the image may free)

-- ★ D470: one live cell per serial — the image's blocks are by serial, so a
-- free's framing needs that no other held cell shares the freed one's
SerU : Heap → Set
SerU h = ∀ i j → 1 ≤ h i → 1 ≤ h j → serial i ≡ serial j → i ≡ j

private
  -- a cell live after an alloc of `a`: `a`, or live before
  born-or : ∀ (a : Id) (h : Heap) j → 1 ≤ h j + δ a j → (a ≡ j) ⊎ (1 ≤ h j)
  born-or a h j p = by (a ≟ᵢ j) p
    where
      by : (d : Dec (a ≡ j)) → 1 ≤ h j + δd d → (a ≡ j) ⊎ (1 ≤ h j)
      by (yes e) _ = inj₁ e
      by (no _)  q = inj₂ (subst (1 ≤_) (+0′ (h j)) q)
        where +0′ : ∀ x → x + 0 ≡ x
              +0′ = solve-∀

  ser-alloc : ∀ (a : Id) (h : Heap) → okPre (alloc a) h → SerU h → SerU (step (alloc a) h)
  ser-alloc a h ok u i j pi pj e = by (born-or a h i pi) (born-or a h j pj)
    where
      dead : ∀ {x} → 1 ≤ h x → serial x ≡ serial a → ⊥
      dead {x} l ex = 1≰0 (subst (1 ≤_) (ok x ex) l)
        where 1≰0 : ¬ (1 ≤ 0)
              1≰0 ()
      by : (a ≡ i) ⊎ (1 ≤ h i) → (a ≡ j) ⊎ (1 ≤ h j) → i ≡ j
      by (inj₁ ai) (inj₁ aj) = trans (sym ai) aj
      by (inj₁ refl) (inj₂ lj) = ⊥-elim (dead lj (sym e))
      by (inj₂ li) (inj₁ refl) = ⊥-elim (dead li e)
      by (inj₂ li) (inj₂ lj) = u i j li lj e

-- ★ legal events keep one live cell per serial
OK-ser : ∀ t h → OK t h → SerU h → SerU (play t h)
OK-ser []             h ok        u = u
OK-ser (alloc a ∷ t)  h (p , ok) u = OK-ser t _ ok (ser-alloc a h p u)
OK-ser (free a ∷ t)   h (p , ok) u = OK-ser t _ ok (λ i j pi pj → u i j (≤-trans pi (m∸n≤m (h i) (δ a i))) (≤-trans pj (m∸n≤m (h j) (δ a j))))
OK-ser (peek _ ∷ t)   h (_ , ok) u = OK-ser t _ ok u
OK-ser (io _ _ _ ∷ t) h (_ , ok) u = OK-ser t _ ok u
OK-ser (stp _ _ ∷ t)  h (_ , ok) u = OK-ser t _ ok u
OK-ser (tmp _ ∷ t)    h (_ , ok) u = OK-ser t _ ok u

-- ★ D471: a cell live after a legal trace was allocated in it, or was live
-- before and its block is none the trace frees (one live cell per serial)

record Pre (h : Heap) (n : ℕ) {A} (v : MV A) (r : Heap) : Set where
  field
    le1   : ∀ i → h i ≤ 1
    above : ∀ i → n ≤ serial i → h i ≡ 0
    sub   : ∀ i → cnt v i + r i ≤ h i
open Pre

private
  +0 : ∀ x → x + 0 ≡ x
  +0 = solve-∀
  assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  assoc = solve-∀
  comm : ∀ a b → a + b ≡ b + a
  comm = solve-∀

  -- two exchanges in a row are one
  chain : ∀ P U H₁ W V H → P + U ≡ H₁ + W → H₁ + V ≡ H + U → P + V ≡ H + W
  chain P U H₁ W V H e₁ e₂ = cancelʳ U (begin′)
    where
      r1 : ∀ P V U → (P + V) + U ≡ (P + U) + V
      r1 = solve-∀
      r2 : ∀ H₁ W V → (H₁ + W) + V ≡ (H₁ + V) + W
      r2 = solve-∀
      r3 : ∀ H U W → (H + U) + W ≡ (H + W) + U
      r3 = solve-∀
      begin′ : (P + V) + U ≡ (H + W) + U
      begin′ = trans (r1 P V U) (trans (cong (_+ V) e₁) (trans (r2 H₁ W V) (trans (cong (_+ W) e₂) (r3 H U W))))

  -- the halves of a pair, exchanged one after the other
  chain⊗ : ∀ P B H₁ B′ A H A′ → P + B ≡ H₁ + B′ → H₁ + A ≡ H + A′ → P + (A + B) ≡ H + (A′ + B′)
  chain⊗ P B H₁ B′ A H A′ e₁ e₂ =
    trans (r1 P A B) (trans (cong (_+ A) e₁) (trans (r2 H₁ B′ A) (trans (cong (_+ B′) e₂) (r3 H A′ B′))))
    where
      r1 : ∀ P A B → P + (A + B) ≡ (P + B) + A
      r1 = solve-∀
      r2 : ∀ H₁ B′ A → (H₁ + B′) + A ≡ (H₁ + A) + B′
      r2 = solve-∀
      r3 : ∀ H A′ B′ → (H + A′) + B′ ≡ H + (A′ + B′)
      r3 = solve-∀

  -- what an exchange leaves of the frame
  post-sub : ∀ P V H W R → P + V ≡ H + W → V + R ≤ H → W + R ≤ P
  post-sub P V H W R e le =
    ≤-cancelʳ V (subst ((W + R) + V ≤_) (trans (comm W H) (sym e)) (subst (_≤ W + H) (r W R V) (≤-+ˡ′ W le)))
    where
      r : ∀ W R V → W + (V + R) ≡ (W + R) + V
      r = solve-∀
      ≤-+ˡ′ : ∀ {a b} c → a ≤ b → c + a ≤ c + b
      ≤-+ˡ′ zero    le = le
      ≤-+ˡ′ (suc c) le = s≤s (≤-+ˡ′ c le)

-- every fresh id comes from the counter
copy-mono : ∀ {A} (v : MV A) n → n ≤ fst (snd (copy v n))
copy-mono mone n = ≤-refl
copy-mono (mpair a b) n = ≤-trans (copy-mono a n) (copy-mono b (fst (snd (copy a n))))
copy-mono (minl a) n = copy-mono a n
copy-mono (minr b) n = copy-mono b n
copy-mono (mbase x) n = ≤-refl
copy-mono (mmu i v) n = ≤-trans (copy-mono v n) (n≤1+n (fst (snd (copy v n))))
copy-mono (mct x) n = copy-mono x n
copy-mono (mfn i c x) n = ≤-trans (copy-mono x n) (n≤1+n (fst (snd (copy x n))))
copy-mono (mnu i p) n = ≤-trans (copy-mono p n) (n≤1+n (fst (snd (copy p n))))

copy-below : ∀ {A} (v : MV A) n i → fst (snd (copy v n)) ≤ serial i → cnt (fst (copy v n)) i ≡ 0
copy-below mone n i le = refl
copy-below (mpair a b) n i le =
  let n₁ = fst (snd (copy a n))
  in cong₂ _+_ (copy-below a n i (≤-trans (copy-mono b n₁) le)) (copy-below b n₁ i le)
copy-below (minl a) n i le = copy-below a n i le
copy-below (minr b) n i le = copy-below b n i le
copy-below (mbase x) n i le = refl
copy-below (mmu j v) n i le = cong₂ _+_ (δ-fresh le) (copy-below v n i (≤-trans (n≤1+n (fst (snd (copy v n)))) le))
copy-below (mct x) n i le = copy-below x n i le
copy-below (mfn j c x) n i le = cong₂ _+_ (δ-fresh le) (copy-below x n i (≤-trans (n≤1+n (fst (snd (copy x n)))) le))
copy-below (mnu j p) n i le = cong₂ _+_ (δ-fresh le) (copy-below p n i (≤-trans (n≤1+n (fst (snd (copy p n)))) le))

-- one allocated cell, at the counter, onto a heap empty from the counter on
private
  alloc-above : ∀ k n (h : Heap) → (∀ i → n ≤ serial i → h i ≡ 0) → ∀ i → suc n ≤ serial i → step (alloc (k , n)) h i ≡ 0
  alloc-above k n h ab i le = trans (cong (h i +_) (δ-fresh le)) (trans (+0 (h i)) (ab i (≤-trans (n≤1+n n) le)))

  alloc-eq : ∀ j (h : Heap) (V : Heap) (P : Heap) → (∀ i → P i ≡ step (alloc j) h i + V i)
           → ∀ i → P i ≡ h i + (δ j i + V i)
  alloc-eq j h V P e i = trans (e i) (assoc (h i) (δ j i) (V i))

  -- ★ B1.4 (post-order copy): a cell allocated after its contents' events
  rearr : ∀ a b c → (a + b) + c ≡ a + (c + b)
  rearr = solve-∀

  cell-ok : ∀ j (t : Trace) (h V : Heap) → OK t h → (∀ i → play t h i ≡ h i + V i)
          → (∀ x → serial x ≡ serial j → h x ≡ 0) → (∀ x → serial x ≡ serial j → V x ≡ 0)
          → OK (t ++ alloc j ∷ []) h × (∀ i → play (t ++ alloc j ∷ []) h i ≡ h i + (δ j i + V i))
  cell-ok j t h V ok eq hj Vj =
    ( OK-++ t (alloc j ∷ []) h ok ((λ x e → trans (eq x) (cong₂ _+_ (hj x e) (Vj x e))) , tt)
    , λ i → trans (cong (λ x → x i) (play-++ t (alloc j ∷ []) h))
                  (trans (cong (_+ δ j i) (eq i)) (rearr (h i) (V i) (δ j i))) )

-- `dup`'s copy: legal, and it adds exactly the copy's cells
copy-ok : ∀ {A} (v : MV A) n (h : Heap) → (∀ i → n ≤ serial i → h i ≡ 0)
        → OK (snd (snd (copy v n))) h × (∀ i → play (snd (snd (copy v n))) h i ≡ h i + cnt (fst (copy v n)) i)
copy-ok mone n h ab = (tt , λ i → sym (+0 (h i)))
copy-ok (mpair a b) n h ab =
  let (a' , n₁ , t₁) = copy a n
      (b' , n₂ , t₂) = copy b n₁
      (oka , eqa) = copy-ok a n h ab
      ab₁ : ∀ i → n₁ ≤ serial i → play t₁ h i ≡ 0
      ab₁ i le = trans (eqa i) (cong₂ _+_ (ab i (≤-trans (copy-mono a n) le)) (copy-below a n i le))
      (okb , eqb) = copy-ok b n₁ (play t₁ h) ab₁
  in ( OK-++ t₁ t₂ h oka okb
     , λ i → trans (cong (λ x → x i) (play-++ t₁ t₂ h)) (trans (eqb i) (trans (cong (_+ cnt b' i) (eqa i)) (assoc (h i) (cnt a' i) (cnt b' i)))))
copy-ok (minl a) n h ab = copy-ok a n h ab
copy-ok (minr b) n h ab = copy-ok b n h ab
copy-ok (mbase x) n h ab = (tt , λ i → sym (+0 (h i)))
copy-ok (mmu {F} j v) n h ab =
  let (v' , n₁ , t₁) = copy v n
      (ok , eq) = copy-ok v n h ab
  in cell-ok (szμ F , n₁) t₁ h (cnt v') ok eq (λ y e → ab y (≤-trans (copy-mono v n) (≤-reflexive (sym e)))) (λ y e → copy-below v n y (≤-reflexive (sym e)))
copy-ok (mct x) n h ab = copy-ok x n h ab
copy-ok (mfn {X = X} j c x) n h ab =
  let (x' , n₁ , t₁) = copy x n
      (ok , eq) = copy-ok x n h ab
  in cell-ok (szc X , n₁) t₁ h (cnt x') ok eq (λ y e → ab y (≤-trans (copy-mono x n) (≤-reflexive (sym e)))) (λ y e → copy-below x n y (≤-reflexive (sym e)))
copy-ok (mnu {F} {S} j p) n h ab =
  let (p' , n₁ , t₁) = copy p n
      (ok , eq) = copy-ok p n h ab
  in cell-ok (szν F S , n₁) t₁ h (cnt p') ok eq (λ y e → ab y (≤-trans (copy-mono p n) (≤-reflexive (sym e)))) (λ y e → copy-below p n y (≤-reflexive (sym e)))

-- freeing one live cell `j` whose contents count `V`
free-step : ∀ j (V : Heap) (h r : Heap) → (∀ i → h i ≤ 1) → (∀ i → (δ j i + V i) + r i ≤ h i)
          → h j ≡ 1 × (∀ i → step (free j) h i ≤ 1) × (∀ i → V i + r i ≤ step (free j) h i)
            × (∀ i → step (free j) h i + δ j i ≡ h i)
free-step j V h r le sb =
  ( ≤-antisym (le j) (≤-trans one≤ (sb j))
  , (λ i → ≤-trans (m∸n≤m (h i) (δ j i)) (le i))
  , (λ i → sub-le (δ j i) (subst (_≤ h i) (assoc (δ j i) (V i) (r i)) (sb i)))
  , (λ i → m∸n+n≡m (≤-trans (m≤m+n (δ j i) (V i + r i)) (subst (_≤ h i) (assoc (δ j i) (V i) (r i)) (sb i)))) )
  where
    one≤ : 1 ≤ (δ j j + V j) + r j
    one≤ = subst (λ x → 1 ≤ (x + V j) + r j) (sym (δ-same j)) (s≤s z≤n)

-- freeing a cell after freeing what it holds
free-cell : ∀ j (V : Heap) (t : Trace) (h r : Heap) → (∀ i → h i ≤ 1) → (∀ i → (δ j i + V i) + r i ≤ h i)
          → (∀ h′ → (∀ i → h′ i ≤ 1) → (∀ i → V i + r i ≤ h′ i) → OK t h′ × (∀ i → play t h′ i + V i ≡ h′ i))
          → OK (free j ∷ t) h × (∀ i → play (free j ∷ t) h i + (δ j i + V i) ≡ h i)
free-cell j V t h r le sb ih =
  let (hj , le′ , sb′ , back) = free-step j V h r le sb
      (ok , eq) = ih (step (free j) h) le′ sb′
  in ((hj , ok) , λ i → trans (r1 (play t (step (free j) h) i) (V i) (δ j i)) (trans (cong (_+ δ j i) (eq i)) (back i)))
  where r1 : ∀ P V D → P + (D + V) ≡ (P + V) + D
        r1 = solve-∀

-- `drop`'s frees: legal, and they remove exactly the value's cells
free-ok : ∀ {A} (v : MV A) (h r : Heap) → (∀ i → h i ≤ 1) → (∀ i → cnt v i + r i ≤ h i)
        → OK (freeAll v) h × (∀ i → play (freeAll v) h i + cnt v i ≡ h i)
free-ok mone h r le sb = (tt , λ i → +0 (h i))
free-ok (mpair a b) h r le sb =
  let (oka , eqa) = free-ok a h (λ i → cnt b i + r i) le (λ i → subst (_≤ h i) (assoc (cnt a i) (cnt b i) (r i)) (sb i))
      (okb , eqb) = free-ok b (play (freeAll a) h) r (OK-le1 (freeAll a) h oka le)
                      (λ i → ≤-cancelʳ (cnt a i)
                               (subst (λ x → (cnt b i + r i) + cnt a i ≤ x) (sym (eqa i))
                                  (subst (_≤ h i) (r2 (cnt a i) (cnt b i) (r i)) (sb i))))
  in ( OK-++ (freeAll a) (freeAll b) h oka okb
     , λ i → trans (cong (λ x → x i + (cnt a i + cnt b i)) (play-++ (freeAll a) (freeAll b) h))
               (trans (r3 (play (freeAll b) (play (freeAll a) h) i) (cnt a i) (cnt b i))
                 (trans (cong (_+ cnt a i) (eqb i)) (eqa i))) )
  where r2 : ∀ A B R → (A + B) + R ≡ (B + R) + A
        r2 = solve-∀
        r3 : ∀ P A B → P + (A + B) ≡ (P + B) + A
        r3 = solve-∀
free-ok (minl a) h r le sb = free-ok a h r le sb
free-ok (minr b) h r le sb = free-ok b h r le sb
free-ok (mbase x) h r le sb = (tt , λ i → +0 (h i))
free-ok (mmu j v) h r le sb = free-cell j (cnt v) (freeAll v) h r le sb (λ h′ le′ sb′ → free-ok v h′ r le′ sb′)
free-ok (mct x) h r le sb = free-ok x h r le sb
free-ok (mfn j c x) h r le sb = free-cell j (cnt x) (freeAll x) h r le sb (λ h′ le′ sb′ → free-ok x h′ r le′ sb′)
free-ok (mnu j p) h r le sb = free-cell j (cnt p) (freeAll p) h r le sb (λ h′ le′ sb′ → free-ok p h′ r le′ sb′)

-- ★ D424/D425: a tagged layer holds exactly the cells it held
cnt-tag : ∀ {l X} F (x : MV (LF∙ F X)) i → cnt (tag {l} F x) i ≡ cnt x i
cnt-tag Idf      x            i = refl
cnt-tag Kone     x            i = refl
cnt-tag Kzero    ()
cnt-tag (Kb b)   x            i = refl
cnt-tag (Kμ G)   x            i = refl
cnt-tag (G ⊕f H) (minl x)     i = cnt-tag G x i
cnt-tag (G ⊕f H) (minr x)     i = cnt-tag H x i
cnt-tag (G ⊗f H) (mpair x x′) i = cong₂ _+_ (cnt-tag G x i) (cnt-tag H x′ i)

Below : ∀ {A} → MV A → ℕ → Set
Below v n = ∀ i → n ≤ serial i → cnt v i ≡ 0


mono-map : ∀ {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n y n′ t} → RunMap ds F alg e G x n (gives y n′) t → n ≤ n′
below-map : ∀ {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n y n′ t} → RunMap ds F alg e G x n (gives y n′) t → Below x n → Below y n′
-- ★ D520: a lent layer's results come from runs on a unit: below their counter, whatever is lent
mono-mapB : ∀ {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n y n′ t} → RunMapB ds F p alg e G x n (gives y n′) t → n ≤ n′
below-mapB : ∀ {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n y n′ t} → RunMapB ds F p alg e G x n (gives y n′) t → Below y n′

mono-leaf : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Leaf ds f e v n w n′ t → n ≤ n′
mono-leaf (lf-dup {v = v} {n}) = copy-mono v n
mono-leaf lf-drop  = ≤-refl
mono-leaf lf-In    = n≤1+n _
mono-leaf lf-Outμ  = ≤-refl
mono-leaf (lf-copy {e = e} {n}) = copy-mono e n
mono-leaf lf-lam   = n≤1+n _
mono-leaf lf-lamω  = n≤1+n _
mono-leaf lf-lamωᶜ = n≤1+n _
mono-leaf lf-unf   = n≤1+n _

mono : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Run ds f e v n (gives w n′) t → n ≤ n′
mono (r-move _)   = ≤-refl
mono (r-leaf l)   = mono-leaf l
mono (r-view _ r) = mono r
mono (r-call _ r) = mono r
mono (r-∘ rg (go-on rf))   = ≤-trans (mono rg) (mono rf)
mono (r-⊗ rf (go-on (fm-gives rg)))   = ≤-trans (mono rf) (mono rg)
mono (r-cata w rm (go-on ra)) = ≤-trans (mono-map rm) (mono ra)
mono (r-cata-reuse rm (go-on (fm-gives rg))) = ≤-trans (mono-map rm) (mono rg)
mono (r-bcata rm (go-on ra)) = ≤-trans (mono-mapB rm) (mono ra)
mono (r-lend (fm-gives r))    = mono r
mono (r-op _)      = ≤-refl
mono (r-iter r (go-on done))    = mono r
mono (r-iter r (go-on (again rn))) = ≤-trans (mono r) (mono rn)
mono (r-tmp r w p)      = mono r

mono-map (m-id r)      = mono r
mono-map m-one         = ≤-refl
mono-map m-b           = ≤-refl
mono-map m-μ           = ≤-refl
mono-map (m-inl (fm-gives r))     = mono-map r
mono-map (m-inr (fm-gives r))     = mono-map r
mono-map (m-pair r (go-on (fm-gives r′))) = ≤-trans (mono-map r) (mono-map r′)

mono-mapB (b-id r)      = mono r
mono-mapB b-one         = ≤-refl
mono-mapB b-b           = ≤-refl
mono-mapB b-μ           = ≤-refl
mono-mapB (b-inl (fm-gives r))     = mono-mapB r
mono-mapB (b-inr (fm-gives r))     = mono-mapB r
mono-mapB (b-pair r (go-on (fm-gives r′))) = ≤-trans (mono-mapB r) (mono-mapB r′)

-- ★ D508: a move keeps the value's cells
cnt-mv : ∀ {E A B} {f : Tm Γ E A B} {v w} → Move f v w → ∀ i → cnt v i ≡ cnt w i
cnt-mv mv-id i = refl
cnt-mv (mv-ρ {a = a}) i = +0 (cnt a i)
cnt-mv (mv-ρ⁻ {a = a}) i = sym (+0 (cnt a i))
cnt-mv mv-λ i = refl
cnt-mv mv-λ⁻ i = refl
cnt-mv (mv-α {a = a} {b} {c}) i = assoc (cnt a i) (cnt b i) (cnt c i)
cnt-mv (mv-α⁻ {a = a} {b} {c}) i = sym (assoc (cnt a i) (cnt b i) (cnt c i))
cnt-mv (mv-swap {a = a} {b}) i = comm (cnt a i) (cnt b i)
cnt-mv mv-inl i = refl
cnt-mv mv-inr i = refl
cnt-mv mv-dist₁ i = refl
cnt-mv mv-dist₂ i = refl
cnt-mv (mv-clo {F = F} {x = x}) i = sym (cnt-tag F x i)
cnt-mv mv-const i = refl

below-leaf : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Leaf ds f e v n w n′ t → Below v n → Below w n′
below-leaf (lf-dup {v = v} {n}) b i le = cong₂ _+_ (b i (≤-trans (copy-mono v n) le)) (copy-below v n i le)
below-leaf lf-drop b i le = refl
below-leaf (lf-In {n = n}) b i le = cong₂ _+_ (δ-fresh le) (b i (≤-trans (n≤1+n n) le))
below-leaf (lf-Outμ {v = v} {i = j}) b i le = +≡0ʳ (δ j i) (cnt v i) (b i le)
below-leaf (lf-copy {e = e} {n}) b = copy-below e n
below-leaf (lf-lam {n = n}) b i le = cong₂ _+_ (δ-fresh le) (b i (≤-trans (n≤1+n n) le))
below-leaf (lf-lamω {n = n}) b i le = cong₂ _+_ (δ-fresh le) (b i (≤-trans (n≤1+n n) le))
below-leaf (lf-lamωᶜ {n = n}) b i le = cong₂ _+_ (δ-fresh le) (b i (≤-trans (n≤1+n n) le))
below-leaf (lf-unf {n = n}) b i le = cong₂ _+_ (δ-fresh le) (b i (≤-trans (n≤1+n n) le))

-- a view or a call allocates nothing: what its sub-run is given is below where its argument was
below-view : ∀ {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀ n}
           → View f e v g e′ v′ t₀ → Below v n → Below v′ n
below-view vw-case₁ b = b
below-view vw-case₂ b = b
below-view vw-lift b = b
below-view vw-fst b = b
below-view vw-snd b = b
below-view vw-caseE₁ b = b
below-view vw-caseE₂ b = b
below-view vw-out b = b

below-call : ∀ {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀ n}
           → Call ds f e v ds′ g e′ v′ t₀ → Below v n → Below v′ n
below-call (cl-app _) b = b
below-call (cl-bapp _) b = b
below-call (cl-ev {i = j} {x} {a}) b k le =
  cong₂ _+_ (+≡0ʳ (δ j k) (cnt x k) (+≡0ˡ (δ j k + cnt x k) (cnt a k) (b k le)))
            (+≡0ʳ (δ j k + cnt x k) (cnt a k) (b k le))
below-call cl-bev b = b
below-call cl-bevᶜ b = b
below-call (cl-evωᶜ {i = j} {x} {a}) b k le =
  cong₂ _+_ (+≡0ʳ (δ j k) (cnt x k) (+≡0ˡ (δ j k + cnt x k) (cnt a k) (b k le)))
            (+≡0ʳ (δ j k + cnt x k) (cnt a k) (b k le))
below-call (cl-evω {i = j} {x} {a}) b k le =
  cong₂ _+_ (+≡0ʳ (δ j k) (cnt x k) (+≡0ˡ (δ j k + cnt x k) (cnt a k) (b k le)))
            (+≡0ʳ (δ j k + cnt x k) (cnt a k) (b k le))
below-call (cl-nout {i = j} {p}) b k le = +≡0ʳ (δ j k) (cnt p k) (b k le)

below : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Run ds f e v n (gives w n′) t → Below v n → Below w n′
below (r-move π) b i le = trans (sym (cnt-mv π i)) (b i le)
below (r-leaf l) b = below-leaf l b
below (r-view vw r) b = below r (below-view vw b)
below (r-call c r) b = below r (below-call c b)
below (r-∘ rg (go-on rf)) b = below rf (below rg b)
below (r-⊗ {a = a} {c = c} rf (go-on (fm-gives rg))) b i le =
  cong₂ _+_ (below rf (λ j l → +≡0ˡ (cnt a j) (cnt c j) (b j l)) i (≤-trans (mono rg) le))
            (below rg (λ j l → +≡0ʳ (cnt a j) (cnt c j) (b j (≤-trans (mono rf) l))) i le)
below (r-cata {i = j} {v} w rm (go-on ra)) b = below ra (below-map rm (λ i le → +≡0ʳ (δ j i) (cnt v i) (b i le)))
below (r-cata-reuse {i = j} {v} rm (go-on (fm-gives rg))) b i le =
  cong₂ _+_ (+≡0ˡ (δ j i) (cnt v i) (b i (≤-trans (≤-trans (mono-map rm) (mono rg)) le)))
            (below rg (below-map rm (λ k l → +≡0ʳ (δ j k) (cnt v k) (b k l))) i le)
below (r-bcata rm (go-on ra)) b = below ra (below-mapB rm)
below (r-lend {x = x} {a} (fm-gives r)) b i le =
  cong₂ _+_ (+≡0ˡ (cnt x i) (cnt a i) (b i (≤-trans (mono r) le)))
            (below r (λ j l → +≡0ʳ (cnt x j) (cnt a j) (b j l)) i le)
below (r-op {s = s} {y = y} _) b i le = cnt-flat (scod s) (mvF (scod s) y) i
below (r-iter r (go-on done)) b = below r b
below (r-iter r (go-on (again rn))) b = below rn (below r b)
below (r-tmp r w p) b = below r b

below-map (m-id r) b = below r b
below-map m-one b = b
below-map m-b b = b
below-map m-μ b = b
below-map (m-inl (fm-gives r)) b = below-map r b
below-map (m-inr (fm-gives r)) b = below-map r b
below-map (m-pair {x = x} {x′} r (go-on (fm-gives r′))) b i le =
  cong₂ _+_ (below-map r (λ j l → +≡0ˡ (cnt x j) (cnt x′ j) (b j l)) i (≤-trans (mono-map r′) le))
            (below-map r′ (λ j l → +≡0ʳ (cnt x j) (cnt x′ j) (b j (≤-trans (mono-map r) l))) i le)

below-mapB (b-id r) = below r (λ i le → refl)
below-mapB b-one i le = refl
below-mapB (b-b {x = mbase _}) i le = refl
below-mapB b-μ i le = refl
below-mapB (b-inl (fm-gives r)) = below-mapB r
below-mapB (b-inr (fm-gives r)) = below-mapB r
below-mapB (b-pair r (go-on (fm-gives r′))) i le = cong₂ _+_ (below-mapB r i (≤-trans (mono-mapB r′) le)) (below-mapB r′ i le)

pre-below : ∀ {h n A} {v : MV A} {r} → Pre h n v r → Below v n
pre-below {h} {v = v} {r} pre i le = +≡0ˡ (cnt v i) (r i) (≤0 (subst (cnt v i + r i ≤_) (above pre i le) (sub pre i)))

-- after a run, the same precondition holds of the output, at the new counter
post-gen : ∀ {A B} {v : MV A} {w : MV B} {n n′ t h r} → n ≤ n′ → (Below v n → Below w n′)
         → Pre h n v r → OK t h → (∀ i → play t h i + cnt v i ≡ h i + cnt w i) → Pre (play t h) n′ w r
post-gen {v = v} {w} {n} {n′} {t} {h} {r} mn bl pre ok eq = record
  { le1   = OK-le1 t h ok (le1 pre)
  ; above = λ i le →
      let n≤i = ≤-trans mn le
          e   = eq i
          e′  = trans (sym (+0 (play t h i)))
                  (trans (cong (play t h i +_) (sym (pre-below pre i n≤i)))
                    (trans e (cong₂ _+_ (above pre i n≤i) (bl (pre-below pre) i le))))
      in e′
  ; sub   = λ i → post-sub (play t h i) (cnt v i) (h i) (cnt w i) (r i) (eq i) (sub pre i) }

post : ∀ {E A B} {f : Tm Γ E A B} {e v w n n′ t h r} → Run ds f e v n (gives w n′) t → Pre h n v r → OK t h
     → (∀ i → play t h i + cnt v i ≡ h i + cnt w i) → Pre (play t h) n′ w r
post {t = t} run = post-gen {t = t} (mono run) (below run)

-- A2: a lent value's cells are in the frame (someone else owns them, and the
-- run does not touch the frame), so they stay live, and every `peek` is legal
Lent : ∀ {E} → MV E → Heap → Set
Lent e r = ∀ i → 1 ≤ cnt e i → 1 ≤ r i

-- nothing lent: a run that reads nothing
lent₀ : ∀ {r} → Lent mone r
lent₀ i ()

-- what is lent already, and the value a scope lends beside it: both are in
-- the frame of the scope's body
lent-pair : ∀ {E X} (e : MV E) (x : MV X) {r : Heap} → Lent e r → Lent (mpair e x) (λ i → cnt x i + r i)
lent-pair e x {r} lent i p = split (cnt e i) (lent i) p
  where
    split : ∀ m {k q} → (1 ≤ m → 1 ≤ q) → 1 ≤ m + k → 1 ≤ k + q
    split zero    {k} {q} f l = ≤-trans l (m≤m+n k q)
    split (suc m) {k} {q} f l = ≤-trans (f (s≤s z≤n)) (m≤n+m q k)

peek-live : ∀ {h n A E} {a : MV A} {e : MV E} {r} → Pre h n a r → Lent e r → ∀ i → 1 ≤ cnt e i → h i ≡ 1
peek-live {a = a} {r = r} pre lent i p =
  ≤-antisym (le1 pre i) (≤-trans (≤-trans (lent i p) (m≤n+m (r i) (cnt a i))) (sub pre i))

-- what a run claims of the heap, by how it ended: if it gives a value, the
-- value's cells replace the input's `V`; if it stopped, only legality is
-- claimed (what is live at an exit stays, the user's exception, 2026-11-08)
Post : ∀ {B} → Trace → Heap → Heap → Outcome B → Set
Post t h V (gives w n′) = ∀ i → play t h i + V i ≡ h i + cnt w i
Post t h V (stop _)     = ⊤

-- two steps in a row
seqP : ∀ {B} (o : Outcome B) t₁ t₂ h (V U : Heap)
     → (∀ i → play t₁ h i + V i ≡ h i + U i) → Post t₂ (play t₁ h) U o → Post (t₁ ++ t₂) h V o
seqP (stop _)     t₁ t₂ h V U e₁ e₂ = tt
seqP (gives w n′) t₁ t₂ h V U e₁ e₂ i =
  trans (cong (λ z → z i + V i) (play-++ t₁ t₂ h))
        (chain (play t₂ (play t₁ h) i) (U i) (play t₁ h i) (cnt w i) (V i) (h i) (e₂ i) (e₁ i))

-- a cell freed first
freeP : ∀ {B} (o : Outcome B) j t (h V : Heap)
      → (∀ i → step (free j) h i + δ j i ≡ h i) → Post t (step (free j) h) V o
      → Post (free j ∷ t) h (λ i → δ j i + V i) o
freeP (stop _)     j t h V back p = tt
freeP (gives w n′) j t h V back p i =
  trans (r8 (play t (step (free j) h) i) (δ j i) (V i))
    (trans (cong (_+ δ j i) (p i))
      (trans (r9 (step (free j) h i) (cnt w i) (δ j i)) (cong (_+ cnt w i) (back i))))
  where r8 : ∀ P D V → P + (D + V) ≡ (P + V) + D
        r8 = solve-∀
        r9 : ∀ H W D → (H + W) + D ≡ (H + D) + W
        r9 = solve-∀

-- a cell read first
peekP : ∀ {B} (o : Outcome B) j t (h V : Heap) → Post t h V o → Post (peek j ∷ t) h V o
peekP (stop _)     j t h V p = tt
peekP (gives w n′) j t h V p = p

-- the same input, written differently
postV : ∀ {B} (o : Outcome B) t h {V V′ : Heap} → (∀ i → V i ≡ V′ i) → Post t h V o → Post t h V′ o
postV (stop _)     t h e p   = tt
postV (gives w n′) t h e p i = trans (cong (play t h i +_) (sym (e i))) (p i)

-- ★ A13: the same claim with temporaries woven in
post-weave : ∀ {B} (o : Outcome B) {t ts t′} → Weave tmp t ts t′ → ∀ h V → Post t h V o → Post t′ h V o
post-weave (stop _)     w h V p = tt
post-weave (gives u n′) w h V p = subst (λ z → ∀ i → z i + V i ≡ h i + cnt u i) (sym (play-weave w h)) p

