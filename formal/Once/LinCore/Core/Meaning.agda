-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Core.Meaning (was `NbEPLinCore`, T4b) — THE LINEAR CORE'S MEANING (plan 0.146; D422).
--
-- The core itself (its types, values and terms) is `Once.LinCore.Core.Syntax`, at the
-- target's numerics alone (D459: what is compiled sees no Interpretation).
-- Here, at the pure FFI answers too: a SigOp means its contract's block
-- (`opF`/`opB`, `DenotTrace.sigOpT`), a term its computation in `T∞` (`Lᶜ`,
-- `Sem`), and a program's table the functions its bodies mean (`⟦_⟧D`).
--
-- `--safe --guardedness`, no sized types, no postulates, no holes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Word using (Carrier)
open import Once.Spec.Type using (Type)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.Denotation.DenotTrace using (sigOpT)

module Once.LinCore.Core.Meaning (fmt : TargetNum) (ans : FFIAnswers) where

-- D459: the core's syntax and values (`Core`) take the numerics only
open import Once.LinCore.Core.Syntax fmt
open import Once.IR.Semantics.Trace using (T; ret)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞; iter∞)
open import Once.LinCore.CoreOpt.Rewrite fmt using (WalkV; wv-L; wv-N; wv-no; walkV)
open Sg using (gr; env; dom; cod)
open Sig using (info)
open Nuᵐ using (outν)

-- ★ B1.2: a SigOp means its contract's BLOCK (`DenotTrace.sigOpT`, as
-- `evalᴰ`'s `SigOp` clause): a pure op returns with no event, an emitting or
-- answering one calls, a halting one halts
opF : (s : Sig) → ⟦ sdom s ⟧f → T ⟦ scod s ⟧f
opF s x = fmapT (fromV (SigOpInfo.conB (info s)))
                (sigOpT fmt ans (info s) (toV (SigOpInfo.baseA (info s)) x))

-- the same, on the core's values
opB : (s : Sig) → ⟦ ⌜ sdom s ⌝ ⟧ → T ⟦ ⌜ scod s ⌝ ⟧
opB s x = fmapT (fromF (scod s)) (opF s (toF (sdom s) x))

------------------------------------------------------------------------
-- 5½. (plan 0.159 M-Acc) A LIST WALK, by its parts' meanings: `mn` the nil part's (at the unit and the
-- accumulator), `ms` the cons part's (at the head and the accumulator). The round opens the list's layer:
-- at nil it is done with the nil part's answer, at a node it goes round again with the tail, untouched,
-- and the accumulator the cons part gave (`Syntax.k-roundL`'s constructors, read through). The walk is
-- the loop of rounds, by the list's induction (a finite block: `Syntax.k-walkL`).
------------------------------------------------------------------------

-- a list of words (`Kone ⊕f (Kb b ⊗f Idf)`)
roundL : ∀ {b} {A B : Set} → (⊤ × A → T B) → ((⟦ Bt b ⟧ × ⊤) × A → T A) → A
       → FS (Kone ⊕f (Kb b ⊗f Idf)) (Mu (Kone ⊕f (Kb b ⊗f Idf))) → T (B ⊎ (Mu (Kone ⊕f (Kb b ⊗f Idf)) × A))
roundL mn ms a (inj₁ u)       = fmapT inj₁ (mn (u , a))
roundL mn ms a (inj₂ (h , t)) = fmapT inj₂ (fmapT (t ,_) (ms ((h , tt) , a)))

walkL : ∀ {b} {A B : Set} → (⊤ × A → T B) → ((⟦ Bt b ⟧ × ⊤) × A → T A) → Mu (Kone ⊕f (Kb b ⊗f Idf)) → A → T B
walkL mn ms (inμ (inj₁ u))       a = mn (u , a)
walkL mn ms (inμ (inj₂ (h , t))) a = bindT (ms ((h , tt) , a)) (walkL mn ms t)

-- a counter (`Kone ⊕f Idf`)
roundN : ∀ {A B : Set} → (⊤ × A → T B) → (⊤ × A → T A) → A → FS (Kone ⊕f Idf) (Mu (Kone ⊕f Idf)) → T (B ⊎ (Mu (Kone ⊕f Idf) × A))
roundN mn ms a (inj₁ u) = fmapT inj₁ (mn (u , a))
roundN mn ms a (inj₂ t) = fmapT inj₂ (fmapT (t ,_) (ms (tt , a)))

walkN : ∀ {A B : Set} → (⊤ × A → T B) → (⊤ × A → T A) → Mu (Kone ⊕f Idf) → A → T B
walkN mn ms (inμ (inj₁ u)) a = mn (u , a)
walkN mn ms (inμ (inj₂ t)) a = bindT (ms (tt , a)) (walkN mn ms t)

-- ★ (plan 0.159 M-Acc, decision (a) 2026-12-15) A LOOP AT WALK EVIDENCE runs its rounds by the list's
-- induction: one round per layer, the next on the tail the round gave, no silent step between them, so it is
-- one block as its grade says (`Syntax.k-walkL`; `GradeMeaning.blk-coh`); the strong `≈` is kept. Any other
-- loop is `iter∞` (a silent step a round: it may not end). The evidence is read by `CoreOpt.Rewrite.WalkV`.
-- (A nil round answers; a round past the walk's length, which a walk's round never asks for, is `iter∞`'s.)
next : ∀ {X B : Set} → (X → T∞ B) → B ⊎ X → T∞ B
next k (inj₁ b) = return∞ b
next k (inj₂ x) = k x

walkIterL : ∀ {b} {S B : Set} → Mu (Kone ⊕f (Kb b ⊗f Idf))
          → (Mu (Kone ⊕f (Kb b ⊗f Idf)) × S → T∞ (B ⊎ (Mu (Kone ⊕f (Kb b ⊗f Idf)) × S)))
          → Mu (Kone ⊕f (Kb b ⊗f Idf)) × S → T∞ B
walkIterL (inμ (inj₁ u))       r s = r s >>=∞ next (iter∞ r)
walkIterL (inμ (inj₂ (h , t))) r s = r s >>=∞ next (walkIterL t r)

walkIterN : ∀ {S B : Set} → Mu (Kone ⊕f Idf) → (Mu (Kone ⊕f Idf) × S → T∞ (B ⊎ (Mu (Kone ⊕f Idf) × S)))
          → Mu (Kone ⊕f Idf) × S → T∞ B
walkIterN (inμ (inj₁ u)) r s = r s >>=∞ next (iter∞ r)
walkIterN (inμ (inj₂ t)) r s = r s >>=∞ next (walkIterN t r)

loopM : ∀ {Γ E A B} {f : Tm Γ E A (B ⊕t A)} {β : Blk f} → WalkV β → (⟦ A ⟧ → T∞ ⟦ B ⊕t A ⟧) → ⟦ A ⟧ → T∞ ⟦ B ⟧
loopM (wv-L βn βs) r (l , a) = walkIterL l r (l , a)
loopM (wv-N βn βs) r (l , a) = walkIterN l r (l , a)
loopM wv-no        r a       = iter∞ r a

------------------------------------------------------------------------
-- 6. ★ THE MEANING, mutual with the recursion operators (`evalᴰ`'s shape).
--
-- `cataC`/`travC` descend a shrinking `Mu`, children left to right, then the
-- algebra. ★ D425: nothing corecurses: a ν is observed by a call.
--
-- ★ D424: at the meaning `ρ` of the labels in scope. A label means a function
-- of its environment and its argument; applying a closure looks it up. The
-- recursion is structural: a body is met only when the table is built
-- (`⟦_⟧D`), over the labels before it.
------------------------------------------------------------------------
module Sem {Γ : Cx} (ρ : Env Γ) where
  mutual
    -- a term means a function of the lent value, which it does not consume, and
    -- of its input, which it does
    Lᶜ : ∀ {E A B} → Tm Γ E A B → ⟦ E ⟧ → ⟦ A ⟧ → T∞ ⟦ B ⟧
    Lᶜ lid            e         x              = return∞ x
    Lᶜ (f ∘l g)       e         x              = Lᶜ g e x >>=∞ Lᶜ f e
    Lᶜ (f ⊗l g)       e         (a , b)        = Lᶜ f e a >>=∞ λ a' → fmap∞ (a' ,_) (Lᶜ g e b)
    Lᶜ ρl             e         (a , tt)       = return∞ a
    Lᶜ ρl⁻            e         a              = return∞ (a , tt)
    Lᶜ lul            e         (tt , a)       = return∞ a
    Lᶜ lul⁻           e         a              = return∞ (tt , a)
    Lᶜ lassoc         e         ((a , b) , c)  = return∞ (a , (b , c))
    Lᶜ lassoc⁻        e         (a , (b , c))  = return∞ ((a , b) , c)
    Lᶜ lswap          e         (a , b)        = return∞ (b , a)
    Lᶜ dup            e         a              = return∞ (a , a)
    Lᶜ drop           e         a              = return∞ tt
    Lᶜ linl           e         a              = return∞ (inj₁ a)
    Lᶜ linr           e         b              = return∞ (inj₂ b)
    Lᶜ (lcase f g)    e         (inj₁ a)       = Lᶜ f e a
    Lᶜ (lcase f g)    e         (inj₂ b)       = Lᶜ g e b
    Lᶜ lzero          e         ()
    Lᶜ ldist          e         (x , inj₁ a)   = return∞ (inj₁ (x , a))
    Lᶜ ldist          e         (x , inj₂ b)   = return∞ (inj₂ (x , b))
    Lᶜ (lIn {F})      e         x              = return∞ (inμ (coh F (μt F) x))
    Lᶜ (lOutμ {F})    e         x              = return∞ (coh⁻¹ F (μt F) (outμ x))
    Lᶜ (lcata F owns alg)   e         x              = cataC F (λ y → Lᶜ alg e (coh⁻¹ F _ y)) x
    Lᶜ (lcata F (borrows p) alg) (x , e) _    = bcataC F (λ w y → Lᶜ alg (coh⁻¹ F _ w , e) (coh⁻¹ (shapeF F) _ y)) x
    Lᶜ (lclo F {l = l} {X = X} p) e x        = return∞ (coh⁻¹ F (Ct l X) (coh F X x))
    Lᶜ (lapp {g = g} p) e       (x , a)        = up g (lookup ρ p x a)
    Lᶜ (lend b)       e         (x , a)        = fmap∞ (x ,_) (Lᶜ b (e , x) a)
    Lᶜ (blift f)      e         a              = Lᶜ f tt a
    Lᶜ (bfst f)       (e₁ , e₂) a              = Lᶜ f e₁ a
    Lᶜ (bsnd f)       (e₁ , e₂) a              = Lᶜ f e₂ a
    Lᶜ (bcaseE f g)   (inj₁ e)  a              = Lᶜ f e a
    Lᶜ (bcaseE f g)   (inj₂ e)  a              = Lᶜ g e a
    Lᶜ (bout {F} f)   e         a              = Lᶜ f (coh⁻¹ F (μt F) (outμ e)) a
    Lᶜ bcopy          e         a              = return∞ e
    Lᶜ (bapp {g = g} p) x       a              = up g (lookup ρ p x a)
    -- ★ D428 part 3: a closure means a function of its argument, its body's
    -- meaning at its grade (`Lg`) at the environment it holds; applying it is
    -- applying that function. Structural: the body is a subterm.
    Lᶜ (llam {g = g} b γ) e     x              = return∞ (λ a → Lg g b γ tt (x , a))
    Lᶜ (llamω {g = g} b γ) e    x              = return∞ (λ a → Lg g b γ x a)
    Lᶜ (lev {g = g})  e         (f , a)        = up g (f a)
    Lᶜ (bev {g = g})  f         a              = up g (f a)
    -- (D480: a copy is its value, so a lent and an owned call mean the same)
    Lᶜ (llamωᶜ {g = g} b₀ γ) e  x              = return∞ (λ a → Lg g b₀ γ tt (x , a))
    Lᶜ (levω {g = g}) e         (f , a)        = up g (f a)
    -- ★ the Spec's unfold and observation
    Lᶜ (lunf {F} {S}) e         cs             = return∞ (anaN F (cohc F S (fst cs)) (snd cs))
    Lᶜ (lout {F})     e         v              = emb (fmapT (coh⁻¹ F (Nu F)) (outν v))
    Lᶜ (lconst v)     e         _              = return∞ (lit v)
    Lᶜ (lop s)        e         x              = emb (opB s x)
    Lᶜ (liter f β)    e         a              = loopM (walkV β) (Lᶜ f e) a

    cataC : ∀ F {X : Set} → (FS F X → T∞ X) → Mu F → T∞ X
    cataC F alg (inμ w) = travC F F alg w >>=∞ alg

    travC : ∀ F G {X : Set} → (FS F X → T∞ X) → FS G (Mu F) → T∞ (FS G X)
    travC F Idf      alg y        = cataC F alg y
    travC F Kone     alg y        = return∞ y
    travC F Kzero    alg ()
    travC F (Kb _)   alg y        = return∞ y
    travC F (Kμ _)   alg y        = return∞ y
    travC F (G ⊕f H) alg (inj₁ y) = fmap∞ inj₁ (travC F G alg y)
    travC F (G ⊕f H) alg (inj₂ z) = fmap∞ inj₂ (travC F H alg z)
    travC F (G ⊗f H) alg (y , z)  = travC F G alg y >>=∞ λ u → fmap∞ (u ,_) (travC F H alg z)

    -- ★ D520: the LENT fold: the algebra sees the node's layer (read, not consumed) and
    -- the results at the layer's shape (each payload a unit)
    bcataC : ∀ F {X : Set} → (FS F (Mu F) → FS (shapeF F) X → T∞ X) → Mu F → T∞ X
    bcataC F alg (inμ w) = travS F F alg w >>=∞ alg w

    travS : ∀ F G {X : Set} → (FS F (Mu F) → FS (shapeF F) X → T∞ X) → FS G (Mu F) → T∞ (FS (shapeF G) X)
    travS F Idf      alg y        = bcataC F alg y
    travS F Kone     alg y        = return∞ tt
    travS F Kzero    alg ()
    travS F (Kb _)   alg y        = return∞ y
    travS F (Kμ _)   alg y        = return∞ tt
    travS F (G ⊕f H) alg (inj₁ y) = fmap∞ inj₁ (travS F G alg y)
    travS F (G ⊕f H) alg (inj₂ z) = fmap∞ inj₂ (travS F H alg z)
    travS F (G ⊗f H) alg (y , z)  = travS F G alg y >>=∞ λ u → fmap∞ (u ,_) (travS F H alg z)

    -- ★ a body at its arrow's grade: a block means a `T` (the Spec's `M act`)
    Lg : ∀ g {E A B} (t : Tm Γ E A B) → Gd g t → ⟦ E ⟧ → ⟦ A ⟧ → Mg g ⟦ B ⟧
    Lg act t φ = Lᴮ φ
    Lg eff t _ = Lᶜ t

    -- ★ A FINITE BLOCK'S MEANING, by induction on the grade judgment: the
    -- Spec's meaning at `act`, a `T`. (`Once.LinCore.Core.GradeMeaning`: `Lᶜ t ≈ emb (Lᴮ φ)`.)
    Lᴮ : ∀ {E A B} {t : Tm Γ E A B} → Blk t → ⟦ E ⟧ → ⟦ A ⟧ → T ⟦ B ⟧
    Lᴮ k-id          e         x             = ret x
    Lᴮ (k-∘ φ ψ)     e         x             = bindT (Lᴮ ψ e x) (Lᴮ φ e)
    Lᴮ (k-⊗ φ ψ)     e         (a , b)       = bindT (Lᴮ φ e a) λ a' → fmapT (a' ,_) (Lᴮ ψ e b)
    Lᴮ k-ρ           e         (a , tt)      = ret a
    Lᴮ k-ρ⁻          e         a             = ret (a , tt)
    Lᴮ k-lul         e         (tt , a)      = ret a
    Lᴮ k-lul⁻        e         a             = ret (tt , a)
    Lᴮ k-assoc       e         ((a , b) , c) = ret (a , (b , c))
    Lᴮ k-assoc⁻      e         (a , (b , c)) = ret ((a , b) , c)
    Lᴮ k-swap        e         (a , b)       = ret (b , a)
    Lᴮ k-dup         e         a             = ret (a , a)
    Lᴮ k-drop        e         a             = ret tt
    Lᴮ k-inl         e         a             = ret (inj₁ a)
    Lᴮ k-inr         e         b             = ret (inj₂ b)
    Lᴮ (k-case φ ψ)  e         (inj₁ a)      = Lᴮ φ e a
    Lᴮ (k-case φ ψ)  e         (inj₂ b)      = Lᴮ ψ e b
    Lᴮ k-zero        e         ()
    Lᴮ k-dist        e         (x , inj₁ a)  = ret (inj₁ (x , a))
    Lᴮ k-dist        e         (x , inj₂ b)  = ret (inj₂ (x , b))
    Lᴮ (k-in {F})    e         x             = ret (inμ (coh F (μt F) x))
    Lᴮ (k-out {F})   e         x             = ret (coh⁻¹ F (μt F) (outμ x))
    Lᴮ (k-cata {F} {w = owns} φ) e x        = cataB F (λ y → Lᴮ φ e (coh⁻¹ F _ y)) x
    Lᴮ (k-cata {F} {w = borrows p} φ) (x , e) _ = bcataB F (λ w y → Lᴮ φ (coh⁻¹ F _ w , e) (coh⁻¹ (shapeF F) _ y)) x
    Lᴮ (k-clo {F} {l} {X = X}) e x           = ret (coh⁻¹ F (Ct l X) (coh F X x))
    Lᴮ (k-app {p = p}) e       (x , a)       = lookup ρ p x a
    Lᴮ (k-lend φ)    e         (x , a)       = fmapT (x ,_) (Lᴮ φ (e , x) a)
    Lᴮ (k-lift φ)    e         a             = Lᴮ φ tt a
    Lᴮ (k-fst φ)     (e₁ , e₂) a             = Lᴮ φ e₁ a
    Lᴮ (k-snd φ)     (e₁ , e₂) a             = Lᴮ φ e₂ a
    Lᴮ (k-caseE φ ψ) (inj₁ e)  a             = Lᴮ φ e a
    Lᴮ (k-caseE φ ψ) (inj₂ e)  a             = Lᴮ ψ e a
    Lᴮ (k-bout {F} φ) e        a             = Lᴮ φ (coh⁻¹ F (μt F) (outμ e)) a
    Lᴮ k-copy        e         a             = ret e
    Lᴮ (k-bapp {p = p}) x      a             = lookup ρ p x a
    Lᴮ (k-lam {g} {b = b} {γ}) e x           = ret (λ a → Lg g b γ tt (x , a))
    Lᴮ (k-lamω {g} {b = b} {γ}) e x          = ret (λ a → Lg g b γ x a)
    Lᴮ k-ev          e         (f , a)       = f a
    Lᴮ k-bev         f         a             = f a
    Lᴮ (k-lamωᶜ {g} {b₀ = b₀} {γ}) e x       = ret (λ a → Lg g b₀ γ tt (x , a))
    Lᴮ k-evω         e         (f , a)       = f a
    Lᴮ (k-unf {F} {S}) e       cs            = ret (anaN F (cohc F S (fst cs)) (snd cs))
    Lᴮ (k-nout {F})  e         v             = fmapT (coh⁻¹ F (Nu F)) (outν v)
    Lᴮ (k-const {v = v}) e     _             = ret (lit v)
    Lᴮ (k-op {s})    e         x             = opB s x
    -- (plan 0.159 M-Acc) a list walk's round, and its loop
    Lᴮ (k-roundL βn βs) e      (l , a)       = roundL (Lᴮ βn e) (Lᴮ βs e) a (outμ l)
    Lᴮ (k-roundN βn βs) e      (l , a)       = roundN (Lᴮ βn e) (Lᴮ βs e) a (outμ l)
    Lᴮ (k-walkL {βn = βn} {βs}) e (l , a)    = walkL (Lᴮ βn e) (Lᴮ βs e) l a
    Lᴮ (k-walkN {βn = βn} {βs}) e (l , a)    = walkN (Lᴮ βn e) (Lᴮ βs e) l a

    cataB : ∀ F {X : Set} → (FS F X → T X) → Mu F → T X
    cataB F alg (inμ w) = bindT (travB F F alg w) alg

    travB : ∀ F G {X : Set} → (FS F X → T X) → FS G (Mu F) → T (FS G X)
    travB F Idf      alg y        = cataB F alg y
    travB F Kone     alg y        = ret y
    travB F Kzero    alg ()
    travB F (Kb _)   alg y        = ret y
    travB F (Kμ _)   alg y        = ret y
    travB F (G ⊕f H) alg (inj₁ y) = fmapT inj₁ (travB F G alg y)
    travB F (G ⊕f H) alg (inj₂ z) = fmapT inj₂ (travB F H alg z)
    travB F (G ⊗f H) alg (y , z)  = bindT (travB F G alg y) λ u → fmapT (u ,_) (travB F H alg z)

    bcataB : ∀ F {X : Set} → (FS F (Mu F) → FS (shapeF F) X → T X) → Mu F → T X
    bcataB F alg (inμ w) = bindT (travSB F F alg w) (alg w)

    travSB : ∀ F G {X : Set} → (FS F (Mu F) → FS (shapeF F) X → T X) → FS G (Mu F) → T (FS (shapeF G) X)
    travSB F Idf      alg y        = bcataB F alg y
    travSB F Kone     alg y        = ret tt
    travSB F Kzero    alg ()
    travSB F (Kb _)   alg y        = ret y
    travSB F (Kμ _)   alg y        = ret tt
    travSB F (G ⊕f H) alg (inj₁ y) = fmapT inj₁ (travSB F G alg y)
    travSB F (G ⊕f H) alg (inj₂ z) = fmapT inj₂ (travSB F H alg z)
    travSB F (G ⊗f H) alg (y , z)  = bindT (travSB F G alg y) λ u → fmapT (u ,_) (travSB F H alg z)

open Sem

------------------------------------------------------------------------
-- 7. ★ D424: THE TABLE'S MEANING, built in order: each body means a function
-- over the labels before it.
------------------------------------------------------------------------

-- what a body means, at the meaning of its prefix
⟦_⟧Bd : ∀ {Γ σ} → Body Γ σ → Env Γ → ⟦ env σ ⟧ → ⟦ dom σ ⟧ → Mg (gr σ) ⟦ cod σ ⟧
⟦ b1 {g} b γ ⟧Bd ρ x a = Lg ρ g b γ tt (x , a)
⟦ bω {g} b γ ⟧Bd ρ x a = Lg ρ g b γ x a

⟦_⟧D : ∀ {Γ} → Defs Γ → Env Γ
⟦ ε ⟧D      = ε
⟦ ds ▸ b ⟧D = ⟦ ds ⟧D ▸ ⟦ b ⟧Bd ⟦ ds ⟧D

-- applying a closure means running its label's body (by induction on the label)
lookup-look : ∀ {Γ Δ l σ} {ds : Defs Γ} {p : Γ ∋[ l ] σ} {ds′ : Defs Δ} {b : Body Δ σ}
            → Look ds p ds′ b → ∀ x a → lookup ⟦ ds ⟧D p x a ≡ ⟦ b ⟧Bd ⟦ ds′ ⟧D x a
lookup-look lk-here      x a = refl
lookup-look (lk-there q) x a = lookup-look q x a
