-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Sound (was `CoreOptOk`, T4b) — plan 0.159, D745 item 2: ★ THE PASS MEANS WHAT
-- THE PROGRAM MEANS. Every term is related to its optimised form
-- (`opt-ok`), every label's body to its optimised body (`defs-V`), so the
-- optimised program's computation is bisimilar to the original's
-- (`opt-sound`) and runs the same against any interpretation, at every
-- budget, from every history (`opt-run`: what `FlatTop.obsP` observes).
--
-- The one step that is not a congruence is the closure rule (`subst-R`): a
-- many-use closure meeting a known environment. Its law: the producer
-- computes the closures of `k` over what `p` computes (`known-sound`), and
-- the substituted body run over `p`'s value is the body run over the
-- closures (`sub-sound`), so the rebuilt closure is pointwise the old one.
-- Where the pass keeps an old body (its evidence not decided again), the
-- old body is related to itself (`fund`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.Sound (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (T; ret; Interp; run)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Ev; lv-id; kcAt; at-tail; at-fuse; Fd; here; fd?; fdRest; fdOne?; enTm)
open import Once.LinCore.CoreOpt.ExpMap fmt using (Mp; MpV; mpv; mp?; mpSub; expG; expO; expMap)
open import Once.LinCore.CoreOpt.ExpMapLaws fmt ans using (fd-K; exp-call)
open import Once.LinCore.CoreOpt.KnownClosureLaws fmt ans using (ev-sound; module Found)
open import Once.LinCore.CoreOpt.AccLoop fmt using (accLeaf; accAt)
open import Once.LinCore.CoreOpt.AccLoopLaws fmt ans using (accLeaf-s)
open import Once.IR.Semantics.Iterative using (T∞; return∞)
open import Once.Denotation.Approx using (approx)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; Lg)
open import Once.LinCore.Events.Bisimilarity fmt ans
  using (_≈_; ≈-refl; >>=-cong; ≈-trans; ≈-sym; _≈[_]_; module _≈[_]_; BlR; ≈retR; >>=-congR; ≈R-∘; ≈-≈R; ≈R-≈)
open import Once.LinCore.Events.RunBisimilar fmt ans using (run-≈)
open import Once.LinCore.Bridge.IR.PassMeaning fmt ans using (V; VEnv; ε; _▸_)
open import Once.LinCore.CoreOpt.Rewrite fmt using (gd?; blk?; KEnv; kωᶜ; sub; WalkV; wv-L; wv-N; wv-no; walkV; evL; evN; keepL; keepN)
open import Once.LinCore.CoreOpt.WalkLaws fmt ans using (NoRound; blkNo; Same; s-no; same-refl)
open import Once.LinCore.CoreOpt.Lifted fmt
open import Once.LinCore.CoreOpt.Laws fmt ans using (lg-coh; KT; SubQ; KnownS; known-sound; sub-sound)
open import Once.LinCore.CoreOpt.KnownTag fmt using (CompV; cv-lamω; cv-case; cv-lift; cv-other; compV; ktC; kt)
open import Once.LinCore.CoreOpt.KnownTagLaws fmt ans using (ktC-sound; kt-sound)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM)
open import Once.LinCore.CoreOpt.Parametric fmt ans using (module RelAt)
open _≈[_]_ using (blockR)

------------------------------------------------------------------------
-- A computation related to a return, related to another return
------------------------------------------------------------------------

private
  swapB : ∀ {X Y : Set} {R S : X → Y → Set} {v w : Y} {b : T (X ⊎ T∞ X)}
        → BlR R b (ret (inj₁ v)) → (∀ {u} → R u v → S u w) → BlR S b (ret (inj₁ w))
  swapB (≈retR r) h = ≈retR (h r)

retR-swap : ∀ {X Y : Set} {R S : X → Y → Set} {m : T∞ X} {v w : Y}
          → m ≈[ R ] return∞ v → (∀ {u} → R u v → S u w) → m ≈[ S ] return∞ w
blockR (retR-swap p h) = swapB (blockR p) h

------------------------------------------------------------------------
-- (G5, D799) a body's tail rule keeps its meaning
------------------------------------------------------------------------

module _ {Γ : Cx} (ρ : Env Γ) where
  root-sound : ∀ {E A B} (t : Tm Γ E A B) e x → Lᶜ ρ t e x ≈ Lᶜ ρ (root t) e x
  rootC-sound : ∀ {E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) (m : Maybe (Ev lv-id f g)) → OkM (Found.EOk ρ) m → ∀ e x → Lᶜ ρ (f ∘l g) e x ≈ Lᶜ ρ (rootC f g m) e x
  rootC-sound f g (just w) h e x = ev-sound ρ w h e x
  rootC-sound f g nothing h e x  = >>=-cong ≈-refl (λ y → root-sound f e y)

  rootBy-sound : ∀ {E A B} (t : Tm Γ E A B) (v : RootV t) e x → Lᶜ ρ t e x ≈ Lᶜ ρ (rootBy t v) e x
  rootBy-sound _ (rv-∘ f g) e x           = rootC-sound f g (accAt at-tail lv-id f g) (Found.evW-ok ρ (accLeaf at-tail) (accLeaf-s ρ at-tail) lv-id f g) e x
  rootBy-sound _ (rv-case f g) e (inj₁ a) = root-sound f e a
  rootBy-sound _ (rv-case f g) e (inj₂ b) = root-sound g e b
  rootBy-sound t rv-other e x             = ≈-refl

  root-sound t = rootBy-sound t (rootV t)

------------------------------------------------------------------------
-- ★ THE PASS, at two related meanings of the labels
------------------------------------------------------------------------

module OptAt {Γ : Cx} {ρ ρ′ : Env Γ} (vρ : VEnv ρ ρ′) where
  open RelAt vρ

  private
    -- the closure rule's continuation: the original's closure, against the rebuilt one over `p`'s value
    subst-k : ∀ {E g X Y A B} {f₀ : Tm Γ E Y (Fn many g A B)} (t : Tm Γ Y A B) (γ : Gd g t) (k : KEnv {Γ} Y X)
              (t′ : Tm Γ X A B) (γ′ : Gd g t′) → Rel f₀ (llamω t γ) → SubQ ρ′ k t t′
            → ∀ {e e′} → V E e e′ → ∀ {y z} → Σ ⟦ Y ⟧ (λ y′ → V Y y y′ × KT ρ′ k y′ z)
            → Lᶜ ρ f₀ e y ≈[ V (Fn many g A B) ] Lᶜ ρ′ (llamω {E = E} t′ γ′) e′ z
    subst-k {g = g} t γ k t′ γ′ rf ss re {z = z} (y′ , vy , kt) =
      retR-swap (Rel.app rf re vy)
        (λ r {a} {a′} ra → ≈R-≈ (r ra) (≈-trans (lg-coh ρ′ g t γ y′ a′) (≈-trans (ss kt a′) (≈-sym (lg-coh ρ′ g t′ γ′ z a′)))))

  -- ★ the closure rule: a many-use closure over a known environment, its lent calls substituted
  subst-R : ∀ {E S g X Y A B} {f₀ : Tm Γ E Y (Fn many g A B)} {g₀ : Tm Γ E S Y}
            (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (k : KEnv {Γ} Y X) (p : Tm Γ E S X) (t′ : Tm Γ X A B) (γ′ : Gd g t′)
          → Rel f₀ (llamω t γ) → Rel g₀ q → (∀ e x → Lᶜ ρ′ q e x ≈[ KT ρ′ k ] Lᶜ ρ′ p e x) → SubQ ρ′ k t t′
          → Rel (f₀ ∘l g₀) (llamω t′ γ′ ∘l p)
  subst-R t γ q k p t′ γ′ rf rq ks ss =
    rel λ {e} {e′} {x} {x′} re rx → >>=-congR (≈R-∘ (Rel.app rq re rx) (ks e′ x′)) (subst-k t γ k t′ γ′ rf ss re)

  private
    relamG-R : ∀ {E S g X Y A B} {f₀ : Tm Γ E Y (Fn many g A B)} {g₀ : Tm Γ E S Y}
               (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (k : KEnv {Γ} Y X) (p : Tm Γ E S X) (t′ : Tm Γ X A B) m
             → Rel f₀ (llamω t γ) → Rel g₀ q → (∀ e x → Lᶜ ρ′ q e x ≈[ KT ρ′ k ] Lᶜ ρ′ p e x) → SubQ ρ′ k t t′
             → Rel (f₀ ∘l g₀) (relamG t γ q p t′ m)
    relamG-R t γ q k p t′ (just γ′) rf rq ks ss = subst-R t γ q k p t′ γ′ rf rq ks ss
    relamG-R t γ q k p t′ nothing   rf rq ks ss = comp-R rf rq

    relamS-R : ∀ {E S g X Y A B} {f₀ : Tm Γ E Y (Fn many g A B)} {g₀ : Tm Γ E S Y}
               (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (k : KEnv {Γ} Y X) (p : Tm Γ E S X) m
             → OkM (SubQ ρ′ k t) m → Rel f₀ (llamω t γ) → Rel g₀ q → (∀ e x → Lᶜ ρ′ q e x ≈[ KT ρ′ k ] Lᶜ ρ′ p e x)
             → Rel (f₀ ∘l g₀) (relamS t γ q p m)
    -- (G4: the substituted body with its known tags taken, `KnownTagLaws.kt-sound`)
    relamS-R {g = g} t γ q k p (just t′) ss rf rq ks =
      relamG-R t γ q k p (kt t′) (gd? g (kt t′)) rf rq ks (λ {y} {z} ky a → ≈-trans (ss ky a) (kt-sound ρ′ t′ z a))
    relamS-R t γ q k p nothing   ss rf rq ks = comp-R rf rq

    -- ★ (the `ana` lever) the fused closure's continuation: the converting closure over the found one's
    -- value, against the fused closure over what is left of the operand (`ExpMapLaws.exp-call`)
    exp-k : ∀ {E g g₀ A₀ B₀ A B Z} {f₀ : Tm Γ E (Fn many g₀ A₀ B₀) (Fn many g A B)} (t : Tm Γ (Fn many g₀ A₀ B₀) A B) (γ : Gd g t)
            {o : Own t} (m : Mp g₀ A₀ B₀ o) (b₀ : LTm Γ (Z ⊗t A₀) B₀) (γ′ : Gd g (kt (mpSub m b₀))) → Rel f₀ (llamω t γ)
          → ∀ {e e′} → V E e e′ → ∀ {y z} → Σ ⟦ Fn many g₀ A₀ B₀ ⟧ (λ y′ → V (Fn many g₀ A₀ B₀) y y′ × KT ρ′ (kωᶜ {g = g₀} b₀) y′ z)
          → Lᶜ ρ f₀ e y ≈[ V (Fn many g A B) ] Lᶜ ρ′ (llamωᶜ {E = E} (kt (mpSub m b₀)) γ′) e′ z
    exp-k t γ m b₀ γ′ rf re (y′ , vy , kc) =
      retR-swap (Rel.app rf re vy) (λ r {a} {a′} ra → ≈R-≈ (r ra) (exp-call ρ′ t γ m b₀ γ′ kc a′))

    expG-R : ∀ {E S g g₀ A₀ B₀ A B Z} {f₀ : Tm Γ E (Fn many g₀ A₀ B₀) (Fn many g A B)} {g₀′ : Tm Γ E S (Fn many g₀ A₀ B₀)}
             (t : Tm Γ (Fn many g₀ A₀ B₀) A B) (γ : Gd g t) {o : Own t} (m : Mp g₀ A₀ B₀ o) (q : Tm Γ E S (Fn many g₀ A₀ B₀))
             (p : Tm Γ E S Z) (b₀ : LTm Γ (Z ⊗t A₀) B₀) mγ
           → Rel f₀ (llamω t γ) → Rel g₀′ q → (∀ e x → Lᶜ ρ′ q e x ≈[ KT ρ′ (kωᶜ {g = g₀} b₀) ] Lᶜ ρ′ p e x)
           → Rel (f₀ ∘l g₀′) (expG t γ q p (kt (mpSub m b₀)) mγ)
    expG-R t γ m q p b₀ (just γ′) rf rq ks =
      rel λ {e} {e′} {x} {x′} re rx → >>=-congR (≈R-∘ (Rel.app rq re rx) (ks e′ x′)) (exp-k t γ m b₀ γ′ rf re)
    expG-R t γ m q p b₀ nothing   rf rq ks = comp-R rf rq

    -- (the found closure's call as a body at none, when it has one, `fdOne?`)
    expO-R : ∀ {E S g g₀ A₀ B₀ A B Z} {f₀ : Tm Γ E (Fn many g₀ A₀ B₀) (Fn many g A B)} {g₀′ : Tm Γ E S (Fn many g₀ A₀ B₀)}
             (t : Tm Γ (Fn many g₀ A₀ B₀) A B) (γ : Gd g t) {o : Own t} (m : Mp g₀ A₀ B₀ o) (q : Tm Γ E S (Fn many g₀ A₀ B₀))
             (p : Tm Γ E S Z) (mb : Maybe (LTm Γ (Z ⊗t A₀) B₀))
           → Rel f₀ (llamω t γ) → Rel g₀′ q → OkM (λ b₀ → ∀ e x → Lᶜ ρ′ q e x ≈[ KT ρ′ (kωᶜ {g = g₀} b₀) ] Lᶜ ρ′ p e x) mb
           → Rel (f₀ ∘l g₀′) (expO t γ m q p mb)
    expO-R {g = g} t γ m q p (just b₀) rf rq ks = expG-R t γ m q p b₀ (gd? g (kt (mpSub m b₀))) rf rq ks
    expO-R t γ m q p nothing rf rq ks           = comp-R rf rq

    expMap-R : ∀ {E S g Y A B} {f₀ : Tm Γ E Y (Fn many g A B)} {g₀ : Tm Γ E S Y} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y)
               {o : Own t} (mv : Maybe (MpV o)) (md : Maybe (Fd q here)) → OkM (Found.FOk ρ′) md
             → Rel f₀ (llamω t γ) → Rel g₀ q → Rel (f₀ ∘l g₀) (expMap t γ q mv md)
    expMap-R {g = g} t γ q (just (mpv m)) (just d) o rf rq =
      expO-R t γ m q (enTm (fdRest d)) (fdOne? d) rf rq (fd-K ρ′ d o)
    expMap-R t γ q (just (mpv m)) nothing o rf rq = comp-R rf rq
    expMap-R t γ q nothing        md      o rf rq = comp-R rf rq

    relamω-R : ∀ {E S g Y A B} {f₀ : Tm Γ E Y (Fn many g A B)} {g₀ : Tm Γ E S Y}
               (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) m → KnownS ρ′ q m
             → Rel f₀ (llamω t γ) → Rel g₀ q → Rel (f₀ ∘l g₀) (relamω t γ q m)
    relamω-R t γ q (just (X , k , p)) ks rf rq = relamS-R t γ q k p (sub k t) (sub-sound ρ′ k t) rf rq ks
    relamω-R t γ q nothing            ks rf rq = expMap-R t γ q (mp? (ownOf t)) (fd? at-fuse q here)
      (Found.fdW?-ok ρ′ (λ c → kcAt at-fuse c) (Found.kcLeaf-ok ρ′ at-fuse) q here) rf rq

  -- ★ G4: a composite whose head is not a many-use closure: the known-tag rules (`CoreOpt.KnownTag.ktC`),
  -- by their law at the optimised side's labels (`KnownTagLaws.ktC-sound`)
  kt-R : ∀ {E A B C} {f₀ : Tm Γ E B C} {g₀ : Tm Γ E A B} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f)
       → Rel f₀ f → Rel g₀ q → Rel (f₀ ∘l g₀) (ktC f q v)
  kt-R f q v rf rq = rel λ {e} {e′} {x} {x′} re rx → ≈R-≈ (Rel.app (comp-R rf rq) re rx) (ktC-sound ρ′ f q v e′ x′)

  -- a composite, at its optimised parts (by the head's view, `CoreOpt.KnownTag.compV`)
  optV-R : ∀ {E A B C} {f₀ : Tm Γ E B C} {g₀ : Tm Γ E A B} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f)
         → Rel f₀ f → Rel g₀ q → Rel (f₀ ∘l g₀) (optV f q v)
  optV-R _ q (cv-lamω t γ) rf rq = relamω-R t γ q (known? q) (known-sound ρ′ q) rf rq
  optV-R f q (cv-case g h) rf rq = kt-R f q (cv-case g h) rf rq
  optV-R f q (cv-lift t) rf rq   = kt-R f q (cv-lift t) rf rq
  optV-R f q cv-other rf rq      = kt-R f q cv-other rf rq

  comp-opt : ∀ {E A B C} {f₀ : Tm Γ E B C} {g₀ : Tm Γ E A B} (f : Tm Γ E B C) (q : Tm Γ E A B)
           → Rel f₀ f → Rel g₀ q → Rel (f₀ ∘l g₀) (optComp f q)
  comp-opt f q rf rq = optV-R f q (compV f) rf rq

  -- a part rebuilt over its rewritten body, else the old one (shared with `CoreOpt.LentPassSound`)
  lamP-R : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m
         → Rel b n → Rel (llam {E = E} b γ) (lamP b γ n m)
  lamP-R b γ n (just γ′) rn = lam-R b γ n γ′ rn
  lamP-R b γ n nothing   rn = lam-R b γ b γ (fund b)

  lamωP-R : ∀ {E g X A B} (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m
          → Rel b n → Rel (llamω {E = E} b γ) (lamωP b γ n m)
  lamωP-R b γ n (just γ′) rn = lamω-R b γ n γ′ rn
  lamωP-R b γ n nothing   rn = lamω-R b γ b γ (fund b)

  lamωᶜP-R : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m
           → Rel b n → Rel (llamωᶜ {E = E} b γ) (lamωᶜP b γ n m)
  lamωᶜP-R b γ n (just γ′) rn = lamωᶜ-R b γ n γ′ rn
  lamωᶜP-R b γ n nothing   rn = lamωᶜ-R b γ b γ (fund b)

  -- neither loop a walk: both `iter∞`
  same-no : ∀ {E A C} {f f′ : Tm Γ E A C} {β : Blk f} {β′ : Blk f′} {v : WalkV β} {v′ : WalkV β′} → v ≡ wv-no → v′ ≡ wv-no → Same v v′
  same-no refl refl = s-no

  iterP-R : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (n : Tm Γ E A (B ⊕t A)) m → walkV β ≡ wv-no → OkM NoRound m
          → Rel f n → Rel (liter f β) (iterP f β n m)
  iterP-R f β n (just β′) w w′ rn = iter-R β β′ (same-no w w′) rn
  iterP-R f β n nothing   w w′ rn = iter-R β β (same-refl (walkV β)) (fund f)

  -- a list walk, over its optimised parts
  keepL-R : ∀ {E b A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} (βn : Blk nc) (βs : Blk st) mn ms
          → Rel nc nc′ → Rel st st′ → Rel (liter _ (k-roundL βn βs)) (keepL βn βs (evL {nc = nc′} {st′} mn ms))
  keepL-R βn βs (just βn′) (just βs′) rn rs = walkL-R βn βs βn′ βs′ rn rs
  keepL-R βn βs (just βn′) nothing    rn rs = fund (liter _ (k-roundL βn βs))
  keepL-R βn βs nothing    ms         rn rs = fund (liter _ (k-roundL βn βs))

  keepN-R : ∀ {E A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E (One ⊗t A) A} (βn : Blk nc) (βs : Blk st) mn ms
          → Rel nc nc′ → Rel st st′ → Rel (liter _ (k-roundN βn βs)) (keepN βn βs (evN {nc = nc′} {st′} mn ms))
  keepN-R βn βs (just βn′) (just βs′) rn rs = walkN-R βn βs βn′ βs′ rn rs
  keepN-R βn βs (just βn′) nothing    rn rs = fund (liter _ (k-roundN βn βs))
  keepN-R βn βs nothing    ms         rn rs = fund (liter _ (k-roundN βn βs))

  -- ★ every term is related to its optimised form
  opt-ok : ∀ {E A B} (t : Tm Γ E A B) → Rel t (opt t)
  optIt-ok : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (v : WalkV β) → walkV β ≡ v → Rel (liter f β) (optIt f β v)
  optIt-ok _ _ (wv-L {nc = nc} {st = st} βn βs) w = keepL-R βn βs (blk? (opt nc)) (blk? (opt st)) (opt-ok nc) (opt-ok st)
  optIt-ok _ _ (wv-N {nc = nc} {st = st} βn βs) w = keepN-R βn βs (blk? (opt nc)) (blk? (opt st)) (opt-ok nc) (opt-ok st)
  optIt-ok f β wv-no w                            = iterP-R f β (opt f) (blk? (opt f)) w (blkNo (opt f)) (opt-ok f)
  opt-ok (f ∘l g)        = comp-opt (opt f) (opt g) (opt-ok f) (opt-ok g)
  opt-ok (f ⊗l g)        = tens-R (opt-ok f) (opt-ok g)
  opt-ok (lcase f g)     = case-R (opt-ok f) (opt-ok g)
  opt-ok (lcata F owns alg)        = cataO-R (opt-ok alg)
  opt-ok (lcata F (borrows p) alg) = cataB-R (opt-ok alg)
  opt-ok (lend b)        = lend-R (opt-ok b)
  opt-ok (blift f)       = blift-R (opt-ok f)
  opt-ok (bfst f)        = bfst-R (opt-ok f)
  opt-ok (bsnd f)        = bsnd-R (opt-ok f)
  opt-ok (bcaseE f g)    = bcaseE-R (opt-ok f) (opt-ok g)
  opt-ok (bout f)        = bout-R (opt-ok f)
  opt-ok (llam {g = g} b γ)    = lamP-R b γ (opt b) (gd? g (opt b)) (opt-ok b)
  opt-ok (llamω {g = g} b γ)   = lamωP-R b γ (opt b) (gd? g (opt b)) (opt-ok b)
  opt-ok (llamωᶜ {g = g} b γ)  = lamωᶜP-R b γ (opt b) (gd? g (opt b)) (opt-ok b)
  opt-ok (liter f β)     = optIt-ok f β (walkV β) refl
  opt-ok lid             = fund lid
  opt-ok ρl              = fund ρl
  opt-ok ρl⁻             = fund ρl⁻
  opt-ok lul             = fund lul
  opt-ok lul⁻            = fund lul⁻
  opt-ok lassoc          = fund lassoc
  opt-ok lassoc⁻         = fund lassoc⁻
  opt-ok lswap           = fund lswap
  opt-ok dup             = fund dup
  opt-ok drop            = fund drop
  opt-ok linl            = fund linl
  opt-ok linr            = fund linr
  opt-ok lzero           = fund lzero
  opt-ok ldist           = fund ldist
  opt-ok lIn             = fund lIn
  opt-ok lOutμ           = fund lOutμ
  opt-ok (lclo F p)      = fund (lclo F p)
  opt-ok (lapp p)        = fund (lapp p)
  opt-ok bcopy           = fund bcopy
  opt-ok (bapp p)        = fund (bapp p)
  opt-ok lev             = fund lev
  opt-ok bev             = fund bev
  opt-ok levω            = fund levω
  opt-ok lunf            = fund lunf
  opt-ok lout            = fund lout
  opt-ok (lconst v)      = fund (lconst v)
  opt-ok (lop s)         = fund (lop s)

  -- a body at its grade, against a related body at its own evidence
  lg-R : ∀ {g X A B} (b n : Tm Γ X A B) (γ : Gd g b) (γ′ : Gd g n) → Rel b n
       → ∀ {x x′ a a′} → V X x x′ → V A a a′ → up g (Lg ρ g b γ x a) ≈[ V B ] up g (Lg ρ′ g n γ′ x′ a′)
  lg-R {g} b n γ γ′ r {x} {x′} {a} {a′} rx ra = ≈-≈R (lg-coh ρ g b γ x a) (≈R-≈ (Rel.app r rx ra) (≈-sym (lg-coh ρ′ g n γ′ x′ a′)))

  body1-V : ∀ {g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m → Rel b n
          → ∀ {x x′ a a′} → V X x x′ → V A a a′
          → up g (⟦ b1 b γ ⟧Bd ρ x a) ≈[ V B ] up g (⟦ body1P b γ n m ⟧Bd ρ′ x′ a′)
  body1-V b γ n (just γ′) rn rx ra = lg-R b n γ γ′ rn tt (rx , ra)
  body1-V b γ n nothing   rn rx ra = lg-R b b γ γ (fund b) tt (rx , ra)

  -- a term related to another, related to that one's tail form
  root-R : ∀ {E A B} {t₀ : Tm Γ E A B} (n : Tm Γ E A B) → Rel t₀ n → Rel t₀ (root n)
  root-R n r = rel λ {e} {e′} {x} {x′} re rx → ≈R-≈ (Rel.app r re rx) (root-sound ρ′ n e′ x′)

  bodyω-V : ∀ {g X A B} (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m → Rel b n
          → ∀ {x x′ a a′} → V X x x′ → V A a a′
          → up g (⟦ bω b γ ⟧Bd ρ x a) ≈[ V B ] up g (⟦ bodyωP b γ n m ⟧Bd ρ′ x′ a′)
  bodyω-V b γ n (just γ′) rn rx ra = lg-R b n γ γ′ rn rx ra
  bodyω-V b γ n nothing   rn rx ra = lg-R b b γ γ (fund b) rx ra

------------------------------------------------------------------------
-- ★ THE PROGRAM
------------------------------------------------------------------------

-- each label's optimised body means what its body means, at the labels before it
defs-V : ∀ {Γ} (ds : Defs Γ) → VEnv ⟦ ds ⟧D ⟦ optDefs ds ⟧D
defs-V ε = ε
defs-V (ds ▸ b1 {g = g} b γ) =
  defs-V ds ▸ OptAt.body1-V (defs-V ds) b γ (optR b) (gd? g (optR b)) (OptAt.root-R (defs-V ds) (opt b) (OptAt.opt-ok (defs-V ds) b))
defs-V (ds ▸ bω {g = g} b γ) =
  defs-V ds ▸ OptAt.bodyω-V (defs-V ds) b γ (optR b) (gd? g (optR b)) (OptAt.root-R (defs-V ds) (opt b) (OptAt.opt-ok (defs-V ds) b))

-- ★ D745 item 2: the optimised program's computation is the original's, up to bisimilarity
opt-sound : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One)
          → Lᶜ ⟦ ds ⟧D f₀ tt tt ≈[ V One ] Lᶜ ⟦ optDefs ds ⟧D (opt f₀) tt tt
opt-sound ds f₀ = RelAt.Rel.app (OptAt.opt-ok (defs-V ds) f₀) tt tt

-- ★ so it runs the same: against any interpretation, at every budget, from every history
opt-run : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) (ι : Interp) (k : ℕ) (h : List SigOpEvent)
        → run ι h (approx k (Lᶜ ⟦ optDefs ds ⟧D (opt f₀) tt tt)) ≡ run ι h (approx k (Lᶜ ⟦ ds ⟧D f₀ tt tt))
opt-run ds f₀ ι k h = sym (run-≈ ι k (opt-sound ds f₀) h)
