-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.AccLoopLaws — plan 0.159 M-Acc: ★ THE LAW OF `CoreOpt.AccLoop`. A fold into an
-- exponential computes a function at once, and that function's call is the loop (`accLeaf-s`, what
-- `CoreOpt.KnownClosureLaws` asks of every closure the call rule's search takes).
--
--   1. a value left at a leaf, RUN there (`runAt`): the continuation a tail call leaves. A structural map
--      commutes with it (`pl-run`), since the map emits no event (`Still`) and moves the leaf (`Pl`).
--   2. a body whose last event-free use of `k` is its tail call is its step, then `k` on the step's result
--      (`TailE`, `TailO`: `k` lent or owned).
--   3. an arm computes its closure at once (`Still`), whose call is the arm's body (`Calls`), for the cons arm
--      its step and then the call of `k` (`Steps`).
--   4. the fold, by the list's induction: its value is the arms' closures nested, and the call runs a step per
--      layer, then the nil arm's body — the walk (`Meaning.walkL`, the loop's meaning by `blk-coh`).
--   5. a tree's fold whose arms build closures returns at once (`cata-ret`, any functor), and its call is the call
--      of its answer put beside it (`AccLoop.callT`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.AccLoopLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.SourcePath using (SrcPath)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; Lᴮ)
open import Once.LinCore.Core.GradeMeaning fmt ans using (blk-coh; emb-bind)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; ret-bind; bind-assoc; bind-return)
open import Once.LinCore.CoreOpt.MonadLaws fmt ans using (fmap-bind; bind-fmap; fmap-ret)
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; blk?; sub; evL; evN; reroundL; reroundN)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM; m1-ok; m2-ok; okTriv)
open import Once.LinCore.CoreOpt.Laws fmt ans using (KT; sub-sound)
open import Once.LinCore.CoreOpt.KnownClosure fmt
  using (Kc; kc-c; kc-l; kc-loop; kc-loopE; kcAt; At; at-acc; Pos; here; pl; pr; put; Pl; pl-id; pl-∘; pl-⊗l; pl-⊗r;
         pl-a₁; pl-a₂; pl-a₃; pl-a⁻₁; pl-a⁻₂; pl-a⁻₃; pl-sl; pl-sr; pl-ρ; pl-ρ⁻; pl-λ; pl-λ⁻; pl-b; plTm; pl?;
         Fd; fd-k; fd-f; fd-g; fd-l; fd-r; fd-b; fdX; fdRest; fdBody; enTm; fd?; orM; PlAt; bodyTm)
open import Once.LinCore.CoreOpt.Structural fmt
open import Once.LinCore.CoreOpt.StructuralLaws fmt ans using (stillV; still-ret; still-∘; still-⊗; still-b)
open import Once.LinCore.CoreOpt.LeafInvariant fmt using (orM-ok)
open import Once.LinCore.CoreOpt.KnownClosureLaws fmt ans using (Calls; KcS; module Found; putF; pl-sound; fnD; fd-sound; fd-call; dropL)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf)
open import Once.LinCore.CoreOpt.AccLoop fmt

------------------------------------------------------------------------
-- A fold whose algebra returns at once returns at once, whatever its functor
------------------------------------------------------------------------

mutual
  cataV : ∀ F {X : Set} → (FS F X → X) → Mu F → X
  cataV F v (inμ w) = v (travV F F v w)

  travV : ∀ F G {X : Set} → (FS F X → X) → FS G (Mu F) → FS G X
  travV F Idf      v y        = cataV F v y
  travV F Kone     v y        = y
  travV F Kzero    v ()
  travV F (Kb b)   v y        = y
  travV F (Kμ H)   v y        = y
  travV F (G ⊕f H) v (inj₁ y) = inj₁ (travV F G v y)
  travV F (G ⊕f H) v (inj₂ y) = inj₂ (travV F H v y)
  travV F (G ⊗f H) v (y , z)  = travV F G v y , travV F H v z

module _ {Γ : Cx} (ρ : Env Γ) where
  mutual
    cata-ret : ∀ F {X : Set} {alg : FS F X → T∞ X} (v : FS F X → X) → (∀ y → alg y ≈ return∞ (v y)) → ∀ l
             → Sem.cataC ρ F alg l ≈ return∞ (cataV F v l)
    cata-ret F v h (inμ w) = ≈-trans (>>=-cong (trav-ret F F v h w) (λ _ → ≈-refl)) (≈-trans ret-bind (h (travV F F v w)))

    trav-ret : ∀ F G {X : Set} {alg : FS F X → T∞ X} (v : FS F X → X) → (∀ y → alg y ≈ return∞ (v y)) → ∀ w
             → Sem.travC ρ F G alg w ≈ return∞ (travV F G v w)
    trav-ret F Idf      v h y        = cata-ret F v h y
    trav-ret F Kone     v h y        = ≈-refl
    trav-ret F Kzero    v h ()
    trav-ret F (Kb b)   v h y        = ≈-refl
    trav-ret F (Kμ H)   v h y        = ≈-refl
    trav-ret F (G ⊕f H) v h (inj₁ y) = ≈-trans (>>=-cong (trav-ret F G v h y) (λ _ → ≈-refl)) ret-bind
    trav-ret F (G ⊕f H) v h (inj₂ y) = ≈-trans (>>=-cong (trav-ret F H v h y) (λ _ → ≈-refl)) ret-bind
    trav-ret F (G ⊗f H) v h (y , z)  =
      ≈-trans (>>=-cong (trav-ret F G v h y) (λ _ → ≈-refl)) (≈-trans ret-bind (≈-trans (>>=-cong (trav-ret F H v h z) (λ _ → ≈-refl)) ret-bind))

  open Found ρ using (FOk; LeafOk; fdW?-ok; kcAt-ok; kcLeaf-ok)
  open Calls

  ----------------------------------------------------------------------
  -- 1. A leaf run
  ----------------------------------------------------------------------

  -- a value with a run at its leaf
  runAt : ∀ {T Y X} (σ : Pos T Y) → (⟦ X ⟧ → T∞ ⟦ Y ⟧) → ⟦ put σ X ⟧ → T∞ ⟦ T ⟧
  runAt here k a         = k a
  runAt (pl σ) k (a , b) = fmap∞ (_, b) (runAt σ k a)
  runAt (pr σ) k (a , b) = fmap∞ (a ,_) (runAt σ k b)

  private
    -- a pair's half run then mapped, the other a value
    half : ∀ {X Y Z : Set} (M : T∞ X) (h : X → Y) (K : Y → T∞ Z) (N : X → T∞ Z) → (∀ x → K (h x) ≈ N x) → (fmap∞ h M >>=∞ K) ≈ (M >>=∞ N)
    half M h K N hk = ≈-trans (fmap-bind h M K) (>>=-cong ≈-refl hk)

    -- a generator: a value moved
    gen : ∀ {X Y Z : Set} (M : T∞ X) (h : X → Y) (w : Y → T∞ Z) (h′ : X → Z) → (∀ x → w (h x) ≈ return∞ (h′ x)) → (fmap∞ h M >>=∞ w) ≈ fmap∞ h′ M
    gen M h w h′ = half M h w (λ x → return∞ (h′ x))

    -- a generator over a run in a pair in a pair
    gen₂ : ∀ {X Y Y′ Z : Set} (M : T∞ X) (h : X → Y) (j : Y → Y′) (w : Y′ → T∞ Z) (h′ : X → Z) → (∀ x → w (j (h x)) ≈ return∞ (h′ x))
         → (fmap∞ j (fmap∞ h M) >>=∞ w) ≈ fmap∞ h′ M
    gen₂ M h j w h′ hw = ≈-trans (fmap-bind j (fmap∞ h M) w) (gen M h (λ y → w (j y)) h′ hw)

    -- two maps are one
    fuse : ∀ {X Y Z : Set} (M : T∞ X) (h : X → Y) (j : Y → Z) → fmap∞ (λ x → j (h x)) M ≈ fmap∞ j (fmap∞ h M)
    fuse M h j = ≈-sym (gen M h (λ y → return∞ (j y)) (λ x → j (h x)) (λ _ → ≈-refl))

    -- a pair whose other half is structural: that half is its value
    pairL : ∀ {E A B C D} (f : Tm Γ E A B) {g : Tm Γ E C D} (s : Still g) e a b → Lᶜ ρ (f ⊗l g) e (a , b) ≈ fmap∞ (_, stillV ρ s e b) (Lᶜ ρ f e a)
    pairL f s e a b = >>=-cong ≈-refl (λ a′ → ≈-trans (>>=-cong (still-ret ρ s e b) (λ _ → ≈-refl)) ret-bind)

    pairR : ∀ {E A B C D} {f : Tm Γ E A B} (g : Tm Γ E C D) (s : Still f) e a b → Lᶜ ρ (f ⊗l g) e (a , b) ≈ fmap∞ (stillV ρ s e a ,_) (Lᶜ ρ g e b)
    pairR g s e a b = ≈-trans (>>=-cong (still-ret ρ s e a) (λ _ → ≈-refl)) ret-bind

    -- a run inside a frame before a map, and after it: the frame taken outside
    framed : ∀ {X₁ X₂ Y Z W W′ : Set} (R : T∞ X₁) (N : X₁ → T∞ X₂) (M : T∞ Y) (R′ : Y → T∞ X₂) (h : X₁ → W) (j : X₂ → Z) (h′ : Y → W′)
             (w : W → T∞ Z) (r : W′ → T∞ Z) {m : T∞ W′}
           → (∀ x → w (h x) ≈ fmap∞ j (N x)) → m ≈ fmap∞ h′ M → (∀ y → r (h′ y) ≈ fmap∞ j (R′ y)) → (R >>=∞ N) ≈ (M >>=∞ R′)
           → (fmap∞ h R >>=∞ w) ≈ (m >>=∞ r)
    framed R N M R′ h j h′ w r hw hm hr hh =
      ≈-trans (half R h w (λ x → fmap∞ j (N x)) hw)
        (≈-trans (bind-fmap R N j)
          (≈-trans (>>=-cong hh (λ _ → ≈-refl))
            (≈-trans (≈-sym (bind-fmap M R′ j))
              (≈-sym (≈-trans (>>=-cong hm (λ _ → ≈-refl)) (half M h′ r (λ y → fmap∞ j (R′ y)) hr))))))

  -- ★ a run at a leaf then a structural map is the map then the run at the moved leaf
  pl-run : ∀ {E T U Y X} {w : Tm Γ E T U} {σ : Pos U Y} {σ₀ : Pos T Y} (p : Pl w σ σ₀) → Still (plTm p X)
         → ∀ (k : ⟦ X ⟧ → T∞ ⟦ Y ⟧) e v → (runAt σ₀ k v >>=∞ Lᶜ ρ w e) ≈ (Lᶜ ρ (plTm p X) e v >>=∞ runAt σ k)
  pl-run pl-id s k e v = ≈-trans bind-return (≈-sym ret-bind)
  pl-run {X = X} (pl-∘ {f = f} {g} {π} {π₁} {π₀} p p′) s k e v =
    ≈-trans (≈-sym (bind-assoc (runAt π₀ k v) (Lᶜ ρ g e) (Lᶜ ρ f e)))
      (≈-trans (>>=-cong (pl-run p′ s₂ k e v) (λ _ → ≈-refl))
        (≈-trans (bind-assoc (Lᶜ ρ (plTm p′ X) e v) (runAt π₁ k) (Lᶜ ρ f e))
          (≈-trans (>>=-cong ≈-refl (λ u → pl-run p s₁ k e u))
            (≈-sym (bind-assoc (Lᶜ ρ (plTm p′ X) e v) (Lᶜ ρ (plTm p X) e) (runAt π k))))))
    where s₁ = proj₁ (still-∘ s) ; s₂ = proj₂ (still-∘ s)
  pl-run {X = X} (pl-⊗l {D = D₁} {f = f} {π} {π₀} p g) s k e (a , b) =
    framed (runAt π₀ k a) (Lᶜ ρ f e) (Lᶜ ρ (plTm p X) e a) (runAt π k) (_, b) (_, stillV ρ s₂ e b) (_, stillV ρ s₂ e b) (Lᶜ ρ (f ⊗l g) e) (runAt {X = X} (pl {B = D₁} π) k)
      (λ a′ → pairL f s₂ e a′ b) (pairL (plTm p X) s₂ e a b) (λ _ → ≈-refl) (pl-run p s₁ k e a)
    where s₁ = proj₁ (still-⊗ s) ; s₂ = proj₂ (still-⊗ s)
  pl-run {X = X} (pl-⊗r {B = B₁} {g = g} {π} {π₀} f p) s k e (a , b) =
    framed (runAt π₀ k b) (Lᶜ ρ g e) (Lᶜ ρ (plTm p X) e b) (runAt π k) (a ,_) (stillV ρ s₁ e a ,_) (stillV ρ s₁ e a ,_) (Lᶜ ρ (f ⊗l g) e) (runAt {X = X} (pr {A = B₁} π) k)
      (λ b′ → pairR g s₁ e a b′) (pairR (plTm p X) s₁ e a b) (λ _ → ≈-refl) (pl-run p s₂ k e b)
    where s₁ = proj₁ (still-⊗ s) ; s₂ = proj₂ (still-⊗ s)
  pl-run {E} (pl-a₁ {A} {B} {C} {π = σ}) s k e ((a , b) , c) =
    ≈-trans (gen₂ (runAt σ k a) (_, b) (_, c) (Lᶜ ρ (lassoc {A = A} {B} {C} {E = E}) e) (_, (b , c)) (λ _ → ≈-refl)) (≈-sym ret-bind)
  pl-run {E} (pl-a₂ {A} {B} {C} {π = σ}) s k e ((a , b) , c) =
    ≈-trans (gen₂ (runAt σ k b) (a ,_) (_, c) (Lᶜ ρ (lassoc {A = A} {B} {C} {E = E}) e) (λ b′ → a , (b′ , c)) (λ _ → ≈-refl))
      (≈-sym (≈-trans ret-bind (≈-sym (fuse (runAt σ k b) (_, c) (a ,_)))))
  pl-run {E} (pl-a₃ {A} {B} {C} {π = σ}) s k e ((a , b) , c) =
    ≈-trans (gen (runAt σ k c) ((a , b) ,_) (Lᶜ ρ (lassoc {A = A} {B} {C} {E = E}) e) (λ c′ → a , (b , c′)) (λ _ → ≈-refl))
      (≈-sym (≈-trans ret-bind (≈-sym (fuse (runAt σ k c) (b ,_) (a ,_)))))
  pl-run {E} (pl-a⁻₁ {A} {B} {C} {π = σ}) s k e (a , (b , c)) =
    ≈-trans (gen (runAt σ k a) (_, (b , c)) (Lᶜ ρ (lassoc⁻ {A = A} {B} {C} {E = E}) e) (λ a′ → (a′ , b) , c) (λ _ → ≈-refl))
      (≈-sym (≈-trans ret-bind (≈-sym (fuse (runAt σ k a) (_, b) (_, c)))))
  pl-run {E} (pl-a⁻₂ {A} {B} {C} {π = σ}) s k e (a , (b , c)) =
    ≈-trans (gen₂ (runAt σ k b) (_, c) (a ,_) (Lᶜ ρ (lassoc⁻ {A = A} {B} {C} {E = E}) e) (λ b′ → (a , b′) , c) (λ _ → ≈-refl))
      (≈-sym (≈-trans ret-bind (≈-sym (fuse (runAt σ k b) (a ,_) (_, c)))))
  pl-run {E} (pl-a⁻₃ {A} {B} {C} {π = σ}) s k e (a , (b , c)) =
    ≈-trans (gen₂ (runAt σ k c) (b ,_) (a ,_) (Lᶜ ρ (lassoc⁻ {A = A} {B} {C} {E = E}) e) ((a , b) ,_) (λ _ → ≈-refl)) (≈-sym ret-bind)
  pl-run {E} (pl-sl {A} {B} {π = σ}) s k e (a , b) = ≈-trans (gen (runAt σ k b) (a ,_) (Lᶜ ρ (lswap {A = A} {B} {E = E}) e) (_, a) (λ _ → ≈-refl)) (≈-sym ret-bind)
  pl-run {E} (pl-sr {A} {B} {π = σ}) s k e (a , b) = ≈-trans (gen (runAt σ k a) (_, b) (Lᶜ ρ (lswap {A = A} {B} {E = E}) e) (b ,_) (λ _ → ≈-refl)) (≈-sym ret-bind)
  pl-run {E} (pl-ρ {A} {π = σ}) s k e (a , tt)  = ≈-trans (half (runAt σ k a) (_, tt) (Lᶜ ρ (ρl {A = A} {E = E}) e) return∞ (λ _ → ≈-refl)) (≈-trans bind-return (≈-sym ret-bind))
  pl-run pl-ρ⁻ s k e a         = ≈-sym ret-bind
  pl-run {E} (pl-λ {A} {π = σ}) s k e (tt , a)  = ≈-trans (half (runAt σ k a) (tt ,_) (Lᶜ ρ (lul {A = A} {E = E}) e) return∞ (λ _ → ≈-refl)) (≈-trans bind-return (≈-sym ret-bind))
  pl-run pl-λ⁻ s k e a         = ≈-sym ret-bind
  pl-run (pl-b p) s k e v = pl-run p (still-b s) k tt v

  ----------------------------------------------------------------------
  -- 2. A tail call of `k` taken away
  ----------------------------------------------------------------------

  -- `b` reading `k` from its lent environment at `π` is its step `t`, then `k` at `σ` of the result
  TailE : ∀ {E S U gk A R} → Tm Γ E S U → (π : Pos E (Fn many gk A R)) (σ : Pos U R) → Tm Γ (put π One) S (put σ A) → Set
  TailE {S = S} {gk = gk} {A} {R} b π σ t = ∀ (k : ⟦ Fn many gk A R ⟧) e (x : ⟦ S ⟧)
    → Lᶜ ρ b (putF ρ One π (λ _ → k) e) x ≈ (Lᶜ ρ t e x >>=∞ runAt σ (λ a → up gk (k a)))

  -- … and from its owned input
  TailO : ∀ {E S U gk A R} → Tm Γ E S U → (π : Pos S (Fn many gk A R)) (σ : Pos U R) → Tm Γ E (put π One) (put σ A) → Set
  TailO {E = E} {gk = gk} {A} {R} b π σ t = ∀ (k : ⟦ Fn many gk A R ⟧) (e : ⟦ E ⟧) v
    → Lᶜ ρ b e (putF ρ One π (λ _ → k) v) ≈ (Lᶜ ρ t e v >>=∞ runAt σ (λ a → up gk (k a)))

  private
    -- the environment without `k` is the environment, `k` unread
    kt-no : ∀ {E Y} (π : Pos E Y) (h : ⟦ One ⟧ → ⟦ Y ⟧) e → KT ρ (kNo π) (putF ρ One π h e) e
    kt-no here h e           = tt
    kt-no (pl π) h (e₁ , e₂) = kt-no π h e₁ , refl
    kt-no (pr π) h (e₁ , e₂) = refl , kt-no π h e₂

    -- the call, then a structural map moving its result
    post : ∀ {E T U X Y} {f : Tm Γ E T U} {σ : Pos U Y} {σ₀ : Pos T Y} (p : Pl f σ σ₀) → Still (plTm p X)
         → ∀ (k : ⟦ X ⟧ → T∞ ⟦ Y ⟧) e (M : T∞ ⟦ put σ₀ X ⟧) {m : T∞ ⟦ T ⟧} → m ≈ (M >>=∞ runAt σ₀ k)
         → (m >>=∞ Lᶜ ρ f e) ≈ ((M >>=∞ Lᶜ ρ (plTm p X) e) >>=∞ runAt σ k)
    post {X = X} {f = f} {σ} {σ₀} p s k e M hm =
      ≈-trans (>>=-cong hm (λ _ → ≈-refl))
        (≈-trans (bind-assoc M (runAt σ₀ k) (Lᶜ ρ f e))
          (≈-trans (>>=-cong ≈-refl (pl-run p s k e))
            (≈-sym (bind-assoc M (Lᶜ ρ (plTm p X) e) (runAt σ k)))))

  tailE-s : ∀ {E S U gk A R} (b : Tm Γ E S U) (π : Pos E (Fn many gk A R)) (σ : Pos U R) → OkM (TailE b π σ) (tailE b π σ)
  tailByE-s : ∀ {E S U gk A R} (b : Tm Γ E S U) (v : TlE b) (π : Pos E (Fn many gk A R)) (σ : Pos U R) → OkM (TailE b π σ) (tailByE b v π σ)

  private
    tailBev-s : ∀ {gk A R g′ A′ B′} (π : Pos (Fn many g′ A′ B′) (Fn many gk A R)) (σ : Pos B′ R)
              → OkM (TailE (bev {g = g′} {A′} {B′}) π σ) (tailBev π σ)
    tailBev-s here here   = λ k e x → ≈-sym ret-bind
    tailBev-s here (pl σ) = tt
    tailBev-s here (pr σ) = tt

    tailFst-s : ∀ {E₁ E₂ S U gk A R} (π : Pos (E₁ ⊗t E₂) (Fn many gk A R)) (f : Tm Γ E₁ S U) (σ : Pos U R)
              → OkM (TailE (bfst f) π σ) (tailFst π f σ)
    tailFst-s (pl π) f σ = m1-ok (tailE f π σ) (tailE-s f π σ) (λ t h k e x → h k (proj₁ e) x)
    tailFst-s (pr π) f σ = tt

    tailSnd-s : ∀ {E₁ E₂ S U gk A R} (π : Pos (E₁ ⊗t E₂) (Fn many gk A R)) (f : Tm Γ E₂ S U) (σ : Pos U R)
              → OkM (TailE (bsnd f) π σ) (tailSnd π f σ)
    tailSnd-s (pl π) f σ = tt
    tailSnd-s (pr π) f σ = m1-ok (tailE f π σ) (tailE-s f π σ) (λ t h k e x → h k (proj₂ e) x)

    tailLend-s : ∀ {E X A₁ B₁ gk A R} (b : Tm Γ (E ⊗t X) A₁ B₁) (π : Pos E (Fn many gk A R)) (σ : Pos (X ⊗t B₁) R)
               → OkM (TailE (lend b) π σ) (tailLend b π σ)
    tailLend-s b π here   = tt
    tailLend-s b π (pl σ) = tt
    tailLend-s {X = X₁} {A = A} b π (pr σ) = m1-ok (tailE b (pl π) σ) (tailE-s b (pl π) σ) (λ t h k e → λ { (x , a) →
      ≈-trans (>>=-cong (h k (e , x) a) (λ _ → ≈-refl))
        (≈-trans (≈-sym (bind-fmap (Lᶜ ρ t (e , x) a) (runAt σ (λ a′ → up _ (k a′))) (x ,_)))
          (≈-sym (fmap-bind (x ,_) (Lᶜ ρ t (e , x) a) (runAt {X = A} (pr {A = X₁} σ) (λ a′ → up _ (k a′)))))) })

    postE-s : ∀ {E S T U gk A R} (f : Tm Γ E T U) (g : Tm Γ E S T) (π : Pos E (Fn many gk A R)) (σ : Pos U R) (m : Maybe (PlS f σ A))
            → OkM (TailE (f ∘l g) π σ) (postE f g π σ m)
    postE-s {A = A} f g π σ (just (σ₀ , p , s)) =
      m2-ok (sub (kNo π) (plTm p A)) (tailE g π σ₀) (sub-sound ρ (kNo π) (plTm p A)) (tailE-s g π σ₀)
        (λ f′ t hf h k e x →
          ≈-trans (post p s (λ a → up _ (k a)) (putF ρ One π (λ _ → k) e) (Lᶜ ρ t e x) (h k e x))
            (>>=-cong (>>=-cong ≈-refl (hf (kt-no π (λ _ → k) e))) (λ _ → ≈-refl)))
    postE-s f g π σ nothing = tt

    preE-s : ∀ {E S T U gk A R} (f : Tm Γ E T U) (g : Tm Γ E S T) (π : Pos E (Fn many gk A R)) (σ : Pos U R) m
           → OkM (λ g′ → ∀ (k : ⟦ Fn many gk A R ⟧) e x → Lᶜ ρ g (putF ρ One π (λ _ → k) e) x ≈ Lᶜ ρ g′ e x) m
           → OkM (TailE (f ∘l g) π σ) (preE f π σ m)
    preE-s f g π σ (just g′) hg = m1-ok (tailE f π σ) (tailE-s f π σ) (λ t h k e x →
      ≈-trans (>>=-cong (hg k e x) (h k e)) (≈-sym (bind-assoc (Lᶜ ρ g′ e x) (Lᶜ ρ t e) (runAt σ (λ a → up _ (k a))))))
    preE-s f g π σ nothing   hg = tt

    subNo-s : ∀ {E S T gk A R} (g : Tm Γ E S T) (π : Pos E (Fn many gk A R)) m → OkM (λ g′ → ∀ {y z} → KT ρ (kNo π) y z → ∀ a → Lᶜ ρ g y a ≈ Lᶜ ρ g′ z a) m
            → OkM (λ g′ → ∀ (k : ⟦ Fn many gk A R ⟧) e x → Lᶜ ρ g (putF ρ One π (λ _ → k) e) x ≈ Lᶜ ρ g′ e x) m
    subNo-s g π (just g′) h = λ k e x → h (kt-no π (λ _ → k) e) x
    subNo-s g π nothing   h = tt

  tailByE-s _ te-ev π σ       = tailBev-s π σ
  tailByE-s _ (te-fst f) π σ  = tailFst-s π f σ
  tailByE-s _ (te-snd f) π σ  = tailSnd-s π f σ
  tailByE-s _ (te-lend b) π σ = tailLend-s b π σ
  tailByE-s {A = A} _ (te-∘ f g) π σ =
    orM-ok (postE f g π σ (purePl A (pl? f σ))) (preE f π σ (sub (kNo π) g)) (postE-s f g π σ (purePl A (pl? f σ)))
      (preE-s f g π σ (sub (kNo π) g) (subNo-s g π (sub (kNo π) g) (sub-sound ρ (kNo π) g)))
  tailByE-s b te-other π σ = tt
  tailE-s b π σ = tailByE-s b (tlE b) π σ

  tailO-s : ∀ {E S U gk A R} (b : Tm Γ E S U) (π : Pos S (Fn many gk A R)) (σ : Pos U R) → OkM (TailO b π σ) (tailO b π σ)
  tailByO-s : ∀ {E S U gk A R} (b : Tm Γ E S U) (v : TlO b) (π : Pos S (Fn many gk A R)) (σ : Pos U R) → OkM (TailO b π σ) (tailByO b v π σ)

  private
    tailEv-s : ∀ {E gk A R g′ A′ B′} (π : Pos (Fn many g′ A′ B′ ⊗t A′) (Fn many gk A R)) (σ : Pos B′ R)
             → OkM (TailO (levω {g = g′} {A′} {B′} {E}) π σ) (tailEv π σ)
    tailEv-s (pl here) here   = λ { k e (tt , a) → ≈-sym ret-bind }
    tailEv-s (pl here) (pl σ) = tt
    tailEv-s (pl here) (pr σ) = tt
    tailEv-s (pr π) σ         = tt

    moveO-s : ∀ {E S T U gk A R} (f : Tm Γ E T U) (g : Tm Γ E S T) (π : Pos S (Fn many gk A R)) (σ : Pos U R) (m : Maybe (PlTo g π))
            → OkM (TailO (f ∘l g) π σ) (moveO f g π σ m)
    moveO-s f g π σ (just (π′ , p)) = m1-ok (tailO f π′ σ) (tailO-s f π′ σ) (λ t h k e v →
      ≈-trans (>>=-cong (pl-sound ρ p (λ _ → k) e v) (λ _ → ≈-refl))
        (≈-trans (half (Lᶜ ρ (plTm p One) e v) (putF ρ One π′ (λ _ → k)) (Lᶜ ρ f e) (λ u → Lᶜ ρ t e u >>=∞ runAt σ (λ a → up _ (k a))) (h k e))
          (≈-sym (bind-assoc (Lᶜ ρ (plTm p One) e v) (Lᶜ ρ t e) (runAt σ (λ a → up _ (k a)))))))
    moveO-s f g π σ nothing = tt

    postO-s : ∀ {E S T U gk A R} (f : Tm Γ E T U) (g : Tm Γ E S T) (π : Pos S (Fn many gk A R)) (σ : Pos U R) (m : Maybe (PlS f σ A))
            → OkM (TailO (f ∘l g) π σ) (postO f g π σ m)
    postO-s f g π σ (just (σ₀ , p , s)) = m1-ok (tailO g π σ₀) (tailO-s g π σ₀) (λ t h k e v → post p s (λ a → up _ (k a)) e (Lᶜ ρ t e v) (h k e v))
    postO-s f g π σ nothing             = tt

  tailByO-s _ to-ev π σ = tailEv-s π σ
  tailByO-s {A = A} _ (to-∘ f g) π σ =
    orM-ok (moveO f g π σ (plF? g π)) (postO f g π σ (purePl A (pl? f σ))) (moveO-s f g π σ (plF? g π)) (postO-s f g π σ (purePl A (pl? f σ)))
  tailByO-s _ (to-b f) π σ = m1-ok (tailO f π σ) (tailO-s f π σ) (λ t h k e v → h k tt v)
  tailByO-s b to-other π σ = tt
  tailO-s b π σ = tailByO-s b (tlO b) π σ

  ----------------------------------------------------------------------
  -- 3. The arms
  ----------------------------------------------------------------------

  -- a closure's body is its step, then the call of the `k` its environment holds at `πk`
  TailB : ∀ {E X gk A R} → Tm Γ E (X ⊗t A) R → (πk : Pos X (Fn many gk A R)) → Tm Γ E (put πk One ⊗t A) A → Set
  TailB {E} {gk = gk} {A} {R} b πk t = ∀ (k : ⟦ Fn many gk A R ⟧) (e : ⟦ E ⟧) v a
    → Lᶜ ρ b e (putF ρ One πk (λ _ → k) v , a) ≈ (Lᶜ ρ t e (v , a) >>=∞ λ a′ → up gk (k a′))

  private
    kcTail-s : ∀ {E X g gk A R} {c : Tm Γ E X (Fn many g A R)} (k : Kc c) (πk : Pos X (Fn many gk A R)) → OkM (TailB (bodyTm k) πk) (kcTail k πk)
    kcTail-s (kc-c b₀ γ) πk = m1-ok (tailO b₀ (pl πk) here) (tailO-s b₀ (pl πk) here) (λ t h k e v a → h k tt (v , a))
    kcTail-s {E} {X} {A = A} {R} (kc-l t γ) πk = m1-ok (tailE t πk here) (tailE-s t πk here) (λ t′ h k e v a →
      ≈-trans (dropL ρ {E} {X} {R} e (putF ρ One πk (λ _ → k) v) (Lᶜ ρ t (putF ρ One πk (λ _ → k) v) a))
        (≈-trans (h k v a) (>>=-cong (≈-sym (dropL ρ {E} {put πk One} {A} e v (Lᶜ ρ t′ v a))) (λ _ → ≈-refl))))
    kcTail-s (kc-loop c b) πk = tt
    kcTail-s (kc-loopE c b) πk = tt

    fdTail-s : ∀ {E S T g gk A R} {q : Tm Γ E S T} {π : Pos T (Fn many g A R)} (d : Fd q π) (πk : Pos (fdX d) (Fn many gk A R))
             → OkM (TailB (fdBody d) πk) (fdTail d πk)
    fdTail-s (fd-k k) πk   = kcTail-s k πk
    fdTail-s (fd-f d g) πk = fdTail-s d πk
    fdTail-s (fd-g p d) πk = fdTail-s d πk
    fdTail-s (fd-l d g) πk = fdTail-s d πk
    fdTail-s (fd-r f d) πk = fdTail-s d πk
    fdTail-s (fd-b d) πk   = m1-ok (fdTail d πk) (fdTail-s d πk) (λ t h k e v a → h k tt v a)

    -- an arm's closure, at once
    arm-ret : ∀ {E T Y} {c : Tm Γ E T Y} (d : Fd c here) (o : FOk d) (s : Still (enTm (fdRest d))) e z → Lᶜ ρ c e z ≈ return∞ (fnD ρ d o e (stillV ρ s e z))
    arm-ret d o s e z = ≈-trans (fd-sound ρ d o e z) (≈-trans (>>=-cong (still-ret ρ s e z) (λ _ → ≈-refl)) ret-bind)

    -- … its call, the body on what is left of the arm
    arm-up : ∀ {E T g A R} {c : Tm Γ E T (Fn many g A R)} (d : Fd c here) (o : FOk d) (s : Still (enTm (fdRest d))) e z a
           → up g (fnD ρ d o e (stillV ρ s e z) a) ≈ (Lᶜ ρ (enTm (fdRest d)) e z >>=∞ λ u → Lᶜ ρ (fdBody d) e (u , a))
    arm-up d o s e z a = ≈-trans (fd-call ρ d o e (stillV ρ s e z) a) (≈-sym (≈-trans (>>=-cong (still-ret ρ s e z) (λ _ → ≈-refl)) ret-bind))

  -- an arm's closures are built just now (`at-acc`)
  fdAcc : ∀ {E S T Y} (c : Tm Γ E S T) (π : Pos T Y) → OkM FOk (fd? at-acc c π)
  fdAcc c π = fdW?-ok (λ c′ → kcAt at-acc c′) (kcLeaf-ok at-acc) c π

  -- ★ the nil arm
  armCall-s : ∀ {X T g A B} (c : Tm Γ X T (Fn many g A B)) → OkM (Calls ρ c) (armCall c)
  private
    armFd-s : ∀ {X T g A B} {c : Tm Γ X T (Fn many g A B)} (m : Maybe (Fd c here)) → OkM FOk m → OkM (Calls ρ c) (callFd (pureFd m))
    armFd-s {X} {T} {A = A} (just d) o = go (still? (enTm (fdRest d)))
      where
        go : ∀ m → OkM (Calls ρ _) (callFd (m1 (d ,_) m))
        go (just s) = record { val = λ e z → fnD ρ d o e (stillV ρ s e z) ; at-ret = arm-ret d o s
          ; at-up = λ e z a → ≈-trans (arm-up d o s e z a) (≈-sym (≈-trans (>>=-cong (>>=-cong ≈-refl (λ _ → ret-bind)) (λ _ → ≈-refl))
                                (fmap-bind (_, a) (Lᶜ ρ (enTm (fdRest d)) e z) (Lᶜ ρ (fdBody d) e)))) }
        go nothing  = tt
    armFd-s nothing o = tt

    armBy-s : ∀ {X T g A B} (c : Tm Γ X T (Fn many g A B)) (v : RdV c) → OkM (Calls ρ c) (armBy c v)
    armBy-s _ (rd-fst f) = m1-ok (armCall f) (armCall-s f) (λ t h → record
      { val = λ e → val h (proj₁ e) ; at-ret = λ e → at-ret h (proj₁ e) ; at-up = λ e → at-up h (proj₁ e) })
    armBy-s _ (rd-snd f) = m1-ok (armCall f) (armCall-s f) (λ t h → record
      { val = λ e → val h (proj₂ e) ; at-ret = λ e → at-ret h (proj₂ e) ; at-up = λ e → at-up h (proj₂ e) })
    armBy-s c rd-other   = armFd-s (fd? at-acc c here) (fdAcc c here)
  armCall-s c = armBy-s c (rdV c)

  -- ★ the cons arm: a closure over `k`, its call the step, then `k`
  record Steps {E T g gk A R} (π₀ : Pos T (Fn many gk A R)) (c : Tm Γ E T (Fn many g A R)) (t : Tm Γ E (put π₀ One ⊗t A) A) : Set where
    field
      sval    : ⟦ E ⟧ → ⟦ T ⟧ → ⟦ Fn many g A R ⟧
      st-ret  : ∀ e z → Lᶜ ρ c e z ≈ return∞ (sval e z)
      st-up   : ∀ (k : ⟦ Fn many gk A R ⟧) e v a
              → up g (sval e (putF ρ One π₀ (λ _ → k) v) a) ≈ (Lᶜ ρ t e (v , a) >>=∞ λ a′ → up gk (k a′))
  open Steps

  armStep-s : ∀ {X T g A R} (π₀ : Pos T (Fn many g A R)) (c : Tm Γ X T (Fn many g A R)) → OkM (Steps π₀ c) (armStep π₀ c)
  private
    stepMv-s : ∀ {X T g A R} {c : Tm Γ X T (Fn many g A R)} (d : Fd c here) (o : FOk d) (s : Still (enTm (fdRest d))) (π₀ : Pos T (Fn many g A R))
               (m : Maybe (PlTo (enTm (fdRest d)) π₀)) → OkM (Steps π₀ c) (stepMv d π₀ m)
    stepMv-s {A = A} d o s π₀ (just (πk , p)) = m1-ok (fdTail d πk) (fdTail-s d πk) (λ t h → record
      { sval = λ e z → fnD ρ d o e (stillV ρ s e z) ; st-ret = arm-ret d o s
      ; st-up = λ k e v a →
          ≈-trans (arm-up d o s e (putF ρ One π₀ (λ _ → k) v) a)
            (≈-trans (>>=-cong (pl-sound ρ p (λ _ → k) e v) (λ _ → ≈-refl))
              (≈-trans (half (Lᶜ ρ (plTm p One) e v) (putF ρ One πk (λ _ → k)) (λ u → Lᶜ ρ (fdBody d) e (u , a)) _ (λ u → h k e u a))
                (≈-sym (≈-trans (bind-assoc (Lᶜ ρ (plTm p One ⊗l lid {A = A}) e (v , a)) (Lᶜ ρ t e) (λ a′ → up _ (k a′)))
                  (≈-trans (>>=-cong (>>=-cong ≈-refl (λ _ → ret-bind)) (λ _ → ≈-refl))
                    (fmap-bind (_, a) (Lᶜ ρ (plTm p One) e v) (λ w → Lᶜ ρ t e w >>=∞ λ a′ → up _ (k a′)))))))) })
    stepMv-s d o s π₀ nothing = tt

    stepFd-s : ∀ {X T g A R} {c : Tm Γ X T (Fn many g A R)} (π₀ : Pos T (Fn many g A R)) (m : Maybe (Fd c here)) → OkM FOk m
             → OkM (Steps π₀ c) (stepFd π₀ (pureFd m))
    stepFd-s {c = c} π₀ (just d) o = go (still? (enTm (fdRest d)))
      where
        go : ∀ m → OkM (Steps π₀ c) (stepFd π₀ (m1 (d ,_) m))
        go (just s) = stepMv-s d o s π₀ (plF? (enTm (fdRest d)) π₀)
        go nothing  = tt
    stepFd-s π₀ nothing o = tt

    stepBy-s : ∀ {X T g A R} (π₀ : Pos T (Fn many g A R)) (c : Tm Γ X T (Fn many g A R)) (v : RdV c) → OkM (Steps π₀ c) (stepBy π₀ c v)
    stepBy-s π₀ _ (rd-fst f) = m1-ok (armStep π₀ f) (armStep-s π₀ f) (λ t h → record
      { sval = λ e → sval h (proj₁ e) ; st-ret = λ e → st-ret h (proj₁ e) ; st-up = λ k e → st-up h k (proj₁ e) })
    stepBy-s π₀ _ (rd-snd f) = m1-ok (armStep π₀ f) (armStep-s π₀ f) (λ t h → record
      { sval = λ e → sval h (proj₂ e) ; st-ret = λ e → st-ret h (proj₂ e) ; st-up = λ k e → st-up h k (proj₂ e) })
    stepBy-s π₀ c rd-other   = stepFd-s π₀ (fd? at-acc c here) (fdAcc c here)
  armStep-s π₀ c = stepBy-s π₀ c (rdV c)

  ----------------------------------------------------------------------
  -- 4. The fold, by the list's induction
  ----------------------------------------------------------------------

  module _ {X g A B} {n : Tm Γ X One (Fn many g A B)} {nc : Tm Γ X (One ⊗t A) B} (cn : Calls ρ n nc) (βn : Blk nc) where

    -- a list
    module _ {b} {k : Tm Γ X (Bt b ⊗t Fn many g A B) (Fn many g A B)} {st : Tm Γ X ((Bt b ⊗t One) ⊗t A) A}
             (ck : Steps (pr here) k st) (βs : Blk st) where

      -- the arms' closures, nested
      valL : ⟦ X ⟧ → Mu (Kone ⊕f (Kb b ⊗f Idf)) → ⟦ Fn many g A B ⟧
      valL z (inμ (inj₁ u))       = val cn z tt
      valL z (inμ (inj₂ (h , t))) = sval ck z (h , valL z t)

      foldL-ret : ∀ {pa : SrcPath} z l → Lᶜ ρ (lcata (Kone ⊕f (Kb b ⊗f Idf)) {at = pa} owns (lcase n k)) z l ≈ return∞ (valL z l)
      foldL-ret z (inμ (inj₁ u)) = ≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) (≈-trans ret-bind (at-ret cn z tt))
      foldL-ret {pa} z (inμ (inj₂ (h , t))) =
        ≈-trans (>>=-cong (≈-trans (>>=-cong (≈-trans ret-bind (≈-trans (>>=-cong (foldL-ret {pa} z t) (λ _ → ≈-refl)) ret-bind)) (λ _ → ≈-refl)) ret-bind) (λ _ → ≈-refl))
          (≈-trans ret-bind (st-ret ck z (h , valL z t)))

      walkL-up : ∀ z l a → up g (valL z l a) ≈ emb (walkL (Lᴮ ρ βn z) (Lᴮ ρ βs z) l a)
      walkL-up z (inμ (inj₁ u)) a       = ≈-trans (at-up cn z tt a) (blk-coh ρ βn z (tt , a))
      walkL-up z (inμ (inj₂ (h , t))) a =
        ≈-trans (st-up ck (valL z t) z (h , tt) a)
          (≈-trans (>>=-cong (blk-coh ρ βs z ((h , tt) , a)) (walkL-up z t))
            (emb-bind (Lᴮ ρ βs z ((h , tt) , a)) (walkL (Lᴮ ρ βn z) (Lᴮ ρ βs z) t)))

      foldL-s : ∀ {pa : SrcPath} → Calls ρ (lcata (Kone ⊕f (Kb b ⊗f Idf)) {at = pa} owns (lcase n k)) (liter _ (k-roundL βn βs))
      foldL-s {pa} = record { val = valL ; at-ret = foldL-ret {pa}
                       ; at-up = λ z l a → ≈-trans (walkL-up z l a) (≈-sym (blk-coh ρ (k-walkL {βn = βn} {βs}) z (l , a))) }

    -- a counter
    module _ {k : Tm Γ X (Fn many g A B) (Fn many g A B)} {st : Tm Γ X (One ⊗t A) A} (ck : Steps here k st) (βs : Blk st) where

      valN : ⟦ X ⟧ → Mu (Kone ⊕f Idf) → ⟦ Fn many g A B ⟧
      valN z (inμ (inj₁ u)) = val cn z tt
      valN z (inμ (inj₂ t)) = sval ck z (valN z t)

      foldN-ret : ∀ {pa : SrcPath} z l → Lᶜ ρ (lcata (Kone ⊕f Idf) {at = pa} owns (lcase n k)) z l ≈ return∞ (valN z l)
      foldN-ret z (inμ (inj₁ u)) = ≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) (≈-trans ret-bind (at-ret cn z tt))
      foldN-ret {pa} z (inμ (inj₂ t)) =
        ≈-trans (>>=-cong (≈-trans (>>=-cong (foldN-ret {pa} z t) (λ _ → ≈-refl)) ret-bind) (λ _ → ≈-refl)) (≈-trans ret-bind (st-ret ck z (valN z t)))

      walkN-up : ∀ z l a → up g (valN z l a) ≈ emb (walkN (Lᴮ ρ βn z) (Lᴮ ρ βs z) l a)
      walkN-up z (inμ (inj₁ u)) a = ≈-trans (at-up cn z tt a) (blk-coh ρ βn z (tt , a))
      walkN-up z (inμ (inj₂ t)) a =
        ≈-trans (st-up ck (valN z t) z tt a)
          (≈-trans (>>=-cong (blk-coh ρ βs z (tt , a)) (walkN-up z t))
            (emb-bind (Lᴮ ρ βs z (tt , a)) (walkN (Lᴮ ρ βn z) (Lᴮ ρ βs z) t)))

      foldN-s : ∀ {pa : SrcPath} → Calls ρ (lcata (Kone ⊕f Idf) {at = pa} owns (lcase n k)) (liter _ (k-roundN βn βs))
      foldN-s {pa} = record { val = valN ; at-ret = foldN-ret {pa}
                       ; at-up = λ z l a → ≈-trans (walkN-up z l a) (≈-sym (blk-coh ρ (k-walkN {βn = βn} {βs}) z (l , a))) }

  -- ★ a term lent its environment, which is then dropped, and its call under the same
  lent-s : ∀ {E X Y g A B} {t : Tm Γ X Y (Fn many g A B)} {w : Tm Γ X (Y ⊗t A) B} → Calls ρ t w
         → Calls ρ (lul ∘l ((drop ⊗l lid) ∘l lend (bsnd {E₁ = E} t))) (blift {E = E} (lul ∘l ((drop ⊗l lid) ∘l (lend (bsnd w) ∘l lassoc))))
  lent-s {E} {X} {Y} {g} {A} {B} {t} {w} h = record
    { val    = λ e p → val h (proj₁ p) (proj₂ p)
    ; at-ret = λ { e (z , y) → ≈-trans (dropL ρ {E} {X} {Fn many g A B} e z (Lᶜ ρ t z y)) (at-ret h z y) }
    ; at-up  = λ { e (z , y) a → ≈-trans (at-up h z y a)
                   (≈-sym (≈-trans (>>=-cong (>>=-cong ret-bind (λ _ → ≈-refl)) (λ _ → ≈-refl)) (dropL ρ {One} {X} {B} tt z (Lᶜ ρ w z (y , a))))) } }

  private
    -- the fold's leaf, `E` its level
    Loop : ∀ {X F g A B} → LTy → SrcPath → Tm Γ X (LF∙ F (Fn many g A B)) (Fn many g A B) → LTm Γ ((X ⊗t μt F) ⊗t A) B → Set
    Loop {F = F} E pa alg b = Calls ρ (lul ∘l ((drop ⊗l lid) ∘l lend (bsnd {E₁ = E} (lcata F {at = pa} owns alg)))) (blift b)

    loopB-s : ∀ {X F g A B} E pa {alg : Tm Γ X (LF∙ F (Fn many g A B)) (Fn many g A B)} (m : Maybe (Tm Γ X (μt F ⊗t A) B))
            → OkM (Calls ρ (lcata F {at = pa} owns alg)) m → OkM (Loop E pa alg) (loopB m)
    loopB-s E pa (just w) h = lent-s h
    loopB-s E pa nothing  h = tt

    roundL-s : ∀ {X b g A B} pa {n : Tm Γ X One (Fn many g A B)} {k : Tm Γ X (Bt b ⊗t Fn many g A B) (Fn many g A B)}
               {nc : Tm Γ X (One ⊗t A) B} {st : Tm Γ X ((Bt b ⊗t One) ⊗t A) A} → Calls ρ n nc → Steps (pr here) k st
             → (mn : Maybe (Blk nc)) (ms : Maybe (Blk st)) → OkM (Calls ρ (lcata (Kone ⊕f (Kb b ⊗f Idf)) {at = pa} owns (lcase n k))) (evL mn ms)
    roundL-s pa cn ck (just βn) (just βs) = foldL-s cn βn ck βs
    roundL-s pa cn ck (just βn) nothing   = tt
    roundL-s pa cn ck nothing   ms        = tt

    roundN-s : ∀ {X g A B} pa {n : Tm Γ X One (Fn many g A B)} {k : Tm Γ X (Fn many g A B) (Fn many g A B)}
               {nc : Tm Γ X (One ⊗t A) B} {st : Tm Γ X (One ⊗t A) A} → Calls ρ n nc → Steps here k st
             → (mn : Maybe (Blk nc)) (ms : Maybe (Blk st)) → OkM (Calls ρ (lcata (Kone ⊕f Idf) {at = pa} owns (lcase n k))) (evN mn ms)
    roundN-s pa cn ck (just βn) (just βs) = foldN-s cn βn ck βs
    roundN-s pa cn ck (just βn) nothing   = tt
    roundN-s pa cn ck nothing   ms        = tt

    armsL-s : ∀ {X b g A B} E pa {n : Tm Γ X One (Fn many g A B)} {k : Tm Γ X (Bt b ⊗t Fn many g A B) (Fn many g A B)} mn ms
            → OkM (Calls ρ n) mn → OkM (Steps (pr here) k) ms
            → OkM (Loop {F = Kone ⊕f (Kb b ⊗f Idf)} E pa (lcase n k)) (loopR l-list mn (m1 (castP l-list (Fn many g A B) (μt (Kone ⊕f (Kb b ⊗f Idf)))) ms))
    armsL-s E pa (just nc) (just st) cn ck = loopB-s E pa (reroundL nc st) (roundL-s pa cn ck (blk? nc) (blk? st))
    armsL-s E pa (just nc) nothing   cn ck = tt
    armsL-s E pa nothing   ms        cn ck = tt

    armsN-s : ∀ {X g A B} E pa {n : Tm Γ X One (Fn many g A B)} {k : Tm Γ X (Fn many g A B) (Fn many g A B)} mn ms
            → OkM (Calls ρ n) mn → OkM (Steps here k) ms
            → OkM (Loop {F = Kone ⊕f Idf} E pa (lcase n k)) (loopR l-nat mn (m1 (castP l-nat (Fn many g A B) (μt (Kone ⊕f Idf))) ms))
    armsN-s E pa (just nc) (just st) cn ck = loopB-s E pa (reroundN nc st) (roundN-s pa cn ck (blk? nc) (blk? st))
    armsN-s E pa (just nc) nothing   cn ck = tt
    armsN-s E pa nothing   ms        cn ck = tt

    loopL-s : ∀ {X b g A B} E pa (alg : Tm Γ X (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) (Fn many g A B)) (Fn many g A B)) (v : CsV alg)
            → OkM (Loop {F = Kone ⊕f (Kb b ⊗f Idf)} E pa alg) (loopC l-list alg v)
    loopL-s E pa _ (cs-case n k) = armsL-s E pa (armCall n) (armStep (pr here) k) (armCall-s n) (armStep-s (pr here) k)
    loopL-s E pa alg cs-other    = tt

    loopN-s : ∀ {X g A B} E pa (alg : Tm Γ X (LF∙ (Kone ⊕f Idf) (Fn many g A B)) (Fn many g A B)) (v : CsV alg)
            → OkM (Loop {F = Kone ⊕f Idf} E pa alg) (loopC l-nat alg v)
    loopN-s E pa _ (cs-case n k) = armsN-s E pa (armCall n) (armStep here k) (armCall-s n) (armStep-s here k)
    loopN-s E pa alg cs-other    = tt

    -- a tree's fold (plan 0.159 C7): its arms closures built at once, so is the fold, and its call is one beside it
    cataT-s : ∀ {X F g A B} pa {alg : Tm Γ X (LF∙ F (Fn many g A B)) (Fn many g A B)} (va : ⟦ X ⟧ → ⟦ LF∙ F (Fn many g A B) ⟧ → ⟦ Fn many g A B ⟧)
            → (∀ e z → Lᶜ ρ alg e z ≈ return∞ (va e z)) → Calls ρ (lcata F {at = pa} owns alg) (levω ∘l (lcata F {at = pa} owns alg ⊗l lid))
    cataT-s {F = F} {g} pa {alg} va h = record
      { val    = λ e → cataV F (λ y → va e (coh⁻¹ F _ y))
      ; at-ret = cr
      ; at-up  = λ e l a → ≈-sym (≈-trans (>>=-cong (≈-trans (>>=-cong (cr e l) (λ _ → ≈-refl)) (≈-trans ret-bind ret-bind)) (λ _ → ≈-refl)) ret-bind) }
      where
        cr : ∀ e l → Lᶜ ρ (lcata F {at = pa} owns alg) e l ≈ return∞ (cataV F (λ y → va e (coh⁻¹ F _ y)) l)
        cr e l = cata-ret F (λ y → va e (coh⁻¹ F _ y)) (λ y → h e (coh⁻¹ F _ y)) l

    -- (the algebra returns at once, at general indices: a functor's layer does not unify with a sum)
    Built : ∀ {X T C} → Tm Γ X T C → Set
    Built {X} {T} {C} alg = Σ (⟦ X ⟧ → ⟦ T ⟧ → ⟦ C ⟧) λ va → ∀ e z → Lᶜ ρ alg e z ≈ return∞ (va e z)

    built-s : ∀ {X T g A B} (alg : Tm Γ X T (Fn many g A B)) (v : CsV alg) → builtArms alg v ≡ true → Built alg
    built-s {X} {g = g} {A} {B} _ (cs-case {S₁} {S₂} n k) = arms (armCall n) (armCall k) (armCall-s n) (armCall-s k)
      where
        arms : ∀ mn mk → OkM (Calls ρ n) mn → OkM (Calls ρ k) mk → is-just mn ∧ is-just mk ≡ true → Built (lcase n k)
        arms (just _) (just _) cn ck _ =
          (λ { e (inj₁ z) → val cn e z ; e (inj₂ z) → val ck e z }) , λ { e (inj₁ z) → at-ret cn e z ; e (inj₂ z) → at-ret ck e z }
        arms (just _) nothing  cn ck ()
        arms nothing  mk       cn ck ()
    built-s alg cs-other ()

    treeT-s : ∀ {X F g A B} E pa (alg : Tm Γ X (LF∙ F (Fn many g A B)) (Fn many g A B)) b → (b ≡ true → Built alg)
            → OkM (Loop E pa alg) (if b then just (callT pa alg) else nothing)
    treeT-s E pa alg false h = tt
    treeT-s E pa alg true  h = lent-s (cataT-s pa (proj₁ (h refl)) (proj₂ (h refl)))

    ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
    ∧-r true  e = e
    ∧-r false ()

    loopF-s : ∀ {X F g A B} E pa (ml : Maybe (LoopL F)) (alg : Tm Γ X (LF∙ F (Fn many g A B)) (Fn many g A B)) → OkM (Loop E pa alg) (loopF ml pa alg)
    loopF-s {F = F} E pa (just l-list) alg = treeT-s E pa alg (builtArms alg (csV alg)) (λ e → built-s alg (csV alg) e)
    loopF-s E pa (just l-nat) alg  = loopN-s E pa alg (csV alg)
    loopF-s {F = F} E pa nothing alg = treeT-s E pa alg (is-just (layerOf F) ∧ builtArms alg (csV alg)) (λ e → built-s alg (csV alg) (∧-r (is-just (layerOf F)) e))

    acFn-s : ∀ {E Xa F C} {pa : SrcPath} (alg : Tm Γ Xa (LF∙ F C) C) (v : FnV C) → OkM (KcS ρ) (acFn {E = E} {at = pa} alg v)
    acFn-s {E} {F = F} {pa = pa} alg (fv g A B) = m1-ok (loopF (loopL? F) pa alg) (loopF-s E pa (loopL? F) alg) (λ _ h → h)
    acFn-s alg fv-other                         = tt

    acBy-s : ∀ {E X Y} (c : Tm Γ E X Y) (v : AcV c) → OkM (KcS ρ) (acBy c v)
    acBy-s _ (av {C = C} alg) = acFn-s alg (fnV C)
    acBy-s c av-other         = tt

  -- ★ THE LAW: every closure the call rule takes computes its function pa once, whose call is the rule's body
  accLeaf-s : ∀ tl → LeafOk (accLeaf tl)
  accLeaf-s tl c = orM-ok (kcAt tl c) (ac? c) (kcAt-ok tl c) (acBy-s c (acV c))

  ----------------------------------------------------------------------
  -- 6. (plan 0.159 arm 3, foldl) A LENT list's fold applied at once (`AccLoop.lentLeaf`, taken in
  -- `CoreOpt.LentPass`): the fold returns at once (`bcata-ret`), its call is the fold and its call side by
  -- side (`bcataT-s`), and the leaf's call, its algebra's environment made at once (`Still`), `callTB`
  ----------------------------------------------------------------------

  mutual
    bcataV : ∀ F {X : Set} → (FS F (Mu F) → FS (shapeF F) X → X) → Mu F → X
    bcataV F v (inμ w) = v w (btravV F F v w)

    btravV : ∀ F G {X : Set} → (FS F (Mu F) → FS (shapeF F) X → X) → FS G (Mu F) → FS (shapeF G) X
    btravV F Idf      v y        = bcataV F v y
    btravV F Kone     v y        = tt
    btravV F Kzero    v ()
    btravV F (Kb _)   v y        = y
    btravV F (Kμ _)   v y        = tt
    btravV F (G ⊕f H) v (inj₁ y) = inj₁ (btravV F G v y)
    btravV F (G ⊕f H) v (inj₂ z) = inj₂ (btravV F H v z)
    btravV F (G ⊗f H) v (y , z)  = btravV F G v y , btravV F H v z

  mutual
    bcata-ret : ∀ F {X : Set} {alg : FS F (Mu F) → FS (shapeF F) X → T∞ X} (v : FS F (Mu F) → FS (shapeF F) X → X)
              → (∀ w y → alg w y ≈ return∞ (v w y)) → ∀ l → Sem.bcataC ρ F alg l ≈ return∞ (bcataV F v l)
    bcata-ret F v h (inμ w) = ≈-trans (>>=-cong (btrav-ret F F v h w) (λ _ → ≈-refl)) (≈-trans ret-bind (h w (btravV F F v w)))

    btrav-ret : ∀ F G {X : Set} {alg : FS F (Mu F) → FS (shapeF F) X → T∞ X} (v : FS F (Mu F) → FS (shapeF F) X → X)
              → (∀ w y → alg w y ≈ return∞ (v w y)) → ∀ w → Sem.travS ρ F G alg w ≈ return∞ (btravV F G v w)
    btrav-ret F Idf      v h y        = bcata-ret F v h y
    btrav-ret F Kone     v h y        = ≈-refl
    btrav-ret F Kzero    v h ()
    btrav-ret F (Kb b)   v h y        = ≈-refl
    btrav-ret F (Kμ H)   v h y        = ≈-refl
    btrav-ret F (G ⊕f H) v h (inj₁ y) = ≈-trans (>>=-cong (btrav-ret F G v h y) (λ _ → ≈-refl)) ret-bind
    btrav-ret F (G ⊕f H) v h (inj₂ z) = ≈-trans (>>=-cong (btrav-ret F H v h z) (λ _ → ≈-refl)) ret-bind
    btrav-ret F (G ⊗f H) v h (y , z)  =
      ≈-trans (>>=-cong (btrav-ret F G v h y) (λ _ → ≈-refl)) (≈-trans ret-bind (≈-trans (>>=-cong (btrav-ret F H v h z) (λ _ → ≈-refl)) ret-bind))

  -- the lent fold's value at its environment (the list beside the algebra's)
  bvalB : ∀ {Xa F C} → (⟦ LF∙ F (μt F) ⊗t Xa ⟧ → ⟦ LF∙ (shapeF F) C ⟧ → ⟦ C ⟧) → ⟦ μt F ⊗t Xa ⟧ → ⟦ One ⟧ → ⟦ C ⟧
  bvalB {F = F} va xe _ = bcataV F (λ w y → va (coh⁻¹ F _ w , proj₂ xe) (coh⁻¹ (shapeF F) _ y)) (proj₁ xe)

  bcataT-s : ∀ {Xa F g A B} pa (p : lentOn ≡ true) {alg : Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) (Fn many g A B)) (Fn many g A B)}
             (va : ⟦ LF∙ F (μt F) ⊗t Xa ⟧ → ⟦ LF∙ (shapeF F) (Fn many g A B) ⟧ → ⟦ Fn many g A B ⟧)
           → (∀ e z → Lᶜ ρ alg e z ≈ return∞ (va e z))
           → Calls ρ (lcata F {at = pa} (borrows p) alg) (levω ∘l (lcata F {at = pa} (borrows p) alg ⊗l lid))
  bcataT-s {Xa} {F} {g} {A} {B} pa p {alg} va h = record
    { val    = bvalB {Xa} {F} {Fn many g A B} va
    ; at-ret = cr
    ; at-up  = cu }
    where
      cr : ∀ e u → Lᶜ ρ (lcata F {at = pa} (borrows p) alg) e u ≈ return∞ (bvalB {Xa} {F} {Fn many g A B} va e u)
      cu : ∀ e u a → up g (bvalB {Xa} {F} {Fn many g A B} va e u a) ≈ Lᶜ ρ (levω ∘l (lcata F {at = pa} (borrows p) alg ⊗l lid {A = A})) e (u , a)
      cu (x , e) u a = ≈-sym (≈-trans (>>=-cong (≈-trans (>>=-cong (cr (x , e) u) (λ _ → ≈-refl)) (≈-trans ret-bind ret-bind)) (λ _ → ≈-refl)) ret-bind)
      cr (x , e) u = bcata-ret F (λ w y → va (coh⁻¹ F _ w , e) (coh⁻¹ (shapeF F) _ y)) (λ w y → h (coh⁻¹ F _ w , e) (coh⁻¹ (shapeF F) _ y)) x

  -- ★ a lent fold's term, its algebra's environment made at once, then lent and dropped: its call under the same
  lentB-s : ∀ {Xa S F g A B} {t : Tm Γ (μt F ⊗t Xa) One (Fn many g A B)} {w : Tm Γ (μt F ⊗t Xa) (One ⊗t A) B}
            {r : Tm Γ (μt F) S (Xa ⊗t One)} → Calls ρ t w → (sr : Still r)
          → Calls ρ (lul ∘l ((drop ⊗l lid) ∘l (lend t ∘l r))) (lul ∘l ((drop ⊗l lid) ∘l (lend w ∘l (lassoc ∘l (r ⊗l lid)))))
  lentB-s {Xa} {S} {F} {g} {A} {B} {t} {w} {r} h sr = record
    { val    = λ l s → val h (l , proj₁ (stillV ρ sr l s)) (proj₂ (stillV ρ sr l s))
    ; at-ret = λ l s →
        ≈-trans (>>=-cong (>>=-cong (≈-trans (>>=-cong (still-ret ρ sr l s) (λ _ → ≈-refl)) ret-bind) (λ _ → ≈-refl)) (λ _ → ≈-refl))
          (≈-trans (dropL ρ {μt F} {Xa} {Fn many g A B} l (proj₁ (stillV ρ sr l s)) (Lᶜ ρ t (l , proj₁ (stillV ρ sr l s)) (proj₂ (stillV ρ sr l s))))
            (at-ret h (l , proj₁ (stillV ρ sr l s)) (proj₂ (stillV ρ sr l s))))
    ; at-up  = λ l s a → ≈-trans (at-up h (l , proj₁ (stillV ρ sr l s)) (proj₂ (stillV ρ sr l s)) a)
        (≈-sym (≈-trans (>>=-cong (>>=-cong
          (≈-trans (>>=-cong (≈-trans (>>=-cong (≈-trans (pairR (lid {A = A}) sr l s a) ret-bind) (λ _ → ≈-refl)) ret-bind) (λ _ → ≈-refl)) ret-bind)
          (λ _ → ≈-refl)) (λ _ → ≈-refl))
          (dropL ρ {μt F} {Xa} {B} l (proj₁ (stillV ρ sr l s)) (Lᶜ ρ w (l , proj₁ (stillV ρ sr l s)) (proj₂ (stillV ρ sr l s) , a))))) }

  -- (the algebra under its lent environment's own half, `bsnd`)
  builtBy-s : ∀ {X T g A B} (alg : Tm Γ X T (Fn many g A B)) (v : BsV alg) → builtBy alg v ≡ true → Built alg
  builtBy-s _ (bs a) e = (λ { (e₁ , e₂) z → proj₁ (built-s a (csV a) e) e₂ z }) , λ { (e₁ , e₂) z → proj₂ (built-s a (csV a) e) e₂ z }
  builtBy-s alg bs-o e = built-s alg (csV alg) e

  private
    LoopB : ∀ {Xa S F g A B} → SrcPath → lentOn ≡ true → Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) (Fn many g A B)) (Fn many g A B)
          → Tm Γ (μt F) S (Xa ⊗t One) → Tm Γ (μt F) (S ⊗t A) B → Set
    LoopB {F = F} pa p alg r b = Calls ρ (lul ∘l ((drop ⊗l lid) ∘l (lend (lcata F {at = pa} (borrows p) alg) ∘l r))) b

    lentT-s : ∀ {Xa S F g A B} pa p (alg : Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) (Fn many g A B)) (Fn many g A B))
              (r : Tm Γ (μt F) S (Xa ⊗t One)) b → (b ≡ true → Built alg)
            → OkM (LoopB pa p alg r) (if b then m1 (λ _ → callTB pa p alg r) (still? r) else nothing)
    lentT-s pa p alg r false h = tt
    lentT-s pa p alg r true  h =
      m1-ok (still? r) (okTriv (still? r)) (λ sr _ → lentB-s (bcataT-s pa p (proj₁ (h refl)) (proj₂ (h refl))) sr)

    loopLent-s : ∀ {Xa S F g A B} (ml : Maybe (LoopL F)) pa p (alg : Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) (Fn many g A B)) (Fn many g A B))
                 (r : Tm Γ (μt F) S (Xa ⊗t One)) → OkM (LoopB pa p alg r) (loopLent ml pa p alg r)
    loopLent-s (just l-list) pa p alg r = lentT-s pa p alg r (builtR alg) (builtBy-s alg (bsV alg))
    loopLent-s (just l-nat)  pa p alg r = tt
    loopLent-s {F = F} nothing pa p alg r =
      lentT-s pa p alg r (is-just (layerOf F) ∧ builtR alg) (λ e → builtBy-s alg (bsV alg) (∧-r′ (is-just (layerOf F)) e))
      where
        ∧-r′ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
        ∧-r′ true  e = e
        ∧-r′ false ()

    abFn-s : ∀ {Xa S F C} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ (LF∙ F (μt F) ⊗t Xa) (LF∙ (shapeF F) C) C)
             (r : Tm Γ (μt F) S (Xa ⊗t One)) (v : FnV C) → OkM (KcS ρ) (abFn {at = pa} p alg r v)
    abFn-s {F = F} {pa = pa} p alg r (fv g A B) = m1-ok (loopLent (loopL? F) pa p alg r) (loopLent-s (loopL? F) pa p alg r) (λ _ h → h)
    abFn-s p alg r fv-other                     = tt

    abE-s : ∀ {E X Z Y} (h : Tm Γ E X (Z ⊗t Y)) (v : LbV h) → OkM (KcS ρ) (abE h v)
    abE-s _ (lb {C = C} p alg r) = abFn-s p alg r (fnV C)
    abE-s h lb-o                 = tt

    abD-s : ∀ {E X Y} (g : Tm Γ E X (One ⊗t Y)) (v : DrV g) → OkM (KcS ρ) (abD g v)
    abD-s _ (dr h) = abE-s h (lbV h)
    abD-s g dr-o   = tt

    abL-s : ∀ {E X Y} (c : Tm Γ E X Y) (v : LuV c) → OkM (KcS ρ) (abL c v)
    abL-s _ (lu g) = abD-s g (drV g)
    abL-s c lu-o   = tt

  -- ★ THE LENT LAW: every lent fold the rule takes computes its function at once, whose call is `callTB`
  lentLeaf-s : LeafOk lentLeaf
  lentLeaf-s c = abL-s c (luV c)
