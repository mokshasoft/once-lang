-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Laws (was `CoreOptSub`, T4b) — plan 0.159, D745 item 2, the pass's two laws
-- (D625), at one meaning of the labels `ρ`, up to plain bisimilarity:
--
--   * `known-sound`: a producer `q` that `known?` reads as `(X , k , p)`
--     computes the closures of `k` over what `p` computes (`KT k`);
--   * `go-sound`: where the environment is `k`'s closures over `z`
--     (`KT k y z`), the substituted term (`sub k t`) run at `z` is `t` run
--     at `y`: a lent call of a known closure (`bev`) is its body
--     (`kω b`: `b` at the environment, D424/D428; `kωᶜ b₀`: `b₀` on the
--     environment and the argument, the copy being its value, D480).
--
-- Neither needs the copy free (`wordsOnly`): that is the cost model's
-- condition (D625), not the meaning's (a copy is its value).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.Laws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
import Data.Bool
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; cong; sym)
open import Once.IR.Semantics.Iterative using (T∞; _>>=∞_)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; Lg; cataC; travC)
open import Once.LinCore.Events.Bisimilarity fmt ans
  using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; iter-cong; _≈[_]_; ret≈R; >>=-congR; fmap-congR; ≈→≈R)
open import Once.LinCore.Core.GradeMeaning fmt ans using (same; blk-coh)
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; blk?; wordsOnly; KEnv; kid; kω; kωᶜ; k⊗; kno; sub; go; goIt; subBev; subFst; subSnd; onlyId; WalkV; wv-L; wv-N; wv-no; walkV; evL; evN; reroundL; reroundN)
open import Once.LinCore.CoreOpt.WalkLaws fmt ans using (walkL-≈; walkN-≈; loopNo; NoRound; blkNo)
open import Once.LinCore.CoreOpt.Lifted fmt using (Known; known?; wordsKnown; known⊗; knownAfter)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM; okTriv; m1-ok; m2-ok; bind-ok)

module _ {Γ : Cx} (ρ : Env Γ) where

  -- a body at its grade, lifted, is the term (`Core.GradeMeaning.blk-coh` at `act`)
  lg-coh : ∀ g {X A B} (b : Tm Γ X A B) (γ : Gd g b) x a → up g (Lg ρ g b γ x a) ≈ Lᶜ ρ b x a
  lg-coh act b γ x a = ≈-sym (blk-coh ρ γ x a)
  lg-coh eff b γ x a = ≈-refl

  -- ★ the environment `y` is `k`'s closures over `z`
  KT : ∀ {Y X} → KEnv {Γ} Y X → ⟦ Y ⟧ → ⟦ X ⟧ → Set
  KT kid y z                       = y ≡ z
  KT (kω {g = g} b) f z            = ∀ a → up g (f a) ≈ Lᶜ ρ b z a
  KT (kωᶜ {g = g} b₀) f z          = ∀ a → up g (f a) ≈ Lᶜ ρ b₀ tt (z , a)
  KT (k⊗ k₁ k₂) y z                = KT k₁ (proj₁ y) (proj₁ z) × KT k₂ (proj₂ y) (proj₂ z)
  -- (plan 0.159 M-Acc) an environment dropped: nothing of it is read
  KT kno y z                       = ⊤

  ----------------------------------------------------------------------
  -- the fold respects bisimilar algebras (plain, one `ρ`)
  ----------------------------------------------------------------------

  mutual
    cata-cong : ∀ F {X : Set} {alg alg′ : FS F X → T∞ X} → (∀ y → alg y ≈ alg′ y) → ∀ x → cataC ρ F alg x ≈ cataC ρ F alg′ x
    cata-cong F aa (inμ w) = >>=-cong (trav-cong F F aa w) aa

    trav-cong : ∀ F G {X : Set} {alg alg′ : FS F X → T∞ X} → (∀ y → alg y ≈ alg′ y) → ∀ w → travC ρ F G alg w ≈ travC ρ F G alg′ w
    trav-cong F Idf      aa y        = cata-cong F aa y
    trav-cong F Kone     aa y        = ≈-refl
    trav-cong F Kzero    aa ()
    trav-cong F (Kb _)   aa y        = ≈-refl
    trav-cong F (Kμ _)   aa y        = ≈-refl
    trav-cong F (G ⊕f H) aa (inj₁ y) = >>=-cong (trav-cong F G aa y) (λ _ → ≈-refl)
    trav-cong F (G ⊕f H) aa (inj₂ z) = >>=-cong (trav-cong F H aa z) (λ _ → ≈-refl)
    trav-cong F (G ⊗f H) aa (y , z)  = >>=-cong (trav-cong F G aa y) (λ u → >>=-cong (trav-cong F H aa z) (λ _ → ≈-refl))

  ----------------------------------------------------------------------
  -- ★ THE SUBSTITUTION RUNS THE SAME
  ----------------------------------------------------------------------

  SubQ : ∀ {Y X A B} → KEnv {Γ} Y X → Tm Γ Y A B → Tm Γ X A B → Set
  SubQ {A = A} k t t′ = ∀ {y z} → KT k y z → ∀ (a : ⟦ A ⟧) → Lᶜ ρ t y a ≈ Lᶜ ρ t′ z a

  private
    onlyId-s : ∀ {Y X A B} (k : KEnv {Γ} Y X) (t : Tm Γ Y A B) → OkM (SubQ k t) (onlyId k t)
    onlyId-s kid        t = λ { refl a → ≈-refl }
    onlyId-s (kω b)     t = tt
    onlyId-s (kωᶜ b₀)   t = tt
    onlyId-s (k⊗ k₁ k₂) t = tt
    onlyId-s kno        t = tt

    subBev-s : ∀ {g A B X} (k : KEnv {Γ} (Fn many g A B) X) → OkM (SubQ k bev) (subBev k)
    subBev-s kid      = λ { refl a → ≈-refl }
    subBev-s (kω b)   = λ kt a → kt a
    subBev-s (kωᶜ b₀) = λ kt a → ≈-trans (kt a) (same refl)
    subBev-s kno      = tt

    ldist-s : ∀ {Y X X′ A′ B′} {k : KEnv {Γ} Y X} → SubQ k (ldist {X = X′} {A = A′} {B = B′}) ldist
    ldist-s kt (x , inj₁ a) = ≈-refl
    ldist-s kt (x , inj₂ b) = ≈-refl

    lzero-s : ∀ {Y X A′} {k : KEnv {Γ} Y X} → SubQ k (lzero {A = A′}) lzero
    lzero-s kt ()

    comp-s : ∀ {Y X A B C} (k : KEnv {Γ} Y X) (f : Tm Γ Y B C) (g : Tm Γ Y A B) f′ g′
           → SubQ k f f′ → SubQ k g g′ → SubQ k (f ∘l g) (f′ ∘l g′)
    comp-s k f g f′ g′ qf qg kt a = >>=-cong (qg kt a) (λ b → qf kt b)

    tens-s : ∀ {Y X A B C D} (k : KEnv {Γ} Y X) (f : Tm Γ Y A B) (g : Tm Γ Y C D) f′ g′
           → SubQ k f f′ → SubQ k g g′ → SubQ k (f ⊗l g) (f′ ⊗l g′)
    tens-s k f g f′ g′ qf qg kt (a , b) = >>=-cong (qf kt a) (λ a′ → >>=-cong (qg kt b) (λ _ → ≈-refl))

    case-s : ∀ {Y X A B C} (k : KEnv {Γ} Y X) (f : Tm Γ Y A C) (g : Tm Γ Y B C) f′ g′
           → SubQ k f f′ → SubQ k g g′ → SubQ k (lcase f g) (lcase f′ g′)
    case-s k f g f′ g′ qf qg kt (inj₁ a) = qf kt a
    case-s k f g f′ g′ qf qg kt (inj₂ b) = qg kt b

    cata-s : ∀ {F A Y X a} (k : KEnv {Γ} Y X) (alg : Tm Γ Y (LF∙ F A) A) alg′
           → SubQ k alg alg′ → SubQ k (lcata F {at = a} owns alg) (lcata F {at = a} owns alg′)
    cata-s {F} k alg alg′ q kt x = cata-cong F (λ y → q kt (coh⁻¹ F _ y)) x

    lend-s : ∀ {Y X X′ A B} (k : KEnv {Γ} Y X) (b : Tm Γ (Y ⊗t X′) A B) b′
           → SubQ (k⊗ k kid) b b′ → SubQ k (lend b) (lend b′)
    lend-s k b b′ q kt (x , a) = >>=-cong (q (kt , refl) a) (λ _ → ≈-refl)

    -- a loop that is no walk, over a substituted round whose evidence `blk?` decided (no walk either)
    iter-s : ∀ {Y X A B} (k : KEnv {Γ} Y X) (f : Tm Γ Y A (B ⊕t A)) (β : Blk f) f′ (β′ : Blk f′)
           → walkV β ≡ wv-no → NoRound β′ → SubQ k f f′ → SubQ k (liter f β) (liter f′ β′)
    iter-s k f β f′ β′ w w′ q {y} {z} kt a =
      ≈-trans (same (cong block (loopNo ρ w y a)))
        (≈-trans (iter-cong (λ s → q kt s) (q kt a)) (same (cong block (sym (loopNo ρ w′ z a)))))

    -- a walk over substituted parts
    evL-s : ∀ {Y X b A B} {nc : Tm Γ Y (One ⊗t A) B} {st : Tm Γ Y ((Bt b ⊗t One) ⊗t A) A} (k : KEnv {Γ} Y X)
            (βn : Blk nc) (βs : Blk st) {nc′ : Tm Γ X (One ⊗t A) B} {st′ : Tm Γ X ((Bt b ⊗t One) ⊗t A) A}
            (mn : Maybe (Blk nc′)) (ms : Maybe (Blk st′))
          → SubQ k nc nc′ → SubQ k st st′ → OkM (SubQ k (liter _ (k-roundL βn βs))) (evL mn ms)
    evL-s k βn βs (just βn′) (just βs′) qn qs kt = walkL-≈ ρ βn βs βn′ βs′ (qn kt) (qs kt)
    evL-s k βn βs (just βn′) nothing    qn qs = tt
    evL-s k βn βs nothing    ms         qn qs = tt

    evN-s : ∀ {Y X A B} {nc : Tm Γ Y (One ⊗t A) B} {st : Tm Γ Y (One ⊗t A) A} (k : KEnv {Γ} Y X)
            (βn : Blk nc) (βs : Blk st) {nc′ : Tm Γ X (One ⊗t A) B} {st′ : Tm Γ X (One ⊗t A) A}
            (mn : Maybe (Blk nc′)) (ms : Maybe (Blk st′))
          → SubQ k nc nc′ → SubQ k st st′ → OkM (SubQ k (liter _ (k-roundN βn βs))) (evN mn ms)
    evN-s k βn βs (just βn′) (just βs′) qn qs kt = walkN-≈ ρ βn βs βn′ βs′ (qn kt) (qs kt)
    evN-s k βn βs (just βn′) nothing    qn qs = tt
    evN-s k βn βs nothing    ms         qn qs = tt

  mutual
    go-sound : ∀ {Y X A B} (t : Tm Γ Y A B) (k : KEnv {Γ} Y X) → OkM (SubQ k t) (go t k)
    go-sound bev k          = subBev-s k
    go-sound (bfst f) k     = subFst-s k f
    go-sound (bsnd f) k     = subSnd-s k f
    go-sound lid k          = λ kt a → ≈-refl
    go-sound (f ∘l g) k     = m2-ok {Q = SubQ k (f ∘l g)} (go f k) (go g k) (go-sound f k) (go-sound g k) (comp-s k f g)
    go-sound (f ⊗l g) k     = m2-ok {Q = SubQ k (f ⊗l g)} (go f k) (go g k) (go-sound f k) (go-sound g k) (tens-s k f g)
    go-sound ρl k           = λ kt a → ≈-refl
    go-sound ρl⁻ k          = λ kt a → ≈-refl
    go-sound lul k          = λ kt a → ≈-refl
    go-sound lul⁻ k         = λ kt a → ≈-refl
    go-sound lassoc k       = λ kt a → ≈-refl
    go-sound lassoc⁻ k      = λ kt a → ≈-refl
    go-sound lswap k        = λ kt a → ≈-refl
    go-sound dup k          = λ kt a → ≈-refl
    go-sound drop k         = λ kt a → ≈-refl
    go-sound linl k         = λ kt a → ≈-refl
    go-sound linr k         = λ kt a → ≈-refl
    go-sound (lcase f g) k  = m2-ok {Q = SubQ k (lcase f g)} (go f k) (go g k) (go-sound f k) (go-sound g k) (case-s k f g)
    go-sound lzero k        = lzero-s {k = k}
    go-sound ldist k        = ldist-s {k = k}
    go-sound lIn k          = λ kt a → ≈-refl
    go-sound lOutμ k        = λ kt a → ≈-refl
    go-sound (lcata F {at = a} owns alg) k = m1-ok {Q = SubQ k (lcata F {at = a} owns alg)} (go alg k) (go-sound alg k) (cata-s {a = a} k alg)
    go-sound (lcata F {at = a} (borrows p) alg) k = onlyId-s k (lcata F {at = a} (borrows p) alg)
    go-sound (lclo F p) k   = λ kt a → ≈-refl
    go-sound (lapp p) k     = λ kt a → ≈-refl
    go-sound (lend b) k     = m1-ok {Q = SubQ k (lend b)} (go b (k⊗ k kid)) (go-sound b (k⊗ k kid)) (lend-s k b)
    go-sound (blift f) k    = λ kt a → ≈-refl
    go-sound (bcaseE f g) k = onlyId-s k (bcaseE f g)
    go-sound (bout f) k     = onlyId-s k (bout f)
    go-sound bcopy k        = onlyId-s k bcopy
    go-sound (bapp p) k     = onlyId-s k (bapp p)
    go-sound (llam b γ) k   = λ kt a → ≈-refl
    go-sound (llamω b γ) k  = λ kt a → ≈-refl
    go-sound lev k          = λ kt a → ≈-refl
    go-sound (llamωᶜ b₀ γ) k = λ kt a → ≈-refl
    go-sound levω k         = λ kt a → ≈-refl
    go-sound lunf k         = λ kt a → ≈-refl
    go-sound lout k         = λ kt a → ≈-refl
    go-sound (lconst v) k   = λ kt a → ≈-refl
    go-sound (lop s) k      = λ kt a → ≈-refl
    go-sound (liter f β) k  = goIt-s f β (walkV β) refl k

    -- the loop at its view (`v` is `walkV β`)
    goIt-s : ∀ {Y X A B} (f : Tm Γ Y A (B ⊕t A)) (β : Blk f) (v : WalkV β) → walkV β ≡ v → (k : KEnv {Γ} Y X)
           → OkM (SubQ k (liter f β)) (goIt f β v k)
    goIt-s _ _ (wv-L {nc = nc} {st = st} βn βs) w k =
      bind-ok {Q₁ = SubQ k nc} {Q = SubQ k (liter _ (k-roundL βn βs))} (go nc k) (λ nc′ → go st k >>= λ st′ → reroundL nc′ st′) (go-sound nc k)
        (λ nc′ qn → bind-ok {Q₁ = SubQ k st} {Q = SubQ k (liter _ (k-roundL βn βs))} (go st k) (λ st′ → reroundL nc′ st′) (go-sound st k)
          (λ st′ qs → evL-s k βn βs (blk? nc′) (blk? st′) qn qs))
    goIt-s _ _ (wv-N {nc = nc} {st = st} βn βs) w k =
      bind-ok {Q₁ = SubQ k nc} {Q = SubQ k (liter _ (k-roundN βn βs))} (go nc k) (λ nc′ → go st k >>= λ st′ → reroundN nc′ st′) (go-sound nc k)
        (λ nc′ qn → bind-ok {Q₁ = SubQ k st} {Q = SubQ k (liter _ (k-roundN βn βs))} (go st k) (λ st′ → reroundN nc′ st′) (go-sound st k)
          (λ st′ qs → evN-s k βn βs (blk? nc′) (blk? st′) qn qs))
    goIt-s f β wv-no w k =
      bind-ok {Q₁ = SubQ k f} {Q = SubQ k (liter f β)} (go f k) (λ f′ → m1 (liter f′) (blk? f′)) (go-sound f k)
              (λ f′ q → m1-ok {Q₁ = NoRound} {Q = SubQ k (liter f β)} (blk? f′) (blkNo f′) (λ β′ w′ → iter-s k f β f′ β′ w w′ q))

    subFst-s : ∀ {E₁ E₂ A B X} (k : KEnv {Γ} (E₁ ⊗t E₂) X) (f : Tm Γ E₁ A B) → OkM (SubQ k (bfst f)) (subFst k f)
    subFst-s kid f        = λ { refl a → ≈-refl }
    subFst-s kno f        = tt
    subFst-s (k⊗ k₁ k₂) f = m1-ok {Q = SubQ (k⊗ k₁ k₂) (bfst f)} (go f k₁) (go-sound f k₁) (λ f′ q kt a → q (proj₁ kt) a)

    subSnd-s : ∀ {E₁ E₂ A B X} (k : KEnv {Γ} (E₁ ⊗t E₂) X) (f : Tm Γ E₂ A B) → OkM (SubQ k (bsnd f)) (subSnd k f)
    subSnd-s kid f        = λ { refl a → ≈-refl }
    subSnd-s kno f        = tt
    subSnd-s (k⊗ k₁ k₂) f = m1-ok {Q = SubQ (k⊗ k₁ k₂) (bsnd f)} (go f k₂) (go-sound f k₂) (λ f′ q kt a → q (proj₂ kt) a)

  -- ★ `sub` is `go`
  sub-sound : ∀ {Y X A B} (k : KEnv {Γ} Y X) (t : Tm Γ Y A B) → OkM (SubQ k t) (sub k t)
  sub-sound k t = go-sound t k

  ----------------------------------------------------------------------
  -- ★ A KNOWN PRODUCER COMPUTES ITS CLOSURES
  ----------------------------------------------------------------------

  KnownS : ∀ {E S Y} → Tm Γ E S Y → Maybe (Known Γ E S Y) → Set
  KnownS {E} {S} q (just (X , k , p)) = ∀ (e : ⟦ E ⟧) (x : ⟦ S ⟧) → Lᶜ ρ q e x ≈[ KT k ] Lᶜ ρ p e x
  KnownS q nothing                    = ⊤

  private
    wordsKnown-s : ∀ {E g X A B} (b₀ : LTm Γ (X ⊗t A) B) (γ : Gd g b₀) (w : Data.Bool.Bool)
                 → KnownS (llamωᶜ {E = E} b₀ γ) (wordsKnown b₀ w)
    wordsKnown-s {g = g} b₀ γ Data.Bool.true = λ e x → ret≈R (λ a → lg-coh g b₀ γ tt (x , a))
    wordsKnown-s b₀ γ Data.Bool.false = tt

    known⊗-s : ∀ {E S₁ S₂ Y₁ Y₂} (f : Tm Γ E S₁ Y₁) (g : Tm Γ E S₂ Y₂) m n
             → KnownS f m → KnownS g n → KnownS (f ⊗l g) (known⊗ m n)
    known⊗-s f g (just (_ , k₁ , p₁)) (just (_ , k₂ , p₂)) s₁ s₂ =
      λ e x → >>=-congR (s₁ e (proj₁ x)) (λ r → fmap-congR (s₂ e (proj₂ x)) (λ r′ → r , r′))
    known⊗-s f g (just _) nothing _ _ = tt
    known⊗-s f g nothing  n       _ _ = tt

    -- the same computation, then related continuations
    bind-same : ∀ {X Y Y′ : Set} {R : Y → Y′ → Set} (m : T∞ X) {h : X → T∞ Y} {h′ : X → T∞ Y′}
              → (∀ x → h x ≈[ R ] h′ x) → (m >>=∞ h) ≈[ R ] (m >>=∞ h′)
    bind-same m {h} {h′} hh = >>=-congR (≈→≈R {R = _≡_} (λ _ → refl) (≈-refl {m = m})) (λ {x} {y} e → subst (λ z → h x ≈[ _ ] h′ z) e (hh x))

    knownAfter-s : ∀ {E S T Y} (f : Tm Γ E T Y) (g : Tm Γ E S T) m → KnownS f m → KnownS (f ∘l g) (knownAfter m g)
    knownAfter-s f g (just (_ , k , p)) sf = λ e x → bind-same (Lᶜ ρ g e x) (λ y → sf e y)
    knownAfter-s f g nothing            _  = tt

  known-sound : ∀ {E S Y} (q : Tm Γ E S Y) → KnownS q (known? q)
  known-sound (llamω {g = g} b γ) = λ e x → ret≈R (λ a → lg-coh g b γ x a)
  known-sound (llamωᶜ {X = X} b₀ γ) = wordsKnown-s b₀ γ (wordsOnly X)
  known-sound (f ⊗l g)       = known⊗-s f g (known? f) (known? g) (known-sound f) (known-sound g)
  known-sound (f ∘l g)       = knownAfter-s f g (known? f) (known-sound f)
  known-sound lid            = tt
  known-sound ρl             = tt
  known-sound ρl⁻            = tt
  known-sound lul            = tt
  known-sound lul⁻           = tt
  known-sound lassoc         = tt
  known-sound lassoc⁻        = tt
  known-sound lswap          = tt
  known-sound dup            = tt
  known-sound drop           = tt
  known-sound linl           = tt
  known-sound linr           = tt
  known-sound (lcase f g)    = tt
  known-sound lzero          = tt
  known-sound ldist          = tt
  known-sound lIn            = tt
  known-sound lOutμ          = tt
  known-sound (lcata F w alg) = tt
  known-sound (lclo F p)     = tt
  known-sound (lapp p)       = tt
  known-sound (lend b)       = tt
  known-sound (blift f)      = tt
  known-sound (bfst f)       = tt
  known-sound (bsnd f)       = tt
  known-sound (bcaseE f g)   = tt
  known-sound (bout f)       = tt
  known-sound bcopy          = tt
  known-sound (bapp p)       = tt
  known-sound (llam b γ)     = tt
  known-sound lev            = tt
  known-sound bev            = tt
  known-sound levω           = tt
  known-sound lunf           = tt
  known-sound lout           = tt
  known-sound (lconst v)     = tt
  known-sound (lop s)        = tt
  known-sound (liter f β)    = tt
