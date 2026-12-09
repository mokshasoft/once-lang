-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.HoldsImage (was `HeldI`, T4b) — plan 0.146 B1.4a: D429 amended, on the image.
--
-- A16's `Image.Holds.held-always` for the finite-code image: at every configuration
-- a closed program's image reaches, whatever its code, every event so far
-- was legal and the live cells are exactly the cells of the values it holds:
-- the current frame's and every saved frame's (D434: a call opens a frame of
-- its own, the caller's configuration saved on the return stack).
--
-- A16's invariant (`Image.Holds.Inv`), spanning the frames (`InvI`): a view sees
-- cells owned by the slots below it, in its frame or in its callers' (a
-- callee's top view is its caller's). Each new step is one of four kinds: a
-- call, or a dispatch into a cell's trampoline (D436), saves the caller's
-- configuration below its top view and operand (`enter-inv`); a return puts
-- the result back on it; a loop's turn moves nothing; a trampoline's cell
-- part opens a view owned below (as `eapply`), frees the cell and holds what
-- it held (`freed`, as `apply`), or builds a cell (as the `prim` it copies).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Data.Product.Base using (_×_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; m≤m+n; m≤n+m; 0∸n≡0; +-comm; +-identityʳ; suc-injective; +-mono-≤; +-monoˡ-≤)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Image.HoldsImage
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.IR.Semantics.Trace using (T)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Events.FrameRule fmt ans bw using (exchange)
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Sized fmt ans bw using (WSC; WSR; ws-stepI; ws-start)
open import Once.LinCore.Events.Temporaries fmt ans bw using (op-NoT)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; see; tailˢ; seeAt; Cfg; _∥_; fsz; start)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.Any as Any
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Owned; Within)
open import Once.LinCore.Image.Machine fmt bw
open BSig using (top)
open import Once.LinCore.Image.Run fmt ans bw
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; _⟫_)

------------------------------------------------------------------------
-- 1. THE FRAMES: what the saved frames hold, what their slots own.
------------------------------------------------------------------------

-- the cells the saved frames hold
OwnR : ∀ {U T} → Ret U T → Heap
OwnR []ʳ              i = 0
OwnR (frm k es os r)  i = (own es i + held os i) + OwnR r i
OwnR (k ∷ⁱ r)         i = OwnR r i

-- the cells the saved frames' slots own: what a callee's views may see
EnvR : ∀ {U T} → Ret U T → Heap
EnvR []ʳ              i = 0
EnvR (frm k es os r)  i = own es i + EnvR r i
EnvR (k ∷ⁱ r)         i = EnvR r i

-- a slot sees only cells owned below it, in its frame or by the frames
-- below (`O`)
Sees′ : ∀ {Es} → Heap → Slots Es → Set
Sees′ O []ᵉ         = ⊤
Sees′ O (vw e es)   = Within (cnt e) (λ i → own es i + O i) × Sees′ O es
Sees′ O (ln e x es) = Within (cnt e) (λ i → own es i + O i) × Sees′ O es

-- every saved frame's slots, likewise
SeesR : ∀ {U T} → Ret U T → Set
SeesR []ʳ             = ⊤
SeesR (frm k es os r) = Sees′ (EnvR r) es × SeesR r
SeesR (k ∷ⁱ r)        = SeesR r

private
  split : ∀ a {b c} → (1 ≤ a → 1 ≤ c) → 1 ≤ a + b → 1 ≤ b + c
  split zero    {b} {c} f l = ≤-trans l (m≤m+n b c)
  split (suc a) {b} {c} f l = ≤-trans (f (s≤s z≤n)) (m≤n+m c b)

  assoc : ∀ X O P → X + (O + P) ≡ (X + O) + P
  assoc = solve-∀

see-own′ : ∀ {E Es O} (es : Slots (E ∷ Es)) → Sees′ O es → Within (cnt (see es)) (λ i → own es i + O i)
see-own′ (vw e es)   (w , _) = w
see-own′ {O = O} (ln e x es) (w , _) i p =
  subst (1 ≤_) (assoc (cnt x i) (own es i) (O i)) (split (cnt e i) (w i) p)

-- the slots' cells are among the frames' cells
envR≤ : ∀ {U T} (r : Ret U T) i → EnvR r i ≤ OwnR r i
envR≤ []ʳ             i = z≤n
envR≤ (frm k es os r) i = +-mono-≤ (m≤m+n (own es i) (held os i)) (envR≤ r i)
envR≤ (k ∷ⁱ r)        i = envR≤ r i

-- a called block's frame: the caller's top view owns nothing
own-topv : ∀ t {Es} (es : Slots (t ⊳ Es)) i → own (topv t es) i ≡ 0
own-topv nothing  es i = refl
own-topv (just E) es i = refl

own-top0 : ∀ t (e : Slots (t ⊳ [])) i → own e i ≡ 0
own-top0 nothing  []ᵉ          i = refl
own-top0 (just E) (vw e []ᵉ)   i = refl

-- …and sees what the caller's top view saw
topv-sees : ∀ t {Es O} (es : Slots (t ⊳ Es)) → Sees′ O es → Sees′ (λ i → own es i + O i) (topv t es)
topv-sees nothing  es s = tt
topv-sees (just E) es s = see-own′ es s , tt

------------------------------------------------------------------------
-- 2. ★ THE INVARIANT, across the frames.
------------------------------------------------------------------------

record InvH {sh U T} (m : Cfg sh) (r : Ret U T) (n : ℕ) (h : Heap) : Set where
  field
    i-le1   : ∀ i → h i ≤ 1
    i-above : ∀ i → n ≤ serial i → h i ≡ 0
    i-ser   : SerU h                -- ★ D470: one live cell per serial
    i-exact : ∀ i → h i ≡ Owned m i + OwnR r i
    i-sees  : Sees′ (EnvR r) (Cfg.envs m)
    i-seesR : SeesR r
open InvH public

private
  cancelˡ : ∀ c {a b} → c + a ≡ c + b → a ≡ b
  cancelˡ zero    e = e
  cancelˡ (suc c) e = cancelˡ c (suc-injective e)

  cancelʳ : ∀ c {a b} → a + c ≡ b + c → a ≡ b
  cancelʳ c {a} {b} e = cancelˡ c (trans (+-comm c a) (trans e (+-comm b c)))

  -- the same cells, held otherwise in the current frame
  same : ∀ {sh sh′ U T} {m : Cfg sh} {m′ : Cfg sh′} {r : Ret U T} {n h} → InvH m r n h
       → (∀ i → Owned m i ≡ Owned m′ i) → Sees′ (EnvR r) (Cfg.envs m′) → InvH m′ r n h
  same {r = r} inv e s = record { i-le1 = i-le1 inv ; i-above = i-above inv ; i-ser = i-ser inv
                                ; i-exact = λ i → trans (i-exact inv i) (cong (_+ OwnR r i) (e i))
                                ; i-sees = s ; i-seesR = i-seesR inv }

  -- ★ a cell `j` freed, all else held: the invariant at what is held after
  freed : ∀ {sh sh′ U T} {m : Cfg sh} {m′ : Cfg sh′} {r : Ret U T} {n h} j → InvH m r n h
        → (∀ i → Owned m i ≡ δ j i + Owned m′ i) → Sees′ (EnvR r) (Cfg.envs m′)
        → OK (free j ∷ []) h × InvH m′ r n (play (free j ∷ []) h)
  freed {m = m} {m′ = m′} {r = r} {h = h} j inv e s =
    ( (fst fr , tt)
    , record { i-le1   = fst (snd fr)
             ; i-above = λ i le → trans (cong (_∸ δ j i) (i-above inv i le)) (0∸n≡0 (δ j i))
             ; i-ser   = OK-ser (free j ∷ []) h (fst fr , tt) (i-ser inv)
             ; i-exact = λ i → cancelʳ (δ j i) (trans (snd (snd (snd fr)) i) (trans (hx i) (rr (δ j i) (Owned m′ i) (OwnR r i))))
             ; i-sees  = s ; i-seesR = i-seesR inv } )
    where
      hx : ∀ i → h i ≡ (δ j i + Owned m′ i) + OwnR r i
      hx i = trans (i-exact inv i) (cong (_+ OwnR r i) (e i))
      rr : ∀ D O R → (D + O) + R ≡ (O + R) + D
      rr = solve-∀
      fr = free-step j (Owned m′) h (OwnR r) (i-le1 inv) (λ i → ≤-reflexive (sym (hx i)))

  topᵒ : ∀ {Es A S} (es : Slots Es) (v : MV A) (os : Stk S) R i
      → (own es i + (cnt v i + held os i)) + R ≡ cnt v i + ((own es i + held os i) + R)
  topᵒ es v os R i = r (own es i) (cnt v i) (held os i) R
    where r : ∀ O V H R → (O + (V + H)) + R ≡ V + ((O + H) + R)
          r = solve-∀

  xch : ∀ P V O H R W → P + V ≡ ((O + (V + H)) + R) + W → P ≡ (O + (W + H)) + R
  xch P V O H R W e = cancelʳ V (trans e (r O V H R W))
    where r : ∀ O V H R W → ((O + (V + H)) + R) + W ≡ ((O + (W + H)) + R) + V
          r = solve-∀

  -- a view of what the top view's cell holds: owned below
  inside : ∀ {E Es X O} (es : Slots (E ∷ Es)) {x : MV X} (v : MV E) → see es ≡ v
         → (∀ i → 1 ≤ cnt x i → 1 ≤ cnt v i) → Sees′ O es → Within (cnt x) (λ i → own es i + O i)
  inside es v eq sub s i p = see-own′ es s i (subst (λ z → 1 ≤ cnt z i) (sym eq) (sub i p))

  -- ★ D520: an entry below the top sees only cells owned below it
  sees-tail : ∀ {E Es O} (es : Slots (E ∷ Es)) → Sees′ O es → Sees′ O (tailˢ es)
  sees-tail (vw e es)   (_ , s) = s
  sees-tail (ln e x es) (_ , s) = s

  own-tail : ∀ {E Es} (es : Slots (E ∷ Es)) i → own (tailˢ es) i ≤ own es i
  own-tail (vw e es)   i = ≤-refl
  own-tail (ln e x es) i = m≤n+m (own es i) (cnt x i)

  seeAt-within : ∀ {T Es O} (q : T ∈ Es) (es : Slots Es) → Sees′ O es → Within (cnt (seeAt q es)) (λ i → own es i + O i)
  seeAt-within (Any.here refl) es s = see-own′ es s
  seeAt-within {O = O} (Any.there q) (vw e es) s i p = seeAt-within q es (sees-tail (vw e es) s) i p
  seeAt-within {O = O} (Any.there q) (ln e x es) s i p =
    ≤-trans (seeAt-within q es (sees-tail (ln e x es) s) i p) (+-monoˡ-≤ (O i) (m≤n+m (own es i) (cnt x i)))

  within-+ : ∀ {V W U : Heap} → Within V U → Within W U → Within (λ i → V i + W i) U
  within-+ {V} {W} {U} f g i p = go (V i) (f i) (g i) p
    where go : ∀ a → (1 ≤ a → 1 ≤ U i) → (1 ≤ W i → 1 ≤ U i) → 1 ≤ a + W i → 1 ≤ U i
          go zero    f′ g′ p′ = g′ p′
          go (suc a) f′ g′ p′ = f′ (s≤s z≤n)

  -- what the top view sees is live
  alive : ∀ {E Es S U T} (es : Slots (E ∷ Es)) (os : Stk S) (r : Ret U T) {n h} → InvH (es ∥ os) r n h
        → ∀ j → 1 ≤ cnt (see es) j → 1 ≤ h j
  alive es os r inv j seen =
    subst (1 ≤_) (sym (i-exact inv j))
      (≤-trans (see-own′ es (i-sees inv) j seen) (+-mono-≤ (m≤m+n (own es j) (held os j)) (envR≤ r j)))

------------------------------------------------------------------------
-- 3. ★ THE INVARIANT, step by step (A16's, and the image's own steps).
------------------------------------------------------------------------

-- a `prim`: the run's exchange (a fresh cell is the counter's)
prim-inv : ∀ {T Γ} {ds : Defs Γ} {Es A B S U} {g : LTm Γ A B} {r : Ret U T} {es : Slots Es} {v : MV A} {w : MV B}
             {os : Stk S} {n n′ t h}
         → Run ds g mone v n (gives w n′) t → InvH (es ∥ v ∷ˢ os) r n h → OK t h × InvH (es ∥ w ∷ˢ os) r n′ (play t h)
prim-inv {r = r} {es = es} {v = v} {w = w} {os = os} {n = n} {t = t} {h = h} run inv =
  ( fst x
  , record { i-le1 = Pre.le1 pr′ ; i-above = Pre.above pr′ ; i-ser = OK-ser t h (fst x) (i-ser inv)
           ; i-exact = λ i → xch _ (cnt v i) (own es i) (held os i) (OwnR r i) (cnt w i)
                               (trans (snd x i) (cong (_+ cnt w i) (i-exact inv i)))
           ; i-sees = i-sees inv ; i-seesR = i-seesR inv } )
  where
    pr : Pre h n v (λ i → (own es i + held os i) + OwnR r i)
    pr = record { le1 = i-le1 inv ; above = i-above inv
                 ; sub = λ i → ≤-reflexive (sym (trans (i-exact inv i) (topᵒ es v os (OwnR r i) i))) }
    x = exchange run pr lent₀
    pr′ = post run pr (fst x) (snd x)

-- ★ D513: a list's copy in one step: the core's `bcopy` leaf at the viewed list (fresh cells
-- from the counter, `copy-ok`; the frame rule's `post`)
copy-inv : ∀ {T Es F S U} {r : Ret U T} (es : Slots (μt F ∷ Es)) (os : Stk S) {n h}
         → InvH (es ∥ mone ∷ˢ os) r n h
         → OK (snd (snd (copy (see es) n))) h
           × InvH (es ∥ fst (copy (see es) n) ∷ˢ os) r (fst (snd (copy (see es) n))) (play (snd (snd (copy (see es) n))) h)
copy-inv {r = r} es os {n} {h} inv =
  ( ok
  , record { i-le1 = Pre.le1 pr′ ; i-above = Pre.above pr′ ; i-ser = OK-ser t h ok (i-ser inv)
           ; i-exact = λ i → xch _ (cnt v i) (own es i) (held os i) (OwnR r i) (cnt w i)
                               (trans (x′ i) (cong (_+ cnt w i) (i-exact inv i)))
           ; i-sees = i-sees inv ; i-seesR = i-seesR inv } )
  where
    v : MV One
    v = mone
    w = fst (copy (see es) n)
    t = snd (snd (copy (see es) n))
    ok = fst (copy-ok (see es) n h (i-above inv))
    x′ : ∀ i → play t h i + cnt v i ≡ h i + cnt w i
    x′ i = trans (Data.Nat.Properties.+-identityʳ _) (snd (copy-ok (see es) n h (i-above inv)) i)
    pr : Pre h n v (λ i → (own es i + held os i) + OwnR r i)
    pr = record { le1 = i-le1 inv ; above = i-above inv
                 ; sub = λ i → ≤-reflexive (sym (trans (i-exact inv i) (topᵒ es v os (OwnR r i) i))) }
    pr′ = post (r-leaf {ds = ε} (lf-copy {e = see es} {n = n})) pr ok x′

-- ★ a frame opened (a call, a dispatch into a trampoline): the caller's
-- configuration saved below its top view and the operand
enter-inv : ∀ {T} t {Es A B S U} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) U} {r : Ret U T} (es : Slots (t ⊳ Es)) (a : MV A)
              (os : Stk S) {n h}
          → InvH (es ∥ a ∷ˢ os) r n h
          → OK (tmp (tnew fsz) ∷ []) h × InvH (topv t es ∥ a ∷ˢ []ˢ) (frm {t = t} k es os r) n (play (tmp (tnew fsz) ∷ []) h)
enter-inv t {r = r} es a os inv =
  ( (tt , tt)
  , record { i-le1 = i-le1 inv ; i-above = i-above inv ; i-ser = i-ser inv
           ; i-exact = λ i → trans (i-exact inv i) (e i)
           ; i-sees = topv-sees t es (i-sees inv) ; i-seesR = i-sees inv , i-seesR inv } )
  where
    rr : ∀ T O A H R → T ≡ 0 → (O + (A + H)) + R ≡ (T + (A + 0)) + ((O + H) + R)
    rr T O A H R refl = q O A H R
      where q : ∀ O A H R → (O + (A + H)) + R ≡ (0 + (A + 0)) + ((O + H) + R)
            q = solve-∀
    e = λ i → rr (own (topv t es) i) (own es i) (cnt a i) (held os i) (OwnR r i) (own-topv t es i)

-- D505: the exchange keeps every count (the node keeps its id, the layers trade places)
xchg-held : ∀ {F L} {e : LF∙ F (μt F) ≡ L} {x x′ : MV (μt F)} {a a′ : MV L} → Xchg e x a x′ a′
          → ∀ i H → cnt x i + (cnt a i + H) ≡ cnt x′ i + (cnt a′ i + H)
xchg-held {e = refl} (xg {i = j} {v} {w}) i H = r (δ j i) (cnt v i) (cnt w i) H
  where r : ∀ D V W H → (D + V) + (W + H) ≡ (D + W) + (V + H)
        r = solve-∀

inv-stepH : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m m′ n n′ t h}
          → StepI c r m n t c′ r′ m′ n′ → InvH m r n h → OK t h × InvH m′ r′ n′ (play t h)
inv-stepH (i-unpair {es = es} {a = a} {b = b} {os = os}) inv =
  (tt , same inv (λ i → cong (own es i +_) (r (cnt a i) (cnt b i) (held os i))) (i-sees inv))
  where r : ∀ A B H → (A + B) + H ≡ A + (B + H)
        r = solve-∀
inv-stepH (i-pair {es = es} {a = a} {b = b} {os = os}) inv =
  (tt , same inv (λ i → cong (own es i +_) (r (cnt a i) (cnt b i) (held os i))) (i-sees inv))
  where r : ∀ A B H → A + (B + H) ≡ (A + B) + H
        r = solve-∀
inv-stepH (i-swap {es = es} {a = a} {b = b} {os = os}) inv =
  (tt , same inv (λ i → cong (own es i +_) (r (cnt a i) (cnt b i) (held os i))) (i-sees inv))
  where r : ∀ A B H → A + (B + H) ≡ B + (A + H)
        r = solve-∀
inv-stepH (i-xchg {es = es} {os = os} g) inv =
  (tt , same inv (λ i → cong (own es i +_) (xchg-held g i (held os i))) (i-sees inv))
inv-stepH i-unit inv = (tt , same inv (λ i → refl) (i-sees inv))
inv-stepH (i-prim run) inv = prim-inv run inv
inv-stepH {r = r} {h = h} (i-opend {s = s} {es = es} {x = x} {os = os} p) inv =
  ( op-OK p h
  , subst (InvH _ r _) (sym (op-play p h))
      (same inv (λ i → cong (λ z → own es i + (z + held os i)) (cnt-flat (sdom s) x i)) (i-sees inv)) )
inv-stepH i-untag inv = (tt , same inv (λ i → refl) (i-sees inv))
inv-stepH i-untag₁ inv = (tt , same inv (λ i → refl) (i-sees inv))
inv-stepH i-oncify inv = (tt , same inv (λ i → refl) (i-sees inv))
inv-stepH i-tag₁ inv = (tt , same inv (λ i → refl) (i-sees inv))
inv-stepH i-case₁ inv = (tt , same inv (λ i → refl) (i-sees inv))
inv-stepH i-case₂ inv = (tt , same inv (λ i → refl) (i-sees inv))
inv-stepH (i-elend {es = es} {x = x} {a = a} {os = os}) inv =
  (tt , same inv (λ i → r (own es i) (cnt x i) (cnt a i) (held os i)) (see-own′ es (i-sees inv) , i-sees inv))
  where r : ∀ O X A H → O + ((X + A) + H) ≡ (X + O) + (A + H)
        r = solve-∀
inv-stepH (i-eunlend {es = es} {x = x} {w = w} {os = os}) inv =
  (tt , same inv (λ i → r (own es i) (cnt x i) (cnt w i) (held os i)) (snd (i-sees inv)))
  where r : ∀ O X W H → (X + O) + (W + H) ≡ O + ((X + W) + H)
        r = solve-∀
inv-stepH i-elift inv = (tt , same inv (λ i → refl) ((λ i ()) , i-sees inv))
inv-stepH (i-shuffle (sh-epair {q = q} {e = e} {y = y} {es = es} eq)) inv =
  (tt , same inv (λ i → refl) (within-+ {V = cnt (see es)} {W = cnt e} (see-own′ es (i-sees inv)) pe , i-sees inv))
  where
    pe : Within (cnt e) _
    pe i p = ≤-trans (seeAt-within q (tailˢ es) (sees-tail es (i-sees inv)) i
                       (subst (λ z → 1 ≤ cnt z i) (sym eq) (≤-trans p (m≤n+m (cnt e i) (cnt y i)))))
                     (+-monoˡ-≤ _ (own-tail es i))
inv-stepH (i-efst {e₁ = e₁} {e₂} {es} {os} eq) inv =
  (tt , same inv (λ i → refl) (inside es {x = e₁} _ eq (λ i p → ≤-trans p (m≤m+n (cnt e₁ i) (cnt e₂ i))) (i-sees inv) , i-sees inv))
inv-stepH (i-esnd {e₁ = e₁} {e₂} {es} {os} eq) inv =
  (tt , same inv (λ i → refl) (inside es {x = e₂} _ eq (λ i p → ≤-trans p (m≤n+m (cnt e₂ i) (cnt e₁ i))) (i-sees inv) , i-sees inv))
inv-stepH {r = r} (i-eout {i = j} {v} {es} {os} eq) inv =
  ( (≤-antisym (i-le1 inv j) (alive es os r inv j seen) , tt)
  , same inv (λ i → refl) (inside es {x = v} _ eq (λ i p → ≤-trans p (m≤n+m (cnt v i) (δ j i))) (i-sees inv) , i-sees inv) )
  where
    seen : 1 ≤ cnt (see es) j
    seen = subst (λ z → 1 ≤ cnt z j) (sym eq) (subst (λ d → 1 ≤ d + cnt v j) (sym (δ-same j)) (s≤s z≤n))
inv-stepH (i-eoutq {i = j} {v} {es} {os} eq) inv =
  (tt , same inv (λ i → refl) (inside es {x = v} _ eq (λ i p → ≤-trans p (m≤n+m (cnt v i) (δ j i))) (i-sees inv) , i-sees inv))
inv-stepH (i-ecase₁ {e = e} {es} {os} eq) inv =
  (tt , same inv (λ i → refl) (inside es {x = e} _ eq (λ i p → p) (i-sees inv) , i-sees inv))
inv-stepH (i-ecase₂ {e = e} {es} {os} eq) inv =
  (tt , same inv (λ i → refl) (inside es {x = e} _ eq (λ i p → p) (i-sees inv) , i-sees inv))
inv-stepH (i-eapp {x = x} {es} {os} eq) inv =
  (tt , same inv (λ i → refl) (inside es {x = x} _ eq (λ i p → p) (i-sees inv) , i-sees inv))
inv-stepH i-epop inv = (tt , same inv (λ i → refl) (snd (i-sees inv)))
inv-stepH (i-eword _) inv = (tt , same inv (λ i → refl) (i-sees inv))
-- ★ a call: the caller's configuration saved below its top view and the argument
inv-stepH (i-call {σ = σ} {es = es} {a = a} {os = os}) inv = enter-inv (top σ) es a os inv
-- ★ a return: the result put back on the caller's configuration
inv-stepH (i-ret {t = t} {r = r} {es = es} {os = os} {e′ = e′} {b = b}) inv =
  ( (tt , tt)
  , record { i-le1 = i-le1 inv ; i-above = i-above inv ; i-ser = i-ser inv
           ; i-exact = λ i → trans (i-exact inv i) (rr (own e′ i) (own es i) (cnt b i) (held os i) (OwnR r i) (own-top0 t e′ i))
           ; i-sees = fst (i-seesR inv) ; i-seesR = snd (i-seesR inv) } )
  where
    rr : ∀ T O B H R → T ≡ 0 → (T + (B + 0)) + ((O + H) + R) ≡ (O + (B + H)) + R
    rr T O B H R refl = q O B H R
      where q : ∀ O B H R → (0 + (B + 0)) + ((O + H) + R) ≡ (O + (B + H)) + R
            q = solve-∀
-- a loop's turn: nothing moves
inv-stepH i-reti inv =
  (tt , record { i-le1 = i-le1 inv ; i-above = i-above inv ; i-ser = i-ser inv ; i-exact = i-exact inv ; i-sees = i-sees inv ; i-seesR = i-seesR inv })
inv-stepH i-loop inv =
  (tt , record { i-le1 = i-le1 inv ; i-above = i-above inv ; i-ser = i-ser inv ; i-exact = i-exact inv ; i-sees = i-sees inv ; i-seesR = i-seesR inv })
-- ★ through a cell's code word: a frame opened on its trampoline (D436)
inv-stepH (i-icall {es = es} {i = j} {x = x} {a} {os}) inv = enter-inv nothing es _ os inv
inv-stepH (i-icallω {es = es} {a = a} {os} eq) inv = enter-inv (just _) es a os inv
inv-stepH (i-iobs {es = es} {os = os}) inv = enter-inv nothing es _ os inv
inv-stepH (i-ccopy {es = es} {os = os} eq) inv = enter-inv (just _) es mone os inv
inv-stepH (i-lcopy {es = es} {os = os} _) inv = copy-inv es os inv
inv-stepH (i-ncopy {es = es} {os = os} eq) inv = enter-inv (just _) es mone os inv
inv-stepH (i-cfree {es = es} {os = os}) inv = enter-inv nothing es _ os inv
inv-stepH (i-nfree {es = es} {os = os}) inv = enter-inv nothing es _ os inv
-- ★ a trampoline's cell part
inv-stepH (i-open1 {es = es} {i = j} {x = x} {a} {os}) inv =
  freed j inv (λ i → r (own es i) (δ j i) (cnt x i) (cnt a i) (held os i)) (i-sees inv)
  where r : ∀ O D X A H → O + (((D + X) + A) + H) ≡ D + (O + ((X + A) + H))
        r = solve-∀
inv-stepH {r = r} (i-openω {i = j} {x} {es} {os} eq) inv =
  ( (≤-antisym (i-le1 inv j) (alive es os r inv j seen) , tt)
  , same inv (λ i → refl) (inside es {x = x} _ eq (λ i p → ≤-trans p (m≤n+m (cnt x i) (δ j i))) (i-sees inv) , i-sees inv) )
  where
    seen : 1 ≤ cnt (see es) j
    seen = subst (λ z → 1 ≤ cnt z j) (sym eq) (subst (λ d → 1 ≤ d + cnt x j) (sym (δ-same j)) (s≤s z≤n))
inv-stepH (i-nopen {es = es} {i = j} {p} {os}) inv =
  freed j inv (λ i → r (own es i) (δ j i) (cnt p i) (held os i)) (i-sees inv)
  where r : ∀ O D P H → O + ((D + P) + H) ≡ D + (O + (P + H))
        r = solve-∀
inv-stepH (i-copen {i = j} {x} {es} eq) inv =
  (tt , same inv (λ i → refl) (inside es {x = x} _ eq (λ i p → ≤-trans p (m≤n+m (cnt x i) (δ j i))) (i-sees inv) , i-sees inv))
inv-stepH (i-copenν {i = j} {p} {es} eq) inv =
  (tt , same inv (λ i → refl) (inside es {x = p} _ eq (λ i q → ≤-trans q (m≤n+m (cnt p i) (δ j i))) (i-sees inv) , i-sees inv))
-- a fresh cell with the viewed cell's code words: the closure's or ν's build
inv-stepH (i-reclose {lam = c1 ds b γ} eq) inv = prim-inv (r-leaf {ds = ds} lf-lam) inv
inv-stepH (i-reclose {lam = cω ds b γ} eq) inv = prim-inv (r-leaf {ds = ds} lf-lamω) inv
inv-stepH (i-reclose {lam = cωᶜ ds b₀ γ} eq) inv = prim-inv (r-leaf {ds = ds} lf-lamωᶜ) inv
inv-stepH (i-recloseν eq) inv = prim-inv (r-leaf {ds = ε} lf-unf) inv
inv-stepH (i-fopen {es = es} {i = j} {x = x} {os}) inv =
  freed j inv (λ i → r (own es i) (δ j i) (cnt x i) (held os i)) (i-sees inv)
  where r : ∀ O D X H → O + ((D + X) + H) ≡ D + (O + (X + H))
        r = solve-∀
inv-stepH (i-fopenν {es = es} {i = j} {p} {os}) inv =
  freed j inv (λ i → r (own es i) (δ j i) (cnt p i) (held os i)) (i-sees inv)
  where r : ∀ O D P H → O + ((D + P) + H) ≡ D + (O + (P + H))
        r = solve-∀

-- along a stretch of steps
inv-stepsH : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m m′ n n′ t h}
           → StepsI c r m n t c′ r′ m′ n′ → InvH m r n h → OK t h × InvH m′ r′ n′ (play t h)
inv-stepsH done inv = (tt , inv)
inv-stepsH {r′ = r′} {m′ = m′} {n′ = n′} {h = h} (_⟫_ {t₁ = t₁} {t₂} x st) inv =
  let (ok₁ , inv₁) = inv-stepH x inv
      (ok₂ , inv₂) = inv-stepsH st inv₁
  in (OK-++ t₁ t₂ h ok₁ ok₂ , subst (InvH m′ r′ n′) (sym (play-++ t₁ t₂ h)) inv₂)

start-invH : ∀ {T n} → InvH start ([]ʳ {T = T}) n (λ _ → 0)
start-invH = record { i-le1 = λ _ → z≤n ; i-above = λ _ _ → refl ; i-ser = λ _ _ () ; i-exact = λ _ → refl
                    ; i-sees = ((λ i ()) , tt) ; i-seesR = tt }


------------------------------------------------------------------------
-- 4. ★ THE INVARIANT WITH THE CELLS' SIZES (D471): every held id well-sized
------------------------------------------------------------------------

record InvI {sh U T} (m : Cfg sh) (r : Ret U T) (n : ℕ) (h : Heap) : Set where
  constructor _&ws_
  field
    i-h  : InvH m r n h
    i-ws : WSC m × WSR r
open InvI public

inv-stepI : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m m′ n n′ t h}
          → StepI c r m n t c′ r′ m′ n′ → InvI m r n h → OK t h × InvI m′ r′ n′ (play t h)
inv-stepI st (inv &ws w) = fst (inv-stepH st inv) , (snd (inv-stepH st inv) &ws ws-stepI st (fst w) (snd w))

inv-stepsI : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m m′ n n′ t h}
           → StepsI c r m n t c′ r′ m′ n′ → InvI m r n h → OK t h × InvI m′ r′ n′ (play t h)
inv-stepsI done inv = (tt , inv)
inv-stepsI {r′ = r′} {m′ = m′} {n′ = n′} {h = h} (_⟫_ {t₁ = t₁} {t₂} x st) inv =
  let (ok₁ , inv₁) = inv-stepI x inv
      (ok₂ , inv₂) = inv-stepsI st inv₁
  in (OK-++ t₁ t₂ h ok₁ ok₂ , subst (InvI m′ r′ n′) (sym (play-++ t₁ t₂ h)) inv₂)

start-invI : ∀ {T n} → InvI start ([]ʳ {T = T}) n (λ _ → 0)
start-invI = start-invH &ws (ws-start , tt)

-- ★ D429 amended, on the image: at every configuration a closed program's
-- image reaches, whatever its code, every event so far was legal and the
-- live cells are exactly the cells of the values it holds, in every frame
held-alwaysI : ∀ {T sh U} {c : Codeᴵ (One ∷ [] ∣ One ∷ []) T} {c′ : Codeᴵ sh U} {r′ : Ret U T} {m′ n′ mt}
             → StepsI c []ʳ start 0 mt c′ r′ m′ n′
             → OK mt (λ _ → 0) × (∀ i → play mt (λ _ → 0) i ≡ Owned m′ i + OwnR r′ i)
held-alwaysI st = let (ok , inv) = inv-stepsI st start-invI in (ok , i-exact (i-h inv))
