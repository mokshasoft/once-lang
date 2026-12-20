-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Spikes.SepFlat.PushFrames — plan 0.159, arm 2 (tree-general) B, the push mode's joint: the shape of the relation
-- between the VCode machine and the flat one when a function pushes words.
--
-- Both machines keep the same frame stack (the compiler's `MemRel.al-eq`): a call enters a frame marked called, a push
-- one marked pushed, holding the word in its slot 0. The suspended callers' relation (`SuspendedCallers.Chain`) gains
-- ONE constructor, `pushed`: a pushed frame above the rest of the chain, its word the same in both memories. Then
--   * a push builds `pushed`, a pop takes it apart (the same word on both sides);
--   * a call from a pushed state suspends its caller ABOVE the pushed frames (`above` over `pushed`), so the callee
--     returning gives back the chain with the pushed words in it: the structural induction's "the pushed words are
--     kept by the call discipline", with no stack invariant of its own (`keep-call-pop`);
--   * a return over a pushed frame, and a pop over a called one, fault on both sides alike (the marks): everything
--     pushed is popped before the function returns, or the run stops (BoundedStack as "everything popped").
-- A straight step keeps both memories' stacks (a bare function writes no slot): the chain stays as it is.
--
-- Found: `Chain`'s `bottom` must fix the saved frames as empty (here `[]`), or a pop at the bottom reads cells the
-- relation says nothing of; the compiler's `bottom g b a h sv fs` takes any `sv`.
------------------------------------------------------------------------

module SepFlat.PushFrames (W : Set) where

open import Data.Nat using (ℕ; zero; suc; _<_; s≤s; _≡ᵇ_)
open import Data.Nat.Properties using (≤-refl; <-trans)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

------------------------------------------------------------------------
-- 1. The frame stack both machines keep
------------------------------------------------------------------------

record Al : Set where
  constructor al
  field
    cur   : ℕ
    slots : ℕ
    saved : List (ℕ × ℕ)
    marks : List Bool
open Al

enter : Bool → ℕ → Al → Al
enter c n a = al (suc (cur a)) n ((cur a , slots a) ∷ saved a) (c ∷ marks a)

leave : Al → Al
leave (al c s []             ms) = al c s [] ms
leave (al c s ((f , t) ∷ sv) ms) = al f t sv (tl ms)
  where
    tl : List Bool → List Bool
    tl []       = []
    tl (_ ∷ xs) = xs

byPush byCall : Al → Bool
byPush (al _ _ (_ ∷ _) (false ∷ _)) = true
byPush _                            = false
byCall (al _ _ (_ ∷ _) (true ∷ _))  = true
byCall _                            = false

-- a memory: the frame stack and each frame's slot 0
record Mem : Set where
  constructor mem
  field
    alc : Al
    stk : ℕ → Maybe W
open Mem

write : ℕ → W → (ℕ → Maybe W) → ℕ → Maybe W
write g w s h = if g ≡ᵇ h then just w else s h

------------------------------------------------------------------------
-- 2. The two machines' stack steps (the outcome: a memory, or a fault)
------------------------------------------------------------------------

data Out : Set where
  ok    : Mem → Out
  fault : Out

pushM : W → Mem → Mem
pushM w (mem a s) = mem (enter false 1 a) (write (suc (cur a)) w s)

popM : Mem → Maybe (W × Mem)
popM (mem a s) = go (byPush a) (s (cur a))
  where
    go : Bool → Maybe W → Maybe (W × Mem)
    go true  (just w) = just (w , mem (leave a) s)
    go _     _        = nothing

callM : Mem → Mem
callM (mem a s) = mem (enter true 0 a) s

retM : Mem → Maybe Mem
retM (mem a s) = go (byCall a)
  where
    go : Bool → Maybe Mem
    go true  = just (mem (leave a) s)
    go false = nothing

------------------------------------------------------------------------
-- 3. The relation: the suspended callers, now with pushed frames between them
------------------------------------------------------------------------

-- a suspended caller (what `SavedAt` says of it is the compiler's; here only that it is one)
postulate Susp : Set

Saved : Set
Saved = List (ℕ × ℕ) × List Bool

savedOf : Al → Saved
savedOf a = saved a , marks a

callOver pushOver : ℕ → ℕ → Saved → Saved
callOver f t (sv , ms) = (f , t) ∷ sv , true ∷ ms
pushOver f t (sv , ms) = (f , t) ∷ sv , false ∷ ms

-- from the current frame `g` down, over the VCode memory's stack `sv′` and the flat one's `sf`
data Chain (sv′ sf : ℕ → Maybe W) : ℕ → List Susp → Saved → Set where
  bottom : ∀ {g ms} → Chain sv′ sf g [] ([] , ms)
  above  : ∀ {g f t sp st S} → f < g → Chain sv′ sf f st S → Chain sv′ sf g (sp ∷ st) (callOver f t S)
  pushed : ∀ {g f t st S w} → f < g → sv′ g ≡ just w → sf g ≡ just w → Chain sv′ sf f st S → Chain sv′ sf g st (pushOver f t S)

-- the running function related: the same frame stack, the chain from its current frame
record Live (mv mf : Mem) (st : List Susp) : Set where
  field
    al-eq : alc mv ≡ alc mf
    chain : Chain (stk mv) (stk mf) (cur (alc mf)) st (savedOf (alc mf))

-- both outcomes alike: related, or both faulted
data Both (st : List Susp) : Maybe (W × Mem) → Maybe (W × Mem) → Set where
  both-ok    : ∀ {w mv mf} → Live mv mf st → Both st (just (w , mv)) (just (w , mf))
  both-fault : Both st nothing nothing

------------------------------------------------------------------------
-- 4. The steps
------------------------------------------------------------------------

private
  refl-b : ∀ n → (n ≡ᵇ n) ≡ true
  refl-b zero    = refl
  refl-b (suc n) = refl-b n

  apart-b : ∀ {n h} → h < n → (n ≡ᵇ h) ≡ false
  apart-b {suc n} {zero}  _         = refl
  apart-b {suc n} {suc h} (s≤s lt) = apart-b lt

  write-here : ∀ g w s → write g w s g ≡ just w
  write-here g w s = cong (λ b → if b then just w else s g) (refl-b g)

  write-other : ∀ {n h} w s → h < n → write n w s h ≡ s h
  write-other {n} {h} w s lt = cong (λ b → if b then just w else s h) (apart-b lt)

  -- a write above the current frame keeps every frame of the chain (frames grow up: `f < g`)
  chain-write′ : ∀ {sv′ sf g st S n} w → g < n → Chain sv′ sf g st S → Chain (write n w sv′) (write n w sf) g st S
  chain-write′ w lt bottom                = bottom
  chain-write′ w lt (above lf C)          = above lf (chain-write′ w (<-trans lf lt) C)
  chain-write′ {sv′} {sf} w lt (pushed lf ev ef C) =
    pushed lf (trans (write-other w sv′ lt) ev) (trans (write-other w sf lt) ef) (chain-write′ w (<-trans lf lt) C)

  chain-write : ∀ {sv′ sf g st S} w → Chain sv′ sf g st S → Chain (write (suc g) w sv′) (write (suc g) w sf) g st S
  chain-write w C = chain-write′ w ≤-refl C

-- ★ a push: the same word in a new frame of both, `pushed` over the chain
push-ok : ∀ {mv mf st} w → Live mv mf st → Live (pushM w mv) (pushM w mf) st
push-ok {mem av sv} {mem af sf} {st} w L = record
  { al-eq = cong (enter false 1) (Live.al-eq L)
  ; chain = pushed {f = cur af} ≤-refl (trans (cong (λ a → write (suc (cur a)) w sv (suc (cur af))) (Live.al-eq L)) (write-here (suc (cur af)) w sv))
                   (write-here (suc (cur af)) w sf)
                   (subst-w (chain-write w (Live.chain L)))
  }
  where
    subst-w : Chain (write (suc (cur af)) w sv) (write (suc (cur af)) w sf) (cur af) st (savedOf af)
            → Chain (write (suc (cur av)) w sv) (write (suc (cur af)) w sf) (cur af) st (savedOf af)
    subst-w C = Relation.Binary.PropositionalEquality.subst (λ a → Chain (write (suc (cur a)) w sv) (write (suc (cur af)) w sf) (cur af) st (savedOf af)) (sym (Live.al-eq L)) C

-- ★ a pop: over a pushed frame, the same word and the chain below; over a called frame or the bottom, both fault
pop-ok : ∀ {mv mf st} → Live mv mf st → Both st (popM mv) (popM mf)
pop-ok {mem av sv} {mem (al g t svd ms) sf} {st} L = go (Live.al-eq L) (Live.chain L)
  where
    go : ∀ {a} → a ≡ al g t svd ms → Chain sv sf g st (svd , ms) → Both st (popM (mem a sv)) (popM (mem (al g t svd ms) sf))
    go refl bottom                     = both-fault
    go refl (above lt C)               = both-fault
    go refl (pushed {f = f} {t = u} lt ev ef C) rewrite ev | ef = both-ok (record { al-eq = refl ; chain = C })

-- ★ a call: the caller suspended above whatever it pushed
call-ok : ∀ {mv mf st} sp → Live mv mf st → Live (callM mv) (callM mf) (sp ∷ st)
call-ok {mem av sv} {mem af sf} sp L = record
  { al-eq = cong (enter true 0) (Live.al-eq L)
  ; chain = above ≤-refl (Live.chain L) }

-- ★ a return: over a called frame, the caller's chain back (its pushed words in it); over a pushed one both fault
data BothR (st : List Susp) : Maybe Mem → Maybe Mem → Set where
  r-ok    : ∀ {mv mf} → Live mv mf st → BothR st (just mv) (just mf)
  r-fault : BothR st nothing nothing

ret-ok : ∀ {mv mf sp st} → Live mv mf (sp ∷ st) → BothR st (retM mv) (retM mf)
ret-ok {mem av sv} {mem (al g t svd ms) sf} {sp} {st} L = go (Live.al-eq L) (Live.chain L)
  where
    go : ∀ {a} → a ≡ al g t svd ms → Chain sv sf g (sp ∷ st) (svd , ms) → BothR st (retM (mem a sv)) (retM (mem (al g t svd ms) sf))
    go refl (above lt C)       = r-ok (record { al-eq = refl ; chain = C })
    go refl (pushed lt ev ef C) = r-fault

------------------------------------------------------------------------
-- 5. The arm's discipline: keep a word, call, pop it back
------------------------------------------------------------------------

-- the callee is any run that, related at the call, ends related to the caller's chain or faults alike (the induction
-- hypothesis at the child); the kept word comes back by `pop-ok`: no invariant about the callee's own pushes
data After (st : List Susp) : Maybe Mem → Maybe Mem → Set where
  a-pop   : ∀ {mv mf} → Both st (popM mv) (popM mf) → After st (just mv) (just mf)
  a-fault : After st nothing nothing

keep-call-pop : ∀ {mv mf st} w sp → Live mv mf st
              → (∀ {mv′ mf′} → Live mv′ mf′ (sp ∷ st) → Σ (Maybe Mem) λ rv → Σ (Maybe Mem) λ rf → BothR st rv rf)
              → Σ (Maybe Mem) λ rv → Σ (Maybe Mem) λ rf → After st rv rf
keep-call-pop w sp L callee =
  let r = callee (call-ok sp (push-ok w L))
  in proj₁ r , proj₁ (proj₂ r) , pop-from (proj₂ (proj₂ r))
  where
    pop-from : ∀ {st rv rf} → BothR st rv rf → After st rv rf
    pop-from (r-ok L′) = a-pop (pop-ok L′)
    pop-from r-fault   = a-fault
