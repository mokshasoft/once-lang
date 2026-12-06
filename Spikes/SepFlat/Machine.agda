-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Spikes.SepFlat.Machine — plan 0.159 (the list-sum arm's proof shape): a flat machine whose
-- registers and heap are ONE map over decidable locations, so a register write leaves every heap
-- location as it was BY COMPUTATION (no frame lemma), and a list segment (`LSeg`) stated over the
-- heap's view is kept by every register instruction definitionally. Each instruction has one `ok`
-- lemma (its run, the fault paths out of the way); the chain free (`freec`, a consumed list spliced
-- whole: the batch free) is proved once for every list arm (`walk-ok`).
--
-- Generic: nothing here is the sum's; `SumLoop` is the arm.
------------------------------------------------------------------------

module SepFlat.Machine where

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s; _<?_)
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-pred; ≤∧≢⇒<; ≮⇒≥)
import Data.Nat
open import Data.List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

------------------------------------------------------------------------
-- 1. Words, locations, the state
------------------------------------------------------------------------

data Val : Set where
  ptr : ℕ → Val      -- a block
  tag : ℕ → Val      -- a tag (null: the tag 0)
  int : ℕ → Val

null : Val
null = tag 0

data Loc : Set where
  R : ℕ → Loc        -- a register
  H : ℕ → ℕ → Loc    -- a block's word

Mem : Set
Mem = Loc → Maybe Val

record St : Set where
  constructor st
  field
    mem : Mem
    nb  : ℕ          -- the blocks so far: every block from `nb` on is empty (`WF`)
open St

private
  injR : ∀ {i j} → R i ≡ R j → i ≡ j
  injR refl = refl
  injH₁ : ∀ {b c o p} → H b o ≡ H c p → b ≡ c
  injH₁ refl = refl
  injH₂ : ∀ {b c o p} → H b o ≡ H c p → o ≡ p
  injH₂ refl = refl

  decR : ∀ {i j} → Dec (i ≡ j) → Dec (R i ≡ R j)
  decR (yes refl) = yes refl
  decR (no n)     = no (λ e → n (injR e))

  decH : ∀ {b c o p} → Dec (b ≡ c) → Dec (o ≡ p) → Dec (H b o ≡ H c p)
  decH (yes refl) (yes refl) = yes refl
  decH (no n)     _          = no (λ e → n (injH₁ e))
  decH (yes _)    (no n)     = no (λ e → n (injH₂ e))

_≟L_ : (a b : Loc) → Dec (a ≡ b)
R i   ≟L R j   = decR (i Data.Nat.≟ j)
H b o ≟L H c p = decH (b Data.Nat.≟ c) (o Data.Nat.≟ p)
R _   ≟L H _ _ = no (λ ())
H _ _ ≟L R _   = no (λ ())

pick : ∀ {a b : Loc} → Dec (a ≡ b) → Maybe Val → Maybe Val → Maybe Val
pick (yes _) new old = new
pick (no _)  new old = old

upd : Mem → Loc → Maybe Val → Mem
upd m l v l′ = pick (l ≟L l′) v (m l′)

setR : St → ℕ → Val → St
setR s d v = st (upd (mem s) (R d) (just v)) (nb s)

-- the heap's view: a register write leaves it as it was, by computation
heap : St → ℕ → ℕ → Maybe Val
heap s c o = mem s (H c o)

hpOf : Mem → ℕ → ℕ → Maybe Val
hpOf m c o = m (H c o)

-- a block cleared (its words empty), registers and other blocks as they were
pickB : ∀ {b c : ℕ} → Dec (b ≡ c) → Maybe Val → Maybe Val
pickB (yes _) v = nothing
pickB (no _)  v = v

clrAt : ℕ → Loc → Maybe Val → Maybe Val
clrAt b (R _)   v = v
clrAt b (H c _) v = pickB (b Data.Nat.≟ c) v

clr : Mem → ℕ → Mem
clr m b l = clrAt b l (m l)

clrs : List ℕ → Mem → Mem
clrs []       m = m
clrs (c ∷ cs) m = clrs cs (clr m c)

------------------------------------------------------------------------
-- 2. The instructions, the code, the run
------------------------------------------------------------------------

-- a cell's words (D631: a list's cons cell, the link first so a consumed list is a free chain)
linkW headW : ℕ
linkW = 0
headW = 1

data Ins : Set where
  ld    : (d p o : ℕ) → Ins   -- R d := the word o of R p's block
  addm  : (d p o : ℕ) → Ins   -- R d := R d + the word o of R p's block (an operand in memory)
  mov   : (d r : ℕ) → Ins
  imm   : (d n : ℕ) → Ins
  freec : (f l : ℕ) → Ins     -- the chain from R f's block to R l's, linked at `linkW`, freed

ptrOf : Maybe Val → Maybe ℕ
ptrOf (just (ptr b)) = just b
ptrOf (just (tag _)) = nothing
ptrOf (just (int _)) = nothing
ptrOf nothing        = nothing

intOf : Maybe Val → Maybe ℕ
intOf (just (int n)) = just n
intOf (just (tag _)) = nothing
intOf (just (ptr _)) = nothing
intOf nothing        = nothing

-- the chain walk: free the block, then the one its link names, to the last (`fuel` the blocks so far)
mutual
  walk : ℕ → Mem → ℕ → ℕ → Maybe Mem
  walk zero    m c l = nothing
  walk (suc n) m c l = stepW n m c l (c Data.Nat.≟ l) (m (H c linkW))

  stepW : ℕ → Mem → (c l : ℕ) → Dec (c ≡ l) → Maybe Val → Maybe Mem
  stepW n m c l (yes _) v               = just (clr m c)
  stepW n m c l (no _)  (just (ptr c′)) = walk n (clr m c) c′ l
  stepW n m c l (no _)  (just (tag _))  = nothing
  stepW n m c l (no _)  (just (int _))  = nothing
  stepW n m c l (no _)  nothing         = nothing

putK : St → ℕ → Maybe Val → Maybe St
putK s d (just v) = just (setR s d v)
putK s d nothing  = nothing

ldK : St → ℕ → ℕ → Maybe ℕ → Maybe St
ldK s d o (just b) = putK s d (mem s (H b o))
ldK s d o nothing  = nothing

addK₂ : St → ℕ → ℕ → Maybe ℕ → Maybe St
addK₂ s d a (just x) = just (setR s d (int (a + x)))
addK₂ s d a nothing  = nothing

addK : St → ℕ → ℕ → Maybe ℕ → Maybe ℕ → Maybe St
addK s d o (just a) (just b) = addK₂ s d a (intOf (mem s (H b o)))
addK s d o (just a) nothing  = nothing
addK s d o nothing  _        = nothing

memK : St → Maybe Mem → Maybe St
memK s (just m) = just (st m (nb s))
memK s nothing  = nothing

frK : St → Maybe ℕ → Maybe ℕ → Maybe St
frK s (just f) (just l) = memK s (walk (nb s) (mem s) f l)
frK s (just f) nothing  = nothing
frK s nothing  _        = nothing

exec : Ins → St → Maybe St
exec (ld d p o)   s = ldK s d o (ptrOf (mem s (R p)))
exec (addm d p o) s = addK s d o (intOf (mem s (R d))) (ptrOf (mem s (R p)))
exec (mov d r)    s = putK s d (mem s (R r))
exec (imm d n)    s = just (setR s d (int n))
exec (freec f l)  s = frK s (ptrOf (mem s (R f))) (ptrOf (mem s (R l)))

-- code: instructions; a branch on a register (null: the first); a do-while on a register (a block:
-- again, null: out to the rest)
data Code : Set where
  done    : Code
  _▸_     : Ins → Code → Code
  ifNull  : ℕ → Code → Code → Code
  doWhile : Code → ℕ → Code → Code
infixr 5 _▸_

mutual
  run : ℕ → Code → St → Maybe St
  run n done              s = just s
  run n (i ▸ c)           s = after n c (exec i s)
  run n (ifNull r a b)    s = choose n a b (mem s (R r)) s
  run zero (doWhile b r k)    s = nothing
  run (suc n) (doWhile b r k) s = again n b r k (run n b s)

  after : ℕ → Code → Maybe St → Maybe St
  after n c (just s) = run n c s
  after n c nothing  = nothing

  choose : ℕ → Code → Code → Maybe Val → St → Maybe St
  choose n a b (just (tag zero))    s = run n a s
  choose n a b (just (ptr _))       s = run n b s
  choose n a b (just (tag (suc _))) s = nothing
  choose n a b (just (int _))       s = nothing
  choose n a b nothing              s = nothing

  again : ℕ → Code → ℕ → Code → Maybe St → Maybe St
  again n b r k (just s) = choose n k (doWhile b r k) (mem s (R r)) s
  again n b r k nothing  = nothing

------------------------------------------------------------------------
-- 3. ★ Each instruction's run, once: the state it leaves (the fault paths out of the way)
------------------------------------------------------------------------

run-▸ : ∀ n i c s {s′} → exec i s ≡ just s′ → run n (i ▸ c) s ≡ run n c s′
run-▸ n i c s e = cong (after n c) e

ld-ok : ∀ s d p o {b v} → mem s (R p) ≡ just (ptr b) → mem s (H b o) ≡ just v → exec (ld d p o) s ≡ just (setR s d v)
ld-ok s d p o ep ev = trans (cong (λ u → ldK s d o (ptrOf u)) ep) (cong (putK s d) ev)

addm-ok : ∀ s d p o {a b x} → mem s (R d) ≡ just (int a) → mem s (R p) ≡ just (ptr b) → mem s (H b o) ≡ just (int x)
        → exec (addm d p o) s ≡ just (setR s d (int (a + x)))
addm-ok s d p o {a} ed ep ex =
  trans (cong₂ (λ u w → addK s d o (intOf u) (ptrOf w)) ed ep) (cong (λ u → addK₂ s d a (intOf u)) ex)

mov-ok : ∀ s d r {v} → mem s (R r) ≡ just v → exec (mov d r) s ≡ just (setR s d v)
mov-ok s d r e = cong (putK s d) e

freec-ok : ∀ s f l {bf bl m′} → mem s (R f) ≡ just (ptr bf) → mem s (R l) ≡ just (ptr bl)
         → walk (nb s) (mem s) bf bl ≡ just m′ → exec (freec f l) s ≡ just (st m′ (nb s))
freec-ok s f l ef el ew = trans (cong₂ (λ u w → frK s (ptrOf u) (ptrOf w)) ef el) (cong (memK s) ew)

------------------------------------------------------------------------
-- 4. ★ A list segment: blocks `cs`, payloads `xs`, from the word `x` to the word `y`
------------------------------------------------------------------------

LSeg : (ℕ → ℕ → Maybe Val) → Val → Val → List ℕ → List ℕ → Set
LSeg hp x y []       []       = x ≡ y
LSeg hp x y (z ∷ zs) (c ∷ cs) = x ≡ ptr c × hp c headW ≡ just (int z) × Σ Val λ n → hp c linkW ≡ just n × LSeg hp n y zs cs
LSeg hp x y []       (_ ∷ _)  = ⊥
LSeg hp x y (_ ∷ _)  []       = ⊥

-- kept by any heap that agrees on its blocks
Agree : (ℕ → ℕ → Maybe Val) → (ℕ → ℕ → Maybe Val) → List ℕ → Set
Agree hp hp′ cs = All (λ c → ∀ o → hp′ c o ≡ hp c o) cs

lseg-stable : ∀ {hp hp′ x y} zs cs → Agree hp hp′ cs → LSeg hp x y zs cs → LSeg hp′ x y zs cs
lseg-stable []       []       ag e = e
lseg-stable (z ∷ zs) (c ∷ cs) (a ∷ ag) (ex , eh , n , el , rest) =
  ex , trans (a headW) eh , n , trans (a linkW) el , lseg-stable zs cs ag rest
lseg-stable []       (_ ∷ _)  ag ()
lseg-stable (_ ∷ _)  []       ag ()

------------------------------------------------------------------------
-- 5. Distinct blocks, and the bound: distinct blocks below `n` are at most `n`
------------------------------------------------------------------------

data Distinct : List ℕ → Set where
  dnil  : Distinct []
  dcons : ∀ {x xs} → All (λ y → ¬ (x ≡ y)) xs → Distinct xs → Distinct (x ∷ xs)

private
  record Rm (k : ℕ) (xs : List ℕ) : Set₁ where
    field
      ys  : List ℕ
      dys : Distinct ys
      lt  : All (λ y → y < k) ys
      len : length xs ≤ suc (length ys)
      sub : ∀ {P : ℕ → Set} → All P xs → All P ys

  lower : ∀ {k} ys → All (λ y → ¬ (k ≡ y)) ys → All (λ y → y < suc k) ys → All (λ y → y < k) ys
  lower []       []         []         = []
  lower (y ∷ ys) (ne ∷ nes) (lt ∷ lts) = ≤∧≢⇒< (≤-pred lt) (λ e → ne (sym e)) ∷ lower ys nes lts

  allTail : ∀ {P : ℕ → Set} {x xs} → All P (x ∷ xs) → All P xs
  allTail (_ ∷ ps) = ps

  rm : ∀ k xs → Distinct xs → All (λ y → y < suc k) xs → Rm k xs
  rm k []       d          a          = record { ys = [] ; dys = dnil ; lt = [] ; len = z≤n ; sub = λ _ → [] }
  rm k (x ∷ xs) (dcons nx d) (lt ∷ a) = rmC (x Data.Nat.≟ k)
    where
      consSub : (r : Rm k xs) → ∀ {P : ℕ → Set} → All P (x ∷ xs) → All P (x ∷ Rm.ys r)
      consSub r (p ∷ ps) = p ∷ Rm.sub r ps
      rmC : Dec (x ≡ k) → Rm k (x ∷ xs)
      rmC (yes x≡k) = record { ys = xs ; dys = d
                             ; lt = lower xs (Data.List.Relation.Unary.All.map (λ ne e → ne (trans x≡k e)) nx) a
                             ; len = ≤-refl ; sub = allTail }
      rmC (no x≢k)  = record { ys = x ∷ Rm.ys (rm k xs d a) ; dys = dcons (Rm.sub (rm k xs d a) nx) (Rm.dys (rm k xs d a))
                             ; lt = ≤∧≢⇒< (≤-pred lt) x≢k ∷ Rm.lt (rm k xs d a)
                             ; len = s≤s (Rm.len (rm k xs d a)) ; sub = consSub (rm k xs d a) }

distinct-bound : ∀ n xs → Distinct xs → All (λ x → x < n) xs → length xs ≤ n
distinct-bound zero    []       d a        = z≤n
distinct-bound zero    (x ∷ xs) d (() ∷ a)
distinct-bound (suc k) xs       d a        = ≤-trans (Rm.len r) (s≤s (distinct-bound k (Rm.ys r) (Rm.dys r) (Rm.lt r)))
  where r = rm k xs d a

-- every block from `nb` on is empty, so a segment's blocks are below it
WF : St → Set
WF s = ∀ b o → nb s ≤ b → mem s (H b o) ≡ nothing

lseg-below : ∀ s {x y} zs cs → WF s → LSeg (heap s) x y zs cs → All (λ c → c < nb s) cs
lseg-below s []       []       wf e = []
lseg-below s (z ∷ zs) (c ∷ cs) wf (_ , eh , n , _ , rest) = below (c <? nb s) ∷ lseg-below s zs cs wf rest
  where
    nj : ∀ {v : Val} → nothing ≡ just v → ⊥
    nj ()
    below : Dec (c < nb s) → c < nb s
    below (yes p) = p
    below (no np) = ⊥-elim (nj (trans (sym (wf c headW (≮⇒≥ np))) eh))
lseg-below s []       (_ ∷ _)  wf ()
lseg-below s (_ ∷ _)  []       wf ()

------------------------------------------------------------------------
-- 6. ★ The chain free, once for every list arm: a null-ended segment's blocks, first to last
------------------------------------------------------------------------

lastOf : ℕ → List ℕ → ℕ
lastOf c []        = c
lastOf c (c′ ∷ cs) = lastOf c′ cs

last-all : ∀ {P : ℕ → Set} c cs → All P (c ∷ cs) → P (lastOf c cs)
last-all c []        (p ∷ [])      = p
last-all c (c′ ∷ cs) (_ ∷ ps)      = last-all c′ cs ps

clr-other : ∀ m {b c} → ¬ (b ≡ c) → ∀ o → clr m b (H c o) ≡ m (H c o)
clr-other m {b} {c} ne o = at (b Data.Nat.≟ c)
  where
    at : (d : Dec (b ≡ c)) → pickB d (m (H c o)) ≡ m (H c o)
    at (yes e) = ⊥-elim (ne e)
    at (no _)  = refl

clr-self : ∀ m b o → clr m b (H b o) ≡ nothing
clr-self m b o = at (b Data.Nat.≟ b)
  where
    at : (d : Dec (b ≡ b)) → pickB d (m (H b o)) ≡ nothing
    at (yes _) = refl
    at (no ne) = ⊥-elim (ne refl)

walk-ok : ∀ f m {xs} c cs → length (c ∷ cs) ≤ f → Distinct (c ∷ cs) → LSeg (hpOf m) (ptr c) null xs (c ∷ cs)
        → walk f m c (lastOf c cs) ≡ just (clrs (c ∷ cs) m)
walk-ok zero    m c cs        () d seg
walk-ok (suc f) m {_ ∷ []} c [] le d seg = at (c Data.Nat.≟ c)
  where
    at : (dd : Dec (c ≡ c)) → stepW f m c c dd (m (H c linkW)) ≡ just (clr m c)
    at (yes _) = refl
    at (no ne) = ⊥-elim (ne refl)
walk-ok (suc f) m {_ ∷ z′ ∷ zs} c (c′ ∷ cs) (s≤s le) (dcons nc d) (_ , _ , .(ptr c′) , el , (refl , rest)) =
  trans (mid (c Data.Nat.≟ lastOf c′ cs))
        (walk-ok f (clr m c) c′ cs le d
          (lseg-stable (z′ ∷ zs) (c′ ∷ cs) (Data.List.Relation.Unary.All.map (λ ne → clr-other m ne) nc) (refl , rest)))
  where
    mid : (dd : Dec (c ≡ lastOf c′ cs)) → stepW f m c (lastOf c′ cs) dd (m (H c linkW)) ≡ walk f (clr m c) c′ (lastOf c′ cs)
    mid (yes e) = ⊥-elim (last-all c′ cs nc e)
    mid (no n)  = cong (stepW f m c (lastOf c′ cs) (no n)) el
walk-ok (suc f) m {[]}     c cs        le d ()
walk-ok (suc f) m {_ ∷ []} c (_ ∷ _)   le d (_ , _ , _ , _ , ())
walk-ok (suc f) m {_ ∷ _ ∷ _} c []     le d (_ , _ , _ , _ , ())

-- what the free leaves: its blocks empty, every other word as it was
clrs-nothing : ∀ cs m l → m l ≡ nothing → clrs cs m l ≡ nothing
clrs-nothing []       m l e = e
clrs-nothing (c ∷ cs) m (R i)   e = clrs-nothing cs (clr m c) (R i) e
clrs-nothing (c ∷ cs) m (H b o) e = clrs-nothing cs (clr m c) (H b o) (at (c Data.Nat.≟ b))
  where
    at : (d : Dec (c ≡ b)) → pickB d (m (H b o)) ≡ nothing
    at (yes _) = refl
    at (no _)  = e

clrs-in : ∀ cs m → All (λ c → ∀ o → clrs cs m (H c o) ≡ nothing) cs
clrs-in []       m = []
clrs-in (c ∷ cs) m = (λ o → clrs-nothing cs (clr m c) (H c o) (clr-self m c o))
                   ∷ clrs-in cs (clr m c)

clrs-out : ∀ cs m {b} → All (λ c → ¬ (c ≡ b)) cs → ∀ o → clrs cs m (H b o) ≡ m (H b o)
clrs-out []       m []         o = refl
clrs-out (c ∷ cs) m (ne ∷ nes) o = trans (clrs-out cs (clr m c) nes o) (clr-other m ne o)

clrs-reg : ∀ cs m i → clrs cs m (R i) ≡ m (R i)
clrs-reg []       m i = refl
clrs-reg (c ∷ cs) m i = clrs-reg cs (clr m c) i
