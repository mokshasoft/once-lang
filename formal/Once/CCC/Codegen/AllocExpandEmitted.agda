-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandEmitted — the expansion of an image is an image
-- the arch layer runs (D470/D472, plan 0.146 B1.6 item 3c4).
--
-- What the arch layer reads of a program (`RunContext.Emitted`) holds of the
-- expansion when it holds of the primitive program: everything the expansion
-- fetches is a primitive instruction's own, or of an alloc's, a free's or the
-- start's code (`fetch-inv`), and that code is the arch layer's (record words
-- below `rec-size`: a class's head word is `3 + c`, `c < count C ≤ 61`), has
-- no start, no call, no entry and no code word; the entries, the functions
-- and the code words are found where the pc map puts them (`ft-exp`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandEmitted {FS : FrameSemantics} where

open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Empty
import Data.Maybe
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch)
open import Once.CCC.Machine.ZeroFlag using (Guard; ZfGuard; NoZf; Knows; zfBranch; after; forgets; guard-++)
open import Once.CCC.Codegen.AllocExpand
open Classes
open import Once.CCC.Codegen.AllocExpandPc {FS} using (off; exp-view; ExpView; ev-alloc; ev-allocT; ev-free; ev-chain; ev-list; ev-start; ev-same)

------------------------------------------------------------------------
-- A fetch from an append: from its left part, or past it
------------------------------------------------------------------------

fetch-split : ∀ (xs ys : AbstractTrace) k {j} → fetch (xs ++ ys) k ≡ just j
            → (fetch xs k ≡ just j) ⊎ (Σ ℕ λ k′ → (k ≡ length xs + k′) × (fetch ys k′ ≡ just j))
fetch-split []       ys k       e = inj₂ (k , refl , e)
fetch-split (x ∷ xs) ys zero    e = inj₁ e
fetch-split (x ∷ xs) ys (suc k) e = up (fetch-split xs ys k e)
  where
    up : ∀ {j} → (fetch xs k ≡ just j) ⊎ (Σ ℕ λ k′ → (k ≡ length xs + k′) × (fetch ys k′ ≡ just j))
       → (fetch (x ∷ xs) (suc k) ≡ just j) ⊎ (Σ ℕ λ k′ → (suc k ≡ length (x ∷ xs) + k′) × (fetch ys k′ ≡ just j))
    up (inj₁ f)             = inj₁ f
    up (inj₂ (k′ , eq , f)) = inj₂ (k′ , cong suc eq , f)

------------------------------------------------------------------------
-- ★ What the expansion fetches: an instruction of some primitive one's expansion
------------------------------------------------------------------------

module _ (C : Classes) where

  record From (s : ℕ) (P : AbstractTrace) (k : ℕ) (j : AbstractInstr) : Set where
    constructor from
    field
      n   : ℕ
      i   : AbstractInstr
      r   : ℕ
      f-P : fetch P n ≡ just i
      f-k : k ≡ off C s P n + r
      f-e : fetch (expand-at C (n + s) i) r ≡ just j

  fetch-inv : ∀ s P k {j} → fetch (expand-from C s P) k ≡ just j → From s P k j
  fetch-inv s []      k ()
  fetch-inv s (x ∷ P) k {j} e = by (fetch-split (expand-at C s x) (expand-from C (suc s) P) k e)
    where
      by : (fetch (expand-at C s x) k ≡ just j)
           ⊎ (Σ ℕ λ k′ → (k ≡ length (expand-at C s x) + k′) × (fetch (expand-from C (suc s) P) k′ ≡ just j))
         → From s (x ∷ P) k j
      by (inj₁ f) = from 0 x k refl refl f
      by (inj₂ (k′ , eq , f)) = shift (fetch-inv (suc s) P k′ f)
        where
          shift : From (suc s) P k′ j → From s (x ∷ P) k j
          shift (from n i r fP fk fe) =
            from (suc n) i r fP
              (trans eq (trans (cong (length (expand-at C s x) +_) fk)
                               (sym (Data.Nat.Properties.+-assoc (length (expand-at C s x)) (off C (suc s) P n) r))))
              (subst (λ z → fetch (expand-at C z i) r ≡ just j) (Data.Nat.Properties.+-suc n s) fe)

------------------------------------------------------------------------
-- The expansion's own code: its instructions' kinds
------------------------------------------------------------------------

open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Nat using (_<_; _≤_; z≤n; s≤s)
open import Data.Maybe.Properties using (just-injective)
open import Once.CCC.Label using (LabelId)

all-fetch : ∀ {Q : AbstractInstr → Set} (xs : AbstractTrace) r {j} → All Q xs → fetch xs r ≡ just j → Q j
all-fetch []       r       []       ()
all-fetch (x ∷ xs) zero    (q ∷ _)  refl = q
all-fetch (x ∷ xs) (suc r) (_ ∷ qs) e    = all-fetch xs r qs e

open import Once.CCC.Machine.AllocMin using (AllocMinI)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Data.Bool using (true)

data GenCtrl : FlatCtrl → Set where
  gc-br  : ∀ s → GenCtrl (c-branch-reg (cd-tag Input1) true (lb-bump s))
  gc-jmp : ∀ s → GenCtrl (c-jmp (lb-done s))
  gc-lbl : ∀ l → GenCtrl (c-label l)

-- (`H`: what is known where the program holds a free list itself, `⊥` of one that holds none)
data Gen (H : Set) : AbstractInstr → Set where
  g-out   : Gen H mov-to-output
  g-in    : Gen H mov-to-input
  g-srec  : ∀ w → RecW w → Gen H (store-rec w)
  g-lrec  : ∀ w → RecW w → Gen H (load-rec w)
  g-lat0  : Gen H (load-at 0)
  g-sat0  : Gen H (store-at 0)
  g-tag0  : Gen H (instr-load-tag-lit 0)
  g-alloc : ∀ d n → 1 ≤ n → Gen H (instr-alloc-heap d n)
  -- (plan 0.159) the alloc's head into Input1, its block into d, the ghost drop
  g-lrecᵣ : ∀ w d → RecW w → Gen H (instr-load (s-word (p-rec w)) d)
  g-srecᵣ : ∀ w r → RecW w → Gen H (instr-store r (p-rec w))
  -- (D813) the chain's splice: the head into the last block's link
  g-link  : ∀ r w → RecW w → Gen H (instr-list (l-link r w))
  g-list  : H → ∀ o → AllocMinI (instr-list o) → Gen H (instr-list o)
  -- (plan 0.159 arm 2) a push's room asked: no free list of the expansion's own
  g-room  : ∀ n → Gen H (instr-list (l-room n))
  -- (D833 option a) a push function's cell bumped under the stack pointer, and its limit read where it is left
  g-bumpt : ∀ d n → 1 ≤ n → Gen H (instr-list (l-bumpt d n))
  g-fits  : Gen H (instr-list l-fits)
  g-mov   : ∀ d → Gen H (instr-load (s-reg Input1) d)
  g-dead  : ∀ d → Gen H (instr-reg-op (r-dead d))
  g-ctrl  : ∀ c → GenCtrl c → Gen H (instr-ctrl c)

module Code (C : Classes) (small : 3 + count C ≤ rec-size) (in-range : ∀ k → cls C k < count C) (fits : ∀ k → k ≤ bsz C k) where
  open import Data.Nat.Properties using (<-≤-trans; ≤-trans; +-monoʳ-<; m≤m+n)

  head< : ∀ c → c < count C → RecW (head-word c)
  head< c lt = <-≤-trans (+-monoʳ-< 3 lt) small

  w1 : RecW w-s1
  w1 = s≤s (s≤s z≤n)
  w2 : RecW w-s2
  w2 = s≤s (s≤s (s≤s z≤n))

  alloc-gen : ∀ {H} site d k → 1 ≤ k → All (Gen H) (alloc-code C site d k)
  alloc-gen site d k one =
    g-lrecᵣ _ _ hl ∷ g-ctrl _ (gc-br site) ∷ g-lat0 ∷ g-srec _ hl ∷ g-mov d ∷ g-dead d
    ∷ g-ctrl _ (gc-jmp site) ∷ g-ctrl _ (gc-lbl _) ∷ g-alloc d _ (≤-trans one (fits k)) ∷ g-ctrl _ (gc-lbl _) ∷ []
    where hl = head< (cls C k) (in-range k)

  -- (D833 option a) an allocation with words pushed: the same, its bump `l-bumpt` (what is known of it given)
  alloc-genT : ∀ {H} site d k → Gen H (instr-list (l-bumpt d (bsz C k))) → All (Gen H) (alloc-codeB C true site d k)
  alloc-genT site d k gb =
    g-lrecᵣ _ _ hl ∷ g-ctrl _ (gc-br site) ∷ g-lat0 ∷ g-srec _ hl ∷ g-mov d ∷ g-dead d
    ∷ g-ctrl _ (gc-jmp site) ∷ g-ctrl _ (gc-lbl _) ∷ gb ∷ g-ctrl _ (gc-lbl _) ∷ []
    where hl = head< (cls C k) (in-range k)

  all-hd : ∀ {P : AbstractInstr → Set} {x xs} → All P (x ∷ xs) → P x
  all-hd (p ∷ _) = p

  free-gen : ∀ {H} k → All (Gen H) (free-code C k)
  free-gen k = g-srec _ w1 ∷ g-lrec _ hl ∷ g-sat0 ∷ g-out ∷ g-srec _ hl ∷ g-lrec _ w1 ∷ []
    where hl = head< (cls C k) (in-range k)

  -- D633: the chain's splice (its link word `free-link`, the allocator's 0)
  chain-gen : ∀ {H} k f l → All (Gen H) (chain-code C k f l)
  chain-gen k f l = g-link l _ hl ∷ g-srecᵣ _ f hl ∷ []
    where hl = head< (cls C k) (in-range k)

  heads-gen : ∀ {H} c → c ≤ count C → All (Gen H) (heads C c)
  heads-gen zero    _  = []
  heads-gen (suc c) le = g-srec _ (head< c le) ∷ heads-gen c (≤-trans (m≤m+n c 1′) (sub le))
    where
      1′ = 1
      sub : suc c ≤ count C → c + 1 ≤ count C
      sub le′ = subst (_≤ count C) (sym (Data.Nat.Properties.+-comm c 1)) le′

  setup-gen : ∀ {H} → All (Gen H) (setup C)
  setup-gen = g-srec _ w1 ∷ g-tag0 ∷ ++⁺ (heads-gen (count C) Data.Nat.Properties.≤-refl) (g-lrec _ w1 ∷ [])

  -- (plan 0.159) a loop's hold on a list: its head loaded or stored, its fresh block, or an instruction kept
  list-gen : ∀ {H} → H → ∀ o → AllocMinI (instr-list o) → All (Gen H) (list-code C o)
  list-gen h (l-take d k)  _   = g-lrecᵣ _ d (head< (cls C k) (in-range k)) ∷ []
  list-gen h (l-give r k)  _   = g-srecᵣ _ r (head< (cls C k) (in-range k)) ∷ []
  list-gen h (l-bump d k)  one = g-alloc d _ (≤-trans one (fits k)) ∷ []
  list-gen h (l-bumpt d k) one = g-list h _ (≤-trans one (fits k)) ∷ []
  list-gen h l-fits        _   = g-list h _ _ ∷ []
  list-gen h (l-room n)    _   = g-list h _ _ ∷ []
  list-gen h (l-link r w)  _   = g-list h _ _ ∷ []

  -- ★ an instruction of one primitive instruction's expansion: that one itself
  -- (kept, or the start, at its offset 0), or of the expansion's own code
  Kept : ℕ → AbstractInstr → Set
  Kept s i = (expand-at C s i ≡ i ∷ []) ⊎ (Σ ℕ λ b → Σ ℕ λ r → i ≡ instr-ctrl (c-start b r))

  gen-of : ∀ s i r {j} → AllocMinI i → fetch (expand-at C s i) r ≡ just j
         → ((r ≡ 0) × (j ≡ i) × Kept s i) ⊎ Gen ⊤ j
  gen-of s i r {j} am₀ e = by (exp-view C s i) am₀ e
    where
      by : ExpView C s i → AllocMinI i → fetch (expand-at C s i) r ≡ just j → ((r ≡ 0) × (j ≡ i) × Kept s i) ⊎ Gen ⊤ j
      by (ev-alloc d k) am f = inj₂ (all-fetch (alloc-code C s d k) r (alloc-gen s d k am) f)
      by (ev-free k)  _ f = inj₂ (all-fetch (free-code C k) r (free-gen k) f)
      by (ev-chain k cf cl) _ f = inj₂ (all-fetch (chain-code C k cf cl) r (chain-gen k cf cl) f)
      by (ev-allocT d k) am f = inj₂ (all-fetch (alloc-codeB C true s d k) r (alloc-genT s d k (g-list tt _ (≤-trans am (fits k)))) f)
      by (ev-list o e) am f = inj₂ (all-fetch (list-code C o) r (list-gen tt o am) (subst (λ xs → fetch xs r ≡ just j) e f))
      by (ev-start b rsv) _ f = st r f
        where
          st : ∀ r′ → fetch (instr-ctrl (c-start b rsv) ∷ setup C) r′ ≡ just j → ((r′ ≡ 0) × (j ≡ instr-ctrl (c-start b rsv)) × Kept s (instr-ctrl (c-start b rsv))) ⊎ Gen ⊤ j
          st zero    f′ = inj₁ (refl , sym (just-injective f′) , inj₂ (b , rsv , refl))
          st (suc r′) f′ = inj₂ (all-fetch (setup C) r′ setup-gen f′)
      by (ev-same eq) _ f = sm r (subst (λ xs → fetch xs r ≡ just j) eq f)
        where
          sm : ∀ r′ → fetch (i ∷ []) r′ ≡ just j → ((r′ ≡ 0) × (j ≡ i) × Kept s i) ⊎ Gen ⊤ j
          sm zero    f′ = inj₁ (refl , sym (just-injective f′) , inj₁ eq)
          sm (suc r′) ()

  ------------------------------------------------------------------------
  -- ★ A property of every expanded instruction: the kept ones' and the code's
  ------------------------------------------------------------------------

  open import Once.CCC.Machine.FrameFree using (ImageI; CoveredI)
  open import Once.CCC.Machine.TagBound using (TagI)
  import Data.List.Relation.Unary.All as All′

  -- (a covered program's list op: a chain's splice, D813, and a push's room, plan 0.159 arm 2)
  cov-list : ∀ o → CoveredI (instr-list o) → AllocMinI (instr-list o) → All (Gen ⊥) (list-code C o)
  cov-list (l-link r w)  c _ = g-link r w c ∷ []
  cov-list (l-take _ _)  () _
  cov-list (l-give _ _)  () _
  cov-list (l-bump _ _)  () _
  cov-list (l-bumpt d k) _  a = g-bumpt d (bsz C k) (≤-trans a (fits k)) ∷ []
  cov-list l-fits        _  _ = g-fits ∷ []
  cov-list (l-room n)    _  _ = g-room n ∷ []

  gen-image : ∀ {j} → Gen ⊤ j → ImageI j
  gen-image g-out = _
  gen-image g-in = _
  gen-image (g-srec w lt) = lt
  gen-image (g-lrec w lt) = lt
  gen-image g-lat0 = _
  gen-image g-sat0 = _
  gen-image g-tag0 = _
  gen-image (g-alloc d n _) = _
  gen-image (g-lrecᵣ w d lt) = lt
  gen-image (g-srecᵣ w r lt) = lt
  gen-image (g-link r w lt) = _
  gen-image (g-list _ o lt) = _
  gen-image (g-room n) = _
  gen-image (g-bumpt d n _) = _
  gen-image g-fits = _
  gen-image (g-mov d) = _
  gen-image (g-dead d) = _
  gen-image (g-ctrl _ (gc-br s)) = _
  gen-image (g-ctrl _ (gc-jmp s)) = _
  gen-image (g-ctrl _ (gc-lbl l)) = _

  -- (no free list of the expansion's own, of a program that holds none)
  gen-covered : ∀ {j} → Gen ⊥ j → CoveredI j
  gen-covered g-out = _
  gen-covered g-in = _
  gen-covered (g-srec w lt) = _
  gen-covered (g-lrec w lt) = _
  gen-covered g-lat0 = _
  gen-covered g-sat0 = _
  gen-covered g-tag0 = _
  gen-covered (g-alloc d n _) = _
  gen-covered (g-lrecᵣ w d lt) = _
  gen-covered (g-srecᵣ w r lt) = _
  gen-covered (g-link r w lt) = lt
  gen-covered (g-list () o lt)
  gen-covered (g-room n) = _
  gen-covered (g-bumpt d n _) = _
  gen-covered g-fits = _
  gen-covered (g-mov d) = _
  gen-covered (g-dead d) = _
  gen-covered (g-ctrl _ (gc-br s)) = _
  gen-covered (g-ctrl _ (gc-jmp s)) = _
  gen-covered (g-ctrl _ (gc-lbl l)) = _

  gen-alloc : ∀ {j} → Gen ⊤ j → AllocMinI j
  gen-alloc g-out = _
  gen-alloc g-in = _
  gen-alloc (g-srec w lt) = _
  gen-alloc (g-lrec w lt) = _
  gen-alloc g-lat0 = _
  gen-alloc g-sat0 = _
  gen-alloc g-tag0 = _
  gen-alloc (g-alloc d n one) = one
  gen-alloc (g-lrecᵣ w d lt) = _
  gen-alloc (g-srecᵣ w r lt) = _
  gen-alloc (g-link r w lt) = _
  gen-alloc (g-list _ o lt) = lt
  gen-alloc (g-room n) = _
  gen-alloc (g-bumpt d n one) = one
  gen-alloc g-fits = _
  gen-alloc (g-mov d) = _
  gen-alloc (g-dead d) = _
  gen-alloc (g-ctrl _ (gc-br s)) = _
  gen-alloc (g-ctrl _ (gc-jmp s)) = _
  gen-alloc (g-ctrl _ (gc-lbl l)) = _

  -- (D765 continued: over any per-instruction fact `K` of the kept ones, `ImageI` or `TagI`)
  -- D765 continued: a generated instruction's tag, if any, is 0
  gen-tag : ∀ {j} → Gen ⊤ j → TagI j
  gen-tag g-out = _
  gen-tag g-in = _
  gen-tag (g-srec w lt) = _
  gen-tag (g-lrec w lt) = _
  gen-tag g-lat0 = _
  gen-tag g-sat0 = _
  gen-tag g-tag0 = _
  gen-tag (g-alloc d n _) = _
  gen-tag (g-lrecᵣ w d lt) = _
  gen-tag (g-srecᵣ w r lt) = _
  gen-tag (g-link r w lt) = _
  gen-tag (g-list _ o lt) = _
  gen-tag (g-room n) = _
  gen-tag (g-bumpt d n _) = _
  gen-tag g-fits = _
  gen-tag (g-mov d) = _
  gen-tag (g-dead d) = _
  gen-tag (g-ctrl _ (gc-br s)) = _
  gen-tag (g-ctrl _ (gc-jmp s)) = _
  gen-tag (g-ctrl _ (gc-lbl l)) = _

  exp-all : ∀ {H} {K Q : AbstractInstr → Set} → (∀ {j} → Gen H j → Q j)
          → (∀ o → K (instr-list o) → AllocMinI (instr-list o) → All (Gen H) (list-code C o)) → (∀ i → K i → AllocMinI i → Q i)
          → ∀ s P → All K P → All AllocMinI P → All Q (expand-from C s P)
  exp-all gq hl kq s []      []         []         = []
  exp-all {K = K} {Q} gq hl kq s (x ∷ P) (ix ∷ is) (ax ∷ as) = ++⁺ (one (exp-view C s x) ix ax) (exp-all gq hl kq (suc s) P is as)
    where
      one : ExpView C s x → K x → AllocMinI x → All Q (expand-at C s x)
      one (ev-alloc d k) _ a = All′.map gq (alloc-gen s d k a)
      one (ev-free k)  _ _ = All′.map gq (free-gen k)
      one (ev-chain k cf cl) _ _ = All′.map gq (chain-gen k cf cl)
      one (ev-allocT d k) i a = All′.map gq (alloc-genT s d k (all-hd (hl (l-bumpt d k) i a)))
      one (ev-list o e) i a = subst (All Q) (sym e) (All′.map gq (hl o i a))
      one (ev-start b _) i a = kq _ i a ∷ All′.map gq setup-gen
      one (ev-same eq) i a = subst (All Q) (sym eq) (kq x i a ∷ [])

  -- (decision B) the expansion's own code has no branch on the flags, and past each instruction it replaces nothing was
  -- known of them: so what the guard says of the program's own it says in the expansion
  gen-nozf : ∀ {j} → Gen ⊤ j → NoZf j
  gen-nozf g-out = refl
  gen-nozf g-in = refl
  gen-nozf (g-srec w lt) = refl
  gen-nozf (g-lrec w lt) = refl
  gen-nozf g-lat0 = refl
  gen-nozf g-sat0 = refl
  gen-nozf g-tag0 = refl
  gen-nozf (g-alloc d n _) = refl
  gen-nozf (g-lrecᵣ w d lt) = refl
  gen-nozf (g-srecᵣ w r lt) = refl
  gen-nozf (g-link r w lt) = refl
  gen-nozf (g-list _ o lt) = refl
  gen-nozf (g-room n) = refl
  gen-nozf (g-bumpt d n _) = refl
  gen-nozf g-fits = refl
  gen-nozf (g-mov d) = refl
  gen-nozf (g-dead d) = refl
  gen-nozf (g-ctrl _ (gc-br s)) = refl
  gen-nozf (g-ctrl _ (gc-jmp s)) = refl
  gen-nozf (g-ctrl _ (gc-lbl l)) = refl

  exp-guard : ∀ s z P → All AllocMinI P → Guard z P → Guard z (expand-from C s P)
  exp-guard s z []      []        g       = tt
  exp-guard s z (x ∷ P) (ax ∷ as) (k , g) = one (exp-view C s x) ax k (exp-guard (suc s) (after z x) P as g)
    where
      none : ∀ z′ xs → All (Gen ⊤) xs → Guard nothing (expand-from C (suc s) P) → Guard z′ (xs ++ expand-from C (suc s) P)
      none z′ xs gs = guard-++ z′ xs _ (All′.map gen-nozf gs)

      past : ∀ i → after z i ≡ nothing → Guard (after z i) (expand-from C (suc s) P) → Guard nothing (expand-from C (suc s) P)
      past i e = subst (λ m → Guard m (expand-from C (suc s) P)) e

      one : ExpView C s x → AllocMinI x → Knows z (zfBranch x) → Guard (after z x) (expand-from C (suc s) P)
          → Guard z (expand-at C s x ++ expand-from C (suc s) P)
      one (ev-alloc d n) a k′ r = none z _ (alloc-gen s d n a) (past (instr-alloc-heap d n) (forgets (instr-alloc-heap d n) refl (λ _ → refl) z) r)
      one (ev-free n)    _ k′ r = none z _ (free-gen n) (past (instr-free-heap n) (forgets (instr-free-heap n) refl (λ _ → refl) z) r)
      one (ev-chain n cf cl) _ k′ r = none z _ (chain-gen n cf cl) (past (instr-free-chain n cf cl) (forgets (instr-free-chain n cf cl) refl (λ _ → refl) z) r)
      one (ev-allocT d n) a k′ r = none z _ (alloc-genT s d n (g-list tt _ (≤-trans a (fits n)))) (past (instr-list (l-bumpt d n)) (forgets (instr-list (l-bumpt d n)) refl (λ _ → refl) z) r)
      one (ev-list o e)  a k′ r =
        subst (λ xs → Guard z (xs ++ expand-from C (suc s) P)) (sym e) (none z _ (list-gen tt o a) (past (instr-list o) (forgets (instr-list o) refl (λ _ → refl) z) r))
      one (ev-start b w) _ k′ r = k′ , none (after z x) _ setup-gen (past (instr-ctrl (c-start b w)) (forgets (instr-ctrl (c-start b w)) refl (λ _ → refl) z) r)
      one (ev-same eq)   _ k′ r = subst (λ xs → Guard z (xs ++ expand-from C (suc s) P)) (sym eq) (k′ , r)

  ------------------------------------------------------------------------
  -- ★ The expansion of an emitted program is emitted
  ------------------------------------------------------------------------

  open import Once.Spec.Name using (CanonicalName)
  open import Once.CCC.FrameSemantics using (module FrameSemantics)
  open import Once.CCC.Codegen.AllocExpandPc {FS} using (fetch-exp; off-suc; ft-exp)
  open FlatMachine {FS} using (find-fn; find-thunk; find-entry)
  open import Once.CCC.Label using (EntryId; e-fn; e-thunk)

  module Em (o : CanonicalName) (slot-size : ℕ) (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where
    open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted; module Emitted; GuardAt)
    open import Once.CCC.Machine.LeafPoints {FS} using (Leaves)

    off0 : ∀ P → off C 0 P 0 ≡ 0
    off0 []      = refl
    off0 (_ ∷ _) = refl

    module _ (P : AbstractTrace) (em : Emitted P) where
      open Emitted em
      E = expand C P

      -- a kept instruction is fetched at its mapped pc
      kept-at : ∀ n x → fetch P n ≡ just x → fetch (expand-at C (n + 0) x) 0 ≡ just x → fetch E (off C 0 P n) ≡ just x
      kept-at n x f k = subst (λ q → fetch E q ≡ just x) (Data.Nat.Properties.+-identityʳ _) (fetch-exp C 0 P n x f 0 x k)

      -- what the expansion fetches, classified
      Cls : ℕ → AbstractInstr → Set
      Cls k j = Σ ℕ λ n → (fetch P n ≡ just j) × (k ≡ off C 0 P n) × Kept (n + 0) j

      classify : ∀ k {j} → fetch E k ≡ just j → Cls k j ⊎ Gen ⊤ j
      classify k {j} e = go (fetch-inv C 0 P k e)
        where
          go : From C 0 P k j → Cls k j ⊎ Gen ⊤ j
          go (from n i r fP fk fe) = pick (gen-of (n + 0) i r (all-fetch P n em-alloc fP) fe)
            where
              pick : ((r ≡ 0) × (j ≡ i) × Kept (n + 0) i) ⊎ Gen ⊤ j → Cls k j ⊎ Gen ⊤ j
              pick (inj₁ (refl , refl , kp)) = inj₁ (n , fP , trans fk (Data.Nat.Properties.+-identityʳ _) , kp)
              pick (inj₂ g) = inj₂ g

      found : ∀ (e : EntryId) j → find-entry P e ≡ just j → find-entry E e ≡ just (0 + off C 0 P j)
      found e j f = trans (ft-exp C 0 P e 0) (cong (Data.Maybe.map (λ p → 0 + off C 0 P p)) f)

      zf : ZfGuard E
      zf = exp-guard 0 nothing P em-alloc em-zf

      -- (its leaf points: `AllocExpandLeaves`)
      emitted : Leaves (FrameSemantics.frame-align FS) E → Emitted E
      emitted lv = record
        { em-budget = em-budget
        ; em-zero = subst (λ q → fetch E q ≡ just (instr-ctrl (c-start em-budget start-stack-words))) (off0 P) (kept-at 0 _ em-zero refl)
        ; em-start = start
        ; em-image = exp-all gen-image (λ o _ a → list-gen tt o a) (λ i ii _ → ii) 0 P em-image em-alloc
        ; em-covered = exp-all gen-covered cov-list (λ i c _ → c) 0 P em-covered em-alloc
        ; em-alloc = exp-all gen-alloc (λ o _ a → list-gen tt o a) (λ i _ ai → ai) 0 P em-image em-alloc
        ; em-tags = exp-all gen-tag (λ o _ a → list-gen tt o a) (λ i t _ → t) 0 P em-tags em-alloc
        ; em-calls = calls
        ; em-code = code
        ; em-guard = guard
        ; em-leaves = lv
        ; em-zf = zf
        }
        where
          no-gen-start : ∀ {b r} → Gen ⊤ (instr-ctrl (c-start b r)) → Data.Empty.⊥
          no-gen-start (g-ctrl _ ())
          start : ∀ k b rsv → fetch E k ≡ just (instr-ctrl (c-start b rsv)) → k ≡ 0
          start k b rsv e = by (classify k e)
            where
              by : Cls k (instr-ctrl (c-start b rsv)) ⊎ Gen ⊤ (instr-ctrl (c-start b rsv)) → k ≡ 0
              by (inj₁ (n , fP , refl , _)) = trans (cong (off C 0 P) (em-start n b rsv fP)) (off0 P)
              by (inj₂ g) = Data.Empty.⊥-elim (no-gen-start g)
          no-gen-call : ∀ {i f} → FnCall i f → Gen ⊤ i → Data.Empty.⊥
          no-gen-call fc-fn  (g-ctrl _ ())
          no-gen-call fc-top (g-ctrl _ ())
          calls : ∀ k i f → fetch E k ≡ just i → FnCall i f → Σ ℕ (λ j → find-fn E f ≡ just j)
          calls k i f e c = by (classify k e)
            where
              by : Cls k i ⊎ Gen ⊤ i → Σ ℕ (λ j → find-fn E f ≡ just j)
              by (inj₁ (n , fP , _ , _)) = let (j , fj) = em-calls n i f fP c in _ , found (e-fn f) j fj
              by (inj₂ g) = Data.Empty.⊥-elim (no-gen-call c g)
          code : ∀ p (ℓ : LabelId) r → fetch E p ≡ just (instr-load (s-code ℓ) r) → Σ ℕ (λ j → find-thunk E ℓ ≡ just j)
          code p ℓ r e = by (classify p e)
            where
              by : Cls p (instr-load (s-code ℓ) r) ⊎ Gen ⊤ (instr-load (s-code ℓ) r) → Σ ℕ (λ j → find-thunk E ℓ ≡ just j)
              by (inj₁ (n , fP , _ , _)) = let (j , fj) = em-code n ℓ r fP in _ , found (e-thunk ℓ) j fj
              by (inj₂ ())
          guard : GuardAt E
          guard p ℓ bb e = by (classify p e)
            where
              Res = Σ ℕ (λ q → (p ≡ suc q)
                      × ((Σ LabelId (λ m → fetch E q ≡ just (instr-ctrl (c-jmp m))))
                         ⊎ (Σ ℕ (λ b → fetch E q ≡ just (instr-ctrl (c-ret b))))
                         ⊎ (fetch E q ≡ just (instr-ctrl c-leave))))
              step : ∀ q x → fetch P q ≡ just x → fetch (expand-at C (q + 0) x) 0 ≡ just x
                   → length (expand-at C (q + 0) x) ≡ 1 → p ≡ off C 0 P (suc q) → p ≡ suc (off C 0 P q)
              step q x f k l pe = trans pe (trans (off-suc C 0 P q x f) (trans (cong (off C 0 P q +_) l) (Data.Nat.Properties.+-comm _ 1)))
              by : Cls p (instr-ctrl (c-entry ℓ bb)) ⊎ Gen ⊤ (instr-ctrl (c-entry ℓ bb)) → Res
              by (inj₂ (g-ctrl _ ()))
              by (inj₁ (n , fP , refl , _)) = from-img (em-guard n ℓ bb fP)
                where
                  from-img : Σ ℕ (λ q → (n ≡ suc q)
                               × ((Σ LabelId (λ m → fetch P q ≡ just (instr-ctrl (c-jmp m))))
                                  ⊎ (Σ ℕ (λ b → fetch P q ≡ just (instr-ctrl (c-ret b))))
                                  ⊎ (fetch P q ≡ just (instr-ctrl c-leave)))) → Res
                  from-img (q , refl , inj₁ (m , f)) = off C 0 P q , step q _ f refl refl refl , inj₁ (m , kept-at q _ f refl)
                  from-img (q , refl , inj₂ (inj₁ (b , f))) = off C 0 P q , step q _ f refl refl refl , inj₂ (inj₁ (b , kept-at q _ f refl))
                  from-img (q , refl , inj₂ (inj₂ f)) = off C 0 P q , step q _ f refl refl refl , inj₂ (inj₂ (kept-at q _ f refl))

  ------------------------------------------------------------------------
  -- ★ The expansion calls the ops the program calls (its own code calls none)
  ------------------------------------------------------------------------

  open import Data.List.Membership.Propositional using (_∈_)
  open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
  open import Data.List.Relation.Unary.Any using (here; there)
  open import Once.SigOp.Info using (SigOpInfo)

  private
    no-gen-sig : ∀ {A B} {si : SigOpInfo A B} → Gen ⊤ (instr-sigop si) → Data.Empty.⊥
    no-gen-sig ()

  exp-sig : ∀ s P → All AllocMinI P → ∀ {A B} (si : SigOpInfo A B) → instr-sigop si ∈ expand-from C s P → instr-sigop si ∈ P
  exp-sig s []      []        si ()
  exp-sig s (x ∷ P) (ax ∷ as) si m = by (∈-++⁻ (expand-at C s x) m)
    where
      at : ExpView C s x → AllocMinI x → instr-sigop si ∈ expand-at C s x → instr-sigop si ∈ (x ∷ P)
      at (ev-alloc d k) one m′ = Data.Empty.⊥-elim (no-gen-sig (All′.lookup (alloc-gen s d k one) m′))
      at (ev-free k)  _ m′ = Data.Empty.⊥-elim (no-gen-sig (All′.lookup (free-gen k) m′))
      at (ev-chain k cf cl) _ m′ = Data.Empty.⊥-elim (no-gen-sig (All′.lookup (chain-gen k cf cl) m′))
      at (ev-allocT d k) one m′ = Data.Empty.⊥-elim (no-gen-sig (All′.lookup (alloc-genT s d k (g-list tt _ (≤-trans one (fits k)))) m′))
      at (ev-list o e) one m′ = Data.Empty.⊥-elim (no-gen-sig (All′.lookup (list-gen tt o one) (subst (instr-sigop si ∈_) e m′)))
      at (ev-start b _) _ (here ())
      at (ev-start b _) _ (there m′) = Data.Empty.⊥-elim (no-gen-sig (All′.lookup setup-gen m′))
      at (ev-same eq) _ m′ = in-one (subst (instr-sigop si ∈_) eq m′)
        where in-one : instr-sigop si ∈ (x ∷ []) → instr-sigop si ∈ (x ∷ P)
              in-one (here e) = here e
              in-one (there ())
      by : (instr-sigop si ∈ expand-at C s x) ⊎ (instr-sigop si ∈ expand-from C (suc s) P) → instr-sigop si ∈ (x ∷ P)
      by (inj₁ m′) = at (exp-view C s x) ax m′
      by (inj₂ m′) = there (exp-sig (suc s) P as si m′)

------------------------------------------------------------------------
-- The room checks add checks only
------------------------------------------------------------------------

open import Once.CCC.Codegen.RoomChecks using (checks; boundary?; stretch; module Rooms)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Codegen.RoomReserve using (∈-reserve; ∈-reserve-back)
open import Once.CCC.Codegen.StackDepth using (own; o-start)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (true; false; if_then_else_)
open import Once.SigOp.Info using (SigOpInfo)

checks-sig : ∀ T o t {A B} (si : SigOpInfo A B) → instr-sigop si ∈ checks T o t → instr-sigop si ∈ t
checks-sig T o []      si ()
checks-sig T o (i ∷ t) si (here e) = here e
checks-sig T o (i ∷ t) si (there m) = there (by (boundary? i) m)
  where
    by : ∀ b → instr-sigop si ∈ (if b then instr-room (stretch T (own o i) t) ∷ checks T (own o i) t else checks T (own o i) t)
       → instr-sigop si ∈ t
    by true  (here ())
    by true  (there m′) = checks-sig T (own o i) t si m′
    by false m′ = checks-sig T (own o i) t si m′

-- (D491 stage 4: the pass also sets the start's reserve; a SigOp is no start)
room-sig : ∀ rooms t {A B} (si : SigOpInfo A B) → instr-sigop si ∈ Rooms.room-checks rooms t → instr-sigop si ∈ t
room-sig rooms t si m =
  checks-sig (Rooms.pick rooms t) o-start t si
    (∈-reserve-back (Rooms.rsv-of rooms t) (checks (Rooms.pick rooms t) o-start t) (λ _ _ ()) (subst (instr-sigop si ∈_) (Rooms.room-checks-def rooms t) m))

∈-checks : ∀ T o t {i} → i ∈ t → i ∈ checks T o t
∈-checks T o (x ∷ t) (here e) = here e
∈-checks T o (x ∷ t) {i} (there m) = there (by (boundary? x))
  where
    by : ∀ b → i ∈ (if b then instr-room (stretch T (own o x) t) ∷ checks T (own o x) t else checks T (own o x) t)
    by true  = there (∈-checks T (own o x) t m)
    by false = ∈-checks T (own o x) t m

∈-room : ∀ rooms t {i} → i ∈ t → (∀ b r → i ≡ instr-ctrl (c-start b r) → Data.Empty.⊥) → i ∈ Rooms.room-checks rooms t
∈-room rooms t m ns =
  subst (_ ∈_) (sym (Rooms.room-checks-def rooms t))
    (∈-reserve (Rooms.rsv-of rooms t) (checks (Rooms.pick rooms t) o-start t) ns (∈-checks (Rooms.pick rooms t) o-start t m))
