-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandPc — where the expansion puts things (D470, 3c3b).
--
-- The pc half of `AllocExpand`'s simulation: `off s P n` is where the primitive
-- program's instruction `n` begins in the expanded one; each instruction's
-- expansion is fetched there (`fetch-exp`); a jump label or a call entry of the
-- primitive program is found at the mapped pc (`fl-exp`, `ft-exp`), since the
-- expansion's own labels have a non-empty path (an image label's is empty) and
-- it adds no entry.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandPc {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using ([]; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-suc; +-assoc; +-comm; +-identityʳ)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable using (dec-false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (LabelId; module LabelId; _≟ᴵ_; _≡ᵇᴵ_; _≡ᵇᴱ_)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch; fl-go; fl-at; fl-label-match; label-of?; ft-go; ft-at; ft-match; entry-of?
                            ; fetch-++-left; fetch-++-right; fl-go-++-miss; ft-go-++-miss)
open import Once.CCC.Codegen.AllocExpand
open Classes

module _ (C : Classes) where

  ------------------------------------------------------------------------
  -- The pc map
  ------------------------------------------------------------------------

  off : ℕ → AbstractTrace → ℕ → ℕ
  off s []      n       = n
  off s (i ∷ P) zero    = 0
  off s (i ∷ P) (suc n) = length (expand-at C s i) + off (suc s) P n

  -- an instruction's expansion, fetched at its mapped pc
  fetch-exp : ∀ s P n i → fetch P n ≡ just i
            → ∀ k j → fetch (expand-at C (n + s) i) k ≡ just j → fetch (expand-from C s P) (off s P n + k) ≡ just j
  fetch-exp s []      n       i () k j _
  fetch-exp s (x ∷ P) zero    i refl k j e = fetch-++-left (expand-at C s x) (expand-from C (suc s) P) k j e
  fetch-exp s (x ∷ P) (suc n) i f  k j e =
    trans (cong (fetch (expand-at C s x ++ expand-from C (suc s) P)) (+-assoc (length (expand-at C s x)) (off (suc s) P n) k))
      (trans (fetch-++-right (expand-at C s x) (expand-from C (suc s) P) (off (suc s) P n + k))
             (fetch-exp (suc s) P n i f k j (trans (cong (λ z → fetch (expand-at C z i) k) (+-suc n s)) e)))

  -- the next instruction begins past this one's expansion
  off-suc : ∀ s P n i → fetch P n ≡ just i → off s P (suc n) ≡ off s P n + length (expand-at C (n + s) i)
  off-suc s []      n       i ()
  off-suc s (x ∷ P) zero    i refl = trans (cong (length (expand-at C s x) +_) (off-zero (suc s) P)) (+-identityʳ _)
    where
      off-zero : ∀ s′ P′ → off s′ P′ zero ≡ 0
      off-zero s′ []       = refl
      off-zero s′ (_ ∷ _)  = refl
  off-suc s (x ∷ P) (suc n) i f =
    trans (cong (length (expand-at C s x) +_) (off-suc (suc s) P n i f))
      (trans (sym (+-assoc (length (expand-at C s x)) (off (suc s) P n) _))
             (cong (λ z → (length (expand-at C s x) + off (suc s) P n) + length (expand-at C z i)) (+-suc n s)))

  ------------------------------------------------------------------------
  -- Which instructions the expansion rewrites (enumerated: `expand-at`'s
  -- catch-all does not reduce on a variable instruction)
  ------------------------------------------------------------------------

  data ExpView (s : ℕ) : AbstractInstr → Set where
    ev-alloc : ∀ ar k → ExpView s (instr-alloc-heap ar k)
    -- (D833 option a) an allocation with words pushed, expanded as any, its bump `l-bumpt`
    ev-allocT : ∀ ar k → ExpView s (instr-list (l-bumpt ar k))
    ev-free  : ∀ k → ExpView s (instr-free-heap k)
    -- D633: the chain free, spliced
    ev-chain : ∀ k cf cl → ExpView s (instr-free-chain k cf cl)
    -- plan 0.159: a loop's hold on a list, one instruction
    ev-list  : ∀ o → expand-at C s (instr-list o) ≡ list-code C o → ExpView s (instr-list o)
    ev-start : ∀ b r → ExpView s (instr-ctrl (c-start b r))
    ev-same  : ∀ {i} → expand-at C s i ≡ i ∷ [] → ExpView s i

  exp-view : ∀ s i → ExpView s i
  exp-view s (instr-load _ _) = ev-same refl
  exp-view s (instr-store _ _) = ev-same refl
  exp-view s instr-call-closure         = ev-same refl
  exp-view s (instr-sigop si)           = ev-same refl
  exp-view s instr-save-closure-reg     = ev-same refl
  exp-view s (instr-alloc-heap ar k)       = ev-alloc ar k
  exp-view s (instr-reg-op op)          = ev-same refl
  exp-view s (instr-free-heap k)        = ev-free k
  exp-view s (instr-room k)             = ev-same refl
  exp-view s (instr-ctrl (c-label l))   = ev-same refl
  exp-view s (instr-ctrl (c-jmp l))     = ev-same refl
  exp-view s (instr-ctrl (c-branch-tag-zero l)) = ev-same refl
  exp-view s (instr-ctrl (c-entry e b)) = ev-same refl
  exp-view s (instr-ctrl (c-call-fn f)) = ev-same refl
  exp-view s (instr-ctrl (c-ret b))     = ev-same refl
  exp-view s (instr-ctrl (c-start b rsv))   = ev-start b rsv
  exp-view s (instr-ctrl c-leave)       = ev-same refl
  exp-view s (instr-ctrl (c-branch-reg r z l)) = ev-same refl
  exp-view s (instr-free-chain k cf cl)       = ev-chain k cf cl
  exp-view s (instr-list (l-bumpt ar k)) = ev-allocT ar k
  exp-view s (instr-list (l-take d k))  = ev-list _ refl
  exp-view s (instr-list (l-give r k))  = ev-list _ refl
  exp-view s (instr-list (l-bump d k))  = ev-list _ refl
  exp-view s (instr-list l-fits)        = ev-list _ refl
  exp-view s (instr-list (l-room n))    = ev-list _ refl
  exp-view s (instr-list (l-link r h))  = ev-list _ refl
  exp-view s (instr-list (l-next r h))  = ev-list _ refl
  exp-view s (instr-ctrl (c-push _)) = ev-same refl
  exp-view s (instr-ctrl (c-pop _)) = ev-same refl
  exp-view s (instr-ctrl (c-push-at _ _)) = ev-same refl
  exp-view s (instr-ctrl (c-keep _)) = ev-same refl
  exp-view s (instr-ctrl (c-call-top _)) = ev-same refl

  ------------------------------------------------------------------------
  -- The label scan: an image label (empty path) is found at the mapped pc
  ------------------------------------------------------------------------

  private
    mm-cong : ∀ {f g : ℕ → ℕ} (m : Maybe ℕ) → (∀ p → f p ≡ g p) → Data.Maybe.map f m ≡ Data.Maybe.map g m
    mm-cong (just p) h = cong just (h p)
    mm-cong nothing  h = refl

    mm-∘ : ∀ (f g : ℕ → ℕ) (m : Maybe ℕ) → Data.Maybe.map f (Data.Maybe.map g m) ≡ Data.Maybe.map (λ p → f (g p)) m
    mm-∘ f g (just p) = refl
    mm-∘ f g nothing  = refl

  -- a scan from one further on finds one further on
  fl-shift  : ∀ P L d → fl-go P L (suc d) ≡ Data.Maybe.map suc (fl-go P L d)
  fl-shiftᵃ : ∀ mo P L d → fl-at mo P L (suc d) ≡ Data.Maybe.map suc (fl-at mo P L d)
  fl-shiftᵐ : ∀ b P L d → fl-label-match b P L (suc d) ≡ Data.Maybe.map suc (fl-label-match b P L d)
  fl-shift []      L d = refl
  fl-shift (x ∷ P) L d = fl-shiftᵃ (label-of? x) P L d
  fl-shiftᵃ (just m) P L d = fl-shiftᵐ (m ≡ᵇᴵ L) P L d
  fl-shiftᵃ nothing  P L d = fl-shift P L (suc d)
  fl-shiftᵐ true  P L d = refl
  fl-shiftᵐ false P L d = fl-shift P L (suc d)

  -- a trace none of whose labels is `L` misses it
  record NoL (L : LabelId) (x : AbstractInstr) : Set where
    constructor nol
    field nol-f : ∀ m → label-of? x ≡ just m → (m ≡ᵇᴵ L) ≡ false
  open NoL

  infixr 5 _∷ᴺ_
  data AllNoL (L : LabelId) : AbstractTrace → Set where
    []ᴺ  : AllNoL L []
    _∷ᴺ_ : ∀ {x xs} → NoL L x → AllNoL L xs → AllNoL L (x ∷ xs)

  nol-++ : ∀ {L xs ys} → AllNoL L xs → AllNoL L ys → AllNoL L (xs ++ ys)
  nol-++ []ᴺ        b = b
  nol-++ (p ∷ᴺ ps) b = p ∷ᴺ nol-++ ps b

  nol-go  : ∀ {L} xs i → AllNoL L xs → fl-go xs L i ≡ nothing
  nol-at  : ∀ {L} x xs i mo → label-of? x ≡ mo → NoL L x → AllNoL L xs → fl-at mo xs L i ≡ nothing
  nol-mt  : ∀ {L} xs i b → b ≡ false → AllNoL L xs → fl-label-match b xs L i ≡ nothing
  nol-go []       i []ᴺ        = refl
  nol-go (x ∷ xs) i (p ∷ᴺ ps) = nol-at x xs i (label-of? x) refl p ps
  nol-at x xs i (just m) e p ps = nol-mt xs i (m ≡ᵇᴵ _) (nol-f p m e) ps
  nol-at x xs i nothing  e p ps = nol-go xs (suc i) ps
  nol-mt xs i .false refl ps = nol-go xs (suc i) ps

  -- the expansion's labels are none of an image's
  lb-false : ∀ site n L → ImgL L → (alloc-label site n ≡ᵇᴵ L) ≡ false
  lb-false site n L pe = dec-false (alloc-label site n ≟ᴵ L) (λ eq → pe (sym (cong LabelId.owner eq)))

  plain : ∀ {L x} → label-of? x ≡ nothing → NoL L x
  plain {L} e = nol (λ m e′ → absurd m (trans (sym e) e′))
    where
      absurd : ∀ m → nothing ≡ just m → (m ≡ᵇᴵ L) ≡ false
      absurd m ()

  heads-nol : ∀ {L} c → AllNoL L (heads C c)
  heads-nol zero    = []ᴺ
  heads-nol (suc c) = plain refl ∷ᴺ heads-nol c

  -- (an allocation's bump, of either kind, is no label and no entry)
  bump-lab : ∀ b d n → label-of? (bumpI b d n) ≡ nothing
  bump-lab false d n = refl
  bump-lab true  d n = refl

  alloc-nolB : ∀ b site d k L → ImgL L → AllNoL L (alloc-codeB C b site d k)
  alloc-nolB b site d k L pe =
      plain refl ∷ᴺ plain refl ∷ᴺ plain refl ∷ᴺ plain refl ∷ᴺ plain refl
    ∷ᴺ lbl 0 ∷ᴺ plain (bump-lab b d (bsz C k)) ∷ᴺ lbl 1 ∷ᴺ []ᴺ
    where
      lbl : ∀ n → NoL L (instr-ctrl (c-label (alloc-label site n)))
      lbl n = nol (λ { .(alloc-label site n) refl → lb-false site n L pe })

  alloc-nol : ∀ site d k L → ImgL L → AllNoL L (alloc-code C site d k)
  alloc-nol site d k L pe = alloc-nolB false site d k L pe

  free-nol : ∀ k L → AllNoL L (free-code C k)
  free-nol k L = plain refl ∷ᴺ plain refl ∷ᴺ plain refl ∷ᴺ plain refl ∷ᴺ plain refl ∷ᴺ plain refl ∷ᴺ []ᴺ

  chain-nol : ∀ k f l L → AllNoL L (chain-code C k f l)
  chain-nol k f l L = plain refl ∷ᴺ plain refl ∷ᴺ []ᴺ

  list-nol : ∀ o L → AllNoL L (list-code C o)
  list-nol (l-take d k) L = plain refl ∷ᴺ []ᴺ
  list-nol (l-give r k) L = plain refl ∷ᴺ []ᴺ
  list-nol (l-bump d k) L = plain refl ∷ᴺ []ᴺ
  list-nol (l-bumpt d k) L = plain refl ∷ᴺ []ᴺ
  list-nol l-fits L = plain refl ∷ᴺ []ᴺ
  list-nol (l-room n) L = plain refl ∷ᴺ []ᴺ
  list-nol (l-link r h) L = plain refl ∷ᴺ []ᴺ
  list-nol (l-next r h) L = plain refl ∷ᴺ []ᴺ

  start-nol : ∀ L → AllNoL L (setup C)
  start-nol L = plain refl ∷ᴺ plain refl ∷ᴺ nol-++ (heads-nol (count C)) (plain refl ∷ᴺ []ᴺ)

  -- ★ the scan of the expanded program, by the primitive one's
  fl-exp : ∀ s P L i → ImgL L → fl-go (expand-from C s P) L i ≡ Data.Maybe.map (λ p → i + off s P p) (fl-go P L 0)
  fl-exp s []      L i pe = refl
  fl-exp s (x ∷ P) L i pe = fl-cons (exp-view s x)
    where
      E′ = expand-from C (suc s) P
      IH : ∀ i′ → fl-go E′ L i′ ≡ Data.Maybe.map (λ p → i′ + off (suc s) P p) (fl-go P L 0)
      IH i′ = fl-exp (suc s) P L i′ pe
      -- past an expansion with no label `L`, by its length
      past : ∀ xs → AllNoL L xs → length (expand-at C s x) ≡ length xs → label-of? x ≡ nothing
           → fl-go (xs ++ E′) L i ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (fl-go (x ∷ P) L 0)
      past xs nl le lx =
        trans (fl-go-++-miss xs E′ L i (nol-go xs i nl))
          (trans (IH (length xs + i))
            (trans (mm-cong (fl-go P L 0) (λ p → trans (cong (_+ off (suc s) P p) (trans (+-comm (length xs) i) (cong (i +_) (sym le))))
                                                   (+-assoc i (length (expand-at C s x)) _)))
              (trans (sym (mm-∘ (λ p → i + off s (x ∷ P) p) suc (fl-go P L 0)))
                (trans (cong (Data.Maybe.map (λ p → i + off s (x ∷ P) p)) (sym (fl-shift P L 0)))
                       (cong (λ mo → Data.Maybe.map (λ p → i + off s (x ∷ P) p) (fl-at mo P L 0)) (sym lx))))))
      -- one instruction kept
      kept-at : ∀ mo → label-of? x ≡ mo → expand-at C s x ≡ x ∷ []
              → fl-at mo E′ L i ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (fl-at mo P L 0)
      kept-mt : ∀ b → expand-at C s x ≡ x ∷ []
              → fl-label-match b E′ L i ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (fl-label-match b P L 0)
      kept-at (just m) _ ex = kept-mt (m ≡ᵇᴵ L) ex
      kept-at nothing  _ ex = after ex
        where
          after : expand-at C s x ≡ x ∷ [] → fl-go E′ L (suc i) ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (fl-go P L 1)
          after ex′ =
            trans (IH (suc i))
              (trans (mm-cong (fl-go P L 0) (λ p → trans (cong (_+ off (suc s) P p) (+-comm 1 i))
                                                     (trans (+-assoc i 1 _) (cong (λ z → i + (z + off (suc s) P p)) (sym (cong length ex′))))))
                (trans (sym (mm-∘ (λ p → i + off s (x ∷ P) p) suc (fl-go P L 0)))
                       (cong (Data.Maybe.map (λ p → i + off s (x ∷ P) p)) (sym (fl-shift P L 0)))))
      kept-mt true  ex = cong just (sym (+-identityʳ i))
      kept-mt false ex =
        trans (IH (suc i))
          (trans (mm-cong (fl-go P L 0) (λ p → trans (cong (_+ off (suc s) P p) (+-comm 1 i))
                                                 (trans (+-assoc i 1 _) (cong (λ z → i + (z + off (suc s) P p)) (sym (cong length ex))))))
            (trans (sym (mm-∘ (λ p → i + off s (x ∷ P) p) suc (fl-go P L 0)))
                   (cong (Data.Maybe.map (λ p → i + off s (x ∷ P) p)) (sym (fl-shift P L 0)))))
      fl-cons : ExpView s x → fl-go (expand-at C s x ++ E′) L i ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (fl-go (x ∷ P) L 0)
      fl-cons (ev-alloc d k) = past (alloc-code C s d k) (alloc-nol s d k L pe) refl refl
      fl-cons (ev-free k)  = past (free-code C k) (free-nol k L) refl refl
      fl-cons (ev-chain k f l) = past (chain-code C k f l) (chain-nol k f l L) refl refl
      fl-cons (ev-allocT d k) = past (alloc-codeB C true s d k) (alloc-nolB true s d k L pe) refl refl
      fl-cons (ev-list o e) = trans (cong (λ xs → fl-go (xs ++ E′) L i) e) (past (list-code C o) (list-nol o L) (cong length e) refl)
      fl-cons (ev-start b rsv) = past (instr-ctrl (c-start b rsv) ∷ setup C) (plain refl ∷ᴺ start-nol L) refl refl
      fl-cons (ev-same ex) =
        trans (cong (λ xs → fl-go (xs ++ E′) L i) ex) (kept-at (label-of? x) refl ex)

  ------------------------------------------------------------------------
  -- The entry scan: the expansion adds no entry, so every entry is found at
  -- its mapped pc
  ------------------------------------------------------------------------

  ft-shift  : ∀ P E d → ft-go P E (suc d) ≡ Data.Maybe.map suc (ft-go P E d)
  ft-shiftᵃ : ∀ mo P E d → ft-at mo P E (suc d) ≡ Data.Maybe.map suc (ft-at mo P E d)
  ft-shiftᵐ : ∀ b P E d → ft-match b P E (suc d) ≡ Data.Maybe.map suc (ft-match b P E d)
  ft-shift []      E d = refl
  ft-shift (x ∷ P) E d = ft-shiftᵃ (entry-of? x) P E d
  ft-shiftᵃ (just m) P E d = ft-shiftᵐ (m ≡ᵇᴱ E) P E d
  ft-shiftᵃ nothing  P E d = ft-shift P E (suc d)
  ft-shiftᵐ true  P E d = refl
  ft-shiftᵐ false P E d = ft-shift P E (suc d)

  record NoE (x : AbstractInstr) : Set where
    constructor noe
    field noe-f : entry-of? x ≡ nothing
  open NoE

  infixr 5 _∷ᴱ_
  data AllNoE : AbstractTrace → Set where
    []ᴱ  : AllNoE []
    _∷ᴱ_ : ∀ {x xs} → NoE x → AllNoE xs → AllNoE (x ∷ xs)

  noe-++ : ∀ {xs ys} → AllNoE xs → AllNoE ys → AllNoE (xs ++ ys)
  noe-++ []ᴱ        b = b
  noe-++ (p ∷ᴱ ps) b = p ∷ᴱ noe-++ ps b

  noe-go : ∀ {E} xs i → AllNoE xs → ft-go xs E i ≡ nothing
  noe-at : ∀ {E} x xs i mo → entry-of? x ≡ mo → NoE x → AllNoE xs → ft-at mo xs E i ≡ nothing
  noe-go []       i []ᴱ        = refl
  noe-go (x ∷ xs) i (p ∷ᴱ ps) = noe-at x xs i (entry-of? x) refl p ps
  noe-at x xs i (just m) e p ps = absurd (trans (sym e) (noe-f p))
    where
      absurd : just m ≡ nothing → _
      absurd ()
  noe-at x xs i nothing  e p ps = noe-go xs (suc i) ps

  heads-noe : ∀ c → AllNoE (heads C c)
  heads-noe zero    = []ᴱ
  heads-noe (suc c) = noe refl ∷ᴱ heads-noe c

  bump-ent : ∀ b d n → entry-of? (bumpI b d n) ≡ nothing
  bump-ent false d n = refl
  bump-ent true  d n = refl

  alloc-noeB : ∀ b site d k → AllNoE (alloc-codeB C b site d k)
  alloc-noeB b site d k =
      noe refl ∷ᴱ noe refl ∷ᴱ noe refl ∷ᴱ noe refl ∷ᴱ noe refl
    ∷ᴱ noe refl ∷ᴱ noe (bump-ent b d (bsz C k)) ∷ᴱ noe refl ∷ᴱ []ᴱ

  alloc-noe : ∀ site d k → AllNoE (alloc-code C site d k)
  alloc-noe site d k = alloc-noeB false site d k

  free-noe : ∀ k → AllNoE (free-code C k)
  free-noe k = noe refl ∷ᴱ noe refl ∷ᴱ noe refl ∷ᴱ noe refl ∷ᴱ noe refl ∷ᴱ noe refl ∷ᴱ []ᴱ

  chain-noe : ∀ k f l → AllNoE (chain-code C k f l)
  chain-noe k f l = noe refl ∷ᴱ noe refl ∷ᴱ []ᴱ

  list-noe : ∀ o → AllNoE (list-code C o)
  list-noe (l-take d k) = noe refl ∷ᴱ []ᴱ
  list-noe (l-give r k) = noe refl ∷ᴱ []ᴱ
  list-noe (l-bump d k) = noe refl ∷ᴱ []ᴱ
  list-noe (l-bumpt d k) = noe refl ∷ᴱ []ᴱ
  list-noe l-fits = noe refl ∷ᴱ []ᴱ
  list-noe (l-room n) = noe refl ∷ᴱ []ᴱ
  list-noe (l-link r h) = noe refl ∷ᴱ []ᴱ
  list-noe (l-next r h) = noe refl ∷ᴱ []ᴱ

  start-noe : AllNoE (setup C)
  start-noe = noe refl ∷ᴱ noe refl ∷ᴱ noe-++ (heads-noe (count C)) (noe refl ∷ᴱ []ᴱ)

  -- ★ the entry scan of the expanded program, by the primitive one's
  ft-exp : ∀ s P E i → ft-go (expand-from C s P) E i ≡ Data.Maybe.map (λ p → i + off s P p) (ft-go P E 0)
  ft-exp s []      E i = refl
  ft-exp s (x ∷ P) E i = ft-cons (exp-view s x)
    where
      E′ = expand-from C (suc s) P
      IH : ∀ i′ → ft-go E′ E i′ ≡ Data.Maybe.map (λ p → i′ + off (suc s) P p) (ft-go P E 0)
      IH i′ = ft-exp (suc s) P E i′
      shifted : ∀ n → length (expand-at C s x) ≡ n
              → ft-go E′ E (n + i) ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (ft-go P E 1)
      shifted n le =
        trans (IH (n + i))
          (trans (mm-cong (ft-go P E 0) (λ p → trans (cong (_+ off (suc s) P p) (trans (+-comm n i) (cong (i +_) (sym le))))
                                                 (+-assoc i (length (expand-at C s x)) _)))
            (trans (sym (mm-∘ (λ p → i + off s (x ∷ P) p) suc (ft-go P E 0)))
                   (cong (Data.Maybe.map (λ p → i + off s (x ∷ P) p)) (sym (ft-shift P E 0)))))
      past : ∀ xs → AllNoE xs → length (expand-at C s x) ≡ length xs → entry-of? x ≡ nothing
           → ft-go (xs ++ E′) E i ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (ft-go (x ∷ P) E 0)
      past xs ne le ex =
        trans (ft-go-++-miss xs E′ E i (noe-go xs i ne))
          (trans (shifted (length xs) le)
                 (cong (λ mo → Data.Maybe.map (λ p → i + off s (x ∷ P) p) (ft-at mo P E 0)) (sym ex)))
      kept-at : ∀ mo → expand-at C s x ≡ x ∷ []
              → ft-at mo E′ E i ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (ft-at mo P E 0)
      kept-mt : ∀ b → expand-at C s x ≡ x ∷ []
              → ft-match b E′ E i ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (ft-match b P E 0)
      kept-at (just m) ex = kept-mt (m ≡ᵇᴱ E) ex
      kept-at nothing  ex = shifted 1 (cong length ex)
      kept-mt true  ex = cong just (sym (+-identityʳ i))
      kept-mt false ex = shifted 1 (cong length ex)
      ft-cons : ExpView s x → ft-go (expand-at C s x ++ E′) E i ≡ Data.Maybe.map (λ p → i + off s (x ∷ P) p) (ft-go (x ∷ P) E 0)
      ft-cons (ev-alloc d k) = past (alloc-code C s d k) (alloc-noe s d k) refl refl
      ft-cons (ev-free k)  = past (free-code C k) (free-noe k) refl refl
      ft-cons (ev-chain k f l) = past (chain-code C k f l) (chain-noe k f l) refl refl
      ft-cons (ev-allocT d k) = past (alloc-codeB C true s d k) (alloc-noeB true s d k) refl refl
      ft-cons (ev-list o e) = trans (cong (λ xs → ft-go (xs ++ E′) E i) e) (past (list-code C o) (list-noe o) (cong length e) refl)
      ft-cons (ev-start b rsv) = past (instr-ctrl (c-start b rsv) ∷ setup C) (noe refl ∷ᴱ start-noe) refl refl
      ft-cons (ev-same ex) = trans (cong (λ xs → ft-go (xs ++ E′) E i) ex) (kept-at (entry-of? x) ex)

  ------------------------------------------------------------------------
  -- ★ The expansion's own labels: an alloc's two, found at its site
  ------------------------------------------------------------------------

  open import Relation.Nullary.Decidable using (dec-true)

  lb-true : ∀ (l : LabelId) → (l ≡ᵇᴵ l) ≡ true
  lb-true l = dec-true (l ≟ᴵ l) refl

  -- a scan finding its label in a prefix finds it there in any extension
  fl-prefix  : ∀ xs ys L i j → fl-go xs L i ≡ just j → fl-go (xs ++ ys) L i ≡ just j
  fl-prefixᵃ : ∀ mo xs ys L i j → fl-at mo xs L i ≡ just j → fl-at mo (xs ++ ys) L i ≡ just j
  fl-prefixᵐ : ∀ b xs ys L i j → fl-label-match b xs L i ≡ just j → fl-label-match b (xs ++ ys) L i ≡ just j
  fl-prefix []       ys L i j ()
  fl-prefix (x ∷ xs) ys L i j e = fl-prefixᵃ (label-of? x) xs ys L i j e
  fl-prefixᵃ (just m) xs ys L i j e = fl-prefixᵐ (m ≡ᵇᴵ L) xs ys L i j e
  fl-prefixᵃ nothing  xs ys L i j e = fl-prefix xs ys L (suc i) j e
  fl-prefixᵐ true  xs ys L i j e = e
  fl-prefixᵐ false xs ys L i j e = fl-prefix xs ys L (suc i) j e

  -- the alloc's code scans to its labels: the bump's at 7, the end's at 9
  idx-ne : ∀ s → (alloc-label s 0 ≡ᵇᴵ alloc-label s 1) ≡ false
  idx-ne s = dec-false (alloc-label s 0 ≟ᴵ alloc-label s 1) (λ e → Data.Nat.Properties.<-irrefl (cong LabelId.idx e) (Data.Nat.Properties.n<1+n (s + s)))

  -- the alloc's code past its bump label
  alloc-tailB : Bool → ℕ → AbstractReg → ℕ → AbstractTrace
  alloc-tailB b s d k = bumpI b d (bsz C k) ∷ instr-ctrl (c-label (lb-done s)) ∷ []

  alloc-tail : ℕ → AbstractReg → ℕ → AbstractTrace
  alloc-tail s d k = alloc-tailB false s d k

  scan-bumpB : ∀ b s d k i → fl-go (alloc-codeB C b s d k) (lb-bump s) i ≡ just (5 + i)
  scan-bumpB b s d k i = cong (λ c → fl-label-match c (alloc-tailB b s d k) (lb-bump s) (5 + i)) (lb-true (lb-bump s))

  scan-bump : ∀ s d k i → fl-go (alloc-code C s d k) (lb-bump s) i ≡ just (5 + i)
  scan-bump s d k i = scan-bumpB false s d k i

  scan-doneB : ∀ b s d k i → fl-go (alloc-codeB C b s d k) (lb-done s) i ≡ just (7 + i)
  scan-doneB b s d k i =
    trans (cong (λ c → fl-label-match c (alloc-tailB b s d k) (lb-done s) (5 + i)) (idx-ne s))
          (trans (scan-past b) (cong (λ c → fl-label-match c [] (lb-done s) (7 + i)) (lb-true (lb-done s))))
    where
      scan-past : ∀ b′ → fl-go (alloc-tailB b′ s d k) (lb-done s) (6 + i) ≡ fl-go (instr-ctrl (c-label (lb-done s)) ∷ []) (lb-done s) (7 + i)
      scan-past false = refl
      scan-past true  = refl

  scan-done : ∀ s d k i → fl-go (alloc-code C s d k) (lb-done s) i ≡ just (7 + i)
  scan-done s d k i = scan-doneB false s d k i

  open FlatMachine {FS} using (label-of?-sound)

  -- a site's labels are none of another site's (their indices: `b + 2·site`, `b ≤ 1`)
  dbl-odd : ∀ a b → ¬ (a + a ≡ suc (b + b))
  dbl-odd zero    b       ()
  dbl-odd (suc a) zero    e = dbl-zero (trans (sym (Data.Nat.Properties.+-suc a a)) (Data.Nat.Properties.suc-injective e))
    where dbl-zero : ¬ (suc (a + a) ≡ 0)
          dbl-zero ()
  dbl-odd (suc a) (suc b) e = dbl-odd a b (Data.Nat.Properties.suc-injective
                                (trans (sym (Data.Nat.Properties.+-suc a a)) (trans (Data.Nat.Properties.suc-injective e) (cong suc (Data.Nat.Properties.+-suc b b)))))
  dbl-inj : ∀ a b → a + a ≡ b + b → a ≡ b
  dbl-inj zero    zero    _ = refl
  dbl-inj zero    (suc b) ()
  dbl-inj (suc a) zero    ()
  dbl-inj (suc a) (suc b) e = cong suc (dbl-inj a b (Data.Nat.Properties.suc-injective
                                (trans (sym (Data.Nat.Properties.+-suc a a)) (trans (Data.Nat.Properties.suc-injective e) (Data.Nat.Properties.+-suc b b)))))
  site-of : ∀ s s′ n n′ → n ≤ 1 → n′ ≤ 1 → n + (s + s) ≡ n′ + (s′ + s′) → s ≡ s′
  site-of s s′ zero    zero    _ _ e = dbl-inj s s′ e
  site-of s s′ zero    (suc zero) _ _ e = ⊥-elim (dbl-odd s s′ e)
  site-of s s′ (suc zero) zero    _ _ e = ⊥-elim (dbl-odd s′ s (sym e))
  site-of s s′ (suc zero) (suc zero) _ _ e = dbl-inj s s′ (Data.Nat.Properties.suc-injective e)
  site-of s s′ (suc (suc _)) _ (s≤s ()) _ _
  site-of s s′ _ (suc (suc _)) _ (s≤s ()) _

  other-site : ∀ s s′ n (L : LabelId) → n ≤ 1 → SiteL L s′ → ¬ s ≡ s′
             → (alloc-label s n ≡ᵇᴵ L) ≡ false
  other-site s s′ n L nb (b , bb , refl) ne = dec-false (alloc-label s n ≟ᴵ alloc-label s′ b) (λ e → ne (site-of s s′ n b nb bb (cong LabelId.idx e)))

  alloc-nol′B : ∀ b site d k (L : LabelId) s′ → SiteL L s′ → ¬ site ≡ s′ → AllNoL L (alloc-codeB C b site d k)
  alloc-nol′B b site d k L s′ pe ne =
      plain refl ∷ᴺ plain refl ∷ᴺ plain refl ∷ᴺ plain refl ∷ᴺ plain refl
    ∷ᴺ lbl 0 z≤n ∷ᴺ plain (bump-lab b d (bsz C k)) ∷ᴺ lbl 1 (s≤s z≤n) ∷ᴺ []ᴺ
    where
      lbl : ∀ n → n ≤ 1 → NoL L (instr-ctrl (c-label (alloc-label site n)))
      lbl n nb = nol (λ { .(alloc-label site n) refl → other-site site s′ n L nb pe ne })

  alloc-nol′ : ∀ site d k (L : LabelId) s′ → SiteL L s′ → ¬ site ≡ s′ → AllNoL L (alloc-code C site d k)
  alloc-nol′ site d k L s′ pe ne = alloc-nol′B false site d k L s′ pe ne

  -- an image instruction kept as it is holds no label of a site's
  kept-nol : ∀ x (L : LabelId) s′ → SiteL L s′ → (∀ m → x ≡ instr-ctrl (c-label m) → ImgL m) → NoL L x
  kept-nol x L s′ (b , _ , refl) img = nol λ m e → dec-false (m ≟ᴵ alloc-label s′ b) (λ eq → img m (label-of?-sound x m e) (cong LabelId.owner eq))

  -- ★ the expanded program's scan of an alloc's label: at its site's mapped pc
  own-labelB : ∀ t Q n b d k (L : LabelId) j → fetch Q n ≡ just (allocI b d k) → SiteL L (n + t)
            → (∀ i → fl-go (alloc-codeB C b (n + t) d k) L i ≡ just (j + i))
            → (∀ n′ m → fetch Q n′ ≡ just (instr-ctrl (c-label m)) → ImgL m)
            → ∀ i → fl-go (expand-from C t Q) L i ≡ just (j + (i + off t Q n))
  own-labelB t []      n b d k L j () pe sc img i
  own-labelB t (x ∷ Q) zero false d k L j refl pe sc img i =
    trans (fl-prefix (alloc-code C t d k) (expand-from C (suc t) Q) L i (j + i) (sc i))
          (cong (λ z → just (j + z)) (sym (+-identityʳ i)))
  own-labelB t (x ∷ Q) zero true d k L j refl pe sc img i =
    trans (fl-prefix (alloc-codeB C true t d k) (expand-from C (suc t) Q) L i (j + i) (sc i))
          (cong (λ z → just (j + z)) (sym (+-identityʳ i)))
  own-labelB t (x ∷ Q) (suc n) b d k L j f pe sc img i =
    trans (fl-go-++-miss (expand-at C t x) (expand-from C (suc t) Q) L i (nol-go (expand-at C t x) i (here-nol (exp-view t x))))
      (trans (own-labelB (suc t) Q n b d k L j f (shift pe) (λ i′ → trans (cong (λ z → fl-go (alloc-codeB C b z d k) L i′) (+-suc n t)) (sc i′))
                (λ n′ m e → img (suc n′) m e) (length (expand-at C t x) + i))
             (cong (λ z → just (j + z)) (trans (cong (_+ off (suc t) Q n) (+-comm (length (expand-at C t x)) i))
                                               (+-assoc i (length (expand-at C t x)) (off (suc t) Q n)))))
    where
      shift : SiteL L (suc n + t) → SiteL L (n + suc t)
      shift (b , bb , e) = b , bb , trans e (cong (alloc-label′ b) (sym (+-suc n t)))
        where alloc-label′ : ℕ → ℕ → LabelId
              alloc-label′ b′ z = alloc-label z b′
      t≢ : ¬ t ≡ suc n + t
      t≢ e = Data.Nat.Properties.m≢1+n+m t e
        where import Data.Nat.Properties
      here-nol : ExpView t x → AllNoL L (expand-at C t x)
      here-nol (ev-alloc d′ k′) = alloc-nol′ t d′ k′ L (suc n + t) pe t≢
      here-nol (ev-free k′)  = free-nol k′ L
      here-nol (ev-chain k′ f l) = chain-nol k′ f l L
      here-nol (ev-allocT d′ k′) = alloc-nol′B true t d′ k′ L (suc n + t) pe t≢
      here-nol (ev-list o e) = subst (AllNoL L) (sym e) (list-nol o L)
      here-nol (ev-start b _)  = plain refl ∷ᴺ start-nol L
      here-nol (ev-same ex)  = subst (AllNoL L) (sym ex) (kept-nol x L (suc n + t) pe (λ m e → img 0 m (cong just e)) ∷ᴺ []ᴺ)

  own-label : ∀ t Q n d k (L : LabelId) j → fetch Q n ≡ just (instr-alloc-heap d k) → SiteL L (n + t)
            → (∀ i → fl-go (alloc-code C (n + t) d k) L i ≡ just (j + i))
            → (∀ n′ m → fetch Q n′ ≡ just (instr-ctrl (c-label m)) → ImgL m)
            → ∀ i → fl-go (expand-from C t Q) L i ≡ just (j + (i + off t Q n))
  own-label t Q n = own-labelB t Q n false

  -- a pc off the primitive program maps off the expanded one
  fetch-none : ∀ s P n → fetch P n ≡ nothing → fetch (expand-from C s P) (off s P n) ≡ nothing
  fetch-none s []      n       _ = refl
  fetch-none s (x ∷ P) zero    ()
  fetch-none s (x ∷ P) (suc n) e =
    trans (fetch-++-right (expand-at C s x) (expand-from C (suc s) P) (off (suc s) P n)) (fetch-none (suc s) P n e)
