-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopySpine — plan 0.157 S2 step 7, D513 (2): a list of a
-- `LoopL` layer as its SPINE in the heap — each node's block holding its tag,
-- its element's words and its link (the last word), the nil node its tag 0
-- and padding. The copy loop (`CopyLoop`) walks the spine; its proof
-- (`LowerSimL`) reads a value's words (`Words.VW`) as a spine and builds the
-- copy's words back from one. On the way down the loop keeps the nodes it
-- passed as a REVERSED CHAIN (`Rv`: each node's link turned to the one
-- before, the first node marked by tag 0); the list is the chain's nodes put
-- back on the rest (`rebuild`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Function using (case_of_)
open import Relation.Nullary using (¬_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Tag; SV-Ptr)
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef)

module Once.LinCore.CopySpine
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl; minr; mpair; mbase; mmu; wsz; Id; serial; copy; szμ)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Words fmt ans bw

-- a layer's words: the tag, then the branch's
wL : ∀ {F} → LoopL F → ℕ
wL {F} l = wsz (LF∙ F (μt F))

-- ★ a cons node's element (a list's word; a counter's nothing)
El : ∀ {F} → LoopL F → Set
El (l-list {b}) = ⟦ b ⟧b
El l-nat        = ⊤

-- the cons and nil layers
consV : ∀ {F} (l : LoopL F) → El l → MV (μt F) → MV (LF∙ F (μt F))
consV l-list x s = minr (mpair (mbase x) s)
consV l-nat  x s = minr s

nilV : ∀ {F} (l : LoopL F) → MV (LF∙ F (μt F))
nilV l-list = minl mone
nilV l-nat  = minl mone

-- ★ the list a reversed chain's nodes (nearest first) make, put back on the rest
rebuild : ∀ {F} (l : LoopL F) → List (Id × El l) → MV (μt F) → MV (μt F)
rebuild l []              s = s
rebuild l ((i , x) ∷ pre) s = rebuild l pre (mmu i (consV l x s))

module Spine {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf

  -- an element's words
  ew : ∀ {F} (l : LoopL F) → El l → List W
  ew l-list x = wordOf x ∷ []
  ew l-nat  x = []

  -- a value's pointer
  ptrOf : ∀ {F} → MV (μt F) → W
  ptrOf (mmu i _) = cellPtr i

  -- (a cons node's words: the tag, the element's, the link — no padding)
  cons-len : ∀ {F} (l : LoopL F) x → suc (length (ew l x) + 1) ≡ wL l
  cons-len l-list x = refl
  cons-len l-nat  x = refl

  -- (… so its words before the link: all but one)
  pre-len′ : ∀ {F} (l : LoopL F) x → length (SV-Tag 1 ∷ ew l x) ≡ wL l ∸ 1
  pre-len′ l-list x = refl
  pre-len′ l-nat  x = refl

  -- the link's offset: the last
  last< : ∀ {F} (l : LoopL F) → wL l ∸ 1 Data.Nat.< wL l
  last< l-list = Data.Nat.Properties.≤-refl
  last< l-nat  = Data.Nat.Properties.≤-refl

  nil-len : ∀ {F} (l : LoopL F) (pad : List W) → length pad ≡ wL l ∸ 1 → length (SV-Tag 0 ∷ pad) ≡ wL l
  nil-len l-list pad e = cong suc e
  nil-len l-nat  pad e = cong suc e

  node-len : ∀ {F} (l : LoopL F) x y → length (SV-Tag 1 ∷ ew l x ++ y ∷ []) ≡ wL l
  node-len l-list x y = refl
  node-len l-nat  x y = refl

  -- ★ THE SPINE: the list's nodes, each block's words
  data Sp (rd : HeapLocation → Maybe W) {F} (l : LoopL F) : MV (μt F) → Set where
    sp-nil  : ∀ {i pad} → length pad ≡ wL l ∸ 1 → At rd i 0 (SV-Tag 0 ∷ pad) → Sp rd l (mmu i (nilV l))
    sp-cons : ∀ {i x s} → At rd i 0 (SV-Tag 1 ∷ ew l x ++ ptrOf s ∷ []) → Sp rd l s → Sp rd l (mmu i (consV l x s))

  -- ★ THE REVERSED CHAIN, its top `i` (nearest node first): every link turned
  -- to the node before; the first node (the chain's last) marked by tag 0,
  -- its link as it was
  Rv : (HeapLocation → Maybe W) → ∀ {F} (l : LoopL F) → List (Id × El l) → Set
  Rv rd l []                          = ⊥
  Rv rd l ((i , x) ∷ [])              = Σ W λ lk → At rd i 0 (SV-Tag 0 ∷ ew l x ++ lk ∷ [])
  Rv rd l ((i , x) ∷ (j , y) ∷ pre)   = At rd i 0 (SV-Tag 1 ∷ ew l x ++ cellPtr j ∷ []) × Rv rd l ((j , y) ∷ pre)

  -- ★ a list's words, read as its spine
  vw→sp : ∀ {rd F} (l : LoopL F) {x : MV (μt F)} {ws} → VW rd x ws → Sp rd l x
  vw→sp l-list (vmu (vinl vone e) ca) = sp-nil e ca
  vw→sp l-list (vmu (vinr {pad = []} (vpair vbase (vmu pw cw)) refl) ca) = sp-cons ca (vw→sp l-list (vmu pw cw))
  vw→sp l-list (vmu (vinr {pad = _ ∷ _} (vpair vbase (vmu pw cw)) ()) ca)
  vw→sp l-nat (vmu (vinl vone e) ca) = sp-nil e ca
  vw→sp l-nat (vmu (vinr {pad = []} (vmu pw cw) refl) ca) = sp-cons ca (vw→sp l-nat (vmu pw cw))
  vw→sp l-nat (vmu (vinr {pad = _ ∷ _} (vmu pw cw) ()) ca)

  -- ★ a spine, read back as the node's layer's words
  sp→vw : ∀ {rd F} {l : LoopL F} {i v} → Sp rd l (mmu i v) → Σ (List W) λ wv → VW rd v wv × At rd i 0 wv
  sp→vw {l = l-list} (sp-nil e ca) = _ , vinl vone e , ca
  sp→vw {l = l-nat}  (sp-nil e ca) = _ , vinl vone e , ca
  sp→vw {l = l-list} (sp-cons {s = mmu j w} ca sp) = case sp→vw sp of λ where
    (_ , pw , cw) → _ , vinr {pad = []} (vpair vbase (vmu pw cw)) refl , ca
  sp→vw {l = l-nat} (sp-cons {s = mmu j w} ca sp) = case sp→vw sp of λ where
    (_ , pw , cw) → _ , vinr {pad = []} (vmu pw cw) refl , ca

  sp→vwμ : ∀ {rd F} {l : LoopL F} {i v} → Sp rd l (mmu i v) → VW rd (mmu i v) (cellPtr i ∷ [])
  sp→vwμ sp = case sp→vw sp of λ where (_ , pw , cw) → vmu pw cw

  ----------------------------------------------------------------------
  -- THE NODES: their serials, all different (a list's cells are its own).
  ----------------------------------------------------------------------

  -- every node's serial, from the head (the nil's last)
  sers : ∀ {F} (l : LoopL F) → MV (μt F) → List ℕ
  sers l-list (mmu i (minl _))           = serial i ∷ []
  sers l-list (mmu i (minr (mpair _ s))) = serial i ∷ sers l-list s
  sers l-nat  (mmu i (minl _))           = serial i ∷ []
  sers l-nat  (mmu i (minr s))           = serial i ∷ sers l-nat s

  sers-cons : ∀ {F} (l : LoopL F) i x s → sers l (mmu i (consV l x s)) ≡ serial i ∷ sers l s
  sers-cons l-list i x s = refl
  sers-cons l-nat  i x s = refl

  sers-nil : ∀ {F} (l : LoopL F) i → sers l (mmu i (nilV l)) ≡ serial i ∷ []
  sers-nil l-list i = refl
  sers-nil l-nat  i = refl

  -- a reversed chain's serials, the first node first
  rsers : ∀ {F} (l : LoopL F) → List (Id × El l) → List ℕ
  rsers l []              = []
  rsers l ((i , x) ∷ pre) = rsers l pre ++ serial i ∷ []

  sers-rebuild : ∀ {F} (l : LoopL F) pre s → sers l (rebuild l pre s) ≡ rsers l pre ++ sers l s
  sers-rebuild l []              s = refl
  sers-rebuild l ((i , x) ∷ pre) s =
    trans (sers-rebuild l pre (mmu i (consV l x s)))
      (trans (cong (rsers l pre ++_) (sers-cons l i x s)) (sym (++-assoc (rsers l pre) (serial i ∷ []) (sers l s))))

  -- all different
  Dist : List ℕ → Set
  Dist []       = ⊤
  Dist (s ∷ ss) = ¬ (s ∈ ss) × Dist ss

  dist-++ : ∀ xs ys → Dist (xs ++ ys) → Dist xs × Dist ys × (∀ s → s ∈ xs → ¬ (s ∈ ys))
  dist-++ []       ys d       = tt , d , (λ s ())
  dist-++ (x ∷ xs) ys (n , d) = case dist-++ xs ys d of λ where
    (dx , dy , ap) → ((λ m → n (∈-++⁺ˡ m)) , dx)
                   , dy , λ { s (here refl) m → n (∈-++⁺ʳ xs m) ; s (there m) m′ → ap s m m′ }

  ----------------------------------------------------------------------
  -- FRAMES: a spine, a chain, where their blocks' words are as they were.
  ----------------------------------------------------------------------

  Kept : (HeapLocation → Maybe W) → (HeapLocation → Maybe W) → ℕ → Set
  Kept rd rd′ s = ∀ k → rd′ (heap-loc (mkHeapRef s) k) ≡ rd (heap-loc (mkHeapRef s) k)

  sp-frame : ∀ {rd rd′ F} {l : LoopL F} {v} → (∀ s → s ∈ sers l v → Kept rd rd′ s) → Sp rd l v → Sp rd′ l v
  sp-frame {rd} {rd′} {l = l-list} e (sp-nil {i = i} len a) = sp-nil len (At-frame {rd} {rd′} {i} (e (serial i) (here refl)) a)
  sp-frame {rd} {rd′} {l = l-nat}  e (sp-nil {i = i} len a) = sp-nil len (At-frame {rd} {rd′} {i} (e (serial i) (here refl)) a)
  sp-frame {rd} {rd′} {l = l-list} e (sp-cons {i = i} a sp) =
    sp-cons (At-frame {rd} {rd′} {i} (e (serial i) (here refl)) a) (sp-frame {rd} {rd′} (λ s m → e s (there m)) sp)
  sp-frame {rd} {rd′} {l = l-nat}  e (sp-cons {i = i} a sp) =
    sp-cons (At-frame {rd} {rd′} {i} (e (serial i) (here refl)) a) (sp-frame {rd} {rd′} (λ s m → e s (there m)) sp)

  rv-frame : ∀ {rd rd′ F} {l : LoopL F} pre → (∀ s → s ∈ rsers l pre → Kept rd rd′ s) → Rv rd l pre → Rv rd′ l pre
  rv-frame []                        e ()
  rv-frame {rd} {rd′} ((i , x) ∷ [])            e (lk , a) = lk , At-frame {rd} {rd′} {i} (e (serial i) (here refl)) a
  rv-frame {rd} {rd′} {l = l} ((i , x) ∷ (j , y) ∷ pre) e (a , rv) =
    At-frame {rd} {rd′} {i} (e (serial i) (∈-++⁺ʳ (rsers l ((j , y) ∷ pre)) (here refl))) a , rv-frame ((j , y) ∷ pre) (λ s m → e s (∈-++⁺ˡ m)) rv

  ----------------------------------------------------------------------
  -- THE WRITTEN BLOCKS: the cons nodes' (the nil is only read); two spines
  -- of one value agree on them (a cons node's words are its value's).
  ----------------------------------------------------------------------

  consSers : ∀ {F} (l : LoopL F) → MV (μt F) → List ℕ
  consSers l-list (mmu i (minl _))           = []
  consSers l-list (mmu i (minr (mpair _ s))) = serial i ∷ consSers l-list s
  consSers l-nat  (mmu i (minl _))           = []
  consSers l-nat  (mmu i (minr s))           = serial i ∷ consSers l-nat s

  consSers-cons : ∀ {F} (l : LoopL F) i x s → consSers l (mmu i (consV l x s)) ≡ serial i ∷ consSers l s
  consSers-cons l-list i x s = refl
  consSers-cons l-nat  i x s = refl

  -- (a written block is a node's)
  consSers⊆ : ∀ {F} (l : LoopL F) v {s} → s ∈ consSers l v → s ∈ sers l v
  consSers⊆ l-list (mmu i (minr (mpair _ v))) (here e)  = here e
  consSers⊆ l-list (mmu i (minr (mpair _ v))) (there m) = there (consSers⊆ l-list v m)
  consSers⊆ l-nat  (mmu i (minr v))           (here e)  = here e
  consSers⊆ l-nat  (mmu i (minr v))           (there m) = there (consSers⊆ l-nat v m)

  at-agree : ∀ {rd₁ rd₂ i o} (ws : List W) → At rd₁ i o ws → At rd₂ i o ws
           → ∀ k → k Data.Nat.< length ws → rd₁ (cellLoc i (k + o)) ≡ rd₂ (cellLoc i (k + o))
  at-agree (w ∷ ws) (e₁ , _) (e₂ , _) zero _ = trans e₁ (sym e₂)
  at-agree {rd₁} {rd₂} {i} {o} (w ∷ ws) (_ , a₁) (_ , a₂) (suc k) (Data.Nat.s≤s k<) =
    trans (cong (λ z → rd₁ (cellLoc i z)) (sym (Data.Nat.Properties.+-suc k o)))
      (trans (at-agree ws a₁ a₂ k k<) (cong (λ z → rd₂ (cellLoc i z)) (Data.Nat.Properties.+-suc k o)))

  sp-agree : ∀ {rd₁ rd₂ F} {l : LoopL F} {v} → Sp rd₁ l v → Sp rd₂ l v
           → ∀ s → s ∈ consSers l v → ∀ k → k Data.Nat.< wL l
           → rd₁ (heap-loc (mkHeapRef s) k) ≡ rd₂ (heap-loc (mkHeapRef s) k)
  sp-agree {rd₁} {rd₂} {l = l-list} (sp-cons {i = i} {x = x} {s = v} a₁ sp₁) (sp-cons a₂ sp₂) s (here refl) k k< =
    trans (cong (λ z → rd₁ (heap-loc (mkHeapRef (serial i)) z)) (sym (Data.Nat.Properties.+-identityʳ k)))
      (trans (at-agree {rd₁} {rd₂} {i} {0} (SV-Tag 1 ∷ ew l-list x ++ ptrOf v ∷ []) a₁ a₂ k k<)
             (cong (λ z → rd₂ (heap-loc (mkHeapRef (serial i)) z)) (Data.Nat.Properties.+-identityʳ k)))
  sp-agree {l = l-list} (sp-cons a₁ sp₁) (sp-cons a₂ sp₂) s (there m) k k< = sp-agree sp₁ sp₂ s m k k<
  sp-agree {rd₁} {rd₂} {l = l-nat} (sp-cons {i = i} {x = x} {s = v} a₁ sp₁) (sp-cons a₂ sp₂) s (here refl) k k< =
    trans (cong (λ z → rd₁ (heap-loc (mkHeapRef (serial i)) z)) (sym (Data.Nat.Properties.+-identityʳ k)))
      (trans (at-agree {rd₁} {rd₂} {i} {0} (SV-Tag 1 ∷ ew l-nat x ++ ptrOf v ∷ []) a₁ a₂ k k<)
             (cong (λ z → rd₂ (heap-loc (mkHeapRef (serial i)) z)) (Data.Nat.Properties.+-identityʳ k)))
  sp-agree {l = l-nat} (sp-cons a₁ sp₁) (sp-cons a₂ sp₂) s (there m) k k< = sp-agree sp₁ sp₂ s m k k<

  ----------------------------------------------------------------------
  -- THE COPY (`Core.Values.copy`, post-order) of a list: a cons node's copy is
  -- a fresh cell over its tail's copy; the copy's cells are its counter's.
  ----------------------------------------------------------------------

  copy-cons : ∀ {F} (l : LoopL F) i x s n
            → (proj₁ (copy (mmu i (consV l x s)) n) ≡ mmu (szμ F , proj₁ (proj₂ (copy s n))) (consV l x (proj₁ (copy s n))))
              × (proj₁ (proj₂ (copy (mmu i (consV l x s)) n)) ≡ suc (proj₁ (proj₂ (copy s n))))
  copy-cons l-list i x s n = refl , refl
  copy-cons l-nat  i x s n = refl , refl

  copy-nil : ∀ {F} (l : LoopL F) i n
           → (proj₁ (copy (mmu i (nilV l)) n) ≡ mmu (szμ F , n) (nilV l)) × (proj₁ (proj₂ (copy (mmu i (nilV l)) n)) ≡ suc n)
  copy-nil l-list i n = refl , refl
  copy-nil l-nat  i n = refl , refl

  -- (the counter only grows)
  copy-le : ∀ {rd F} {l : LoopL F} {v} → Sp rd l v → ∀ n → n Data.Nat.≤ proj₁ (proj₂ (copy v n))
  copy-le {l = l-list} (sp-nil len a) n = Data.Nat.Properties.n≤1+n n
  copy-le {l = l-nat}  (sp-nil len a) n = Data.Nat.Properties.n≤1+n n
  copy-le {l = l-list} (sp-cons a sp) n = Data.Nat.Properties.≤-trans (copy-le sp n) (Data.Nat.Properties.n≤1+n _)
  copy-le {l = l-nat}  (sp-cons a sp) n = Data.Nat.Properties.≤-trans (copy-le sp n) (Data.Nat.Properties.n≤1+n _)

  copy-sers : ∀ {rd F} {l : LoopL F} {v} → Sp rd l v → ∀ n s → s ∈ sers l (proj₁ (copy v n))
            → (n Data.Nat.≤ s) × (s Data.Nat.< proj₁ (proj₂ (copy v n)))
  copy-sers {l = l-list} (sp-nil len a) n s (here refl) = Data.Nat.Properties.≤-refl , Data.Nat.Properties.n<1+n n
  copy-sers {l = l-nat}  (sp-nil len a) n s (here refl) = Data.Nat.Properties.≤-refl , Data.Nat.Properties.n<1+n n
  copy-sers {l = l-list} (sp-cons {s = v} a sp) n s (here refl) =
    copy-le sp n , Data.Nat.Properties.n<1+n _
  copy-sers {l = l-list} (sp-cons {s = v} a sp) n s (there m) =
    case copy-sers sp n s m of λ where (le , lt) → le , Data.Nat.Properties.<-trans lt (Data.Nat.Properties.n<1+n _)
  copy-sers {l = l-nat} (sp-cons {s = v} a sp) n s (here refl) =
    copy-le sp n , Data.Nat.Properties.n<1+n _
  copy-sers {l = l-nat} (sp-cons {s = v} a sp) n s (there m) =
    case copy-sers sp n s m of λ where (le , lt) → le , Data.Nat.Properties.<-trans lt (Data.Nat.Properties.n<1+n _)
  consSers-nil : ∀ {F} (l : LoopL F) i → consSers l (mmu i (nilV l)) ≡ []
  consSers-nil l-list i = refl
  consSers-nil l-nat  i = refl

  consSers-rebuild : ∀ {F} (l : LoopL F) pre s → consSers l (rebuild l pre s) ≡ rsers l pre ++ consSers l s
  consSers-rebuild l []              s = refl
  consSers-rebuild l ((i , x) ∷ pre) s =
    trans (consSers-rebuild l pre (mmu i (consV l x s)))
      (trans (cong (rsers l pre ++_) (consSers-cons l i x s)) (sym (++-assoc (rsers l pre) (serial i ∷ []) (consSers l s))))

  ----------------------------------------------------------------------
  -- ★ A SPINE'S NODES ARE ALL DIFFERENT (from the heap alone): two nodes of
  -- one serial share a block, so their words, so their spines (same length);
  -- a node in its own tail would make the list longer than itself.
  ----------------------------------------------------------------------

  -- a value's head node
  hid : ∀ {F} → MV (μt F) → Id
  hid (mmu i _) = i

  private
    just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
    just-inj refl = refl

    tag01 : SV-Tag {FS} 0 ≡ SV-Tag 1 → ⊥
    tag01 ()

    ptr-inj : ∀ {s s′} → SV-Ptr {FS} (AtDynamic (heap-loc (mkHeapRef s) 0)) ≡ SV-Ptr (AtDynamic (heap-loc (mkHeapRef s′) 0)) → s ≡ s′
    ptr-inj refl = refl

    -- the word at an offset of a block, by its serial
    at-word : ∀ {rd i o} (ws : List W) → At rd i o ws → ∀ k → k Data.Nat.< length ws
            → Σ W λ w → rd (cellLoc i (k + o)) ≡ just w
    at-word (w ∷ ws) (e , _) zero _ = w , e
    at-word {rd} {i} {o} (w ∷ ws) (_ , a) (suc k) (Data.Nat.s≤s k<) = case at-word ws a k k< of λ where
      (w′ , e′) → w′ , trans (cong (λ z → rd (cellLoc i z)) (sym (Data.Nat.Properties.+-suc k o))) e′

    -- two blocks of one serial hold the same words
    same-at : ∀ {rd i j o} → serial i ≡ serial j → (ws ws′ : List W) → At rd i o ws → At rd j o ws′
            → length ws ≡ length ws′ → ws ≡ ws′
    same-at e []       []         _ _ _ = refl
    same-at {rd} {i} {j} {o} e (w ∷ ws) (w′ ∷ ws′) (a , as) (b , bs) len =
      cong₂ _∷_ (just-inj (trans (sym a) (trans (cong (λ s → rd (heap-loc (mkHeapRef s) o)) e) b)))
                (same-at e ws ws′ as bs (Data.Nat.Properties.suc-injective len))

    last-of : ∀ {xs ys : List W} {x y : W} → xs ++ x ∷ [] ≡ ys ++ y ∷ [] → length xs ≡ length ys → x ≡ y
    last-of {[]}     {[]}     refl _ = refl
    last-of {_ ∷ xs} {_ ∷ ys} e    len = last-of {xs} {ys} (proj₂ (∷-inj e)) (Data.Nat.Properties.suc-injective len)
      where ∷-inj : ∀ {a b : W} {as bs} → a ∷ as ≡ b ∷ bs → (a ≡ b) × (as ≡ bs)
            ∷-inj refl = refl , refl

  -- ★ two spines whose heads share a serial have as many nodes
  same-len : ∀ {rd F} {l : LoopL F} {A B} → Sp rd l A → Sp rd l B → serial (hid A) ≡ serial (hid B)
           → length (sers l A) ≡ length (sers l B)
  same-len {l = l-list} (sp-nil _ _) (sp-nil _ _) e = refl
  same-len {l = l-nat}  (sp-nil _ _) (sp-nil _ _) e = refl
  same-len {rd} {l = l-list} (sp-nil _ a) (sp-cons b _) e = ⊥-elim (tag01 (just-inj (trans (sym (proj₁ a)) (trans (cong (λ s → rd (heap-loc (mkHeapRef s) 0)) e) (proj₁ b)))))
  same-len {rd} {l = l-nat}  (sp-nil _ a) (sp-cons b _) e = ⊥-elim (tag01 (just-inj (trans (sym (proj₁ a)) (trans (cong (λ s → rd (heap-loc (mkHeapRef s) 0)) e) (proj₁ b)))))
  same-len {rd} {l = l-list} (sp-cons a _) (sp-nil _ b) e = ⊥-elim (tag01 (just-inj (trans (sym (proj₁ b)) (trans (cong (λ s → rd (heap-loc (mkHeapRef s) 0)) (sym e)) (proj₁ a)))))
  same-len {rd} {l = l-nat}  (sp-cons a _) (sp-nil _ b) e = ⊥-elim (tag01 (just-inj (trans (sym (proj₁ b)) (trans (cong (λ s → rd (heap-loc (mkHeapRef s) 0)) (sym e)) (proj₁ a)))))
  same-len {rd} {l = l-list} (sp-cons {i = iA} {x = x} {s = mmu jA wA} a spA) (sp-cons {i = iB} {x = y} {s = mmu jB wB} b spB) e =
    cong suc (same-len {rd} {A = mmu jA wA} {B = mmu jB wB} spA spB (ptr-inj (last-of {SV-Tag 1 ∷ ew l-list x} {SV-Tag 1 ∷ ew l-list y}
               (same-at {rd} {iA} {iB} {0} e (SV-Tag 1 ∷ ew l-list x ++ cellPtr jA ∷ []) (SV-Tag 1 ∷ ew l-list y ++ cellPtr jB ∷ []) a b refl) refl)))
  same-len {rd} {l = l-nat} (sp-cons {i = iA} {x = x} {s = mmu jA wA} a spA) (sp-cons {i = iB} {x = y} {s = mmu jB wB} b spB) e =
    cong suc (same-len {rd} {A = mmu jA wA} {B = mmu jB wB} spA spB (ptr-inj (last-of {SV-Tag 1 ∷ ew l-nat x} {SV-Tag 1 ∷ ew l-nat y}
               (same-at {rd} {iA} {iB} {0} e (SV-Tag 1 ∷ ew l-nat x ++ cellPtr jA ∷ []) (SV-Tag 1 ∷ ew l-nat y ++ cellPtr jB ∷ []) a b refl) refl)))

  -- a node of a spine: a suffix spine headed by it, no longer
  suffix : ∀ {rd F} {l : LoopL F} {V} → Sp rd l V → ∀ {s} → s ∈ sers l V
         → Σ (MV (μt F)) λ B → Sp rd l B × (serial (hid B) ≡ s) × (length (sers l B) Data.Nat.≤ length (sers l V))
  suffix {l = l-list} sp@(sp-nil _ _) (here refl) = _ , sp , refl , Data.Nat.Properties.≤-refl
  suffix {l = l-nat}  sp@(sp-nil _ _) (here refl) = _ , sp , refl , Data.Nat.Properties.≤-refl
  suffix {l = l-list} sp@(sp-cons _ _) (here refl) = _ , sp , refl , Data.Nat.Properties.≤-refl
  suffix {l = l-nat}  sp@(sp-cons _ _) (here refl) = _ , sp , refl , Data.Nat.Properties.≤-refl
  suffix {l = l-list} (sp-cons _ sp) (there m) = case suffix sp m of λ where
    (B , spB , e , le) → B , spB , e , Data.Nat.Properties.≤-trans le (Data.Nat.Properties.n≤1+n _)
  suffix {l = l-nat}  (sp-cons _ sp) (there m) = case suffix sp m of λ where
    (B , spB , e , le) → B , spB , e , Data.Nat.Properties.≤-trans le (Data.Nat.Properties.n≤1+n _)

  -- the head is in no tail: else its suffix spine, as long as the list, fits in the tail
  no-loop : ∀ {rd F} {l : LoopL F} {i x s} → Sp rd l (mmu i (consV l x s)) → Sp rd l s → ¬ (serial i ∈ sers l s)
  no-loop {l = l} {i} {x} {s} spV spS m = case suffix spS m of λ where
    (B , spB , e , le) → Data.Nat.Properties.1+n≰n
      (subst (Data.Nat._≤ length (sers l s)) (trans (sym (same-len spV spB (sym e))) (cong length (sers-cons l i x s))) le)

  -- ★ the nodes all different
  sp-dist : ∀ {rd F} {l : LoopL F} {V} → Sp rd l V → Dist (sers l V)
  sp-dist {l = l-list} (sp-nil _ _) = (λ ()) , tt
  sp-dist {l = l-nat}  (sp-nil _ _) = (λ ()) , tt
  sp-dist {l = l-list} sp@(sp-cons a spS) = no-loop sp spS , sp-dist spS
  sp-dist {l = l-nat}  sp@(sp-cons a spS) = no-loop sp spS , sp-dist spS
