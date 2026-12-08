-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VNames — plan 0.159 R2b (D613): ★ NAMES HOLDING WORDS,
-- SPLIT AND JOINED.
--
-- VLower renames instead of moving (plumbing is renaming): a pair's names
-- are its parts' names appended, a part's names a prefix or suffix of the
-- whole's. Here: `gets` over appended, taken and dropped names; a pair's
-- words split by its parts' sizes (`vv-len`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat.Properties
open import Relation.Nullary using (¬_; does; yes; no)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
import Data.List.Relation.Unary.All.Properties
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Properties using (take++drop≡id)
import Data.List.Properties
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Memory.HeapAddress using (HeapLocation)
import Data.Nat
import Data.Bool

module Once.LinCore.VNames
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (LTy; _⊗t_)
open import Once.LinCore.Values fmt bw using (MV; mpair; mct; wsz)
open import Once.LinCore.Keys fmt bw using (Univ)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW; ordW; lastW; initW)
open import Once.LinCore.VCode fmt using (module Step)
open import Once.LinCore.Code fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; see; tailˢ; seeAt; Cfg; _∥_)
open import Once.LinCore.VLower fmt bw using (Nm; Nms; _∥ₙ_; freshV; cellOrd; lastN; initN)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.All
open import Data.Unit using (⊤; tt)

module N {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; W; set; sets)

  ----------------------------------------------------------------------
  -- 1. gets: a monoid homomorphism where it is defined
  ----------------------------------------------------------------------

  -- one name's word and the rest's
  gets-∷ : ∀ e n ns {ws} → gets e (n ∷ ns) ≡ just ws
         → Σ W λ w → Σ (List W) λ ws′ → ws ≡ w ∷ ws′ × e n ≡ just w × gets e ns ≡ just ws′
  gets-∷ e n ns eq = go (e n) refl eq
    where
      go : ∀ (x : Maybe W) → e n ≡ x → ∀ {ws} → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e ns)) nothing x ≡ just ws
         → Σ W λ w → Σ (List W) λ ws′ → ws ≡ w ∷ ws′ × e n ≡ just w × gets e ns ≡ just ws′
      go (just w) en q = go₂ (gets e ns) refl q
        where
          go₂ : ∀ (y : Maybe (List W)) → gets e ns ≡ y → ∀ {ws} → maybe′ (λ ws → just (w ∷ ws)) nothing y ≡ just ws
              → Σ W λ w′ → Σ (List W) λ ws′ → ws ≡ w′ ∷ ws′ × e n ≡ just w′ × gets e ns ≡ just ws′
          go₂ (just ws′) g refl = w , ws′ , refl , en , g

  gets-∷⁺ : ∀ e n ns {w ws} → e n ≡ just w → gets e ns ≡ just ws → gets e (n ∷ ns) ≡ just (w ∷ ws)
  gets-∷⁺ e n ns {w} en g =
    trans (cong (maybe′ (λ v → maybe′ (λ ws → just (v ∷ ws)) nothing (gets e ns)) nothing) en)
          (cong (maybe′ (λ ws → just (w ∷ ws)) nothing) g)

  gets-++⁺ : ∀ e xs ys {a b} → gets e xs ≡ just a → gets e ys ≡ just b → gets e (xs ++ ys) ≡ just (a ++ b)
  gets-++⁺ e []       ys refl gb = gb
  gets-++⁺ e (x ∷ xs) ys {a} ga gb =
    let (w , ws′ , ea , ex , gx) = gets-∷ e x xs ga
    in trans (gets-∷⁺ e x (xs ++ ys) ex (gets-++⁺ e xs ys gx gb)) (cong (λ z → just (z ++ _)) (sym ea))

  gets-++⁻ : ∀ e xs ys {w} → gets e (xs ++ ys) ≡ just w
           → Σ (List W) λ a → Σ (List W) λ b → w ≡ a ++ b × gets e xs ≡ just a × gets e ys ≡ just b
  gets-++⁻ e []       ys g = [] , _ , refl , refl , g
  gets-++⁻ e (x ∷ xs) ys g =
    let (v , ws′ , ew , ex , gr) = gets-∷ e x (xs ++ ys) g
        (a , b , eab , ga , gb) = gets-++⁻ e xs ys gr
    in v ∷ a , b , trans ew (cong (v ∷_) eab) , gets-∷⁺ e x xs ex ga , gb

  -- the words of names are as many as the names
  gets-len : ∀ e ns {ws} → gets e ns ≡ just ws → length ws ≡ length ns
  gets-len e []       refl = refl
  gets-len e (n ∷ ns) g = let (w , ws′ , ew , _ , gr) = gets-∷ e n ns g in trans (cong length ew) (cong suc (gets-len e ns gr))

  gets-take : ∀ e k ns {ws} → gets e ns ≡ just ws → gets e (take k ns) ≡ just (take k ws)
  gets-take e zero    ns       g    = refl
  gets-take e (suc k) []       refl = refl
  gets-take e (suc k) (n ∷ ns) g    =
    let (w , ws′ , ew , en , gr) = gets-∷ e n ns g
    in trans (gets-∷⁺ e n (take k ns) en (gets-take e k ns gr)) (cong (λ z → just (take (suc k) z)) (sym ew))

  gets-drop : ∀ e k ns {ws} → gets e ns ≡ just ws → gets e (drop k ns) ≡ just (drop k ws)
  gets-drop e zero    ns       g    = g
  gets-drop e (suc k) []       refl = refl
  gets-drop e (suc k) (n ∷ ns) g    =
    let (w , ws′ , ew , en , gr) = gets-∷ e n ns g
    in trans (gets-drop e k ns gr) (cong (λ z → just (drop (suc k) z)) (sym ew))

  ----------------------------------------------------------------------
  -- 1b. ★ FRESH NAMES DISTURB NO OTHER: names below the counter keep their
  -- words while fresh ones (at or above it) are bound
  ----------------------------------------------------------------------

  Below : ℕ → Nm → Set
  Below c ns = All (λ n → n < c) ns

  -- names below `c` are below any later counter
  below-up : ∀ {c c′} ns → Below c ns → c ≤ c′ → Below c′ ns
  below-up ns b le = Data.List.Relation.Unary.All.map (λ p → Data.Nat.Properties.<-≤-trans p le) b

  -- the same words where each name agrees
  gets-cong : ∀ e e′ ns → All (λ n → e′ n ≡ e n) ns → gets e′ ns ≡ gets e ns
  gets-cong e e′ []       []       = refl
  gets-cong e e′ (n ∷ ns) (p ∷ ps) =
    cong₂ (λ x y → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing y) nothing x) p (gets-cong e e′ ns ps)

  set-miss : ∀ e d w m → ¬ m ≡ d → set e d w m ≡ e m
  set-miss e d w m ne = cong (λ b → Data.Bool.if b then just w else e m) (dec-false (m Data.Nat.≟ d) ne)

  set-hit : ∀ e d w → set e d w d ≡ just w
  set-hit e d w = cong (λ b → Data.Bool.if b then just w else e d) (dec-true (d Data.Nat.≟ d) refl)

  sets-miss : ∀ e ds ws m → All (λ d → ¬ m ≡ d) ds → sets e ds ws m ≡ e m
  sets-miss e []       ws       m _          = refl
  sets-miss e (d ∷ ds) []       m _          = refl
  sets-miss e (d ∷ ds) (w ∷ ws) m (ne ∷ nes) = trans (sets-miss (set e d w) ds ws m nes) (set-miss e d w m ne)

  -- (D698) the last name set holds the last word
  -- binding a concatenation: the first part, then the second
  sets-++ : ∀ e (xs ys : List ℕ) a b → length xs ≡ length a → sets e (xs ++ ys) (a ++ b) ≡ sets (sets e xs a) ys b
  sets-++ e []       ys []      b _  = refl
  sets-++ e (x ∷ xs) ys (w ∷ a) b eq = sets-++ (set e x w) xs ys a b (Data.Nat.Properties.suc-injective eq)
  sets-++ e []       ys (w ∷ a) b ()
  sets-++ e (x ∷ xs) ys []      b ()

  sets-last : ∀ e ds ws d w → length ds ≡ length ws → sets e (ds ++ d ∷ []) (ws ++ w ∷ []) d ≡ just w
  sets-last e []       []       d w _  = set-hit e d w
  sets-last e (x ∷ ds) (y ∷ ws) d w eq = sets-last (set e x y) ds ws d w (Data.Nat.Properties.suc-injective eq)

  private
    lt-ne : ∀ {m c d} → m < c → c ≤ d → ¬ m ≡ d
    lt-ne mc cd = Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans mc cd)

  -- ★ names below `c` read the same after binding names at or above it
  gets-sets-below : ∀ e c ds ws ns → Below c ns → All (c ≤_) ds → gets (sets e ds ws) ns ≡ gets e ns
  gets-sets-below e c ds ws ns bl ge =
    gets-cong e (sets e ds ws) ns
      (Data.List.Relation.Unary.All.map (λ {m} mc → sets-miss e ds ws m (Data.List.Relation.Unary.All.map (lt-ne mc) ge)) bl)

  -- fresh names: from the counter up, the counter past them
  freshV-ge : ∀ n c → All (c ≤_) (proj₁ (freshV n c))
  freshV-ge zero    c = []
  freshV-ge (suc n) c =
    Data.Nat.Properties.≤-refl ∷ Data.List.Relation.Unary.All.map (λ p → Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n c) p) (freshV-ge n (suc c))

  freshV-end : ∀ n c → proj₂ (freshV n c) ≡ n + c
  freshV-end zero    c = refl
  freshV-end (suc n) c = trans (freshV-end n (suc c)) (Data.Nat.Properties.+-suc n c)

  freshV-below : ∀ n c → Below (proj₂ (freshV n c)) (proj₁ (freshV n c))
  freshV-below zero    c = []
  freshV-below (suc n) c =
    subst (c <_) (sym (freshV-end n (suc c))) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n<1+n c) (Data.Nat.Properties.m≤n+m (suc c) n))
    ∷ freshV-below n (suc c)

  freshV-len : ∀ n c → length (proj₁ (freshV n c)) ≡ n
  freshV-len zero    c = refl
  freshV-len (suc n) c = cong suc (freshV-len n (suc c))

  -- ★ fresh names bound to words read them back
  gets-sets-fresh : ∀ e n c ws → length ws ≡ n → gets (sets e (proj₁ (freshV n c)) ws) (proj₁ (freshV n c)) ≡ just ws
  gets-sets-fresh e zero    c []       refl = refl
  gets-sets-fresh e (suc n) c (w ∷ ws) eq =
    gets-∷⁺ _ c (proj₁ (freshV n (suc c)))
      (trans (sets-miss (set e c w) (proj₁ (freshV n (suc c))) ws c
               (Data.List.Relation.Unary.All.map (λ p → Data.Nat.Properties.<⇒≢ p) (freshV-ge n (suc c))))
             (set-hit e c w))
      (gets-sets-fresh (set e c w) n (suc c) ws (Data.Nat.Properties.suc-injective eq))

  ----------------------------------------------------------------------
  -- (D725) a null-nil cell's words loaded in its order (`cellOrd`: the last first) bind the names
  -- as in order, the names distinct (fresh)
  ----------------------------------------------------------------------

  -- the name's word from an environment agreeing there
  set-pt : ∀ e e′ x w m → e′ m ≡ e m → set e′ x w m ≡ set e x w m
  set-pt e e′ x w m p = cong (λ v → Data.Bool.if does (m Data.Nat.≟ x) then just w else v) p

  sets-pt : ∀ e e′ xs ws m → e′ m ≡ e m → sets e′ xs ws m ≡ sets e xs ws m
  sets-pt e e′ []       ws       m p = p
  sets-pt e e′ (x ∷ xs) []       m p = p
  sets-pt e e′ (x ∷ xs) (w ∷ ws) m p = sets-pt (set e x w) (set e′ x w) xs ws m (set-pt e e′ x w m p)

  -- binding a last name: the rest's binding, then it
  sets-snoc : ∀ e xs ws x w → length xs ≡ length ws → sets e (xs ++ x ∷ []) (ws ++ w ∷ []) ≡ set (sets e xs ws) x w
  sets-snoc e []       []       x w _  = refl
  sets-snoc e (y ∷ xs) (v ∷ ws) x w eq = sets-snoc (set e y v) xs ws x w (Data.Nat.Properties.suc-injective eq)

  -- a name bound first or last, the others not it: the same word everywhere
  swap-pt : ∀ e L Lw I Iw m → All (λ y → ¬ L ≡ y) I → sets (set e L Lw) I Iw m ≡ set (sets e I Iw) L Lw m
  swap-pt e L Lw I Iw m ni = sw (m Data.Nat.≟ L)
    where
      sw : Relation.Nullary.Dec (m ≡ L) → sets (set e L Lw) I Iw m ≡ set (sets e I Iw) L Lw m
      sw (yes refl) = trans (sets-miss (set e L Lw) I Iw m ni) (trans (set-hit e m Lw) (sym (set-hit (sets e I Iw) m Lw)))
      sw (no ne)    = trans (sets-pt e (set e L Lw) I Iw m (set-miss e L Lw m ne)) (sym (set-miss (sets e I Iw) L Lw m ne))

  init-last : ∀ {X : Set} (d : X) ds → d ∷ ds ≡ initW d ds ++ lastW d ds ∷ []
  init-last d []       = refl
  init-last d (y ∷ ys) = cong (d ∷_) (init-last y ys)

  len-init : ∀ {X : Set} (d : X) ds → length (initW d ds) ≡ length ds
  len-init d []       = refl
  len-init d (y ∷ ys) = cong suc (len-init y ys)

  ord-pt : ∀ e d ds w ws → length ds ≡ length ws → All (λ y → ¬ lastW d ds ≡ y) (initW d ds)
         → ∀ m → sets e (ordW (d ∷ ds)) (ordW (w ∷ ws)) m ≡ sets e (d ∷ ds) (w ∷ ws) m
  ord-pt e d ds w ws eq ni m =
    trans (swap-pt e (lastW d ds) (lastW w ws) (initW d ds) (initW w ws) m ni)
          (sym (trans (cong₂ (λ a b → sets e a b m) (init-last d ds) (init-last w ws))
                      (cong (λ g → g m) (sets-snoc e (initW d ds) (initW w ws) (lastW d ds) (lastW w ws)
                                                   (trans (len-init d ds) (trans eq (sym (len-init w ws))))))))

  -- the cell order on names is the one on words
  cellOrd-ord : ∀ ns → cellOrd ns ≡ ordW ns
  cellOrd-ord []       = refl
  cellOrd-ord (n ∷ ns) = cong₂ _∷_ (lastN-w n ns) (initN-w n ns)
    where
      lastN-w : ∀ n ns → lastN (n ∷ ns) ≡ lastW n ns
      lastN-w n []       = refl
      lastN-w n (m ∷ ns) = lastN-w m ns
      initN-w : ∀ n ns → initN (n ∷ ns) ≡ initW n ns
      initN-w n []       = refl
      initN-w n (m ∷ ns) = cong (n ∷_) (initN-w m ns)

  -- fresh names: the last above the rest
  fresh-last-ge : ∀ n c → c ≤ lastW c (proj₁ (freshV n (suc c)))
  fresh-last-ge zero    c = Data.Nat.Properties.≤-refl
  fresh-last-ge (suc n) c = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n c) (fresh-last-ge n (suc c))

  fresh-init< : ∀ n c → All (_< lastW c (proj₁ (freshV n (suc c)))) (initW c (proj₁ (freshV n (suc c))))
  fresh-init< zero    c = []
  fresh-init< (suc n) c = fresh-last-ge n (suc c) ∷ fresh-init< n (suc c)

  -- ★ a fresh range bound in the cell order reads back in order
  gets-sets-ord : ∀ e n c ws → length ws ≡ n
                → gets (sets e (cellOrd (proj₁ (freshV n c))) (ordW ws)) (proj₁ (freshV n c)) ≡ just ws
  gets-sets-ord e zero    c []       _  = refl
  gets-sets-ord e zero    c (w ∷ ws) ()
  gets-sets-ord e (suc n) c []       ()
  gets-sets-ord e (suc n) c (w ∷ ws) eq =
    trans (cong (λ ns′ → gets (sets e ns′ (ordW (w ∷ ws))) ds) (cellOrd-ord ds))
          (trans (gets-cong (sets e ds (w ∷ ws)) (sets e (ordW ds) (ordW (w ∷ ws))) ds
                   (Data.List.Relation.Unary.All.tabulate (λ {m} _ →
                      ord-pt e c (proj₁ (freshV n (suc c))) w ws
                        (trans (freshV-len n (suc c)) (sym (Data.Nat.Properties.suc-injective eq)))
                        (Data.List.Relation.Unary.All.map (λ lt → λ e′ → Data.Nat.Properties.<⇒≢ lt (sym e′)) (fresh-init< n c)) m)))
                 (gets-sets-fresh e (suc n) c (w ∷ ws) eq))
    where ds = proj₁ (freshV (suc n) c)

------------------------------------------------------------------------
-- 2. ★ A VALUE AT NAMES; a pair's parts at its names' prefix and suffix
------------------------------------------------------------------------

module V {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open VRelW {FS} U wordOf using (VV; Rd; vpair; vct; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; W)
  open N {FS} ldConst

  -- (D672: a placement and a heap: `VWords.VRelW.Rd`)
  ValN : Rd → Env → ∀ {A} → List ℕ → MV A → Set
  ValN rd e ns v = Σ (List W) λ ws → gets e ns ≡ just ws × VV rd v ws

  -- a pair's words: its parts'
  vw-pair⁻ : ∀ {rd A B} {a : MV A} {b : MV B} {w} → VV rd (mpair a b) w
           → Σ (List W) λ wa → Σ (List W) λ wb → w ≡ wa ++ wb × VV rd a wa × VV rd b wb
  vw-pair⁻ (vpair p q) = _ , _ , refl , p , q

  private
    take-++ : ∀ {X : Set} (a b : List X) → take (length a) (a ++ b) ≡ a
    take-++ []       b = refl
    take-++ (x ∷ a)  b = cong (x ∷_) (take-++ a b)

    drop-++ : ∀ {X : Set} (a b : List X) → drop (length a) (a ++ b) ≡ b
    drop-++ []       b = refl
    drop-++ (x ∷ a)  b = drop-++ a b

  -- ★ a pair at names: its first part at their first `wsz A`, its second at the rest
  valN-fst : ∀ {rd e A B} {a : MV A} {b : MV B} ns → ValN rd e ns (mpair a b) → ValN rd e (take (wsz A) ns) a
  valN-fst {A = A} ns (w , g , p) =
    let (wa , wb , ew , pa , pb) = vw-pair⁻ p
        eq : take (wsz A) w ≡ wa
        eq = trans (cong (λ z → take z w) (sym (vv-len pa))) (trans (cong (take (length wa)) ew) (take-++ wa wb))
    in wa , trans (gets-take _ (wsz A) ns g) (cong just eq) , pa

  valN-snd : ∀ {rd e A B} {a : MV A} {b : MV B} ns → ValN rd e ns (mpair a b) → ValN rd e (drop (wsz A) ns) b
  valN-snd {A = A} ns (w , g , p) =
    let (wa , wb , ew , pa , pb) = vw-pair⁻ p
        eq : drop (wsz A) w ≡ wb
        eq = trans (cong (λ z → drop z w) (sym (vv-len pa))) (trans (cong (drop (length wa)) ew) (drop-++ wa wb))
    in wb , trans (gets-drop _ (wsz A) ns g) (cong just eq) , pb

  -- ★ a pair from its parts' names
  valN-pair : ∀ {rd e A B} {a : MV A} {b : MV B} xs ys → ValN rd e xs a → ValN rd e ys b → ValN rd e (xs ++ ys) (mpair a b)
  valN-pair {e = e} xs ys (wa , ga , pa) (wb , gb , pb) = wa ++ wb , gets-++⁺ e xs ys ga gb , vpair pa pb

  -- a tag is no word
  valN-ct⁻ : ∀ {rd e l X} {x : MV X} ns → ValN rd e ns (mct {l = l} x) → ValN rd e ns x
  valN-ct⁻ ns (w , g , vct p) = w , g , p

  valN-ct⁺ : ∀ {rd e l X} {x : MV X} ns → ValN rd e ns x → ValN rd e ns (mct {l = l} x)
  valN-ct⁺ ns (w , g , p) = w , g , vct p

  -- the environment: each entry what it sees (a lend's entry its pair)
  EnvN : Rd → Env → ∀ {Es} → All (λ _ → Nm) Es → Slots Es → Set
  EnvN rd e []       []ᵉ          = ⊤
  EnvN rd e (n ∷ ns) (vw v es)    = ValN rd e n v × EnvN rd e ns es
  EnvN rd e (n ∷ ns) (ln v x es)  = ValN rd e n (mpair v x) × EnvN rd e ns es

  StkN : Rd → Env → ∀ {S} → All (λ _ → Nm) S → Stk S → Set
  StkN rd e []       []ˢ       = ⊤
  StkN rd e (n ∷ ns) (v ∷ˢ os) = ValN rd e n v × StkN rd e ns os

  CfgN : Rd → Env → ∀ {sh} → Nms sh → Cfg sh → Set
  CfgN rd e (en ∥ₙ on) (es ∥ os) = EnvN rd e en es × StkN rd e on os

  -- the top entry's names hold what it shows; the entries below
  envN-see : ∀ {rd e E Es} (n : Nm) ns (es : Slots (E ∷ Es)) → EnvN rd e (n ∷ ns) es → ValN rd e n (see es)
  envN-see n ns (vw v es)   (p , _) = p
  envN-see n ns (ln v x es) (p , _) = p

  envN-tail : ∀ {rd e E Es} (n : Nm) ns (es : Slots (E ∷ Es)) → EnvN rd e (n ∷ ns) es → EnvN rd e ns (tailˢ es)
  envN-tail n ns (vw v es)   (_ , q) = q
  envN-tail n ns (ln v x es) (_ , q) = q

  -- ★ an entry below, by its place
  envN-seeAt : ∀ {rd e T Es} ns (q : T ∈ Es) (es : Slots Es) → EnvN rd e ns es
             → ValN rd e (Data.List.Relation.Unary.All.lookup ns q) (seeAt q es)
  envN-seeAt (n ∷ ns) (here refl) es p = envN-see n ns es p
  envN-seeAt (n ∷ ns) (there q)   es p = envN-seeAt ns q (tailˢ es) (envN-tail n ns es p)

  ----------------------------------------------------------------------
  -- 3. ★ A CONFIGURATION'S NAMES BELOW THE COUNTER keep their words while
  -- fresh names are bound
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (sets)

  BelowA : ℕ → ∀ {Ts : List LTy} → All (λ _ → Nm) Ts → Set
  BelowA c []       = ⊤
  BelowA c (n ∷ ns) = Below c n × BelowA c ns

  belowA-up : ∀ {c c′} {Ts : List LTy} (ns : All (λ _ → Nm) Ts) → BelowA c ns → c ≤ c′ → BelowA c′ ns
  belowA-up []       _        le = tt
  belowA-up (n ∷ ns) (b , bs) le = below-up n b le , belowA-up ns bs le

  BelowN : ℕ → ∀ {sh} → Nms sh → Set
  BelowN c (en ∥ₙ on) = BelowA c en × BelowA c on

  valN-sets : ∀ {rd e A} {v : MV A} c ds ws ns → Below c ns → All (c ≤_) ds → ValN rd e ns v → ValN rd (sets e ds ws) ns v
  valN-sets {e = e} c ds ws ns bl ge (w , g , p) = w , trans (gets-sets-below e c ds ws ns bl ge) g , p

  envN-sets : ∀ {rd e Es} c ds ws (ns : All (λ _ → Nm) Es) (es : Slots Es) → BelowA c ns → All (c ≤_) ds
            → EnvN rd e ns es → EnvN rd (sets e ds ws) ns es
  envN-sets c ds ws []       []ᵉ         _        ge _       = tt
  envN-sets c ds ws (n ∷ ns) (vw v es)   (b , bs) ge (p , q) = valN-sets c ds ws n b ge p , envN-sets c ds ws ns es bs ge q
  envN-sets c ds ws (n ∷ ns) (ln v x es) (b , bs) ge (p , q) = valN-sets c ds ws n b ge p , envN-sets c ds ws ns es bs ge q

  stkN-sets : ∀ {rd e S} c ds ws (ns : All (λ _ → Nm) S) (os : Stk S) → BelowA c ns → All (c ≤_) ds
            → StkN rd e ns os → StkN rd (sets e ds ws) ns os
  stkN-sets c ds ws []       []ˢ       _        ge _       = tt
  stkN-sets c ds ws (n ∷ ns) (v ∷ˢ os) (b , bs) ge (p , q) = valN-sets c ds ws n b ge p , stkN-sets c ds ws ns os bs ge q

  cfgN-sets : ∀ {rd e sh} c ds ws (nm : Nms sh) (m : Cfg sh) → BelowN c nm → All (c ≤_) ds
            → CfgN rd e nm m → CfgN rd (sets e ds ws) nm m
  cfgN-sets c ds ws (en ∥ₙ on) (es ∥ os) (be , bo) ge (p , q) = envN-sets c ds ws en es be ge p , stkN-sets c ds ws on os bo ge q
