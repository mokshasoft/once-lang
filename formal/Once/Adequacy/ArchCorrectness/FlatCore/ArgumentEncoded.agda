-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ArgumentEncoded (plan 0.111 S4 (c))
--
-- A VALUE THE ABSTRACT MACHINE READS IN PLACE IS LAID OUT AS THE CONTRACT
-- SAYS (`Spec.ABI.Layout`): where the concrete memory holds the encoding of
-- each written abstract word (`Encodes`), the words at the value's address
-- lay out the value the Spec's event names (`valOf`). A sum's padding is
-- whatever is there; a float's word is any pattern of its value.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Word using (Carrier)
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention; module Call)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.Type using (fits-int; fits-float)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.Adequacy.ArchCorrectness.FlatCore.ArgumentEncoded
  (FS : FrameSemantics)
  {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum)
  -- the concrete word of an abstract one: a literal's and a tag's is itself
  (word     : StoredValue FS → Carrier)
  (word-int : ∀ v → word (SV-Lit fits-int v) ≡ v)
  (word-flt : ∀ v → word (SV-Lit fits-float v) ≡ v)
  (word-tag : ∀ n → word (SV-Tag n) ≡ n)
  where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _⊔_; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (+-assoc; +-identityʳ; *-distribʳ-+; +-monoʳ-<; <-≤-trans; ≤-refl; m≤m+n; m≤m⊔n; m≤n⊔m; m+[n∸m]≡n)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
import Data.List.Relation.Unary.All as All
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst)

open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.Spec.Type using (Type; Unit; Int; Float; Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)
import Once.Spec.Type as T
import Once.Spec.Signature as S
open import Once.Spec.ABI.Layout using (Cell; Layout; Read; words; l-unit; l-int; l-float; l-pair; l-inl; l-inr)
open import Once.ABI.Laws using (layout-length)
open import Once.Adequacy.CPU.Observed M κ using (ty; stored; pair; tagged)
open import Once.IR.Semantics.Event using (baseOf; valOf)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.FlatLeaf FS using (offset-0; offset-+)
open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (readTyped; readTyped-int; readTyped-float; readTyped-sum; combine-typed; tsize)
open Machine M using (State)
open Convention κ using (word-bytes)
open Call M κ tn using (F; WordsAt; []; _∷_; loadWords)

-- the concrete words from `base` are those of the `n` abstract ones from `loc`,
-- wherever one is written
record Encodes (s : State) (ls : LocState FS) (loc : ValueLocation FS) (base : Carrier) (n : ℕ) : Set where
  constructor encodes
  field word-at : ∀ i {v} → i < n → readLoc ls (offsetLoc loc i) ≡ just v → Machine.load M s (base + i * word-bytes) ≡ just (word v)
open Encodes

------------------------------------------------------------------------
-- Sizes and addresses
------------------------------------------------------------------------
-- the contract's size of a base type is the machine's
words-tsize : ∀ {A} (bt : Base ∅ₖ A) → words (baseOf A bt) ≡ tsize A
words-tsize (b-var {i = ()} _)
words-tsize b-Unit    = refl
words-tsize b-Void    = refl
words-tsize b-Int     = refl
words-tsize b-Float   = refl
words-tsize (b-* a b) = cong₂ _+_ (words-tsize a) (words-tsize b)
words-tsize (b-+ a b) = cong₂ (λ m n → suc (m ⊔ n)) (words-tsize a) (words-tsize b)

private
  suc-offset : ∀ (loc : ValueLocation FS) → sucLoc loc ≡ offsetLoc loc 1
  suc-offset (AtStack f k)  = refl
  suc-offset (AtDynamic hl) = refl

  at-0 : ∀ base → base + 0 * word-bytes ≡ base
  at-0 = +-identityʳ

  step : ∀ base k i → (base + k * word-bytes) + i * word-bytes ≡ base + (k + i) * word-bytes
  step base k i = trans (+-assoc base (k * word-bytes) (i * word-bytes)) (cong (base +_) (sym (*-distribʳ-+ word-bytes k i)))

  -- the words from the k-th on
  from : ∀ {s ls loc base} k m n → k + m ≤ n → Encodes s ls loc base n
       → Encodes s ls (offsetLoc loc k) (base + k * word-bytes) m
  from {s} {ls} {loc} {base} k m n le e = encodes λ i lt r →
    trans (cong (Machine.load M s) (step base k i))
      (word-at e (k + i) (<-≤-trans (+-monoʳ-< k lt) le) (trans (cong (readLoc ls) (sym (offset-+ loc k i))) r))

  first : ∀ {s ls loc base n v} → 0 < n → Encodes s ls loc base n → readLoc ls loc ≡ just v → Machine.load M s base ≡ just (word v)
  first {s} {ls} {loc} {base} lt e r =
    trans (cong (Machine.load M s) (sym (at-0 base))) (word-at e 0 lt (trans (cong (readLoc ls) (offset-0 loc)) r))

  append : ∀ {s base ws vs} → WordsAt s base ws → WordsAt s (base + length ws * word-bytes) vs → WordsAt s base (ws ++ vs)
  append {s} {base} {vs = vs} []       q = subst (λ a → WordsAt s a vs) (at-0 base) q
  append {s} {base} {vs = vs} (_∷_ {ws = ws} e p) q =
    e ∷ append p (subst (λ a → WordsAt s a vs) (sym (+-assoc base word-bytes (length ws * word-bytes))) q)

  raw : ∀ s base n → WordsAt s base (loadWords s base n)
  raw s base zero    = []
  raw s base (suc n) = refl ∷ raw s (base + word-bytes) n

  raw-length : ∀ s base n → length (loadWords s base n) ≡ n
  raw-length s base zero    = refl
  raw-length s base (suc n) = cong suc (raw-length s (base + word-bytes) n)

------------------------------------------------------------------------
-- What a successful read read
------------------------------------------------------------------------
private
  int-read : ∀ (m : Maybe (StoredValue FS)) {v} → readTyped-int m ≡ just v → m ≡ just (SV-Lit fits-int v)
  int-read (just (SV-Lit fits-int w)) refl = refl
  int-read (just (SV-Lit fits-float _)) ()
  int-read (just (SV-Ptr _)) ()
  int-read (just (SV-Tag _)) ()
  int-read (just (SV-Code _)) ()
  int-read nothing ()

  float-read : ∀ (m : Maybe (StoredValue FS)) {v} → readTyped-float m ≡ just v → m ≡ just (SV-Lit fits-float v)
  float-read (just (SV-Lit fits-float w)) refl = refl
  float-read (just (SV-Lit fits-int _)) ()
  float-read (just (SV-Ptr _)) ()
  float-read (just (SV-Tag _)) ()
  float-read (just (SV-Code _)) ()
  float-read nothing ()

  pair-read : ∀ {A B : Type} (ma : Maybe ⟦ A ⟧) (mb : Maybe ⟦ B ⟧) {a b} → combine-typed {A = A} {B = B} ma mb ≡ just (a , b)
            → (ma ≡ just a) × (mb ≡ just b)
  pair-read (just x) (just y) refl = refl , refl
  pair-read (just x) nothing  ()
  pair-read nothing  _        ()

  map-read : ∀ {X Y : Set} (f : X → Y) (m : Maybe X) {y} → Data.Maybe.Base.map f m ≡ just y → Σ[ x ∈ X ] (m ≡ just x × f x ≡ y)
  map-read f (just x) refl = x , refl , refl
  map-read f nothing  ()

  data SumRead {A B : Type} (ma : Maybe ⟦ A ⟧) (mb : Maybe ⟦ B ⟧) (m : Maybe (StoredValue FS)) : ⟦ A T.+ B ⟧ → Set where
    left  : ∀ {x} → m ≡ just (SV-Tag 0) → ma ≡ just x → SumRead ma mb m (inj₁ x)
    right : ∀ {y} → m ≡ just (SV-Tag 1) → mb ≡ just y → SumRead ma mb m (inj₂ y)

  mk-left : ∀ {A B : Type} {ma : Maybe ⟦ A ⟧} {mb : Maybe ⟦ B ⟧} {v} → Σ[ x ∈ ⟦ A ⟧ ] (ma ≡ just x × inj₁ x ≡ v)
          → SumRead {A} {B} ma mb (just (SV-Tag 0)) v
  mk-left (x , e , refl) = left refl e

  mk-right : ∀ {A B : Type} {ma : Maybe ⟦ A ⟧} {mb : Maybe ⟦ B ⟧} {v} → Σ[ y ∈ ⟦ B ⟧ ] (mb ≡ just y × inj₂ y ≡ v)
           → SumRead {A} {B} ma mb (just (SV-Tag 1)) v
  mk-right (y , e , refl) = right refl e

  sum-read : ∀ {A B : Type} (ma : Maybe ⟦ A ⟧) (mb : Maybe ⟦ B ⟧) (m mp : Maybe (StoredValue FS)) {v}
           → readTyped-sum {A} {B} (λ _ → ma) (λ _ → mb) m mp ≡ just v → SumRead {A} {B} ma mb m v
  sum-read ma mb (just (SV-Tag zero))          mp e = mk-left (map-read inj₁ ma e)
  sum-read ma mb (just (SV-Tag (suc zero)))    mp e = mk-right (map-read inj₂ mb e)
  sum-read ma mb (just (SV-Tag (suc (suc _)))) mp ()
  sum-read ma mb (just (SV-Ptr _))             mp ()
  sum-read ma mb (just (SV-Lit _ _))           mp ()
  sum-read ma mb (just (SV-Code _))            mp ()
  sum-read ma mb nothing                       mp ()

------------------------------------------------------------------------
-- THE LEMMA
------------------------------------------------------------------------
LaidOut : State → Carrier → (b : S.BTy) → S.⟦ b ⟧ᵇ → Set
LaidOut s base b v = Σ[ ws ∈ List Cell ] (Layout (Read F) b v ws × WordsAt s base ws)

private
  pair-laid : ∀ {s base a b x y n} → words a ≡ n
            → LaidOut s base a x → LaidOut s (base + n * word-bytes) b y → LaidOut s base (a S.* b) (x , y)
  pair-laid {s} {base} {n = n} sz (ws , p , wp) (vs , q , wq) =
    ws ++ vs , l-pair p q , append wp (subst (λ k → WordsAt s (base + k * word-bytes) vs) (sym (trans (layout-length p) sz)) wq)

  -- a payload at the word after the tag, then whatever is there up to the larger alternative
  padded : ∀ {s base b v} m → words b ≤ m → LaidOut s base b v
         → Σ[ ws ∈ List Cell ] (Layout (Read F) b v ws × Σ[ pad ∈ List Cell ] (length (ws ++ pad) ≡ m × WordsAt s base (ws ++ pad)))
  padded {s} {base} {b} m le (ws , p , wp) =
    ws , p , pad
    , trans (length-++ ws) (trans (cong₂ _+_ (layout-length p) (raw-length s end (m ∸ words b))) (m+[n∸m]≡n le))
    , append wp (raw s end (m ∸ words b))
    where end = base + length ws * word-bytes
          pad = loadWords s end (m ∸ words b)

  inl-laid : ∀ {s base a b x} → Machine.load M s base ≡ just 0 → LaidOut s (base + word-bytes) a x → LaidOut s base (a S.+ b) (inj₁ x)
  inl-laid {s} {base} {a} {b} t l = go (padded (words a ⊔ words b) (m≤m⊔n (words a) (words b)) l)
    where go : _ → LaidOut s base (a S.+ b) _
          go (ws , p , pad , len , wp) = just 0 ∷ ws ++ pad , l-inl p len (All.universal (λ _ → tt) pad) , t ∷ wp

  inr-laid : ∀ {s base a b y} → Machine.load M s base ≡ just 1 → LaidOut s (base + word-bytes) b y → LaidOut s base (a S.+ b) (inj₂ y)
  inr-laid {s} {base} {a} {b} t l = go (padded (words a ⊔ words b) (m≤n⊔m (words a) (words b)) l)
    where go : _ → LaidOut s base (a S.+ b) _
          go (ws , p , pad , len , wp) = just 1 ∷ ws ++ pad , l-inr p len (All.universal (λ _ → tt) pad) , t ∷ wp

laid-out : ∀ {A} (bt : Base ∅ₖ A) {s ls} loc {base} {v} → Encodes s ls loc base (tsize A)
         → readTyped A loc ls ≡ just v → LaidOut s base (baseOf A bt) (valOf F A bt v)
laid-out (b-var {i = ()} _) loc e r
laid-out b-Unit  loc e r = [] , l-unit , []
laid-out b-Void  loc e ()
laid-out b-Int   {ls = ls} loc {v = v} e r =
  just v ∷ [] , l-int , trans (first (s≤s z≤n) e (int-read (readLoc ls loc) r)) (cong just (word-int v)) ∷ []
laid-out b-Float {ls = ls} loc {v = v} e r =
  just v ∷ [] , l-float refl , trans (first (s≤s z≤n) e (float-read (readLoc ls loc) r)) (cong just (word-flt v)) ∷ []
laid-out {A = A T.* B} (b-* a b) {s} {ls} loc {base} {x , y} e r = go (pair-read {A} {B} (readTyped A loc ls) _ r)
  where
    go : _ → LaidOut s base (baseOf A a S.* baseOf B b) (valOf F A a x , valOf F B b y)
    go (p , q) = pair-laid (words-tsize a)
      (laid-out a loc (encodes λ i lt → word-at e i (<-≤-trans lt (m≤m+n (tsize A) (tsize B)))) p)
      (laid-out b (offsetLoc loc (tsize A)) (from (tsize A) (tsize B) _ Data.Nat.Properties.≤-refl e) q)
      where import Data.Nat.Properties
laid-out {A = A T.+ B} (b-+ a b) {s} {ls} loc {base} {v} e r =
  go (sum-read {A} {B} (readTyped A (sucLoc loc) ls) (readTyped B (sucLoc loc) ls) (readLoc ls loc) _ r)
  where
    tag : ∀ {n} → readLoc ls loc ≡ just (SV-Tag n) → Machine.load M s base ≡ just n
    tag {n} t = trans (first (s≤s z≤n) e t) (cong just (word-tag n))
    payload : ∀ {m} → m ≤ tsize A ⊔ tsize B → Encodes s ls (sucLoc loc) (base + word-bytes) m
    payload {m} le = subst (λ l → Encodes s ls l (base + word-bytes) m) (sym (suc-offset loc))
                       (subst (λ k → Encodes s ls (offsetLoc loc 1) (base + k) m) (+-identityʳ word-bytes) (from 1 m _ (s≤s le) e))
    go : ∀ {v} → SumRead {A} {B} (readTyped A (sucLoc loc) ls) (readTyped B (sucLoc loc) ls) (readLoc ls loc) v
       → LaidOut s base (baseOf A a S.+ baseOf B b) (valOf F (A T.+ B) (b-+ a b) v)
    go (left t p)  = inl-laid (tag t) (laid-out a (sucLoc loc) (payload (m≤m⊔n (tsize A) (tsize B))) p)
    go (right t p) = inr-laid (tag t) (laid-out b (sucLoc loc) (payload (m≤n⊔m (tsize A) (tsize B))) p)

------------------------------------------------------------------------
-- The same read, by the machine (`CPU.Observed.stored`): the value's words as they are
------------------------------------------------------------------------
private
  size : ∀ b → words b ≡ tsize (ty b)
  size S.unit    = refl
  size S.void    = refl
  size S.int     = refl
  size S.float   = refl
  size (a S.* b) = cong₂ _+_ (size a) (size b)
  size (a S.+ b) = cong₂ (λ m n → suc (m ⊔ n)) (size a) (size b)

  tag-at : ∀ {s ls} {loc : ValueLocation FS} {base n k} → Encodes s ls loc base (suc k) → readLoc ls loc ≡ just (SV-Tag n) → Machine.load M s base ≡ just n
  tag-at {n = n} e t = trans (first (s≤s z≤n) e t) (cong just (word-tag n))

  payload-at : ∀ {s ls} {loc : ValueLocation FS} {base m k} → m ≤ k → Encodes s ls loc base (suc k) → Encodes s ls (sucLoc loc) (base + word-bytes) m
  payload-at {s} {ls} {loc} {base} {m} le e =
    subst (λ l → Encodes s ls l (base + word-bytes) m) (sym (suc-offset loc))
      (subst (λ k → Encodes s ls (offsetLoc loc 1) (base + k) m) (+-identityʳ word-bytes) (from 1 m _ (s≤s le) e))

mem-read : ∀ b {s ls} loc {base v} → Encodes s ls loc base (tsize (ty b)) → readTyped (ty b) loc ls ≡ just v → stored b s base ≡ just v

private
  mem-sum : ∀ a b {s ls} (loc : ValueLocation FS) {base v} → Encodes s ls loc base (tsize (ty (a S.+ b)))
          → SumRead {ty a} {ty b} (readTyped (ty a) (sucLoc loc) ls) (readTyped (ty b) (sucLoc loc) ls) (readLoc ls loc) v
          → stored (a S.+ b) s base ≡ just v
  mem-pair : ∀ a b {s ls} (loc : ValueLocation FS) {base x y} → Encodes s ls loc base (tsize (ty (a S.* b)))
           → (readTyped (ty a) loc ls ≡ just x) × (readTyped (ty b) (offsetLoc loc (tsize (ty a))) ls ≡ just y)
           → stored (a S.* b) s base ≡ just (x , y)

mem-read S.unit    loc e refl = refl
mem-read S.void    loc e ()
mem-read S.int     {ls = ls} loc {v = v} e r = trans (first (s≤s z≤n) e (int-read (readLoc ls loc) r)) (cong just (word-int v))
mem-read S.float   {ls = ls} loc {v = v} e r = trans (first (s≤s z≤n) e (float-read (readLoc ls loc) r)) (cong just (word-flt v))
mem-read (a S.* b) {ls = ls} loc {v = x , y} e r =
  mem-pair a b loc e (pair-read {ty a} {ty b} (readTyped (ty a) loc ls) (readTyped (ty b) (offsetLoc loc (tsize (ty a))) ls) r)
mem-read (a S.+ b) {ls = ls} loc e r =
  mem-sum a b loc e (sum-read {ty a} {ty b} (readTyped (ty a) (sucLoc loc) ls) (readTyped (ty b) (sucLoc loc) ls) (readLoc ls loc) (readLoc ls (sucLoc loc)) r)

mem-pair a b {s} {ls} loc {base} e (p , q) =
  cong₂ pair (mem-read a loc (encodes λ i lt → word-at e i (<-≤-trans lt (m≤m+n (tsize (ty a)) (tsize (ty b))))) p)
    (trans (cong (λ n → stored b s (base + n * word-bytes)) (size a))
      (mem-read b (offsetLoc loc (tsize (ty a))) (from (tsize (ty a)) (tsize (ty b)) _ ≤-refl e) q))

mem-sum a b {s} {ls} loc {base} e (left t p) =
  trans (cong (λ m → tagged m (stored a s (base + word-bytes)) (stored b s (base + word-bytes))) (tag-at e t))
    (cong (Data.Maybe.Base.map inj₁) (mem-read a (sucLoc loc) (payload-at (m≤m⊔n (tsize (ty a)) (tsize (ty b))) e) p))
mem-sum a b {s} {ls} loc {base} e (right t p) =
  trans (cong (λ m → tagged m (stored a s (base + word-bytes)) (stored b s (base + word-bytes))) (tag-at e t))
    (cong (Data.Maybe.Base.map inj₂) (mem-read b (sucLoc loc) (payload-at (m≤n⊔m (tsize (ty a)) (tsize (ty b))) e) p))
