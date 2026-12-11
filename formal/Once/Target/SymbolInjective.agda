-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.SymbolInjective
--
-- Plan 0.50, D771. INJECTIVITY of `once-symbol-path`, on EVERY name: two
-- names with one symbol are one name.
--
-- Why it holds: the symbol is `once_` + `_`-joined, per-component
-- `<decimal-length><z-encoded-component>` segments. A component's encoding
-- never starts with a digit (a first digit is escaped, `Symbol.z-encode-head`),
-- so the boundary between `<length>` and `<component>` is unambiguous, the
-- length pins the component's char-count, and the whole thing decodes uniquely.
--
-- The proof bottoms out at the String tool hypotheses T1/T2
-- (`Once.Postulates`, D329), the facts the stdlib's `Data.String.Unsafe`
-- states by `trustMe`. Everything else is proved.
--
-- Plan 0.159 (small postulates, plan 0.111 §5): the digit the argument
-- needs is `isDecDigit` — one of the ten chars '0'..'9', decided on the
-- char's CODE — not the primitive `isDigit`. The length prefix is made of
-- those ten literals, so nothing about `isDigit` was ever needed.
------------------------------------------------------------------------

module Once.Target.SymbolInjective where

open import Data.Bool using (Bool; true; false; _∨_; T)
open import Data.Char using (Char; isAlpha; toℕ)
open import Data.Char.Properties using (_≟_) renaming (toℕ-injective to charToℕ-injective)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.List.Properties using (∷-injective; ++-assoc; ++-conicalˡ; ++-conicalʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Nat.Show using (charsInBase)
open import Data.Digit using (showDigit)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Data.Empty using (⊥; ⊥-elim)

open import Data.List.Properties using (map-cong; map-∘; ++-cancelˡ)
                                 renaming (map-injective to mapL-injective)
import Data.String as Str
open import Data.String using (String; toList)
open import Data.String.Properties using (toList-injective)
open import Once.Postulates using (toList-++; toList∘fromList)

open import Once.Name.Chars using (isIdentStart; isIdentContinue; toNat; isOpNameChar; decDigits; isDecDigit)
import Data.Bool.ListAction
open import Once.Target.Symbol
  using (z-encode-char; z-encode-char-aux; z-encode-head; z-encode-chars; z-encode; showNat; symbol-char?;
         mangle-component; join-us; once-prefix; once-symbol-path; once-symbol-own)
open import Once.Spec.Name using (CanonicalName; canonical; module CanonicalName)
open CanonicalName using (parts)

------------------------------------------------------------------------
-- Digit-character predicate.
------------------------------------------------------------------------

-- `isDecDigit` is decided on the char's code (`Name.Chars`): a `true` answer
-- pins the char to one of ten literals (`digit-elim`).
IsDigitC : Char → Set
IsDigitC c = isDecDigit c ≡ true

NotDigitC : Char → Set
NotDigitC c = isDecDigit c ≡ false

-- A char among `ks` (by code) has every property all of `ks` have.
among-elim : ∀ (Q : Char → Set) {c} ks → All Q ks
           → Data.Bool.ListAction.any (λ k → toNat c ≡ᵇ toNat k) ks ≡ true → Q c
among-elim Q {c} []       []       ()
among-elim Q {c} (k ∷ ks) (qk ∷ a) h = at (toNat c ≡ᵇ toNat k) refl h
  where
    at : ∀ b → (toNat c ≡ᵇ toNat k) ≡ b
       → (b ∨ Data.Bool.ListAction.any (λ k → toNat c ≡ᵇ toNat k) ks) ≡ true → Q c
    at true  e _  = subst Q (sym (charToℕ-injective c k (≡ᵇ⇒≡ (toNat c) (toNat k) (subst T (sym e) tt)))) qk
    at false _ h′ = among-elim Q ks a h′

-- A digit has every property the ten digit literals have.
digit-elim : ∀ (Q : Char → Set) → All Q decDigits → ∀ {c} → IsDigitC c → Q c
digit-elim Q a {c} = among-elim Q {c} decDigits a

-- Every char produced by `charsInBase 10` is a digit char.
------------------------------------------------------------------------

-- `showDigit` of a base-10 digit is one of '0'..'9' — a digit char.
showDigit10-isDigit : ∀ (d : Fin 10) → isDecDigit (showDigit {10} d) ≡ true
showDigit10-isDigit zero = refl
showDigit10-isDigit (suc zero) = refl
showDigit10-isDigit (suc (suc zero)) = refl
showDigit10-isDigit (suc (suc (suc zero))) = refl
showDigit10-isDigit (suc (suc (suc (suc zero)))) = refl
showDigit10-isDigit (suc (suc (suc (suc (suc zero))))) = refl
showDigit10-isDigit (suc (suc (suc (suc (suc (suc zero)))))) = refl
showDigit10-isDigit (suc (suc (suc (suc (suc (suc (suc zero))))))) = refl
showDigit10-isDigit (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = refl
showDigit10-isDigit (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = refl

------------------------------------------------------------------------
-- Per-character z-encoding: classification + left inverse.
--
-- `unescape` maps an escape tag back to the special char it stands for
-- (defined on explicit `_≟_` decisions, NO `with` — exact-split friendly,
-- and the user's blanket preference). `zec-class` then classifies any char:
-- either it is special — `z-encode-char c ≡ 'z' ∷ tag ∷ []` with
-- `unescape tag ≡ c` recovering it — or ordinary — `z-encode-char c ≡ c ∷ []`
-- and `c ≢ 'z'`. This is the proof-carrying VIEW the injectivity argument
-- consumes (cf. lessons-learned: classify by a datatype that carries the
-- proof, never by piercing an opaque `with`-chain).
------------------------------------------------------------------------

unescape-aux :
  (t : Char)
  → Dec (t ≡ 'z') → Dec (t ≡ 'q') → Dec (t ≡ 'p') → Dec (t ≡ 't')
  → Dec (t ≡ 'b') → Dec (t ≡ 'h') → Dec (t ≡ 'd') → Char
unescape-aux t (yes _) _ _ _ _ _ _ = 'z'
unescape-aux t (no _) (yes _) _ _ _ _ _ = '\''
unescape-aux t (no _) (no _) (yes _) _ _ _ _ = '+'
unescape-aux t (no _) (no _) (no _) (yes _) _ _ _ = '*'
unescape-aux t (no _) (no _) (no _) (no _) (yes _) _ _ = '!'
unescape-aux t (no _) (no _) (no _) (no _) (no _) (yes _) _ = '?'
unescape-aux t (no _) (no _) (no _) (no _) (no _) (no _) (yes _) = '.'
unescape-aux t (no _) (no _) (no _) (no _) (no _) (no _) (no _) = t

unescape : Char → Char
unescape t = unescape-aux t (t ≟ 'z') (t ≟ 'q') (t ≟ 'p') (t ≟ 't')
                            (t ≟ 'b') (t ≟ 'h') (t ≟ 'd')

-- Classification of one char's z-encoding, with the char recoverable: a NAMED
-- escape (`z` + a tag that is not `u`), the D275 GENERIC escape (`zu<code>_`),
-- or the char itself (never `z`).
TagEsc : Char → List Char → Set
TagEsc c enc = Σ[ t ∈ Char ] (enc ≡ 'z' ∷ t ∷ []) × (unescape t ≡ c) × ¬ (t ≡ 'u')

GenEsc : Char → List Char → Set
GenEsc c enc = enc ≡ 'z' ∷ 'u' ∷ (charsInBase 10 (toℕ c) ++ '_' ∷ [])

OrdChar : Char → List Char → Set
OrdChar c enc = (enc ≡ c ∷ []) × ¬ (c ≡ 'z')

ZClass : Char → List Char → Set
ZClass c enc = TagEsc c enc ⊎ (GenEsc c enc ⊎ OrdChar c enc)

private
  toList-showNat′ : ∀ (n : ℕ) → toList (showNat n) ≡ charsInBase 10 n
  toList-showNat′ n = toList∘fromList (charsInBase 10 n)

zec-class-aux :
  (c : Char)
  → (d1 : Dec (c ≡ 'z')) (d2 : Dec (c ≡ '\'')) (d3 : Dec (c ≡ '+'))
    (d4 : Dec (c ≡ '*')) (d5 : Dec (c ≡ '!')) (d6 : Dec (c ≡ '?'))
    (d7 : Dec (c ≡ '.')) (b : Bool)
  → ZClass c (z-encode-char-aux c d1 d2 d3 d4 d5 d6 d7 b)
zec-class-aux c (yes p) _ _ _ _ _ _ _ = inj₁ ('z' , refl , sym p , λ ())
zec-class-aux c (no _) (yes p) _ _ _ _ _ _ = inj₁ ('q' , refl , sym p , λ ())
zec-class-aux c (no _) (no _) (yes p) _ _ _ _ _ = inj₁ ('p' , refl , sym p , λ ())
zec-class-aux c (no _) (no _) (no _) (yes p) _ _ _ _ = inj₁ ('t' , refl , sym p , λ ())
zec-class-aux c (no _) (no _) (no _) (no _) (yes p) _ _ _ = inj₁ ('b' , refl , sym p , λ ())
zec-class-aux c (no _) (no _) (no _) (no _) (no _) (yes p) _ _ = inj₁ ('h' , refl , sym p , λ ())
zec-class-aux c (no _) (no _) (no _) (no _) (no _) (no _) (yes p) _ = inj₁ ('d' , refl , sym p , λ ())
zec-class-aux c (no ¬z) (no _) (no _) (no _) (no _) (no _) (no _) true = inj₂ (inj₂ (refl , ¬z))
zec-class-aux c (no ¬z) (no _) (no _) (no _) (no _) (no _) (no _) false =
  inj₂ (inj₁ (cong (λ D → 'z' ∷ 'u' ∷ (D ++ '_' ∷ [])) (toList-showNat′ (toℕ c))))

zec-class : (c : Char) → ZClass c (z-encode-char c)
zec-class c = zec-class-aux c (c ≟ 'z') (c ≟ '\'') (c ≟ '+') (c ≟ '*')
                              (c ≟ '!') (c ≟ '?') (c ≟ '.') (symbol-char? c)

------------------------------------------------------------------------
-- `zencL` (= `concatMap z-encode-char`, the char-list z-encoding) is
-- injective. By induction: the per-char classification fixes whether the
-- next 1 or 2 chars belong to this component, the escape tag decodes back
-- to the original char, and an ordinary char (≢ 'z') can never collide with
-- an escape (which always starts 'z').
------------------------------------------------------------------------

-- a component's tail, and the component (its first char escaped if a digit)
zcsL : List Char → List Char
zcsL = concatMap z-encode-char

zencL : List Char → List Char
zencL = z-encode-chars

head-class : (c : Char) (b : Bool) → ZClass c (z-encode-head c b)
head-class c true  = inj₂ (inj₁ (cong (λ D → 'z' ∷ 'u' ∷ (D ++ '_' ∷ [])) (toList-showNat′ (toℕ c))))
head-class c false = zec-class c

cons≢[] : ∀ {A : Set} {x : A} {xs : List A} → ¬ (x ∷ xs ≡ [])
cons≢[] ()

------------------------------------------------------------------------
-- Length-prefix self-delimiting machinery.
--
-- The decimal length-prefix `charsInBase 10 n` is made of digit chars,
-- while a z-encoded component never starts with one (a first digit is escaped:
-- `zencL-headND`). So in `<digits><component>…` the maximal digit run is exactly the
-- length prefix: the boundary is forced. `digit-prefix-unique` makes that
-- precise; `len-prefix-cancel` then splits at the (now known) length.
------------------------------------------------------------------------

false≢true : false ≡ true → ⊥
false≢true ()

-- Every char in `charsInBase 10 n` is a digit char.
all-digits-mapped : ∀ (zs : List (Fin 10)) → All IsDigitC (map (showDigit {10}) zs)
all-digits-mapped [] = []
all-digits-mapped (z ∷ zs) = showDigit10-isDigit z ∷ all-digits-mapped zs

charsInBase-all-digits : ∀ (n : ℕ) → All IsDigitC (charsInBase 10 n)
charsInBase-all-digits n = all-digits-mapped _

-- "the list is empty, or its head is a non-digit char"
HeadNotDigit : List Char → Set
HeadNotDigit [] = ⊤
HeadNotDigit (c ∷ _) = isDecDigit c ≡ false

-- The decimal length-prefix is uniquely determined: matching digit prefixes
-- (each followed by a non-digit) coincide, and so do the remainders.
digit-prefix-unique : ∀ (D1 D2 r1 r2 : List Char)
  → All IsDigitC D1 → All IsDigitC D2 → HeadNotDigit r1 → HeadNotDigit r2
  → D1 ++ r1 ≡ D2 ++ r2 → (D1 ≡ D2) × (r1 ≡ r2)
digit-prefix-unique [] [] r1 r2 _ _ _ _ eq = refl , eq
digit-prefix-unique [] (d2 ∷ D2') r1 r2 _ (ad2 ∷ _) hnd1 _ eq =
  ⊥-elim (false≢true (trans (sym (subst HeadNotDigit eq hnd1)) ad2))
digit-prefix-unique (d1 ∷ D1') [] r1 r2 (ad1 ∷ _) _ _ hnd2 eq =
  ⊥-elim (false≢true (trans (sym (subst HeadNotDigit (sym eq) hnd2)) ad1))
digit-prefix-unique (d1 ∷ D1') (d2 ∷ D2') r1 r2 (_ ∷ aD1) (_ ∷ aD2) hnd1 hnd2 eq =
  let (d1≡d2 , eqrest) = ∷-injective eq
      (D1'≡D2' , r1≡r2) = digit-prefix-unique D1' D2' r1 r2 aD1 aD2 hnd1 hnd2 eqrest
  in cong₂ _∷_ d1≡d2 D1'≡D2' , r1≡r2

-- Equal-length prefixes of equal concatenations coincide (with remainders).
len-prefix-cancel : ∀ (A B s t : List Char)
  → length A ≡ length B → A ++ s ≡ B ++ t → (A ≡ B) × (s ≡ t)
len-prefix-cancel [] [] s t _ eq = refl , eq
len-prefix-cancel (a ∷ A') (b ∷ B') s t leq eq =
  let (a≡b , eqrest) = ∷-injective eq
      (A'≡B' , s≡t) = len-prefix-cancel A' B' s t (cong-pred leq) eqrest
  in cong₂ _∷_ a≡b A'≡B' , s≡t
  where
    cong-pred : ∀ {m n : ℕ} → suc m ≡ suc n → m ≡ n
    cong-pred refl = refl

------------------------------------------------------------------------
-- Component lists → the joined symbol body, and its injectivity.
--
-- `mangL` is the per-component mangling at the char-list level
-- (matches `toList ∘ mangle-component`); `joinUsL'`/`withSep` the `_`-join
-- (matches `toList ∘ join-us`). `joinL-inj` is the core: the list of
-- components is recovered from the joined body.
------------------------------------------------------------------------

open import Data.Nat.Show.Properties using (charsInBase-injective)

zenc++-nonempty : ∀ {y e} → ZClass y e → (rest : List Char) → ¬ (e ++ rest ≡ [])
zenc++-nonempty (inj₁ (t , refl , _))    rest eq = cons≢[] eq
zenc++-nonempty (inj₂ (inj₁ refl))       rest eq = cons≢[] eq
zenc++-nonempty (inj₂ (inj₂ (refl , _))) rest eq = cons≢[] eq

private
  -- a generic escape's code is a digit run closed by `_`: equal escapes, equal codes
  gen-split : ∀ (x y : Char) (r s : List Char)
            → (charsInBase 10 (toℕ x) ++ '_' ∷ []) ++ r ≡ (charsInBase 10 (toℕ y) ++ '_' ∷ []) ++ s
            → (x ≡ y) × (r ≡ s)
  gen-split x y r s eq =
    let eq′ = trans (sym (++-assoc (charsInBase 10 (toℕ x)) ('_' ∷ []) r))
                    (trans eq (++-assoc (charsInBase 10 (toℕ y)) ('_' ∷ []) s))
        (D≡ , rest≡) = digit-prefix-unique (charsInBase 10 (toℕ x)) (charsInBase 10 (toℕ y)) ('_' ∷ r) ('_' ∷ s)
                         (charsInBase-all-digits (toℕ x)) (charsInBase-all-digits (toℕ y)) refl refl eq′
    in charToℕ-injective x y (charsInBase-injective 10 (toℕ x) (toℕ y) D≡) , proj₂ (∷-injective rest≡)

-- One induction step: peel the leading char's encoding off both sides.
consStep : ∀ {x y e f} (r s : List Char)
  → ZClass x e → ZClass y f → e ++ r ≡ f ++ s → (x ≡ y) × (r ≡ s)
consStep r s (inj₁ (tx , refl , dx , _)) (inj₁ (ty , refl , dy , _)) eq =
  let (txty , zz) = ∷-injective (proj₂ (∷-injective eq))
  in trans (sym dx) (trans (cong unescape txty) dy) , zz
consStep r s (inj₁ (tx , refl , _ , nu)) (inj₂ (inj₁ refl)) eq =
  ⊥-elim (nu (proj₁ (∷-injective (proj₂ (∷-injective eq)))))
consStep r s (inj₂ (inj₁ refl)) (inj₁ (ty , refl , _ , nu)) eq =
  ⊥-elim (nu (sym (proj₁ (∷-injective (proj₂ (∷-injective eq))))))
consStep {x} {y} r s (inj₂ (inj₁ refl)) (inj₂ (inj₁ refl)) eq =
  gen-split x y r s (proj₂ (∷-injective (proj₂ (∷-injective eq))))
consStep r s (inj₁ (tx , refl , _)) (inj₂ (inj₂ (refl , ¬y))) eq = ⊥-elim (¬y (sym (proj₁ (∷-injective eq))))
consStep r s (inj₂ (inj₁ refl)) (inj₂ (inj₂ (refl , ¬y))) eq = ⊥-elim (¬y (sym (proj₁ (∷-injective eq))))
consStep r s (inj₂ (inj₂ (refl , ¬x))) (inj₁ (ty , refl , _)) eq = ⊥-elim (¬x (proj₁ (∷-injective eq)))
consStep r s (inj₂ (inj₂ (refl , ¬x))) (inj₂ (inj₁ refl)) eq = ⊥-elim (¬x (proj₁ (∷-injective eq)))
consStep r s (inj₂ (inj₂ (refl , _))) (inj₂ (inj₂ (refl , _))) eq = ∷-injective eq

zcsL-inj : ∀ (xs ys : List Char) → zcsL xs ≡ zcsL ys → xs ≡ ys
zcsL-inj [] [] eq = refl
zcsL-inj [] (y ∷ ys) eq = ⊥-elim (zenc++-nonempty (zec-class y) (zcsL ys) (sym eq))
zcsL-inj (x ∷ xs) [] eq = ⊥-elim (zenc++-nonempty (zec-class x) (zcsL xs) eq)
zcsL-inj (x ∷ xs) (y ∷ ys) eq =
  let (x≡y , zz) = consStep (zcsL xs) (zcsL ys) (zec-class x) (zec-class y) eq
  in cong₂ _∷_ x≡y (zcsL-inj xs ys zz)

zencL-inj : ∀ (xs ys : List Char) → zencL xs ≡ zencL ys → xs ≡ ys
zencL-inj [] [] eq = refl
zencL-inj [] (y ∷ ys) eq = ⊥-elim (zenc++-nonempty (head-class y (isDecDigit y)) (zcsL ys) (sym eq))
zencL-inj (x ∷ xs) [] eq = ⊥-elim (zenc++-nonempty (head-class x (isDecDigit x)) (zcsL xs) eq)
zencL-inj (x ∷ xs) (y ∷ ys) eq =
  let (x≡y , zz) = consStep (zcsL xs) (zcsL ys) (head-class x (isDecDigit x)) (head-class y (isDecDigit y)) eq
  in cong₂ _∷_ x≡y (zcsL-inj xs ys zz)

ValidIdentChars : List Char → Set
ValidIdentChars [] = ⊥
ValidIdentChars (c ∷ cs) =
  (isIdentStart c ≡ true) × All (λ d → isIdentContinue d ≡ true) cs

-- An operator's name (`(<+>)`): one or more operator characters (R14).
OpNameChars : List Char → Set
OpNameChars []       = ⊥
OpNameChars (c ∷ cs) = All (λ d → isOpNameChar d ≡ true) (c ∷ cs)

-- A name the lexer makes for a definition: an identifier or an operator.
NameChars : List Char → Set
NameChars cs = ValidIdentChars cs ⊎ OpNameChars cs

mangL : List Char → List Char
mangL cs = charsInBase 10 (length (zencL cs)) ++ zencL cs

-- A component's encoding never starts with a digit: a first digit is escaped.
private
  headND : ∀ c b → isDecDigit c ≡ b → (r : List Char) → HeadNotDigit (z-encode-head c b ++ r)
  headND c true  _  r = refl
  headND c false nd r = at (zec-class c)
    where
      at : ∀ {e} → ZClass c e → HeadNotDigit (e ++ r)
      at (inj₁ (t , refl , _))    = refl
      at (inj₂ (inj₁ refl))       = refl
      at (inj₂ (inj₂ (refl , _))) = nd

zencL-headND : ∀ (cs : List Char) {w} → HeadNotDigit w → HeadNotDigit (zencL cs ++ w)
zencL-headND []       h = h
zencL-headND (c ∷ cs) {w} h =
  subst HeadNotDigit (sym (++-assoc (z-encode-head c (isDecDigit c)) (zcsL cs) w))
    (headND c (isDecDigit c) refl (zcsL cs ++ w))

mangL-nonempty : ∀ d → ¬ (mangL d ≡ [])
mangL-nonempty []       ()
mangL-nonempty (c ∷ cs) eq =
  zenc++-nonempty (head-class c (isDecDigit c)) (zcsL cs)
    (++-conicalʳ (charsInBase 10 (length (zencL (c ∷ cs)))) (zencL (c ∷ cs)) eq)

joinUsL' : List (List Char) → List Char
withSep  : List (List Char) → List Char
joinUsL' []       = []
joinUsL' (x ∷ xs) = x ++ withSep xs
withSep []       = []
withSep (x ∷ xs) = '_' ∷ (x ++ withSep xs)

withSep-headND : ∀ (xs : List (List Char)) → HeadNotDigit (withSep xs)
withSep-headND []       = tt
withSep-headND (x ∷ xs) = refl

-- Peel one mangled component (+ what follows it) off both sides.
peel : ∀ {c d} (wc wd : List Char)
  → HeadNotDigit wc → HeadNotDigit wd
  → mangL c ++ wc ≡ mangL d ++ wd
  → (c ≡ d) × (wc ≡ wd)
peel {c} {d} wc wd hc hd eq =
  let A = charsInBase 10 (length (zencL c))
      B = charsInBase 10 (length (zencL d))
      eq' : A ++ (zencL c ++ wc) ≡ B ++ (zencL d ++ wd)
      eq' = trans (sym (++-assoc A (zencL c) wc)) (trans eq (++-assoc B (zencL d) wd))
      pu = digit-prefix-unique A B (zencL c ++ wc) (zencL d ++ wd)
             (charsInBase-all-digits (length (zencL c)))
             (charsInBase-all-digits (length (zencL d)))
             (zencL-headND c hc) (zencL-headND d hd) eq'
      lenEq = charsInBase-injective 10 (length (zencL c)) (length (zencL d)) (proj₁ pu)
      lpc = len-prefix-cancel (zencL c) (zencL d) wc wd lenEq (proj₂ pu)
  in zencL-inj c d (proj₁ lpc) , proj₂ lpc

withSep-inj : ∀ (css dss : List (List Char))
  → withSep (map mangL css) ≡ withSep (map mangL dss) → css ≡ dss
withSep-inj [] [] eq = refl
withSep-inj [] (d ∷ dss') eq = ⊥-elim (cons≢[] (sym eq))
withSep-inj (c ∷ css') [] eq = ⊥-elim (cons≢[] eq)
withSep-inj (c ∷ css') (d ∷ dss') eq =
  let (c≡d , wEq) = peel {c} {d} (withSep (map mangL css')) (withSep (map mangL dss'))
                         (withSep-headND (map mangL css')) (withSep-headND (map mangL dss')) (proj₂ (∷-injective eq))
  in cong₂ _∷_ c≡d (withSep-inj css' dss' wEq)

joinL-inj : ∀ (css dss : List (List Char))
  → joinUsL' (map mangL css) ≡ joinUsL' (map mangL dss) → css ≡ dss
joinL-inj [] [] eq = refl
joinL-inj [] (d ∷ dss') eq =
  ⊥-elim (mangL-nonempty d (++-conicalˡ (mangL d) (withSep (map mangL dss')) (sym eq)))
joinL-inj (c ∷ css') [] eq =
  ⊥-elim (mangL-nonempty c (++-conicalˡ (mangL c) (withSep (map mangL css')) eq))
joinL-inj (c ∷ css') (d ∷ dss') eq =
  let (c≡d , wEq) = peel {c} {d} (withSep (map mangL css')) (withSep (map mangL dss'))
                         (withSep-headND (map mangL css')) (withSep-headND (map mangL dss')) eq
  in cong₂ _∷_ c≡d (withSep-inj css' dss' wEq)

------------------------------------------------------------------------
-- String ⇄ char-list bridge, and the headline injectivity theorem.
--
-- `toList` is the homomorphism from the String-level mangling
-- (`mangle-component`/`join-us`/`once-symbol-path`) to the char-list
-- mirrors above. Pushing `toList` through, cancelling the shared `once_`
-- prefix, and applying `joinL-inj` recovers the component list; `toList`
-- injectivity then recovers the component strings, and record-η the name.
------------------------------------------------------------------------

-- A name the lexer makes for a definition, as a string.
ValidName : String → Set
ValidName s = NameChars (toList s)

toList-showNat : ∀ (n : ℕ) → toList (showNat n) ≡ charsInBase 10 n
toList-showNat n = toList∘fromList (charsInBase 10 n)

toList-zencode : ∀ (s : String) → toList (z-encode s) ≡ zencL (toList s)
toList-zencode s = toList∘fromList (z-encode-chars (toList s))

toList-mangle : ∀ (s : String) → toList (mangle-component s) ≡ mangL (toList s)
toList-mangle s =
  trans (toList-++ (showNat L) (z-encode s))
        (cong₂ _++_
          (trans (toList-showNat L) (cong (charsInBase 10) (cong length (toList-zencode s))))
          (toList-zencode s))
  where L = length (toList (z-encode s))

toList-joinUs : ∀ (strs : List String) → toList (join-us strs) ≡ joinUsL' (map toList strs)
toList-joinUs [] = refl
toList-joinUs (x ∷ []) = sym (++-identityʳ (toList x))
  where open import Data.List.Properties using (++-identityʳ)
toList-joinUs (x ∷ y ∷ xs) =
  trans (toList-++ x ("_" Str.++ join-us (y ∷ xs)))
        (cong (toList x ++_)
          (trans (toList-++ "_" (join-us (y ∷ xs)))
                 (cong ('_' ∷_) (toList-joinUs (y ∷ xs)))))

-- component-body relation: map toList ∘ map mangle-component ≡ map mangL ∘ map toList
body-rel : ∀ (p : List String) → map toList (map mangle-component p) ≡ map mangL (map toList p)
body-rel p = trans (sym (map-∘ p)) (trans (map-cong toList-mangle p) (map-∘ p))

-- ★ Distinct names have distinct symbols, whatever the names.
once-symbol-path-injective :
  ∀ (cn₁ cn₂ : CanonicalName) → once-symbol-path cn₁ ≡ once-symbol-path cn₂ → cn₁ ≡ cn₂
once-symbol-path-injective cn₁ cn₂ eq =
  cong canonical
    (mapL-injective (λ {a} {b} → toList-injective a b)
      (joinL-inj (map toList (parts cn₁)) (map toList (parts cn₂)) bodyEq))
  where
    M : CanonicalName → String
    M cn = join-us (map mangle-component (parts cn))
    -- cancel the shared `once_` prefix at the char-list level
    teq : toList (M cn₁) ≡ toList (M cn₂)
    teq = ++-cancelˡ (toList once-prefix) _ _
      (trans (sym (toList-++ once-prefix (M cn₁)))
             (trans (cong toList eq) (toList-++ once-prefix (M cn₂))))
    bodyEq : joinUsL' (map mangL (map toList (parts cn₁)))
           ≡ joinUsL' (map mangL (map toList (parts cn₂)))
    bodyEq =
      trans (sym (trans (toList-joinUs (map mangle-component (parts cn₁)))
                        (cong joinUsL' (body-rel (parts cn₁)))))
            (trans teq
                   (trans (toList-joinUs (map mangle-component (parts cn₂)))
                          (cong joinUsL' (body-rel (parts cn₂)))))

-- A bare name's symbol: the same, and its ≢-form (`NameClash`).
once-symbol-own-injective : ∀ (x y : String) → once-symbol-own x ≡ once-symbol-own y → x ≡ y
once-symbol-own-injective x y eq =
  proj₁ (∷-injective (cong parts (once-symbol-path-injective (canonical (x ∷ [])) (canonical (y ∷ [])) eq)))

once-symbol-own-≢ : ∀ (x y : String) → x ≢ y → once-symbol-own x ≢ once-symbol-own y
once-symbol-own-≢ x y x≢y eq = x≢y (once-symbol-own-injective x y eq)
