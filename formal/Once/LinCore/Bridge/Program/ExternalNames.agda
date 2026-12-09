-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Program.ExternalNames (was `ExtNames`, T4b) — plan 0.159 (D752, D753 amended): ★ A REFERENCE'S
-- NAME, AND WHAT IT GIVES: AN EXTERNAL OP'S SYMBOL IS NO ARITH BLOCK'S.
--
-- The fact is on the program's canonical REFERENCES, not on the world's
-- signatures (whose keys are renderings, which forget the parts: `import
-- arith.block` with an imported `d0` declares the string `"arith.block.d0"`).
-- The checker emits a generator reference `sigOp cn` only at a word name
-- (`Once.Name.WordName`: every part nonempty and without `.`, D329), and the
-- bridge's sources carry it (`ElaborateLinked.DeclIn`). A block's name is
-- one part, `arith.block.<d>`, with a `.` in it; the symbol is injective
-- over parts once the length prefix is fixed:
--
--   * no part: the empty body is no block's (`mangL-nonempty`);
--   * else the first part `x` is a run of digits `ds` then `r` (empty or led
--     by a non-digit); digits encode to themselves, so the digit prefix of
--     both bodies is `<len x> ++ ds` and `<len block>`
--     (`digit-prefix-unique`), and what follows, `zencL r` then `_`-and-the-
--     rest (or nothing), is the block's z-encoding: `arith` read char by
--     char, then `zd`, which only a `.` encodes to; `r` has none.
--
-- `NotBlockSym n`: `n`'s symbol is no arith block's
-- (`Compile.Emit.block-symbol b = once-symbol-path (canonical
-- [Block.block-name (block-body b)])`, `block-name e = "arith.block." ++
-- block-digest e`). `ExtOK si`: an external op's name is such. It holds of
-- the unlinked op (`Bridge.IR.Translate.unlinked-i`) and survives `as-block`.
------------------------------------------------------------------------

module Once.LinCore.Bridge.Program.ExternalNames where

open import Data.Bool.Base using (Bool; true; false; T; not; _∧_; _∨_)
open import Data.Char using (Char; isAlpha; isDigit; _≈ᵇ_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.List using (List; []; _∷_; length; map)
import Data.List
open import Data.List.Properties using (∷-injective; ++-assoc; ++-cancelˡ; ++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Show using (charsInBase)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; toList; _++_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Name using (CanonicalName; canonical; module CanonicalName)
open import Once.Name using (WordName; wordB; wordsB; wordCharsB; noDotB)
open import Once.Postulates using (toList-++)
open import Once.Target.Symbol using (once-symbol-path; once-prefix; z-encode-char; z-encode-char-aux; symbol-char?)
open import Once.Target.SymbolInjective
  using (IsDigitC; HeadNotDigit; ZClass; zec-class; unescape; PeelS; zencL; mangL; mangL-nonempty; joinUsL'; withSep;
         digit-prefix-unique; charsInBase-all-digits; once-symbol-path-injective-peel; toList-joinUs; body-rel)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; External; blockV; primV; ffiV; callsV; emitsV; haltsV; module SigOpInfo)
open import Once.Arith.SigOp.AsBlock using (as-block; block-of; name-at; sem-at; prim-block)
open import Once.Arith.SigOp.AsBlock using (Lifted; lifted)

------------------------------------------------------------------------
-- ★ what an external op's name must be
------------------------------------------------------------------------

-- an arith block's symbol (`block-symbol b` at `d = block-digest (block-body b)`)
blockSym : String → String
blockSym d = once-symbol-path (canonical (("arith.block." ++ d) ∷ []))

-- ★ a name whose symbol is no arith block's
NotBlockSym : CanonicalName → Set
NotBlockSym n = ∀ d → once-symbol-path n ≡ blockSym d → ⊥

-- ★ an external op's name is such
ExtOK : ∀ {A B} → SigOpInfo A B → Set
ExtOK si = External (SigOpInfo.sem si) → NotBlockSym (SigOpInfo.name si)

------------------------------------------------------------------------
-- the block's name, as characters
------------------------------------------------------------------------

private
  blk-chars : ∀ d → toList ("arith.block." ++ d) ≡ 'a' ∷ 'r' ∷ 'i' ∷ 't' ∷ 'h' ∷ '.' ∷ 'b' ∷ 'l' ∷ 'o' ∷ 'c' ∷ 'k' ∷ '.' ∷ toList d
  blk-chars d = toList-++ "arith.block." d

  -- its z-encoding starts with `a`
  blk-zenc : ∀ d → Σ (List Char) λ t → zencL (toList ("arith.block." ++ d)) ≡ 'a' ∷ t
  blk-zenc d = _ , cong zencL (blk-chars d)

  blk-peel : ∀ d → PeelS ("arith.block." ++ d)
  blk-peel d = 'a' , proj₁ (blk-zenc d) , proj₂ (blk-zenc d) , refl

------------------------------------------------------------------------
-- symbols as character lists (`SymbolInjective.once-symbol-path-injective-peel`'s first steps)
------------------------------------------------------------------------

private
  M : CanonicalName → String
  M cn = Once.Target.Symbol.join-us (map Once.Target.Symbol.mangle-component (CanonicalName.parts cn))

  body : CanonicalName → List Char
  body cn = joinUsL' (map mangL (map toList (CanonicalName.parts cn)))

  body-eq : ∀ (cn₁ cn₂ : CanonicalName) → once-symbol-path cn₁ ≡ once-symbol-path cn₂ → body cn₁ ≡ body cn₂
  body-eq cn₁ cn₂ eq =
    trans (sym (trans (toList-joinUs (map Once.Target.Symbol.mangle-component (CanonicalName.parts cn₁)))
                      (cong joinUsL' (body-rel (CanonicalName.parts cn₁)))))
          (trans teq
                 (trans (toList-joinUs (map Once.Target.Symbol.mangle-component (CanonicalName.parts cn₂)))
                        (cong joinUsL' (body-rel (CanonicalName.parts cn₂)))))
    where
      teq : toList (M cn₁) ≡ toList (M cn₂)
      teq = ++-cancelˡ (toList once-prefix) (toList (M cn₁)) (toList (M cn₂))
              (trans (sym (toList-++ once-prefix (M cn₁)))
                     (trans (cong toList eq) (toList-++ once-prefix (M cn₂))))

------------------------------------------------------------------------
-- a part's leading digits: they encode to themselves
------------------------------------------------------------------------

private
  -- a digit is none of the escaped characters, and a symbol character
  zda : ∀ (c : Char) d1 d2 d3 d4 d5 d6 d7 (b : Bool) → isDigit c ≡ true → b ≡ true
      → z-encode-char-aux c d1 d2 d3 d4 d5 d6 d7 b ≡ c ∷ []
  zda c (yes refl) d2 d3 d4 d5 d6 d7 b () _
  zda c (no _) (yes refl) d3 d4 d5 d6 d7 b () _
  zda c (no _) (no _) (yes refl) d4 d5 d6 d7 b () _
  zda c (no _) (no _) (no _) (yes refl) d5 d6 d7 b () _
  zda c (no _) (no _) (no _) (no _) (yes refl) d6 d7 b () _
  zda c (no _) (no _) (no _) (no _) (no _) (yes refl) d7 b () _
  zda c (no _) (no _) (no _) (no _) (no _) (no _) (yes refl) b () _
  zda c (no _) (no _) (no _) (no _) (no _) (no _) (no _) true  _ _ = refl
  zda c (no _) (no _) (no _) (no _) (no _) (no _) (no _) false _ ()

  or3 : ∀ a x y → x ≡ true → (a ∨ (x ∨ y)) ≡ true
  or3 true  x     y _    = refl
  or3 false .true y refl = refl

  zenc-digit : ∀ c → isDigit c ≡ true → z-encode-char c ≡ c ∷ []
  zenc-digit c h = zda c _ _ _ _ _ _ _ (symbol-char? c) h (or3 (isAlpha c) (isDigit c) _ h)

  zencL-digits : ∀ (ds r : List Char) → All IsDigitC ds → zencL (ds Data.List.++ r) ≡ ds Data.List.++ zencL r
  zencL-digits []       r []      = refl
  zencL-digits (c ∷ ds) r (h ∷ a) =
    trans (cong (Data.List._++ zencL (ds Data.List.++ r)) (zenc-digit c h)) (cong (c ∷_) (zencL-digits ds r a))

  -- ★ a part splits into its leading digits and the rest (empty, or led by a non-digit)
  DSplit : List Char → Set
  DSplit cs = Σ (List Char) λ ds → Σ (List Char) λ r → (cs ≡ ds Data.List.++ r) × All IsDigitC ds × HeadNotDigit r

  dsplit : ∀ cs → DSplit cs
  dsplit []       = [] , [] , refl , [] , tt
  dsplit (c ∷ cs) = at (isDigit c) refl
    where
      at : ∀ b → isDigit c ≡ b → DSplit (c ∷ cs)
      at false e = [] , c ∷ cs , refl , [] , e
      at true  e = c ∷ proj₁ s , proj₁ (proj₂ s) , cong (c ∷_) (proj₁ (proj₂ (proj₂ s))) ,
                   e ∷ proj₁ (proj₂ (proj₂ (proj₂ s))) , proj₂ (proj₂ (proj₂ (proj₂ s)))
        where s = dsplit cs

  -- an encoding led by a non-digit is led by a non-digit (an escape by `z`)
  hz : ∀ c (R enc : List Char) → ZClass c enc → isDigit c ≡ false → HeadNotDigit (enc Data.List.++ R)
  hz c R enc (inj₁ (t , refl , _))   _ = refl
  hz c R enc (inj₂ (inj₁ refl))      _ = refl
  hz c R enc (inj₂ (inj₂ (refl , _))) h = h

  hnd-zenc : ∀ (r w : List Char) → HeadNotDigit r → HeadNotDigit w → HeadNotDigit (zencL r Data.List.++ w)
  hnd-zenc []      w _ hw = hw
  hnd-zenc (c ∷ r) w h _  =
    subst HeadNotDigit (sym (++-assoc (z-encode-char c) (zencL r) w)) (hz c (zencL r Data.List.++ w) (z-encode-char c) (zec-class c) h)

  -- what follows a first part: nothing, or `_` and the rest
  Sep : List Char → Set
  Sep []      = ⊤
  Sep (c ∷ _) = c ≡ '_'

  sep-W : ∀ (xs : List String) → Sep (withSep (map mangL (map toList xs)))
  sep-W []      = tt
  sep-W (_ ∷ _) = refl

  hnd-sep : ∀ w → Sep w → HeadNotDigit w
  hnd-sep []      _    = tt
  hnd-sep (c ∷ w) refl = refl

------------------------------------------------------------------------
-- a word's chars hold no `.`
------------------------------------------------------------------------

private
  ∧-l : ∀ a b → T (a ∧ b) → T a
  ∧-l true  b _ = tt
  ∧-l false b ()

  ∧-r : ∀ a b → T (a ∧ b) → T b
  ∧-r true  b t = t
  ∧-r false b ()

  word-nodot : ∀ cs → T (wordCharsB cs) → T (noDotB cs)
  word-nodot []       ()
  word-nodot (c ∷ cs) t = t

  nodot-++ : ∀ (ds r : List Char) → T (noDotB (ds Data.List.++ r)) → T (noDotB r)
  nodot-++ []       r t = t
  nodot-++ (c ∷ ds) r t = nodot-++ ds r (∧-r (not (c ≈ᵇ '.')) (noDotB (ds Data.List.++ r)) t)

------------------------------------------------------------------------
-- reading the block's encoding: `arith`, then `zd`, which only a `.` gives
------------------------------------------------------------------------

private
  -- an encoding meeting a char that is no `z`: it is that char, and the rests agree
  oh : ∀ c (enc R : List Char) h S → ZClass c enc → (h ≡ 'z' → ⊥) → enc Data.List.++ R ≡ h ∷ S → R ≡ S
  oh c enc R h S (inj₁ (t , refl , _))    nz eq = ⊥-elim (nz (sym (proj₁ (∷-injective eq))))
  oh c enc R h S (inj₂ (inj₁ refl))       nz eq = ⊥-elim (nz (sym (proj₁ (∷-injective eq))))
  oh c enc R h S (inj₂ (inj₂ (refl , _))) nz eq = proj₂ (∷-injective eq)

  -- the escape `zd` is a `.`'s
  dot : ∀ c (r : List Char) → unescape 'd' ≡ c → T (noDotB (c ∷ r)) → ⊥
  dot c r refl ()

  gz : ∀ c (r w R enc : List Char) → ZClass c enc → T (noDotB (c ∷ r)) → enc Data.List.++ (zencL r Data.List.++ w) ≡ 'z' ∷ 'd' ∷ R → ⊥
  gz c r w R enc (inj₁ (t , refl , ut , _)) nd refl = dot c r ut nd
  gz c r w R enc (inj₂ (inj₁ refl))         nd ()
  gz c r w R enc (inj₂ (inj₂ (refl , nz)))  nd eq = nz (proj₁ (∷-injective eq))

  -- the leading characters, none `z` or `_`
  Lead : Char → Set
  Lead h = (h ≡ 'z' → ⊥) × (h ≡ '_' → ⊥)

  -- ★ no dot-free chars, then nothing or `_`, encode to `L` (lead chars) then `zd`
  go : ∀ (L r w R : List Char) → All Lead L → T (noDotB r) → Sep w → zencL r Data.List.++ w ≡ L Data.List.++ ('z' ∷ 'd' ∷ R) → ⊥
  go []      []      []      R _              _  _    ()
  go []      []      (c ∷ w) R _              _  refl ()
  go []      (c ∷ r) w       R _              nd _    eq =
    gz c r w R (z-encode-char c) (zec-class c) nd (trans (sym (++-assoc (z-encode-char c) (zencL r) w)) eq)
  go (h ∷ L) []      []      R _              _  _    ()
  go (h ∷ L) []      (c ∷ w) R ((_ , nu) ∷ _) _  refl eq = nu (sym (proj₁ (∷-injective eq)))
  go (h ∷ L) (c ∷ r) w       R ((nz , _) ∷ a) nd s    eq =
    go L r w R a (∧-r (not (c ≈ᵇ '.')) (noDotB r) nd) s
       (oh c (z-encode-char c) (zencL r Data.List.++ w) h _ (zec-class c) nz (trans (sym (++-assoc (z-encode-char c) (zencL r) w)) eq))

  arith-lead : All Lead ('a' ∷ 'r' ∷ 'i' ∷ 't' ∷ 'h' ∷ [])
  arith-lead = ((λ ()) , (λ ())) ∷ ((λ ()) , (λ ())) ∷ ((λ ()) , (λ ())) ∷ ((λ ()) , (λ ())) ∷ ((λ ()) , (λ ())) ∷ []

------------------------------------------------------------------------
-- ★ a word name's symbol is no block's
------------------------------------------------------------------------

word-nb : ∀ (c : CanonicalName) → WordName c → NotBlockSym c
word-nb (canonical []) _ d eq =
  mangL-nonempty {toList ("arith.block." ++ d)} (blk-peel d)
    (sym (trans (body-eq (canonical []) (canonical (("arith.block." ++ d) ∷ [])) eq) (++-identityʳ _)))
word-nb (canonical (x ∷ xs)) w d eq =
  go ('a' ∷ 'r' ∷ 'i' ∷ 't' ∷ 'h' ∷ []) r W _ arith-lead nd (sep-W xs) (trans e2 (cong (λ z → zencL z Data.List.++ []) (blk-chars d)))
  where
    cx = toList x
    bB = toList ("arith.block." ++ d)
    W  = withSep (map mangL (map toList xs))
    sp = dsplit cx
    ds = proj₁ sp
    r  = proj₁ (proj₂ sp)
    ceq : cx ≡ ds Data.List.++ r
    ceq = proj₁ (proj₂ (proj₂ sp))
    zc : zencL cx ≡ ds Data.List.++ zencL r
    zc = trans (cong zencL ceq) (zencL-digits ds r (proj₁ (proj₂ (proj₂ (proj₂ sp)))))
    n = length (zencL cx)
    m = length (zencL bB)
    lhs : (charsInBase 10 n Data.List.++ ds) Data.List.++ (zencL r Data.List.++ W) ≡ mangL cx Data.List.++ W
    lhs = trans (++-assoc (charsInBase 10 n) ds (zencL r Data.List.++ W))
            (trans (cong (charsInBase 10 n Data.List.++_) (sym (++-assoc ds (zencL r) W)))
              (trans (cong (λ z → charsInBase 10 n Data.List.++ (z Data.List.++ W)) (sym zc))
                     (sym (++-assoc (charsInBase 10 n) (zencL cx) W))))
    e1 : (charsInBase 10 n Data.List.++ ds) Data.List.++ (zencL r Data.List.++ W) ≡ charsInBase 10 m Data.List.++ (zencL bB Data.List.++ [])
    e1 = trans lhs (trans (body-eq (canonical (x ∷ xs)) (canonical (("arith.block." ++ d) ∷ [])) eq) (++-assoc (charsInBase 10 m) (zencL bB) []))
    e2 : zencL r Data.List.++ W ≡ zencL bB Data.List.++ []
    e2 = proj₂ (digit-prefix-unique (charsInBase 10 n Data.List.++ ds) (charsInBase 10 m) (zencL r Data.List.++ W) (zencL bB Data.List.++ [])
                  (++⁺ (charsInBase-all-digits n) (proj₁ (proj₂ (proj₂ (proj₂ sp))))) (charsInBase-all-digits m)
                  (hnd-zenc r W (proj₂ (proj₂ (proj₂ (proj₂ sp)))) (hnd-sep W (sep-W xs)))
                  (subst (λ z → HeadNotDigit (z Data.List.++ [])) (sym (proj₂ (blk-zenc d))) refl) e1)
    nd : T (noDotB r)
    nd = nodot-++ ds r (subst (λ z → T (noDotB z)) ceq (word-nodot cx (∧-l (wordB x) (wordsB xs) w)))

------------------------------------------------------------------------
-- ★ the unlinked op's name (`Bridge.IR.Translate.unlinked-i`), and `as-block`
------------------------------------------------------------------------

-- two parts, the block's one
unlinked-nb : NotBlockSym (canonical ("Generators" ∷ "unlinked" ∷ []))
unlinked-nb d eq = two (cong CanonicalName.parts
  (once-symbol-path-injective-peel (canonical ("Generators" ∷ "unlinked" ∷ [])) (canonical (("arith.block." ++ d) ∷ []))
    (('G' , _ , refl , refl) ∷ ('u' , _ , refl , refl) ∷ []) (blk-peel d ∷ []) eq))
  where
    two : ("Generators" ∷ "unlinked" ∷ []) ≡ (("arith.block." ++ d) ∷ []) → ⊥
    two e = tl (proj₂ (∷-injective e))
      where
        tl : ("unlinked" ∷ []) ≡ [] → ⊥
        tl ()

private
  -- an op as its block: a block or a primitive is internal, an external op keeps its name
  at-block : ∀ {A B} (nm : CanonicalName) (s : SigOpSem A B) → (External s → NotBlockSym nm)
           → External (sem-at s (block-of s)) → NotBlockSym (name-at nm (block-of s))
  at-block nm (blockV e eA eB) h ()
  at-block nm (primV p) h e = at-prim (prim-block p) e
    where
      at-prim : (m : Maybe (Lifted _ _)) → External (sem-at (primV p) m) → NotBlockSym (name-at nm m)
      at-prim nothing                 ()
      at-prim (just (lifted e′ eA eB)) ()
  at-block nm ffiV       h e = h e
  at-block nm callsV     h e = h e
  at-block nm (emitsV x) h e = h e
  at-block nm (haltsV x) h e = h e

-- ★ `as-block` keeps an external op's name
ext-as-block : ∀ {A B} (si : SigOpInfo A B) → ExtOK si → ExtOK (as-block si)
ext-as-block si h = at-block (SigOpInfo.name si) (SigOpInfo.sem si) h
