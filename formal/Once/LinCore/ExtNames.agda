-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ExtNames — plan 0.159 (D752): ★ THE WORLD'S NAME PREMISE,
-- AND WHAT IT GIVES: AN EXTERNAL OP'S SYMBOL IS NO ARITH BLOCK'S.
--
-- `ExtNames σ`: every name the world's signatures declare is a lexer name
-- (`SymbolInjective.ValidName`: an identifier or an operator name). The
-- prelude's builtins and a module's `primitive` declarations are written
-- by the parser (`Module.entrySig`: `funName`), so at `Certified` it is a
-- parser fact (with `moduleSig m ≡ sig ι`).
--
-- Why this form and not "no name is `arith.block.<d>`": `σ` holds a name as
-- its rendering (`DeclIn σ c A = (showCanonical c , A) ∈ σ`), which forgets
-- the parts (`["a.b"]` and `["a","b"]` render alike), while the symbol
-- reads the parts (`once-symbol-path`). A reserved-string premise does not
-- bound the parts, so it does not decide the symbol; a lexer name does:
--
--   * one part: a lexer name, so its symbol reads it back
--     (`once-symbol-path-injective-peel`), and `arith.block.<d>` is none
--     (its `.` is neither an identifier's character nor, after `a`, an
--     operator's);
--   * several parts: the rendering holds a `.`, so it is an operator name
--     (an identifier has no `.`), so the first part is an operator name or
--     empty, and its mangled form ends before the block's (`peel`;
--     `digit-prefix-unique` for the empty part: `_` is no `a`);
--   * no part: the empty rendering is no lexer name.
--
-- `NotBlockSym n`: `n`'s symbol is no arith block's
-- (`Compile.Emit.block-symbol b = once-symbol-path (canonical
-- [Block.block-name (block-body b)])`, `block-name e = "arith.block." ++
-- block-digest e`). `ExtOK si`: an external op's name is such. It holds of
-- the unlinked op (`FromIR.unlinked-i`) and survives `as-block`.
------------------------------------------------------------------------

module Once.LinCore.ExtNames where

open import Data.Bool using (true; false)
open import Data.Char using (Char)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; length; map)
import Data.List
open import Data.List.Properties using (∷-injective; ++-assoc; ++-cancelˡ)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat.Show using (charsInBase)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String using (String; toList; _++_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Name using (CanonicalName; canonical; module CanonicalName)
open import Once.Spec.Type using (Type)
open import Once.Name using (showCanonical)
open import Once.Contract using (ISig)
open import Once.Postulates using (toList-++)
open import Once.Name.Chars using (isOpNameChar)
open import Once.Target.Symbol using (once-symbol-path; once-prefix)
open import Once.Target.SymbolInjective
  using (ValidName; NameChars; ValidIdentChars; Peel; PeelS; zencL; zencL-vic; mangL; joinUsL'; withSep; peel;
         digit-prefix-unique; charsInBase-all-digits; once-symbol-path-injective-peel; toList-joinUs; body-rel)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; External; blockV; primV; ffiV; callsV; emitsV; haltsV; mk-info'; module SigOpInfo)
open import Once.Arith.SigOp.AsBlock using (as-block; block-of; name-at; sem-at; prim-block)
open import Once.Arith.SigOp.AsBlock using (Lifted; lifted)

------------------------------------------------------------------------
-- ★ the premise, and what an external op's name must be
------------------------------------------------------------------------

-- ★ every name the signatures declare is a lexer name
ExtNames : ISig → Set
ExtNames σ = All (λ e → ValidName (proj₁ e)) σ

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

  -- ★ it is no lexer name: `.` continues no identifier, `a` is no operator character
  blk-chars-invalid : ∀ (r : List Char) → NameChars ('a' ∷ 'r' ∷ 'i' ∷ 't' ∷ 'h' ∷ '.' ∷ r) → ⊥
  blk-chars-invalid r (inj₁ (_ , (_ ∷ _ ∷ _ ∷ _ ∷ () ∷ _)))
  blk-chars-invalid r (inj₂ (() ∷ _))

  blk-invalid : ∀ d → ValidName ("arith.block." ++ d) → ⊥
  blk-invalid d v = blk-chars-invalid _ (subst NameChars (blk-chars d) v)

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
-- ★ a lexer name's symbol is no block's
------------------------------------------------------------------------

private
  -- a rendering with a `.` is no identifier
  ident-dot : ∀ (cs r : List Char) → ValidIdentChars (cs Data.List.++ ('.' ∷ r)) → ⊥
  ident-dot []       r (() , _)
  ident-dot (c ∷ cs) r (_ , a) = dot (++⁻ʳ cs a)
    where
      dot : All _ ('.' ∷ r) → ⊥
      dot (() ∷ _)

  -- several parts, the first an operator name or empty: its mangled form ends before the block's
  multi : ∀ (cx w cb : List Char) → All (λ ch → isOpNameChar ch ≡ true) cx → Peel cb
        → (Σ (List Char) λ t → zencL cb ≡ 'a' ∷ t)
        → mangL cx Data.List.++ ('_' ∷ w) ≡ mangL cb Data.List.++ [] → ⊥
  multi [] w cb _ vb (t , za) eq = under (proj₂ pu)
    where
      eq′ : charsInBase 10 0 Data.List.++ ('_' ∷ w) ≡ charsInBase 10 (length (zencL cb)) Data.List.++ (zencL cb Data.List.++ [])
      eq′ = trans (sym (++-assoc (charsInBase 10 0) [] ('_' ∷ w)))
                  (trans eq (++-assoc (charsInBase 10 (length (zencL cb))) (zencL cb) []))
      pu = digit-prefix-unique (charsInBase 10 0) (charsInBase 10 (length (zencL cb))) ('_' ∷ w) (zencL cb Data.List.++ [])
             (charsInBase-all-digits 0) (charsInBase-all-digits (length (zencL cb))) refl
             (subst (λ z → Once.Target.SymbolInjective.HeadNotDigit (z Data.List.++ [])) (sym za) refl) eq′
      under : ('_' ∷ w) ≡ zencL cb Data.List.++ [] → ⊥
      under e = ua (trans e (cong (Data.List._++ []) za))
        where
          ua : ('_' ∷ w) ≡ ('a' ∷ t Data.List.++ []) → ⊥
          ua ()
  multi (c ∷ cs) w cb op vb _ eq = sep (proj₂ (peel {c ∷ cs} {cb} ('_' ∷ w) [] (zencL-vic {c ∷ cs} (inj₂ op)) vb eq))
    where
      sep : ('_' ∷ w) ≡ [] → ⊥
      sep ()

  -- the first part's characters, from the rendering's
  multi-chars : ∀ (cx r : List Char) → NameChars (cx Data.List.++ ('.' ∷ r)) → All (λ ch → isOpNameChar ch ≡ true) cx
  multi-chars cx r (inj₁ v) = Data.Empty.⊥-elim (ident-dot cx r v)
  multi-chars []       r (inj₂ _) = []
  multi-chars (c ∷ cs) r (inj₂ a) = ++⁻ˡ (c ∷ cs) a

-- ★ a name whose rendering is a lexer name has a symbol no block has
valid-nb : ∀ (c : CanonicalName) → ValidName (showCanonical c) → NotBlockSym c
valid-nb (canonical [])  (inj₁ ())
valid-nb (canonical [])  (inj₂ ())
valid-nb (canonical (x ∷ [])) v d eq =
  blk-invalid d (subst ValidName (proj₁ (∷-injective (cong CanonicalName.parts
    (once-symbol-path-injective-peel (canonical (x ∷ [])) (canonical (("arith.block." ++ d) ∷ []))
      (zencL-vic {toList x} v ∷ []) (blk-peel d ∷ []) eq)))) v)
valid-nb (canonical (x ∷ y ∷ xs)) v d eq =
  multi (toList x) (mangL (toList y) Data.List.++ withSep (map mangL (map toList xs))) (toList ("arith.block." ++ d))
        firstOp (blk-peel d) (blk-zenc d) (body-eq (canonical (x ∷ y ∷ xs)) (canonical (("arith.block." ++ d) ∷ [])) eq)
  where
    r : String
    r = showCanonical (canonical (y ∷ xs))
    v′ : NameChars (toList x Data.List.++ ('.' ∷ toList r))
    v′ = subst NameChars (trans (toList-++ x ("." ++ r)) (cong (toList x Data.List.++_) (toList-++ "." r))) v
    firstOp : All (λ ch → isOpNameChar ch ≡ true) (toList x)
    firstOp = multi-chars (toList x) (toList r) v′

-- ★ a declared name's symbol is no block's
decl-nb : ∀ {σ : ISig} {c : CanonicalName} {A : Type} → ExtNames σ → (showCanonical c , A) ∈ σ → NotBlockSym c
decl-nb {σ} {c} {A} h m = valid-nb c (lookup h m)

------------------------------------------------------------------------
-- ★ the unlinked op's name (`FromIR.unlinked-i`), and `as-block`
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
