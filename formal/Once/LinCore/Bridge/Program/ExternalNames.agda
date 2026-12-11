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
-- one part, `arith.block.<d>`, with a `.` in it; the symbol is injective on
-- every name (`SymbolInjective`, D771), so the two differ.
--
--
-- `NotBlockSym n`: `n`'s symbol is no arith block's
-- (`Compile.Emit.block-symbol b = once-symbol-path (canonical
-- [Block.block-name (block-body b)])`, `block-name e = "arith.block." ++
-- block-digest e`). `ExtOK si`: an external op's name is such. It holds of
-- the unlinked op (`Bridge.IR.Translate.unlinked-i`) and survives `as-block`.
------------------------------------------------------------------------

module Once.LinCore.Bridge.Program.ExternalNames where

open import Data.Bool.Base using (true; false; T; _∧_)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (tt)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base using (String; toList; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong; subst)
open import Once.Spec.Name using (CanonicalName; canonical; module CanonicalName)
open import Once.Contract using (ISig)
open import Once.SigOp.Declared using (DeclaredIn; Form)
open import Once.Spec.Type using (Base; ∅ₖ)
open import Once.Name using (showCanonical; WordName; wordB; wordCharsB; noDotB)
open import Once.Postulates using (toList-++)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.SymbolInjective using (once-symbol-path-injective)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; External; blockV; primV; ffiV; callsV; emitsV; haltsV; mk-info'; module SigOpInfo)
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

-- ★ an external op's name is such, and it is declared in the signature `σ` (plan 0.111 S4)
ExtOK : ISig → ∀ {A B} → SigOpInfo A B → Set
ExtOK σ si = External (SigOpInfo.sem si) → NotBlockSym (SigOpInfo.name si) × DeclaredIn σ si

------------------------------------------------------------------------
-- the block's name, as characters
------------------------------------------------------------------------

private
  blk-chars : ∀ d → toList ("arith.block." ++ d) ≡ 'a' ∷ 'r' ∷ 'i' ∷ 't' ∷ 'h' ∷ '.' ∷ 'b' ∷ 'l' ∷ 'o' ∷ 'c' ∷ 'k' ∷ '.' ∷ toList d
  blk-chars d = toList-++ "arith.block." d

  ∧-l : ∀ a b → T (a ∧ b) → T a
  ∧-l true  b _ = tt
  ∧-l false b ()

  word-nodot : ∀ cs → T (wordCharsB cs) → T (noDotB cs)
  word-nodot []       ()
  word-nodot (c ∷ cs) t = t

------------------------------------------------------------------------
-- ★ a word name's symbol is no block's
------------------------------------------------------------------------

word-nb : ∀ (c : CanonicalName) → WordName c → NotBlockSym c
word-nb c w d eq = subst (λ z → T (noDotB z)) (blk-chars d)
  (word-nodot (toList ("arith.block." ++ d))
    (∧-l (wordB ("arith.block." ++ d)) true
      (subst WordName (once-symbol-path-injective c (canonical (("arith.block." ++ d) ∷ [])) eq) w)))

------------------------------------------------------------------------
-- ★ a declared op, and `as-block`
------------------------------------------------------------------------

ext-declared : ∀ {σ : ISig} {A B} {si : SigOpInfo A B} {T} → ((showCanonical (SigOpInfo.name si) , T) ∈ σ) × WordName (SigOpInfo.name si) → Form si T → ExtOK σ si
ext-declared {si = si} (m , w) f _ = word-nb (SigOpInfo.name si) w , (_ , m , w , f)

private
  -- an op as its block: a block or a primitive is internal, an external op is itself
  at-block : ∀ {σ : ISig} {A B} (nm : CanonicalName) (s : SigOpSem A B) (bA : Base ∅ₖ A) (bB : Base ∅ₖ B) → ExtOK σ (mk-info' nm s bA bB)
           → ExtOK σ (as-block (mk-info' nm s bA bB))
  at-block nm (blockV e eA eB) bA bB h ()
  at-block {σ} nm (primV p) bA bB h e = at-prim (prim-block p) e
    where
      at-prim : (m : Maybe (Lifted _ _)) → ExtOK σ (mk-info' (name-at nm m) (sem-at (primV p) m) bA bB)
      at-prim nothing                  ()
      at-prim (just (lifted e′ eA eB)) ()
  at-block nm ffiV       bA bB h e = h e
  at-block nm callsV     bA bB h e = h e
  at-block nm (emitsV x) bA bB h e = h e
  at-block nm (haltsV x) bA bB h e = h e

-- ★ `as-block` keeps an external op
ext-as-block : ∀ {σ : ISig} {A B} (si : SigOpInfo A B) → ExtOK σ si → ExtOK σ (as-block si)
ext-as-block (mk-info' nm s bA bB) h = at-block nm s bA bB h
