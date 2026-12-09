-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ImageUnique — plan 0.107 §8 step 4: EVERY SYMBOL A FILE
-- DEFINES IS DEFINED ONCE (`AsmWF.defined-once`).
--
-- Were `ImageWF.prog-unique` / `lib-unique`, postulates (master's image, deleted with it in plan
-- 0.146 step 4, D467: the linear core's image is `LinCore.ImageSyms`). What is left is generic: the
-- defined labels of a trace, the table's names, the arith blocks' symbols. The argument was:
--   * the image's definitions are the `labelSym` of its defined LABELS;
--   * a label's `key` — a counter label's index, a function entry's symbol —
--     is recovered from its symbol (`LabelSymbols.sym-key`), so distinct keys
--     mean distinct symbols;
--   * the counter labels are pairwise distinct: each unit's by
--     `CLabelsUnique.frag`, across units by their disjoint counter windows;
--   * the function entries are the table's, whose symbols the extractor's guard
--     keeps distinct (`NameClash.program-no-clash`), and no unit defines one
--     (`CLabelsUnique.frag-nf`);
--   * the entry (`once_main`) and the arith blocks are separated from all of these
--     by their characters.
-- The labels and the characters are the back end's (`Adequacy.ImageLabelsDistinct`, plan 0.159
-- T4b); the table's names, the extractor's, are here.
------------------------------------------------------------------------

module Once.Adequacy.ImageUnique where

open import Data.List using (List; []; _∷_; _++_; map)
import Data.List
import Data.List.Relation.Unary.All
import Data.String
import Data.Nat
import Once.Arith.Machine.IR
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_) renaming ()
open import Data.List.Relation.Unary.All.Properties using () renaming (++⁺ to All-++⁺)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat using (ℕ)
import Data.Maybe
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Once.Spec.Name using (CanonicalName; canonical)
open import Once.CCC.Label using (Label; once; callee; e-thunk; e-fn; labelSym; LabelId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Codegen.ImageSymbols using (instr-defs; adefs)
open import Once.CCC.Codegen.LabelDefs using (Dst; clab-of; cl-at; clabs; fdef-of; fdefs)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Adequacy.LabelSymbols using (key; DefL; d-once; d-callee; keys→syms)
open import Data.Nat using (suc; _≤_)
open import Once.Denotation.Program using (IRFun; IRProgram)
open Once.Denotation.Program.IRFun using (fbody; fname)

------------------------------------------------------------------------
-- The table's entries: distinct symbols, each an identifier's (D249 guard).
------------------------------------------------------------------------

open import Data.Bool using (Bool; true; false; if_then_else_)
import Data.Bool

open import Data.Maybe using (nothing)
open import Data.List using (reverse)
open import Data.List.Properties using (unfold-reverse)
open import Data.List.Relation.Unary.AllPairs.Properties using () renaming (++⁺ to AP-++⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.Any.Properties
open import Once.Parser using (extractFunctions-go; funsOf; emittedNames)
open import Once.Parser.Module.Core using (Resolved; resolved)
open import Once.Spec.Surface.Syntax using (mkModule)
open import Once.Target.Symbol using (once-symbol-own)
open import Once.Target.SymbolInjective using (ValidName)
open import Once.Adequacy.NameClash using (guard-true; namesDistinct-sound; allValidNameB-sound; map-allpairs-own; ce-syms; ∧-elimˡ; ∧-elimʳ)
import Once.Compile as C
import Once.Compile.Emit as Emit
import Once.IR as IR
import Once.Parser as Parser

record TableNames (T : List IRFun) : Set where
  field
    names : List String
    syms≡ : Data.List.map (λ e → once-symbol-path (fname e)) T ≡ reverse (Data.List.map once-symbol-own names)
    dist  : AllPairs _≢_ (Data.List.map once-symbol-own names)
    valid : All ValidName names

private
  sym-of : IRFun → String
  sym-of e = once-symbol-path (fname e)

  tbl-go : ∀ (cfs : List C.CompiledFun) (acc : List IRFun)
         → Data.List.map sym-of (C.tableOf-go cfs acc) ≡ reverse (C.emittedSyms cfs) ++ Data.List.map sym-of acc
  tbl-go []         acc = refl
  tbl-go (cf ∷ cfs) acc =
    trans (tbl-go cfs (C.irFunOf cf ∷ acc))
      (trans (sym (++-assoc (reverse (C.emittedSyms cfs)) (once-symbol-path (C.CompiledFun.cfName cf) ∷ []) _))
             (cong (_++ Data.List.map sym-of acc) (sym (unfold-reverse _ (C.emittedSyms cfs)))))

  no-names : TableNames []
  no-names = record { names = [] ; syms≡ = refl ; dist = [] ; valid = [] }

-- At either build: the optimizer keeps every function's name (plan 0.39).
table-names-at : ∀ (doOpt : Bool) (m : Resolved) → TableNames (C.tableOfResult (C.compileResolvedModule IR.Heap doOpt m))
table-names-at doOpt (resolved (mkModule ds) is) with Parser.extractFunctions (resolved (mkModule ds) is) in efeq
... | inj₁ _ = no-names
... | inj₂ es with C.compileEntries IR.Heap doOpt C.emptyCScope es in caeq
...   | inj₁ _ = no-names
...   | inj₂ cfs = record
        { names = emittedNames (funsOf es)
        ; syms≡ = trans (trans (tbl-go cfs []) (++-identityʳ _)) (cong reverse (ce-syms doOpt C.emptyCScope es cfs caeq))
        ; dist  = map-allpairs-own _ (namesDistinct-sound _ (∧-elimˡ guard)) (allValidNameB-sound _ (∧-elimʳ guard))
        ; valid = allValidNameB-sound _ (∧-elimʳ guard)
        }
  where
    guard = guard-true (Parser.thenExtract (Parser.sigsAdjacent ds nothing) (extractFunctions-go (Parser.sigsFirst ds is) nothing)) efeq

table-names : ∀ (m : Resolved) → TableNames (C.moduleTable m)
table-names = table-names-at false

-- distinctness survives reversal
ap-reverse : ∀ {xs : List String} → AllPairs _≢_ xs → AllPairs _≢_ (reverse xs)
ap-reverse {[]}     []         = []
ap-reverse {x ∷ xs} (px ∷ pxs) =
  subst (AllPairs _≢_) (sym (unfold-reverse x xs))
    (AP-++⁺ (ap-reverse pxs) ([] ∷ []) (rev-all (Data.List.Relation.Unary.All.map (λ ne eq → ne (sym eq)) px)))
  where
    rev-all : ∀ {ys : List String} → All (_≢ x) ys → All (λ y → All (y ≢_) (x ∷ [])) (reverse ys)
    rev-all {ys} a = Data.List.Relation.Unary.All.tabulate
      (λ {y} y∈ → (λ eq → Data.List.Relation.Unary.All.lookup a (rev-∈ y∈) eq) ∷ [])
      where
        rev-∈ : ∀ {y} → y ∈ reverse ys → y ∈ ys
        rev-∈ = Data.List.Relation.Unary.Any.Properties.reverse⁻

------------------------------------------------------------------------
-- plan 0.135 S3: THE TABLE'S NAMES ARE DISTINCT (`LinkedProgram`'s last
-- component, what `find-fn` resolving a linked call to ITS entry needs). The
-- symbols are distinct (the extractor guard), and equal names give equal
-- symbols. At either build: the optimizer keeps every function's name.
------------------------------------------------------------------------

open import Once.Denotation.Program using (NamesDistinct)

private
  ap-unmap : ∀ {xs : List IRFun}
           → AllPairs _≢_ (Data.List.map (λ e → once-symbol-path (fname e)) xs)
           → NamesDistinct xs
  ap-unmap {[]}     []         = []
  ap-unmap {x ∷ xs} (px ∷ pxs) = all-un xs px ∷ ap-unmap pxs
    where
      all-un : ∀ (ys : List IRFun) → All (once-symbol-path (fname x) ≢_) (Data.List.map (λ e → once-symbol-path (fname e)) ys)
             → All (λ y → fname x ≢ fname y) ys
      all-un []       []       = []
      all-un (y ∷ ys) (n ∷ ns) = (λ eq → n (cong once-symbol-path eq)) ∷ all-un ys ns

names-distinct-at : ∀ (T : List IRFun) → TableNames T → NamesDistinct T
names-distinct-at T tn =
  ap-unmap (subst (AllPairs _≢_) (sym (TableNames.syms≡ tn)) (ap-reverse (TableNames.dist tn)))

table-names-distinct : ∀ (m : Resolved) → NamesDistinct (C.moduleTable m)
table-names-distinct m = names-distinct-at (C.moduleTable m) (table-names m)
