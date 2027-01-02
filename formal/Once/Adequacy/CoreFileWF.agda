-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CoreFileWF — plan 0.146 B1.7 step 3 (D466): ★ A BACKEND'S
-- FILE OF AN IMAGE IS WELL-FORMED when the image's symbols are.
--
-- Each arch's file of an image (`Target.<Arch>.Backend.file`: the image's
-- code from its entry, its blocks' table, its externs) defines `once_main`,
-- the image's labels and the blocks' symbols, and references the image's
-- (`<Arch>.FileSymbols`). So `AsmWF` is the image's facts: its definitions
-- once each, its references among them or the externs, every symbol one `as`
-- reads (`ImageValid`). The linear core's image meets them (`ImageSyms`).
------------------------------------------------------------------------

module Once.Adequacy.CoreFileWF where

open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.AllPairs using ([])
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Once.CCC.Codegen.ImageExterns using (Defs)
open import Once.Target.AsmSymbol using (AsmSym)
open import Once.Arith.Machine.IR using (ArithBlock)
open import Once.CCC.Machine.SMCore
open import Once.Adequacy.ImageValid using (adefs-asm; block-syms-asm; entry-asm)

-- (used by each arch's file, `CoreFileWF.<Arch>`)
map-fst : ∀ {A B D : Set} (f : A × B → D) (xs : List (A × B))
        → map proj₁ (map (λ sb → proj₁ sb , f sb) xs) ≡ map proj₁ xs
map-fst f []       = refl
map-fst f (x ∷ xs) = cong (proj₁ x ∷_) (map-fst f xs)


-- the defined symbols are `as`'s
defs-asm : ∀ (t : AbstractTrace) (bs : List ArithBlock) → All AsmSym (Defs t bs)
defs-asm t bs = entry-asm ∷ record-asm ∷ ++⁺ (adefs-asm t) (block-syms-asm bs)
  where
    -- D472: `once_alloc_record`, the program's allocator record
    record-asm : AsmSym "once_alloc_record"
    record-asm = (tt , tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ [])
