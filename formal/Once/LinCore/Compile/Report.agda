-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Compile.Report — plan 0.159 T3b S2 (D768; docs/design/t3b/design.md §2.2, §2.3):
-- `--report`, one line per decided fold block of the `--vcode` image.
--
-- The report is not a second walk of the core: it maps the image's own key list (`allK U`, the
-- universe the image is lowered from: `Compile.ImageAndFile.univT`), and each fold key's line is its
-- source path (the key's `at`), its ownership and its verdict, `VCode.Compile.Lower.verdictOf κ`,
-- the very value `blockFun` cases on. So each line is a block the image has, decided as it was
-- (`line-of-key`), and each line comes from such a block (`key-of-line`).
--
-- The text (`reportText`): a header, then the lines sorted bytewise with duplicates removed (copies
-- of a fold, inlined at several uses, give the same line; copies decided differently would each
-- show). Nothing in a line is an internal index, label or digest, and the verdict takes no arch,
-- so the text is the same on every arch.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat using (ℕ)

module Once.LinCore.Compile.Report (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; Σ; ∃)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.String using (String; _++_; _==_; concat)
import Data.String.Properties
open import Relation.Nullary.Decidable.Core using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.SourcePath using (SrcPath; showPath)
open import Once.LinCore.Image.Machine fmt bw using (BSig; Key; kfold; kbfold)
open import Once.LinCore.Image.Universe fmt bw using (Univ; allK; AKey)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (verdictOf)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (Verdict; showVerdict)

------------------------------------------------------------------------
-- 1. Lines, from the image's keys
------------------------------------------------------------------------

data Own : Set where
  owned borrowed : Own

-- one decided fold block: where it came from, whether it owns its input, its verdict
record Line : Set where
  constructor line
  field
    path    : SrcPath
    own     : Own
    verdict : Verdict

-- a fold key's place (`nothing`: not a fold's key)
placeOf : ∀ {σ} → Key σ → Maybe (SrcPath × Own)
placeOf (kfold {at = pa} _ _ _)    = just (pa , owned)
placeOf (kbfold {at = pa} _ _ _ _) = just (pa , borrowed)
{-# CATCHALL #-}
placeOf _                          = nothing

lineOf : Maybe (SrcPath × Own) → Maybe Verdict → Maybe Line
lineOf (just (pa , o)) (just v) = just (line pa o v)
{-# CATCHALL #-}
lineOf _               _        = nothing

-- ★ a key's line: its place and `verdictOf κ`, what `blockFun` decided it by
foldLine : AKey → Maybe Line
foldLine (_ , κ) = lineOf (placeOf κ) (verdictOf κ)

private
  consM : Maybe Line → List Line → List Line
  consM (just l) ls = l ∷ ls
  consM nothing  ls = ls

linesOf : List AKey → List Line
linesOf []       = []
linesOf (k ∷ ks) = consM (foldLine k) (linesOf ks)

-- ★ the report's lines: the image's keys' (in the universe's order)
foldLines : Univ → List Line
foldLines U = linesOf (allK U)

------------------------------------------------------------------------
-- 2. Each fold block gives a line, and each line is a block's
------------------------------------------------------------------------

private
  here-line : ∀ m {l} ls → m ≡ just l → l ∈ consM m ls
  here-line (just l) ls refl = here refl

  there-line : ∀ m {l} ls → l ∈ ls → l ∈ consM m ls
  there-line (just x) ls p = there p
  there-line nothing  ls p = p

linesOf-∈ : ∀ {k l} ks → k ∈ ks → foldLine k ≡ just l → l ∈ linesOf ks
linesOf-∈ (k ∷ ks) (here refl) q = here-line (foldLine k) (linesOf ks) q
linesOf-∈ (k ∷ ks) (there p)   q = there-line (foldLine k) (linesOf ks) (linesOf-∈ ks p q)

-- ★ a key of the image gives its line (for a fold key `foldLine` is `just`, by `refl`)
line-of-key : ∀ (U : Univ) {k l} → k ∈ allK U → foldLine k ≡ just l → l ∈ foldLines U
line-of-key U = linesOf-∈ (allK U)

linesOf-∋ : ∀ {l} ks → l ∈ linesOf ks → ∃ λ k → k ∈ ks × foldLine k ≡ just l
linesOf-∋ {l} (k ∷ ks) p = go (foldLine k) refl p
  where
    go : ∀ m → foldLine k ≡ m → l ∈ consM m (linesOf ks) → ∃ λ k′ → k′ ∈ (k ∷ ks) × foldLine k′ ≡ just l
    go (just x) q (here refl) = k , here refl , q
    go (just x) q (there p′)  = let (k′ , m , e) = linesOf-∋ ks p′ in k′ , there m , e
    go nothing  q p′          = let (k′ , m , e) = linesOf-∋ ks p′ in k′ , there m , e

-- ★ and each line is the line of a key of the image
key-of-line : ∀ (U : Univ) {l} → l ∈ foldLines U → ∃ λ k → k ∈ allK U × foldLine k ≡ just l
key-of-line U = linesOf-∋ (allK U)

------------------------------------------------------------------------
-- 3. The text (design §2.3)
------------------------------------------------------------------------

showOwn : Own → String
showOwn owned    = "owned"
showOwn borrowed = "borrowed"

-- `fold PATH owned|borrowed VERDICT`
showLine : Line → String
showLine (line pa o v) = "fold " ++ showPath pa ++ " " ++ showOwn o ++ " " ++ showVerdict v

private
  -- into a list sorted bytewise (code points: UTF-8's byte order), a duplicate dropped
  insertS : String → List String → List String
  insertS x []       = x ∷ []
  insertS x (y ∷ ys) =
    if x == y then y ∷ ys
    else if isYes (x Data.String.Properties.<? y) then x ∷ y ∷ ys
    else y ∷ insertS x ys

  sortUniq : List String → List String
  sortUniq []       = []
  sortUniq (x ∷ xs) = insertS x (sortUniq xs)

-- ★ the report: a header, then one line per distinct `(path, ownership, verdict)`, sorted
reportText : Univ → String
reportText U = concat ("# once --report 1\n" ∷ map (λ s → s ++ "\n") (sortUniq (map showLine (foldLines U))))
