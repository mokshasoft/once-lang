-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Lower — plan 0.146 B1.4b (D434/D435): what the lowerings share of the flat
-- machine's names and ops: an op's sigop (`cmpOf`, `opSig`), an answer in memory (`inMem`),
-- a block's name and jump labels (`nameOf`, `jl`, `tl`), a closure's lent entry (`lentW`).
-- (The slot lowering itself — `Lowering`, `Program′` — went with `--slot`, plan 0.159 T5;
-- the register lowering is `VCode.Compile.Lower`.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≡ᵇ_)
open import Data.List using (List; []; _∷_; _++_; concat; length)
open import Data.Bool.ListAction using (any)
import Data.Bool
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Data.List.Membership.Propositional using (_∈_; mapWith∈)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
import Once.Spec.Type as ST
import Once.SigOp.Info
open import Once.Spec.Name using (CanonicalName; canonical)
open import Data.Nat.Show using (charsInBase)
import Data.String
import Data.Char
import Data.Sum
import Once.CCC.Label
open import Once.CCC.Label using (LabelId; mkLabelId; e-fn; e-thunk)
open import Once.Arith.SigOp.Compare using (CmpAt; cmp-of; cmp-block-info)

module Once.LinCore.Lower
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (FTy; Base; Lit)
open Sig using (info; sA)

-- ★ D447: the sigop an op's code runs: its own, or a compare's block
cmpOf : (s : Sig) → Maybe (CmpAt (sA s))
cmpOf s = cmp-of (Once.SigOp.Info.SigOpInfo.sem (info s))

opSig : (s : Sig) → Maybe (CmpAt (sA s)) → Sig
opSig s nothing  = s
opSig s (just o) = sig (cmp-block-info o)

-- ★ D451: an answer in memory: a product's, a sum's (the machine's `in-memory?`)
inMem : ∀ {B} → ST.Base ST.∅ₖ B → Bool
inMem (ST.b-* _ _) = true
inMem (ST.b-+ _ _) = true
{-# CATCHALL #-}
inMem _            = false

-- a SigOp's base type as a flat type (`flat`, under a name no machine module shares)
flatB : ∀ {A} → ST.Base ST.∅ₖ A → FTy Once.LinCore.Core.FlatTypes.Base
flatB = flat

------------------------------------------------------------------------
-- NAMES: a block by its index, its jump labels, its trampoline.
------------------------------------------------------------------------

-- opaque: a name is compared by its index, never by its digits (only `LabelsI.nameF-inj`
-- and `ImageSyms` unfold it); transparent digits are normalised (well-founded digit recursion)
-- whenever a conversion meets two copies of a key's constructors above a name.
-- D466: `once-lincore.b<j>`: `once-lincore` is no source name
-- (an identifier holds no `-`, an operator no letter)
-- (plan 0.159 arm 2 B) the names' families: a block's (`b<j>`), and a loop form's second function (`r<j>`, a name no
-- block has: the tree recursion's own function, D822), and a fold's accumulator entry (`a<j>`: its parameters, then
-- the accumulator; plan 0.159 arm 3, foldl); one family of names, so the symbols' facts are said once
data Fam : Set where
  fam-b fam-r fam-a : Fam

famC : Fam → Data.Char.Char
famC fam-b = 'b'
famC fam-r = 'r'
famC fam-a = 'a'

opaque
  nameF : Fam → ℕ → CanonicalName
  nameF φ j = canonical ("once-lincore" ∷ Data.String.fromList (famC φ ∷ charsInBase 10 j) ∷ [])

nameOf nameR nameA : ℕ → CanonicalName
nameOf = nameF fam-b
nameR  = nameF fam-r
nameA  = nameF fam-a

jl : ℕ → ℕ → LabelId
jl j m = mkLabelId (nameOf j) [] (suc m)

tl : ℕ → LabelId
tl j = mkLabelId (nameOf j) [] 0

-- ★ (plan 0.159 arm 2 B) an entry the image names: a function of either family (`nameF`), or a block's trampoline
EntName : Once.CCC.Label.EntryId → Set
EntName e = Σ ℕ λ j → (Σ Fam λ φ → e ≡ e-fn (nameF φ j)) Data.Sum.⊎ e ≡ e-thunk (tl j)

-- a member's index
idx : ∀ {A : Set} {x : A} {xs} → x ∈ xs → ℕ
idx (here _)  = 0
idx (there p) = suc (idx p)

-- ★ D498: a many-use closure's word 1: its lent entry's index where its type is lent-called
-- (else any index: never dispatched through)
lentW : ∀ {A : Set} {x : A} {xs} (b : Bool) → (b ≡ true → x ∈ xs) → ℕ → ℕ
lentW true  k d = idx (k refl)
lentW false k d = d

lentW-eq : ∀ {A : Set} {x : A} {xs} (b : Bool) (k : b ≡ true → x ∈ xs) d (e : b ≡ true) → lentW b k d ≡ idx (k e)
lentW-eq true k d refl = refl
