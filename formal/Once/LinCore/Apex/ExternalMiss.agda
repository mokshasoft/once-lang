-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.ExternalMiss (was `ExtMissG`, T4b) — plan 0.159 (D752): ★ `ExtMiss` OF ANY IMAGE
-- WHOSE EXTERNAL OPS ARE NAMED NO BLOCK'S SYMBOL, AT ANY ARCH WHOSE
-- TABLE READS ONLY ITS KEYS.
--
--   * `BlockEnvSound A`: what the arch's table finds is under a key
--     (each arch's `CPU.<arch>.block-env-sound`, `Target/<arch>/ExtMissArch`);
--   * `table-keys`: every key of the file's table is a block's symbol
--     (`Backend.file-table`: `dedup-blocks` drops, never adds);
--   * `ext-miss`: an image whose external ops are `ExtOK`
--     (`Bridge.Program.ExternalNames.NotBlockSym`) misses the table at each.
-- Over variables (the arch, the block list, the image): D700.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.Apex.ExternalMiss where

open import Data.Bool using (true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there; satisfied)
open import Data.List.Relation.Unary.Any.Properties using (map⁻)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; instr-sigop)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
import Once.IR.Semantics.Trace as TM
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Once.Arith.Machine.IR using (ArithBlock; module ArithBlock)
open import Once.Compile.Emit using (block-symbol; dedup-go)
open import Once.Arith.SigOp.Block using (block-digest)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
open import Once.LinCore.Bridge.Program.ExternalNames using (ExtOK)

-- ★ what the arch's table finds is under a key
BlockEnvSound : ∀ {o : CanonicalName} {B : Backend} → ArchSim o B → Set
BlockEnvSound {o} {B} A = ∀ (tb : List (String × Backend.Payload B)) (s : String) {pl : Backend.Payload B}
                        → ArchSim.block-env A tb s ≡ just pl → Any (λ x → proj₁ x ≡ s) tb

private
  -- `dedup-go` keeps a subsequence
  dedup-any : ∀ {Q : String × ArithBlock → Set} (seen : List String) (ys : List (String × ArithBlock))
            → Any Q (dedup-go seen ys) → Any Q ys
  dedup-any {Q} seen []             ()
  dedup-any {Q} seen ((s , b) ∷ ys) a = step _ a
    where
      step : ∀ c → Any Q (if c then dedup-go seen ys else ((s , b) ∷ dedup-go (s ∷ seen) ys)) → Any Q ((s , b) ∷ ys)
      step true  a′         = there (dedup-any {Q} seen ys a′)
      step false (here q)   = here q
      step false (there a′) = there (dedup-any {Q} (s ∷ seen) ys a′)

-- ★ every key of the file's table is a block's symbol
table-keys : ∀ {P : Set} (pay : ArithBlock → P) (bs : List ArithBlock) (s : String)
           → Any (λ x → proj₁ x ≡ s) (file-table pay bs) → Σ ArithBlock λ b → block-symbol b ≡ s
table-keys {P} pay bs s a =
  satisfied (map⁻ {f = λ b → block-symbol b , b} {xs = bs}
    (dedup-any {λ sb → proj₁ sb ≡ s} [] (map (λ b → block-symbol b , b) bs)
      (map⁻ {f = λ sb → proj₁ sb , pay (proj₂ sb)} {xs = Once.Compile.Emit.dedup-blocks (map (λ b → block-symbol b , b) bs)} a)))

private
  fetch-∈ : ∀ (FS : FrameSemantics) (xs : AbstractTrace) n {i : AbstractInstr} → FlatMachine.fetch {FS} xs n ≡ just i → i ∈ xs
  fetch-∈ FS []       n       ()
  fetch-∈ FS (x ∷ xs) zero    refl = here refl
  fetch-∈ FS (x ∷ xs) (suc n) e    = there (fetch-∈ FS xs n e)

  miss : ∀ {P : Set} (m : Maybe P) → (∀ p → m ≡ just p → ⊥) → m ≡ nothing
  miss (just p) h = ⊥-elim (h p refl)
  miss nothing  h = refl

-- ★★ an image whose external ops are named no block's symbol misses the file's table at each,
-- and each is declared
ext-miss : ∀ {o : CanonicalName} {B : Backend} (A : ArchSim o B) → BlockEnvSound A → (bs : List ArithBlock) (t : AbstractTrace)
         → (∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ t → ExtOK (TM.Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) si)
         → ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) bs)) t
ext-miss {o} {B} A bes bs t h si k e f =
  (miss (ArchSim.block-env A (file-table (Backend.payload B) bs) (once-symbol-path (SigOpInfo.name si))) hit)
  , proj₂ (h si (fetch-∈ (ArchSim.FS A) t k f) e)
  where
    hit : ∀ p → ArchSim.block-env A (file-table (Backend.payload B) bs) (once-symbol-path (SigOpInfo.name si)) ≡ just p → ⊥
    hit p eq = proj₁ (h si (fetch-∈ (ArchSim.FS A) t k f) e) (block-digest (ArithBlock.block-body (proj₁ key))) (sym (proj₂ key))
      where
        key : Σ ArithBlock λ b → block-symbol b ≡ once-symbol-path (SigOpInfo.name si)
        key = table-keys (Backend.payload B) bs (once-symbol-path (SigOpInfo.name si))
                (bes (file-table (Backend.payload B) bs) (once-symbol-path (SigOpInfo.name si)) eq)
