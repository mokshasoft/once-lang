-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Core.Show (was `ShowCore`, T4b) — plan 0.159 T1, a DEBUG PRINT of the linear core
-- (`--vcode --dump-core`): each term as an s-expression of its generators,
-- the program's table (each label's body) and main. Compiler code only, for
-- reading what the bridge and the core passes produce.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.Core.Show (fmt : TargetNum) where

open import Data.Nat using (ℕ)
import Data.Nat.Show
open import Data.List using (List; []; _∷_)
open import Data.String using (String; _++_; intersperse)
open import Once.Spec.Name using (CanonicalName)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (showPath)
open import Once.LinCore.CoreOpt.Rewrite fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-int; sv-op; sev; envOf; isAdd)
import Data.Bool
open import Once.LinCore.Core.FlatTypes using (int; float)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Integer.Show

private
  showℕ : ℕ → String
  showℕ = Data.Nat.Show.show

  nameS : CanonicalName → String
  nameS c = intersperse "." (CanonicalName.parts c)

  sigS : Sig → String
  sigS s = nameS (SigOpInfo.name (Sig.info s))

  labS : ∀ {Γ l σ} → Γ ∋[ l ] σ → String
  labS {l = l} _ = "L" ++ showℕ l

  p1 : String → String → String
  p1 h a = "(" ++ h ++ " " ++ a ++ ")"

  p2 : String → String → String → String
  p2 h a b = "(" ++ h ++ " " ++ a ++ " " ++ b ++ ")"

-- a symbolic value (`CoreOpt.Rewrite.SV`), for reading what the recognisers see
showSV : SV → String
showSV sv-unit       = "()"
showSV (sv-pair a b) = "<" ++ showSV a ++ "," ++ showSV b ++ ">"
showSV (sv-inl a)    = p1 "inl" (showSV a)
showSV (sv-inr a)    = p1 "inr" (showSV a)
showSV (sv-var n)    = "v" ++ showℕ n
showSV (sv-int z)    = Data.Integer.Show.show z
showSV (sv-op s a)   = p1 (sigS s ++ addTag (isAdd s)) (showSV a)
  where
    addTag : Data.Bool.Bool → String
    addTag Data.Bool.true  = "{+}"
    addTag Data.Bool.false = "{not +}"

showMSV : Maybe SV → String
showMSV (just v) = showSV v
showMSV nothing  = "?"

carrierS : LTy → String
carrierS (Bt int)   = "Int"
carrierS (Bt float) = "Float"
carrierS One        = "1"
carrierS (A ⊗t B)   = p2 "*" (carrierS A) (carrierS B)
carrierS (A ⊕t B)   = p2 "+" (carrierS A) (carrierS B)
{-# CATCHALL #-}
carrierS _          = "other"

showLF : LF → String
showLF Idf      = "Id"
showLF Kone     = "1"
showLF Kzero    = "0"
showLF (Kb int)   = "Int"
showLF (Kb float) = "Float"
showLF (Kμ G)   = p1 "μ" (showLF G)
showLF (F ⊕f G) = p2 "+" (showLF F) (showLF G)
showLF (F ⊗f G) = p2 "*" (showLF F) (showLF G)

showTm : ∀ {Γ E A B} → Tm Γ E A B → String
showTm lid            = "id"
showTm (f ∘l g)       = p2 "∘" (showTm f) (showTm g)
showTm (f ⊗l g)       = p2 "⊗" (showTm f) (showTm g)
showTm ρl             = "ρ"
showTm ρl⁻            = "ρ⁻"
showTm lul            = "λu"
showTm lul⁻           = "λu⁻"
showTm lassoc         = "assoc"
showTm lassoc⁻        = "assoc⁻"
showTm lswap          = "swap"
showTm dup            = "dup"
showTm drop           = "drop"
showTm linl           = "inl"
showTm linr           = "inr"
showTm (lcase f g)    = p2 "case" (showTm f) (showTm g)
showTm lzero          = "zero"
showTm ldist          = "dist"
showTm lIn            = "In"
showTm lOutμ          = "Out"
showTm (lcata F {A = A} {E = E} {at = a} owns alg) =
  "(cata@" ++ showPath a ++ " " ++ showLF F ++ " →" ++ carrierS A ++ " [nil: " ++ showMSV (sev alg (envOf E) (sv-inl sv-unit))
  ++ " cons: " ++ showMSV (sev alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))) ++ "] "
  ++ showTm alg ++ ")"
showTm (lcata F {at = a} (borrows _) alg) = p1 ("bcata@" ++ showPath a) (showTm alg)
showTm (lclo F p)     = p1 "clo" (labS p)
showTm (lapp p)       = p1 "app" (labS p)
showTm (lend b)       = p1 "lend" (showTm b)
showTm (blift f)      = p1 "blift" (showTm f)
showTm (bfst f)       = p1 "bfst" (showTm f)
showTm (bsnd f)       = p1 "bsnd" (showTm f)
showTm (bcaseE f g)   = p2 "bcaseE" (showTm f) (showTm g)
showTm (bout f)       = p1 "bout" (showTm f)
showTm bcopy          = "bcopy"
showTm (bapp p)       = p1 "bapp" (labS p)
showTm (llam b _)     = p1 "lam" (showTm b)
showTm (llamω b _)    = p1 "lamω" (showTm b)
showTm lev            = "ev"
showTm bev            = "bev"
showTm (llamωᶜ b _)   = p1 "lamωᶜ" (showTm b)
showTm levω           = "evω"
showTm lunf           = "unf"
showTm lout           = "out"
showTm (lconst v)     = "const"
showTm (lop s)        = p1 "op" (sigS s)
showTm (liter f _)    = p1 "iter" (showTm f)

showBody : ∀ {Γ σ} → Body Γ σ → String
showBody (b1 b _) = p1 "once" (showTm b)
showBody (bω b _) = p1 "many" (showTm b)

-- the table, oldest label first
showDefs : ∀ {Γ} → Defs Γ → String
showDefs ε        = ""
showDefs {Γ ▸ _} (ds ▸ b) = showDefs ds ++ "L" ++ showℕ (len Γ) ++ " = " ++ showBody b ++ "\n"
