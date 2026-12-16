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

open import Data.Nat using (ℕ; _∸_)
open import Data.Product using (_×_; _,_)
import Data.Nat.Show
open import Data.List using (List; []; _∷_)
open import Data.String using (String; _++_; intersperse)
open import Once.Spec.Name using (CanonicalName)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (showPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app; envOf; nf; cap)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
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

-- a symbolic value (`CoreOpt.Normalise.SV`), for reading what the recognisers see
showSV : SV → String
showSV sv-unit       = "()"
showSV (sv-pair a b) = "<" ++ showSV a ++ "," ++ showSV b ++ ">"
showSV (sv-inl a)    = p1 "inl" (showSV a)
showSV (sv-inr a)    = p1 "inr" (showSV a)
showSV (sv-var n)    = "v" ++ showℕ n
showSV sv-hidden     = "?"
showSV (sv-lit {int} z)   = Data.Integer.Show.show z
showSV (sv-lit {float} d) = "float"
showSV (sv-lam1 _ _ a)  = p1 "lam" (showSV a)
showSV (sv-lamω _ _ a)  = p1 "lamω" (showSV a)
showSV (sv-lamωᶜ _ _ a) = p1 "lamωᶜ" (showSV a)
showSV (sv-ct a)     = p1 "clo" (showSV a)
showSV (sv-in a)     = p1 "in" (showSV a)
showSV (sv-cond c a b) = p1 "cond" (showSV c Data.String.++ " ? " Data.String.++ showSV a Data.String.++ " : " Data.String.++ showSV b)
showSV (sv-app k a)  = p1 ("v" ++ showℕ k) (showSV a)
showSV (sv-op s a)   = p1 (sigS s ++ addTag (isAdd s)) (showSV a)
  where
    addTag : Data.Bool.Bool → String
    addTag Data.Bool.true  = "{+}"
    addTag Data.Bool.false = "{not +}"

-- a normal form, with the steps it took
showNF : Maybe (ℕ × SV) → String
showNF (just (left , v)) = showSV v ++ " (" ++ showℕ (cap ∸ left) ++ " steps)"
showNF nothing           = "?"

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

showTm : ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → String
showTm ds lid            = "id"
showTm ds (f ∘l g)       = p2 "∘" (showTm ds f) (showTm ds g)
showTm ds (f ⊗l g)       = p2 "⊗" (showTm ds f) (showTm ds g)
showTm ds ρl             = "ρ"
showTm ds ρl⁻            = "ρ⁻"
showTm ds lul            = "λu"
showTm ds lul⁻           = "λu⁻"
showTm ds lassoc         = "assoc"
showTm ds lassoc⁻        = "assoc⁻"
showTm ds lswap          = "swap"
showTm ds dup            = "dup"
showTm ds drop           = "drop"
showTm ds linl           = "inl"
showTm ds linr           = "inr"
showTm ds (lcase f g)    = p2 "case" (showTm ds f) (showTm ds g)
showTm ds lzero          = "zero"
showTm ds ldist          = "dist"
showTm ds lIn            = "In"
showTm ds lOutμ          = "Out"
showTm ds (lcata F {A = A} {E = E} {at = a} owns alg) =
  "(cata@" ++ showPath a ++ " " ++ showLF F ++ " →" ++ carrierS A ++ " [nil: " ++ showNF (nf cap ds alg (envOf E) (sv-inl sv-unit) cap)
  ++ " cons: " ++ showNF (nf cap ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) cap) ++ "] "
  ++ showTm ds alg ++ ")"
showTm ds (lcata F {at = a} (borrows _) alg) = p1 ("bcata@" ++ showPath a) (showTm ds alg)
showTm ds (lclo F p)     = p1 "clo" (labS p)
showTm ds (lapp p)       = p1 "app" (labS p)
showTm ds (lend b)       = p1 "lend" (showTm ds b)
showTm ds (blift f)      = p1 "blift" (showTm ds f)
showTm ds (bfst f)       = p1 "bfst" (showTm ds f)
showTm ds (bsnd f)       = p1 "bsnd" (showTm ds f)
showTm ds (bcaseE f g)   = p2 "bcaseE" (showTm ds f) (showTm ds g)
showTm ds (bout f)       = p1 "bout" (showTm ds f)
showTm ds bcopy          = "bcopy"
showTm ds (bapp p)       = p1 "bapp" (labS p)
showTm ds (llam b _)     = p1 "lam" (showTm ds b)
showTm ds (llamω b _)    = p1 "lamω" (showTm ds b)
showTm ds lev            = "ev"
showTm ds bev            = "bev"
showTm ds (llamωᶜ b _)   = p1 "lamωᶜ" (showTm ds b)
showTm ds levω           = "evω"
showTm ds lunf           = "unf"
showTm ds lout           = "out"
showTm ds (lconst v)     = "const"
showTm ds (lop s)        = p1 "op" (sigS s)
showTm ds (liter f _)    = p1 "iter" (showTm ds f)

showBody : ∀ {Γ σ} → Defs Γ → Body Γ σ → String
showBody ds (b1 b _) = p1 "once" (showTm ds b)
showBody ds (bω b _) = p1 "many" (showTm ds b)

-- the table, oldest label first
showDefs : ∀ {Γ} → Defs Γ → String
showDefs ε        = ""
showDefs {Γ ▸ _} (ds ▸ b) = showDefs ds ++ "L" ++ showℕ (len Γ) ++ " = " ++ showBody ds b ++ "\n"
