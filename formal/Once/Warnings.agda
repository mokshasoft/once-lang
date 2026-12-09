-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Warnings — THE WARNING CHANNEL (plan 0.74 K4, D116)
--
-- Once had none, and its absence is why the interim rejection existed: with
-- no way to SAY "this rounded", the only honest thing left was to refuse.
-- K3 removed the refusal; this is what replaces it.
--
-- A PURE QUERY, NOT AN EFFECT. `roundingWarnings arch m` is a function of the
-- parsed module and the target — it is not threaded through `compile` and it
-- does not appear in `correct`. Warnings do not change what is compiled, so
-- they must not change the pipeline's type; keeping them a separate
-- observation is precisely what stops them leaking into the theorem.
--
-- THE WARNING CARRIES THE ERROR, EXACTLY. Both sides are exact — the literal
-- is a `Decimal` and the stored value is `m · 2^E` — so their difference is an
-- exact rational and no floating point is involved in computing it. That is
-- why `Warning`'s constructors carry NUMBERS rather than a rendered `String`:
-- a message is a projection, and a projection is not checkable. `TypeError`
-- already works this way (`FloatNotRepresentable` carries the decimal "so the
-- message can quote it back"), and this mirrors it deliberately.
--
-- IT REPLACES A DEAD ERROR. `TypeError.FloatNotRepresentable (int frac flen)`
-- is now unreachable — K3 made every float literal well-typed. `FloatRounded`
-- carries those same three fields plus the figures: what used to abort the
-- compile now reports.
--
-- IT SAYS WHERE. `at` is the literal's source offset, read from the lexer's
-- `TFloat` (plan 0.122). "Some literal somewhere was rounded" is
-- nearly useless in a large module, and a warning that cannot be located is a
-- warning that gets ignored — which is how a warning channel dies.
--
-- The offset is DIAGNOSTIC METADATA and goes no further than this: the parser
-- drops it, so it never reaches the syntax tree, the IR, the machine or any
-- correspondence proof. A position cannot change what is compiled, and
-- the fact that it stops here is what says so.
------------------------------------------------------------------------

module Once.Warnings where

open import Data.Nat as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_)
open import Data.Nat.Show using () renaming (show to showNat)
open import Data.Integer using (ℤ; +_; -[1+_])
import Data.Integer as ℤ
open import Data.Integer.Show using () renaming (show to showℤ)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Bool using (Bool; true; false)
open import Data.String using (String; length) renaming (_++_ to _<>_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Once.Target.Arch using (Arch; arch-float-format)
open import Once.Spec.Float.Dyadic using (FloatFormat; binary32; binary64)
open import Once.Spec.Float.Decimal using (roundDec)
open import Once.Spec.Float.Value using (pos; FloatVal; fv-zero; fv-num; fv-inf; fv-nan; odd; quantum)
open import Once.Spec.Float.Dyadic using (bitLen)
open import Once.Float.Word using (round)
open import Once.Parser.Token using (Token; TFloat)
open import Once.Parser.Lexer using (tokenize)
open import Data.String using (toList)
open import Once.Compile using (silentRoundDefs; floatIdentityEqDefs)
open import Once.Parser.Module.Core using (Resolved)
import Once.CompileSrc
import Once.Compile.Source
import Once.IR
import Once.Target.Arch
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Bridge.Program.Build
import Data.Sum
import Data.List
open import Once.Spec.Float.Decimal using (signedDecimal)
open import Once.Spec.Surface.Syntax using (Module; mkModule; Decl; DTypeSig; DFunDef; DSignature; DTypeAlias; DImport)

------------------------------------------------------------------------
-- An exact rational, unnormalised
--
-- `num / den`. No `gcd`, because nothing here needs a canonical form — the
-- figures are reported, not compared. Unnormalised and EXACT beats normalised
-- and approximate: the point of the payload change was that this difference
-- can be computed without floating point at all.
------------------------------------------------------------------------

record ExactQ : Set where
  constructor _/Q_
  field
    num : ℤ
    den : ℕ

open ExactQ

------------------------------------------------------------------------
-- The warnings
------------------------------------------------------------------------

data Warning : Set where
  -- The literal was stored inexactly. Carries the digits AS WRITTEN (the
  -- dead `FloatNotRepresentable`'s three fields), the pattern actually
  -- emitted, and the error BOTH ways.
  --
  -- BOTH, and absolute FIRST, deliberately. Here is `3.1` at three formats:
  --
  --     binary64   3.1                    +8.9e-17   +0.2 ulp
  --     binary32   3.0999999046325684     −9.5e-08   −0.4 ulp
  --     4-bit sig  3.0                    −0.1       −0.4 ulp
  --
  -- The ulp figure is ~0.4 in all three. A ulp-ONLY warning would hide the
  -- one case a warning exists for — a 3% error on a narrow target.
  FloatRounded : (int frac flen : ℕ) (at : ℕ) (stored : ℕ) (absErr ulps : ExactQ) → Warning

  -- Too large for the format: stored as ±∞ (plan 0.74 K2).
  FloatOverflow : (int frac flen : ℕ) (at : ℕ) → Warning

  -- Too small: below half the least subnormal, so stored as zero — every
  -- digit lost, which is why it is its own constructor rather than a
  -- `FloatRounded` with a 100% error.
  FloatUnderflow : (int frac flen : ℕ) (at : ℕ) → Warning
  -- plan 0.119 D5 (GOAL.md): a loop in definition `fn` runs a round that
  -- performs no event (`Once.Surface.LoopWarn`) — correct, and silent forever
  -- if it never ends.
  SilentRound : (fn : String) → Warning
  -- plan 0.150 step 5: definition `fn` applies `==` or `!=` at `Float`
  -- directly. That is identity (`NaN == NaN`, `-0.0 != 0.0`); IEEE equality
  -- is the dotted `==.` / `!=.`. Not raised through a generic definition.
  FloatIdentityEq : (fn : String) → Warning

------------------------------------------------------------------------
-- Classifying one literal
------------------------------------------------------------------------

-- | `max 0 E` and `max 0 (−E)`. Exactly one is non-zero, and together they
-- write `2^E` as `2^posPart / 2^negPart` without needing a signed power.
posPart negPart : ℤ → ℕ
posPart (+ n)      = n
posPart -[1+ _ ]   = 0
negPart (+ _)      = 0
negPart -[1+ n ]   = suc n

-- | The error of storing `sig/10^l` as `M · 2^e`, absolute and in ulps of the
-- format at the stored value (`2^u`, `u` its quantum).
--
--   stored − literal  =  (M·2^p·10^l − sig·2^q) / (10^l·2^q)      p,q the parts of e
--   ulps              =  that / 2^u
--
-- Same numerator both times — only the denominator differs — which is what
-- makes "absolute or ulps" a presentation choice rather than two computations.
perUlp : ExactQ → ℤ → ExactQ
perUlp (n /Q d) (+ a)    = n /Q (d * 2 ^ a)
perUlp (n /Q d) -[1+ b ] = (n ℤ.* (+ (2 ^ suc b))) /Q d

errorOf : (sig l M : ℕ) (e u : ℤ) → ExactQ × ExactQ
errorOf sig l M e u = absE , perUlp absE u
  where
    p = posPart e
    q = negPart e
    absE : ExactQ
    absE = ((+ (M * 2 ^ p * 10 ^ l)) ℤ.- (+ (sig * 2 ^ q))) /Q (10 ^ l * 2 ^ q)

-- | The warning this literal deserves at this format, if any.
--
-- `nothing` means STORED EXACTLY — the common case, and it must stay silent or
-- the channel is noise. An exactly-representable literal has a zero error
-- numerator, and that is the test.
warn-exact : ℕ → ℕ → ℕ → ℕ → FloatFormat → ExactQ → ExactQ → Maybe Warning
warn-exact i f l at F ((+ zero) /Q _) u = nothing            -- exact: say nothing
{-# CATCHALL #-}
warn-exact i f l at F a               u =
  just (FloatRounded i f l at (round F (signedDecimal pos i f l)) a u)

warn-under : ℕ → ℕ → ℕ → ℕ → ℕ → Maybe Warning
warn-under i f l at zero    = nothing                        -- 0.0 IS exactly 0.0
warn-under i f l at (suc _) = just (FloatUnderflow i f l at)

-- | By the value the literal rounds to (plan 0.150: a level-2 value).
warn-val : FloatFormat → ℕ → ℕ → ℕ → ℕ → FloatVal → Maybe Warning
warn-val F i f l at (fv-inf _)     = just (FloatOverflow i f l at)
warn-val F i f l at fv-nan         = nothing                 -- no literal is a NaN
warn-val F i f l at (fv-zero _)    = warn-under i f l at (i * 10 ^ l + f)
warn-val F i f l at (fv-num _ m e) =
  warn-exact i f l at F (proj₁ er) (proj₂ er)
  where
    er = errorOf (i * 10 ^ l + f) l (odd m) e
                 (quantum F (e ℤ.+ (+ (bitLen (odd m) ∸ 1))))

floatWarning : FloatFormat → ℕ → ℕ → ℕ → ℕ → Maybe Warning
floatWarning F i f l at = warn-val F i f l at (roundDec F (signedDecimal pos i f l))

------------------------------------------------------------------------
-- The literals of a source
------------------------------------------------------------------------

-- The float literals are the tokens: a literal's offset is where the lexer
-- found it, and the syntax tree does not carry it (plan 0.122: the compiler's
-- expressions are the Spec's). Every float literal of the module is a
-- `TFloat` of its source, in order. A negated literal is the token after the
-- `-`; every figure the warning carries is unaffected by the sign (`round`
-- splits into `signBit (sig d)` and `∣ sig d ∣`).
tokenFloatLits : List Token → List (ℕ × ℕ × ℕ × ℕ)
tokenFloatLits []                    = []
tokenFloatLits (TFloat i f l p ∷ ts) = (i , f , l , p) ∷ tokenFloatLits ts
{-# CATCHALL #-}
tokenFloatLits (_ ∷ ts)              = tokenFloatLits ts

-- | THE query. A function of the source's tokens and the target, and of nothing else.
roundingWarnings : Arch → List Token → List Warning
roundingWarnings arch ts = go (tokenFloatLits ts)
  where
    F = arch-float-format arch
    go : List (ℕ × ℕ × ℕ × ℕ) → List Warning
    go [] = []
    go ((i , f , l , p) ∷ rest) = keep (floatWarning F i f l p)
      where
        keep : Maybe Warning → List Warning
        keep nothing  = go rest
        keep (just w) = w ∷ go rest

------------------------------------------------------------------------
-- PINNED
--
-- The figures are the whole point of this module, so they are checked against
-- errors computed elsewhere (Python `fractions`, exact rational arithmetic).
-- `refl` decides them by evaluation.
--
-- The fractions are UNNORMALISED here, so a pin states the numerator and the
-- denominator this computation actually produces; the VALUE is what was
-- checked externally.
------------------------------------------------------------------------

private
  -- 3.1 at binary64: stored slightly HIGH. `2 / (10·2^51)` is
  -- `1/11258999068426240` ≈ +8.9e-17, and `2·2^51 / (10·2^51)` is +0.2 ulp —
  -- both exactly the figures in this plan's own table (checked with Python's
  -- `fractions`), computed here without any floating point at all.
  _ : floatWarning binary64 3 1 1 0
        ≡ just (FloatRounded 3 1 1 0 (round binary64 (signedDecimal pos 3 1 1))
                             ((+ 2) /Q (10 ^ 1 * 2 ^ 51))
                             (((+ 2) ℤ.* (+ (2 ^ 51))) /Q (10 ^ 1 * 2 ^ 51)))
  _ = refl

  -- …and at binary32 it is stored LOW, and the SIGN says so. `−2/(10·2^21)`
  -- is `−1/10485760` ≈ −9.5e-08, and `−2·2^22/(10·2^21)` is −0.4 ulp — again
  -- the table's own figures.
  --
  -- THIS PAIR IS THE ARGUMENT FOR REPORTING BOTH. The ulp figure is 0.2 and
  -- 0.4 — same order — while the absolute error differs by nine orders of
  -- magnitude. On a narrow enough format the ulps stay ~0.4 while the absolute
  -- error reaches 3%, and a ulp-only warning would report the harmless case
  -- and the catastrophic one identically.
  _ : floatWarning binary32 3 1 1 0
        ≡ just (FloatRounded 3 1 1 0 (round binary32 (signedDecimal pos 3 1 1))
                             (-[1+ 1 ] /Q (10 ^ 1 * 2 ^ 21))
                             ((-[1+ 1 ] ℤ.* (+ (2 ^ 22))) /Q (10 ^ 1 * 2 ^ 21)))
  _ = refl

  -- An exactly-representable literal is SILENT at both formats. If this ever
  -- returns a warning the channel has become noise, which is the failure mode
  -- a warning system dies of.
  _ : floatWarning binary64 5 0 1 0 ≡ nothing
  _ = refl

  _ : floatWarning binary32 5 0 1 0 ≡ nothing
  _ = refl

  _ : floatWarning binary64 2 75 2 0 ≡ nothing
  _ = refl

  -- 0.0 is exactly 0.0 — the underflow branch must not fire on it.
  _ : floatWarning binary32 0 0 1 0 ≡ nothing
  _ = refl

  -- 16777217 is exact at binary64 and ROUNDED at binary32 — the literal K3
  -- stopped rejecting. Silent on one target, a warning on the other, which is
  -- the whole reason the query takes an `Arch`.
  _ : floatWarning binary64 16777217 0 1 0 ≡ nothing
  _ = refl

  -- Past the largest binary32 (≈ 3.4e38): ∞, and said so.
  _ : floatWarning binary32 400000000000000000000000000000000000000 0 1 0
        ≡ just (FloatOverflow 400000000000000000000000000000000000000 0 1 0)
  _ = refl

  -- Below half the least binary32 subnormal (≈ 1.4e-45): zero, and said so;
  -- 1e-46 has 46 fraction digits.
  _ : floatWarning binary32 0 1 46 0 ≡ just (FloatUnderflow 0 1 46 0)
  _ = refl

  -- THE POSITION SURVIVES THE WALK. `3.14` at offset 42 is reported AT 42 —
  -- the whole point of the lexer/parser threading.
  _ : tokenFloatLits (TFloat 3 14 2 42 ∷ []) ≡ (3 , 14 , 2 , 42) ∷ []
  _ = refl

  _ : floatWarning binary32 3 1 1 42
        ≡ just (FloatRounded 3 1 1 42 (round binary32 (signedDecimal pos 3 1 1))
                             (-[1+ 1 ] /Q (10 ^ 1 * 2 ^ 21))
                             ((-[1+ 1 ] ℤ.* (+ (2 ^ 22))) /Q (10 ^ 1 * 2 ^ 21)))
  _ = refl

------------------------------------------------------------------------
-- RENDERING
--
-- The message is a PROJECTION of the numbers above, written here so the
-- numbers stay the thing that is checked. `TypeError`'s `renderError` works
-- the same way and for the same reason.
--
-- The absolute error is shown as an EXACT FRACTION. A decimal rendering wants
-- scientific notation (`-9.5e-08`), which is real formatting work and not
-- worth faking with a truncation — the fraction is exact and the ulps figure
-- is the one a reader compares at a glance.
------------------------------------------------------------------------

showQ : ExactQ → String
showQ q = showℤ (num q) <> "/" <> showNat (den q)

-- | The fraction numeral, PADDED to its digit count.
--
-- The payload stores `0.01` as `frac = 1, flen = 2` (D116: the payload is the
-- decimal the programmer wrote, and `flen` is part of it). Printing `frac`
-- alone renders that as `0.1` — a DIFFERENT literal from the one in the source,
-- which is the one thing a diagnostic may never do. The digit count is not
-- decoration; it is where the leading zeros live.
zeros : ℕ → String
zeros zero    = ""
zeros (suc n) = "0" <> zeros n

showFrac : ℕ → ℕ → String
showFrac f l = zeros (l ∸ length (showNat f)) <> showNat f

showLit : ℕ → ℕ → ℕ → String
showLit i f l = showNat i <> "." <> showFrac f l <> " (" <> showNat l <> " frac digits)"

renderWarning : Warning → String
renderWarning (FloatRounded i f l at stored absErr ulps) =
  "warning: float literal " <> showLit i f l <> " at offset " <> showNat at
    <> " is not exact at this target; stored as 0x-pattern " <> showNat stored
    <> ", absolute error " <> showQ absErr
    <> ", " <> showQ ulps <> " ulp"
renderWarning (FloatOverflow i f l at) =
  "warning: float literal " <> showLit i f l <> " at offset " <> showNat at
    <> " is too large for this target's format; stored as infinity"
renderWarning (FloatUnderflow i f l at) =
  "warning: float literal " <> showLit i f l <> " at offset " <> showNat at
    <> " is too small for this target's format; stored as zero"

renderWarning (SilentRound fn) =
  "warning: a loop in `" <> fn <> "` runs a round that performs no event;"
    <> " if the loop never ends, the program goes silent"

renderWarning (FloatIdentityEq fn) =
  "warning: `" <> fn <> "` compares Floats with `==` or `!=`, which is identity"
    <> " (NaN == NaN, -0.0 != 0.0); for IEEE equality use `==.` or `!=.`"

-- | plan 0.119 D5: the loops whose round performs no event, one warning per
-- definition (`Once.Compile.silentRoundDefs`).
loopWarnings : Resolved → List Warning
loopWarnings m = go (silentRoundDefs m)
  where
    go : List String → List Warning
    go []       = []
    go (f ∷ fs) = SilentRound f ∷ go fs

-- | plan 0.150 step 5: one warning per definition that applies `==` / `!=`
-- at `Float` directly (`Once.Compile.floatIdentityEqDefs`).
eqWarnings : Resolved → List Warning
eqWarnings m = go (floatIdentityEqDefs m)
  where
    go : List String → List Warning
    go []       = []
    go (f ∷ fs) = FloatIdentityEq f ∷ go fs

-- | The compiler's entry point: every rounding warning this module has for
-- this target, rendered. `Once.Compile` re-exports it and the CLI prints it,
-- which is what keeps this module ON the apex path rather than beside it.
-- ★ D500 (decided by the user): where the program is NOT linear (`LinCore.Linearity.Linear`): a value
-- owned twice is copied there. No such warning means `Linear₀`, the premise of `NoCopy`.
linearWarnings : Arch → Resolved → List String
linearWarnings arch m = bySrcs (Once.CompileSrc.srcModule Once.IR.Heap false m)
  where
    fmt = Once.Target.Arch.arch-numerics arch
    render : String → String
    render s = "warning: not linear (a copy here): " <> s
    byMain : List Once.Compile.Source.CompiledSrc → Maybe _ → List String
    byMain srcs (just (T , pm)) =
      Data.List.map render (Once.LinCore.Compile.ImageAndFile.linearSites fmt (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm)
    byMain srcs nothing = []
    bySrcs : String Data.Sum.⊎ List Once.Compile.Source.CompiledSrc → List String
    bySrcs (Data.Sum.inj₁ _)    = []
    bySrcs (Data.Sum.inj₂ srcs) = byMain srcs (Once.CompileSrc.mainOf srcs)

warningsFor : Arch → String → Resolved → List String
warningsFor arch src m =
  go (roundingWarnings arch (tokenize (toList src)) ++ loopWarnings m ++ eqWarnings m) ++ linearWarnings arch m
  where
    go : List Warning → List String
    go []       = []
    go (w ∷ ws) = renderWarning w ∷ go ws
