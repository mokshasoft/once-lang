module Main (main) where

import qualified Once.Compile.Bridge as Bridge
import System.Environment (getArgs)
import System.Exit (exitFailure)
import qualified Data.Text.IO as TIO

import Data.List (isPrefixOf, stripPrefix)
import Once.CLI (run, Command (..), BuildOptions (..), CheckOptions (..), StatsOptions (..), StageOptions (..), OutputMode (..), Target (..), InterpType (..), FmtOptions (..), FmtMode (..), parseTarget, hostTarget, parseInterpType)

main :: IO ()
main = do
  args <- getArgs
  case parseArgs args of
    Nothing -> usage
    Just cmd -> run cmd

-- | Parse command-line arguments
parseArgs :: [String] -> Maybe Command
parseArgs ("build"      : rest) = parseBuild rest
parseArgs ("check"      : rest) = parseCheck rest
parseArgs ("parse"      : rest) = Parse      <$> parseStageOpts rest
parseArgs ("elaborate"  : rest) = Elaborate  <$> parseStageOpts rest
parseArgs ("optimize"   : rest) = Optimize   <$> parseStageOpts rest
parseArgs ("fmt"        : rest) = parseFmt rest
parseArgs ("stats"      : rest) = parseStats rest
parseArgs _                     = Nothing

-- | `check [--target ARCH] [-o FILE] FILE`: the warnings are the target's
-- (default: the host's, as `build`).
parseCheck :: [String] -> Maybe Command
parseCheck = go False hostTarget []
  where
    go r _ acc ("--target" : a : rest) = parseTarget a >>= \t' -> go r (Just t') acc rest
    go _ t acc ("--require-linear" : rest) = go True t acc rest
    go r t acc (x : rest)              = go r t (acc ++ [x]) rest
    go r t acc []                      = parseStageArgs acc >>= \(i, o) ->
      Just $ Check CheckOptions { checkInput = i, checkOutput = o, checkTarget = t, checkRequireLinear = r }

-- | `stats [--target ARCH] [-o FILE] FILE`: the costs of the image at the target (default: the host's).
parseStats :: [String] -> Maybe Command
parseStats = go hostTarget []
  where
    go _ acc ("--target" : a : rest) = parseTarget a >>= \t' -> go (Just t') acc rest
    go t acc (x : rest)              = go t (acc ++ [x]) rest
    go t acc []                      = parseStageArgs acc >>= \(i, o) ->
      Just $ Stats StatsOptions { statsInput = i, statsOutput = o, statsTarget = t }

-- | `fmt [--check | --stdout] FILE...` (`--stdout` takes one file).
parseFmt :: [String] -> Maybe Command
parseFmt ("--check" : files@(_ : _))   = Just (Fmt (FmtOptions FmtCheck files))
parseFmt ("--stdout" : file : [])      = Just (Fmt (FmtOptions FmtStdout [file]))
parseFmt files@(f : _)
  | take 1 f /= "-"                     = Just (Fmt (FmtOptions FmtInPlace files))
parseFmt _                              = Nothing

-- | Parse [-o FILE] FILE argument combination for inspection stages.
-- Accepts -o FILE either before or after the input path, but not both.
-- Returns (input, output) where output is Nothing = stdout.
parseStageArgs :: [String] -> Maybe (String, Maybe String)
parseStageArgs = go Nothing Nothing
  where
    go Nothing    _     []                    = Nothing           -- no input
    go (Just i)   o     []                    = Just (i, o)
    go _          _     ("-o" : [])           = Nothing           -- trailing -o
    go i          Nothing ("-o" : arg : rest) = go i (Just arg) rest
    go _          _     ("-o" : _ : _)        = Nothing           -- duplicate -o
    go Nothing    o     (arg : rest)
      | take 1 arg == "-"                     = Nothing           -- unknown flag
      | otherwise                             = go (Just arg) o rest
    go (Just _)   _     (_ : _)               = Nothing           -- second positional

parseStageOpts :: [String] -> Maybe StageOptions
parseStageOpts args = do
  (i, o) <- parseStageArgs args
  pure StageOptions { stageInput = i, stageOutput = o }

-- | Build configuration state for parsing
data BuildConfig = BuildConfig
  { bcOutput    :: Maybe String
  , bcMode      :: OutputMode
  , bcTarget    :: Maybe Target
  , bcSaveTemps :: Bool
  , bcOptimize  :: Bool
  , bcAlloc     :: Bridge.Alloc
  , bcInlineAlloc :: Bool
  , bcUnchecked :: Bool
  , bcSlot :: Bool
  , bcInlineAll :: Bool
  , bcDumpCore :: Bool
  , bcReport :: Bool
  , bcRequireLinear :: Bool
  , bcStrata    :: Maybe String
  , bcInterp    :: Maybe String
  , bcExplicit  :: [(InterpType, String)]
  , bcHost      :: String
  , bcInput     :: Maybe String
  , bcPrograms  :: [String]
  }

defaultBuildConfig :: BuildConfig
defaultBuildConfig = BuildConfig
  { bcOutput    = Nothing
  , bcMode      = Infer  -- program iff the module defines `main`, else library
  , bcTarget    = hostTarget
  , bcSaveTemps = False
  , bcOptimize  = True
  , bcAlloc     = Bridge.AllocSlab
  , bcInlineAlloc = False  -- D482: the allocator is a call; `--inline-alloc` inlines it
  , bcSlot = False         -- D775: `--slot`, the slot lowering, outside the proof (the default is the register lowering)
  , bcInlineAll = False    -- D623/D624: `--inline` inlines every definition (speed); default single uses only
  , bcDumpCore = False     -- plan 0.159 T1: `--dump-core` writes the vcode path's core to OUTPUT.core
  , bcReport = False       -- plan 0.159 T3b (D768): `--report` writes the vcode image's fold decisions to OUTPUT.report
  , bcUnchecked = False    -- D489: room checks on; `--unchecked` drops them (outside the proof)
  , bcRequireLinear = False  -- D500: `--require-linear` refuses a program that is not linear
  , bcStrata    = Nothing
  , bcInterp    = Nothing
  , bcExplicit  = []
  , bcHost      = "Linux"
  , bcInput     = Nothing
  , bcPrograms  = []
  }

-- | Parse build command arguments
parseBuild :: [String] -> Maybe Command
parseBuild args = go args defaultBuildConfig
  where
    go :: [String] -> BuildConfig -> Maybe Command
    go [] cfg = case bcInput cfg of
      Nothing -> Nothing  -- no input file
      Just input -> Just $ Build BuildOptions
        { buildInput     = input
        , buildPrograms  = bcPrograms cfg
        , buildOutput    = bcOutput cfg
        , buildMode      = bcMode cfg
        , buildTarget    = bcTarget cfg
        , buildSaveTemps = bcSaveTemps cfg
        , buildOptimize  = bcOptimize cfg
        , buildAlloc     = bcAlloc cfg
        , buildInlineAlloc = bcInlineAlloc cfg
        , buildUnchecked = bcUnchecked cfg
        , buildSlot = bcSlot cfg
        , buildInlineAll = bcInlineAll cfg
        , buildDumpCore = bcDumpCore cfg
        , buildReport = bcReport cfg
        , buildRequireLinear = bcRequireLinear cfg
        , buildStrata    = bcStrata cfg
        , buildInterp    = bcInterp cfg
        , buildExplicitInterps = bcExplicit cfg
        , buildHost      = bcHost cfg
        }
    go ("-o" : out : rest) cfg = go rest cfg { bcOutput = Just out }
    go ("--lib" : rest) cfg = go rest cfg { bcMode = Library }
    go ("--exe" : rest) cfg = go rest cfg { bcMode = Executable }
    go ("--target" : t : rest) cfg = case parseTarget t of
      Just target -> go rest cfg { bcTarget = Just target }
      Nothing -> Nothing  -- invalid target
    go ("--save-temps" : rest) cfg = go rest cfg { bcSaveTemps = True }
    go ("--no-optimize" : rest) cfg = go rest cfg { bcOptimize = False }
    go ("--alloc=slab" : rest) cfg = go rest cfg { bcAlloc = Bridge.AllocSlab }
    go ("--alloc=pool" : rest) cfg = go rest cfg { bcAlloc = Bridge.AllocPool }
    go ("--inline-alloc" : rest) cfg = go rest cfg { bcInlineAlloc = True }
    go ("--unchecked" : rest) cfg = go rest cfg { bcUnchecked = True }
    go ("--vcode" : rest) cfg = go rest cfg   -- D775: the default; kept so existing scripts run
    go ("--slot" : rest) cfg = go rest cfg { bcSlot = True }
    go ("--inline" : rest) cfg = go rest cfg { bcInlineAll = True }
    go ("--dump-core" : rest) cfg = go rest cfg { bcDumpCore = True }
    go ("--report" : rest) cfg = go rest cfg { bcReport = True }
    go ("--require-linear" : rest) cfg = go rest cfg { bcRequireLinear = True }
    go ("--strata" : s : rest) cfg = go rest cfg { bcStrata = Just s }
    go ("--interp" : i : rest) cfg = go rest cfg { bcInterp = Just i }
    go ("--host" : h : rest) cfg = go rest cfg { bcHost = h }
    -- Parse -I:TYPE MODULE (explicit interpretation with type)
    go (x : modPath : rest) cfg
      | "-I:" `isPrefixOf` x =
          case stripPrefix "-I:" x >>= parseInterpType of
            Just itype -> go rest cfg { bcExplicit = bcExplicit cfg ++ [(itype, modPath)] }
            Nothing -> Nothing  -- invalid interpretation type
    go (x : rest) cfg = case x of
      ('-':_) -> Nothing  -- unknown flag
      _ -> go rest $ case bcInput cfg of
        Nothing -> cfg { bcInput = Just x }  -- the input file, or program 0 of an image
        Just _  -> cfg { bcPrograms = bcPrograms cfg ++ [x] }  -- a further program

-- | Print usage information
usage :: IO ()
usage = do
  TIO.putStrLn "Usage: once <command> [options]"
  TIO.putStrLn ""
  TIO.putStrLn "Inspection (each takes [-o FILE] <file.once>):"
  TIO.putStrLn "  parse <file.once>             Signatures after `import` resolution"
  TIO.putStrLn "  check <file.once>             Parse and type check ([--target ARCH] for its warnings)"
  TIO.putStrLn "  elaborate <file.once>         Each function's IR, as elaborated"
  TIO.putStrLn "  optimize <file.once>          Each function's IR, after the optimizer"
  TIO.putStrLn ""
  TIO.putStrLn "Formatting (one canonical layout, no options):"
  TIO.putStrLn "  fmt <file.once>...            Rewrite files in the canonical layout"
  TIO.putStrLn "  fmt --check <file.once>...    Fail if a file is not in the canonical layout"
  TIO.putStrLn "  fmt --stdout <file.once>      Print the formatted file"
  TIO.putStrLn ""
  TIO.putStrLn "Measuring ([-o FILE] <file.once>):"
  TIO.putStrLn "  stats [--target ARCH] <file.once>  Static costs of the program image at the target (heap sites/cells, frames)"
  TIO.putStrLn ""
  TIO.putStrLn "Full compile:"
  TIO.putStrLn "  build [options] <file.once>   Full compile → assembly, optionally to executable"
  TIO.putStrLn "  build [options] <file.once> <program.once>...  One image of several programs, if the Host has them"
  TIO.putStrLn ""
  TIO.putStrLn "Build options:"
  TIO.putStrLn "  -o OUTPUT           Output base name (default: input file name)"
  TIO.putStrLn "  (default)           Infer: executable if the module defines `main`, else library"
  TIO.putStrLn "  --lib               Force library output (no entry point)"
  TIO.putStrLn "  --exe               Force standalone executable (requires a `main`)"
  TIO.putStrLn "  --target ARCH       Target architecture (x86_64|x86_32|riscv64) [default: the host's]"
  TIO.putStrLn "  --save-temps        Keep intermediate files (.s, .o)"
  TIO.putStrLn "  --no-optimize       Skip optimizer"
  TIO.putStrLn "  --inline-alloc      Inline the allocator at each site (default: a call)"
  TIO.putStrLn "  --inline            Inline every definition (speed; default: only those used once)"
  TIO.putStrLn "  --dump-core         Write the program's linear core to OUTPUT.core (debug)"
  TIO.putStrLn "  --report            Write each fold block's decision to OUTPUT.report"
  TIO.putStrLn "  --slot              The old slot lowering: NOT covered by the verification (until it is removed)"
  TIO.putStrLn "  --unchecked         No room checks: running out of memory is NOT detected and the"
  TIO.putStrLn "                      verification does not cover the build (for comparison, trusted inputs)"
  TIO.putStrLn "  --vcode             Accepted for old scripts: the register lowering is the default"
  TIO.putStrLn "  --require-linear    Refuse a program that is not linear (a value with cells copied; D500)"
  TIO.putStrLn "  --strata PATH       Path to Strata directory for imports"
  TIO.putStrLn "  --interp PATH       Interpretation path (deprecated)"
  TIO.putStrLn "  -I:TYPE MODULE      Link interpretation (e.g., -I:x86_64 I.Linux.Syscalls)"
  TIO.putStrLn ""
  TIO.putStrLn "Target architectures:"
  TIO.putStrLn "  x86_64  - x86-64 native (verified via MAlonzo, full IR coverage)"
  TIO.putStrLn "  x86_32  - x86-32 native (verified via abstract-trace, simple-IR subset)"
  TIO.putStrLn "  riscv64 - RISC-V 64-bit (verified via abstract-trace, simple-IR subset)"
  exitFailure
