{-# LANGUAGE ScopedTypeVariables #-}
-- | Simplified CLI for Once compiler
--
-- Architecture:
--   Haskell CLI: I/O only (read files, write files, invoke as/ld)
--   Agda (MAlonzo): all compilation logic (parse → elaborate → optimize → codegen → emit)
--
-- For x86_64 target, the entire pipeline is in Agda via MAlonzo.
-- Other targets return "Not yet implemented".
module Once.CLI
  ( run
  , Command (..)
  , BuildOptions (..)
  , StageOptions (..)
  , CheckOptions (..)
  , StatsOptions (..)
  , FmtOptions (..)
  , FmtMode (..)
  , OutputMode (..)
  , Target (..)
  , InterpType (..)
  , parseTarget
  , hostTarget
  , parseInterpType
  ) where

import Control.Exception (try, SomeException)
import Control.Monad (foldM, forM, forM_, unless, when)
import Data.Char (isAlphaNum, isDigit, isSpace)
import Data.List (isPrefixOf, intercalate, nub)
import qualified Data.Text as T
import qualified Data.Text.IO as TIO
import System.Directory (removeFile, doesFileExist, doesDirectoryExist, getCurrentDirectory, makeAbsolute)
import System.Exit (ExitCode(..), exitFailure, exitSuccess)
import System.IO (IOMode (ReadMode), char8, hPutStrLn, hSetEncoding, stderr, withFile)
import System.FilePath (takeBaseName, takeDirectory, (</>))
import System.Environment (getExecutablePath, lookupEnv)
import System.Process (readProcessWithExitCode)
import qualified System.Info as SysInfo

-- Bridge to MAlonzo-generated code (stable API)
import qualified Once.Compile.Bridge as Bridge
import qualified Once.Inspect.Bridge as Inspect
import qualified Once.Measure.Bridge as Measure
import qualified Once.Format.Bridge as Format
import qualified Once.Target.SymbolName as SymName

------------------------------------------------------------------------
-- Types
------------------------------------------------------------------------

-- | CLI commands
data Command
  = Build BuildOptions
  | Check CheckOptions
  | Parse StageOptions
  | Elaborate StageOptions
  | Optimize StageOptions
  | Fmt FmtOptions
  | Stats StatsOptions
  deriving (Eq, Show)

-- | `once fmt` (plan 0.124): rewrite files in place, check them, or print one.
-- One style, no options (D342).
data FmtMode
  = FmtInPlace  -- ^ rewrite each file in the canonical layout
  | FmtCheck    -- ^ fail if a file is not in the canonical layout
  | FmtStdout   -- ^ print the formatted file (for editors)
  deriving (Eq, Show)

data FmtOptions = FmtOptions
  { fmtMode  :: FmtMode
  , fmtFiles :: [FilePath]
  } deriving (Eq, Show)

-- | Common options for the inspection and measuring commands
-- (parse, elaborate, optimize, stats).
-- Output goes to stdout unless stageOutput is Just FILE.
data StageOptions = StageOptions
  { stageInput  :: FilePath
  , stageOutput :: Maybe FilePath
  } deriving (Eq, Show)

-- | Output mode for build command.
-- The DEFAULT is `Infer`: program-vs-library is determined by whether the
-- module defines `main` (the anchor), not by a flag. `--lib`/`--exe` are
-- explicit overrides (with `--exe` asserting a `main` exists).
data OutputMode
  = Library     -- ^ Generate assembly library (no entry point)
  | Executable  -- ^ Generate standalone executable (requires a `main`)
  | Infer       -- ^ Default: Executable iff the module defines `main`, else Library
  deriving (Eq, Show)

-- | Target architecture
data Target
  = TargetX86_64  -- ^ x86-64 assembly (active, full IR coverage)
  | TargetX86_32  -- ^ x86-32 assembly (active via abstract-trace, simple-IR subset)
  | TargetRiscV64 -- ^ RISC-V 64-bit (active via abstract-trace, simple-IR subset)
  deriving (Eq, Show)

-- | Parse target from string
parseTarget :: String -> Maybe Target
parseTarget "x86_64" = Just TargetX86_64
parseTarget "x86_32" = Just TargetX86_32
parseTarget "riscv64" = Just TargetRiscV64
parseTarget _ = Nothing

-- | Plan 0.125: the default target is the host's architecture (GHC's
-- `System.Info.arch` names). A host no target names has no default; the
-- build then asks for `--target`.
hostTarget :: Maybe Target
hostTarget = case SysInfo.arch of
  "x86_64"  -> Just TargetX86_64
  "i386"    -> Just TargetX86_32
  "riscv64" -> Just TargetRiscV64
  _         -> Nothing

-- | Interpretation type for explicit imports (for future use)
data InterpType
  = InterpX86_64  -- ^ x86-64 interpretation
  | InterpX86_32  -- ^ x86-32 interpretation
  | InterpRiscV64 -- ^ RISC-V interpretation
  deriving (Eq, Show)

-- | Parse interpretation type from string
parseInterpType :: String -> Maybe InterpType
parseInterpType "x86_64" = Just InterpX86_64
parseInterpType "x86_32" = Just InterpX86_32
parseInterpType "riscv64" = Just InterpRiscV64
parseInterpType _ = Nothing

-- | Options for the build command
data BuildOptions = BuildOptions
  { buildInput     :: FilePath
  , buildPrograms  :: [FilePath]                  -- ^ D404: further programs of one image
  , buildOutput    :: Maybe FilePath              -- ^ Output base name (without extension)
  , buildMode      :: OutputMode                  -- ^ Library or executable
  , buildTarget    :: Maybe Target                -- ^ Target architecture (default: hostTarget; Nothing on an unknown host)
  , buildSaveTemps :: Bool                        -- ^ Keep intermediate files (.s, .o)
  , buildOptimize  :: Bool                        -- ^ Run optimizer (default: True)
  , buildAlloc     :: Bridge.Alloc                -- ^ D470: the cell allocator (`--alloc`, default: slab)
  , buildInlineAlloc :: Bool                      -- ^ D482: inline the allocator at each site (`--inline-alloc`; default: a call)
  , buildUnchecked :: Bool                        -- ^ D490: no room checks (`--unchecked`): OUTSIDE the proof
  , buildInlineAll :: Bool                        -- ^ D624/D625: every definition inlined (`--inline`, speed); default: single uses only (size)
  , buildDumpCore  :: Bool                        -- ^ plan 0.159 T1: write the `--vcode` path's linear core to OUTPUT.core (`--dump-core`)
  , buildReport    :: Bool                        -- ^ plan 0.159 T3b (D769): write the `--vcode` image's fold decisions to OUTPUT.report (`--report`)
  , buildRequireLinear :: Bool                    -- ^ D501: refuse a program that is not linear (`--require-linear`)
  -- Future options (not yet wired to Agda)
  , buildStrata    :: Maybe FilePath              -- ^ Strata directory path
  , buildInterp    :: Maybe FilePath              -- ^ Legacy interpretation path
  , buildExplicitInterps :: [(InterpType, FilePath)]  -- ^ Explicit interpretations
  -- | D320: the Host the executable runs under (`Strata/Hosts/<host>/Host.<arch>`,
  -- which defines `once_leave`). The compiled code never depends on it.
  , buildHost      :: String
  } deriving (Eq, Show)

-- | Options for the check command
-- | `stats [--target ARCH] [-o FILE] FILE`: the static costs of the image the default build emits at the
-- target (default: the host's, as `build`; plan 0.159 T5: the register lowering's image is per arch).
data StatsOptions = StatsOptions
  { statsInput  :: FilePath
  , statsOutput :: Maybe FilePath
  , statsTarget :: Maybe Target
  } deriving (Eq, Show)

data CheckOptions = CheckOptions
  { checkInput  :: FilePath
  , checkOutput :: Maybe FilePath
  , checkTarget :: Maybe Target   -- ^ whose warnings to report (default: the host, as `build`)
  , checkRequireLinear :: Bool    -- ^ D501: refuse a program that is not linear (`--require-linear`)
  } deriving (Eq, Show)

------------------------------------------------------------------------
-- Main Entry Point
------------------------------------------------------------------------

-- | Run the CLI with a command
run :: Command -> IO ()
run cmd = case cmd of
  Build opts      -> runBuild opts
  Check opts      -> runCheck opts
  Parse opts      -> runParse opts
  Elaborate opts  -> runDumpIR False opts
  Optimize opts   -> runDumpIR True opts
  Fmt opts        -> runFmt opts
  Stats opts      -> runStats opts

-- | Emit the output text to the stage's configured destination.
-- Nothing means stdout; Just path writes to that file. "-" also means stdout.
emitStage :: Maybe FilePath -> T.Text -> IO ()
emitStage Nothing     text = TIO.putStr text
emitStage (Just "-")  text = TIO.putStr text
emitStage (Just path) text = TIO.writeFile path text

------------------------------------------------------------------------
-- Parse Command
------------------------------------------------------------------------

-- | Run an inspection on the resolved module and print its output.
-- Each tool is one bridge call (D352); this is the I/O around it.
runInspection :: FilePath -> Maybe FilePath -> (Bridge.Resolved -> Either T.Text T.Text) -> IO ()
runInspection inputPath output tool = do
  source <- TIO.readFile inputPath
  loadResult <- loadAndResolve inputPath Nothing source
  case loadResult of
    Left err -> do
      TIO.putStrLn $ "Error: " <> T.pack err
      exitFailure
    Right (mod_, _, _) ->
      case tool mod_ of
        Right out -> emitStage output out >> exitSuccess
        Left err -> do
          TIO.putStrLn $ "Error: " <> err
          exitFailure

-- | Run the parse command: parse + resolve imports, and show the signatures of
-- the declarations the typechecker sees (an imported primitive appears as
-- `<alias>.<name> : <type>`).
runParse :: StageOptions -> IO ()
runParse opts = runInspection (stageInput opts) (stageOutput opts) Inspect.signatures

-- | Run the elaborate (`False`) or optimize (`True`) command: each function's
-- IR, the functions a built file is emitted from (`Once.Inspect.Proof`).
runDumpIR :: Bool -> StageOptions -> IO ()
runDumpIR doOpt opts = runInspection (stageInput opts) (stageOutput opts) (Inspect.dumpIR doOpt)

------------------------------------------------------------------------
-- Check Command
------------------------------------------------------------------------

-- | Run the check command: parse + resolve imports + type check. The warnings
-- are the target's, as `build` reports them; whether a literal fits the target
-- is `build`'s to refuse.
runCheck :: CheckOptions -> IO ()
runCheck opts = do
  let inputPath = checkInput opts
  source <- TIO.readFile inputPath
  loadResult <- loadAndResolve inputPath Nothing source
  case loadResult of
    Left err -> do
      TIO.putStrLn $ "Error: " <> T.pack err
      exitFailure
    Right (mod_, _, _) -> do
      mapM_ (\arch -> emitWarnings (checkRequireLinear opts) arch source mod_) (checkTarget opts >>= bridgeArch)
      case Inspect.check mod_ of
        Right () -> do
          emitStage (checkOutput opts) "Typecheck OK\n"
          exitSuccess
        Left err -> do
          TIO.putStrLn $ "Error: " <> err
          exitFailure

-- | The wired backends.
bridgeArch :: Target -> Maybe Bridge.Arch
bridgeArch TargetX86_64  = Just Bridge.X86_64
bridgeArch TargetX86_32  = Just Bridge.X86_32
bridgeArch TargetRiscV64 = Just Bridge.RiscV64

------------------------------------------------------------------------
-- Fmt Command
------------------------------------------------------------------------

-- | Format each file; with `--check`, report the ones not in the canonical
-- layout and fail if there is one. A file that does not parse is an error.
runFmt :: FmtOptions -> IO ()
runFmt opts = do
  results <- mapM one (fmtFiles opts)
  if and results then exitSuccess else exitFailure
  where
    one path = do
      source <- TIO.readFile path
      case Format.formatSource source of
        Left err -> do
          hPutStrLn stderr (path ++ ": " ++ T.unpack err)
          pure False
        Right out -> case fmtMode opts of
          FmtStdout -> TIO.putStr out >> pure True
          FmtCheck
            | out == source -> pure True
            | otherwise     -> do
                hPutStrLn stderr (path ++ ": not formatted")
                pure False
          FmtInPlace -> do
            if out == source then pure () else TIO.writeFile path out
            pure True

------------------------------------------------------------------------
-- Stats Command
------------------------------------------------------------------------

-- | The static costs of the program image the build emits at the target (optimized), one
-- `key value` line each (`Once.Measure`; MERGE.md §1, `tests/codegen-measure.sh`).
runStats :: StatsOptions -> IO ()
runStats opts = case statsTarget opts >>= bridgeArch of
  Nothing   -> do
    hPutStrLn stderr "stats: no target (pass --target x86_64|x86_32|riscv64)"
    exitFailure
  Just arch -> runInspection (statsInput opts) (statsOutput opts) (Measure.statsFromModule True arch)

------------------------------------------------------------------------
-- Build Command
------------------------------------------------------------------------

-- | Run the build command
-- For x86_64: calls Agda pipeline via MAlonzo, then assembles/links
-- Other targets: not yet implemented
runBuild :: BuildOptions -> IO ()
runBuild opts | not (null (buildPrograms opts)) = runImageBuild opts
runBuild opts = do
  let inputPath = buildInput opts
      outputBase = case buildOutput opts of
        Just base -> base
        Nothing -> takeBaseName inputPath
      target = buildTarget opts
      strataOpt = buildStrata opts

  -- Read source file
  source <- TIO.readFile inputPath

  -- Resolve imports (AST-level, via verified Agda resolver)
  loadResult <- loadAndResolve inputPath strataOpt source
  case loadResult of
    Left err -> do
      TIO.putStrLn $ "Error: " <> T.pack err
      exitFailure
    Right (mod_, strataDir, importPaths) -> case target of
      Just TargetX86_64  -> runVerifiedBuild opts outputBase Bridge.X86_64  source mod_ strataDir importPaths
      Just TargetX86_32  -> runVerifiedBuild opts outputBase Bridge.X86_32  source mod_ strataDir importPaths
      Just TargetRiscV64 -> runVerifiedBuild opts outputBase Bridge.RiscV64 source mod_ strataDir importPaths

      Nothing -> do
        TIO.putStrLn $ "Error: no backend for this host (" <> T.pack SysInfo.arch <> ")"
        TIO.putStrLn "Use --target {x86_64|x86_32|riscv64}"
        exitFailure

-- | Run the verified pipeline for a Bridge.Arch and write the resulting
-- assembly. Shared by all wired backends (x86_64, x86_32, riscv64).
--
-- Plan 0.11: also assembles and statically links the per-arch impl
-- files (`Strata/Interpretations/<…>.<arch>`) for every transitive
-- import. This is how SigOp `call once_<name>` references resolve to
-- actual code (e.g. an `exit` syscall body lives in
-- `Strata/Interpretations/<interp>/Syscalls.<arch>`'s `once_exit`).
-- | D123/D116: print the target's rounding warnings to stderr.
--
-- `Bridge.moduleWarnings` is a pure query of the source, the module and the
-- arch (a literal's position is read from the source's tokens), so this
-- is a REPORT, not a pipeline stage — it cannot change what is compiled. It is
-- what makes D116's "the refusal is replaced by a warning" true rather than
-- half true: before this, `Once.Warnings` computed the exact error and the ulps
-- and nothing called it.
--
-- Arch-relative on purpose (D113): the same literal is exact at one target's
-- format and rounded at another's.
--
-- D501: with `--require-linear` (the first argument), a "not linear (a copy
-- here)" warning (`Once.Warnings.linearWarnings`) refuses the program: no such
-- warning is the premise of the bridge half of `NoCopy` (`LinCore.NoCopyCore`).
emitWarnings :: Bool -> Bridge.Arch -> T.Text -> Bridge.Resolved -> IO ()
emitWarnings requireLinear arch src m = do
  let ws = Bridge.moduleWarnings arch src m
  mapM_ (hPutStrLn stderr . T.unpack) ws
  when (requireLinear && any (notLinearPrefix `T.isPrefixOf`) ws) $ do
    hPutStrLn stderr "Error: --require-linear: the program is not linear (a value with cells is copied; see above)"
    exitFailure
  where notLinearPrefix = T.pack "warning: not linear"

-- | The assembly of a resolved module: the verified compiler's file (the register lowering,
-- proved by `Once.Adequacy.VCodeCorrect`, D755; the only lowering since plan 0.159 T5).
assemblyOf :: BuildOptions -> Bridge.Arch -> [([T.Text], Integer)] -> Bridge.Resolved -> IO (Either T.Text T.Text)
assemblyOf opts arch needs mod_ = do
  when (buildUnchecked opts) $
    hPutStrLn stderr ("warning: --unchecked: the program has no room checks. Running out of memory (stack or "
                      ++ "cells) is not detected, so the verification does not cover this build: a run that "
                      ++ "runs out writes past its region.")
  pure (Bridge.assemblyFromModule (buildOptimize opts) (buildAlloc opts) (buildInlineAlloc opts) (buildUnchecked opts) (buildInlineAll opts) arch needs mod_)

runVerifiedBuild :: BuildOptions -> FilePath -> Bridge.Arch -> T.Text -> Bridge.Resolved
                 -> FilePath -> [[T.Text]] -> IO ()
runVerifiedBuild opts outputBase arch source mod_ strataDir importPaths = do
  emitWarnings (buildRequireLinear opts) arch source mod_
  -- plan 0.159 T1: `--dump-core` writes the `--vcode` path's linear core to OUTPUT.core (a debug print)
  when (buildDumpCore opts) $
    case Bridge.dumpCoreFromModule (buildInlineAll opts) (buildOptimize opts) arch mod_ of
      Right coreText -> TIO.writeFile (outputBase ++ ".core") coreText
      Left err       -> hPutStrLn stderr ("--dump-core: " ++ T.unpack err)
  -- plan 0.159 T3b (D769): `--report` writes the `--vcode` image's decided fold blocks to OUTPUT.report
  -- (`Driver.reportᵛ`: the verdicts the lowering chose by, over the image's own keys)
  when (buildReport opts) $
    case Bridge.reportFromModule (buildInlineAll opts) (buildOptimize opts) arch mod_ of
      Right reportText -> TIO.writeFile (outputBase ++ ".report") reportText
      Left err         -> hPutStrLn stderr ("--report: " ++ T.unpack err)
  -- plan 0.111 W3 (D798): the callees' declared stack words, read off the stub files the link uses
  needs <- orDie "Error" =<< stackNeeds strataDir arch (buildHost opts) importPaths
  asm <- assemblyOf opts arch needs mod_
  case asm of
    Right asmText -> do
      let asmPath = outputBase ++ ".s"
          objPath = outputBase ++ ".o"

      -- Write assembly file
      TIO.writeFile asmPath asmText

      let hasMain = Bridge.isProgram mod_
      effMode <- case buildMode opts of
        Infer   -> pure (if hasMain then Executable else Library)
        Library -> pure Library
        Executable
          | hasMain   -> pure Executable
          | otherwise -> do
              TIO.putStrLn "Error: --exe requires a `main` function, but this module defines none (it is a library). Use --lib, or omit the flag to infer the mode."
              exitFailure
      case effMode of
        Library -> do
          TIO.putStrLn $ "Generated: " <> T.pack asmPath
          exitSuccess

        Executable -> do
          -- Assemble user .s → .o
          asmResult <- assemble arch asmPath objPath
          case asmResult of
            Left err -> do
              TIO.putStrLn $ "Assembly failed: " <> T.pack err
              exitFailure
            Right _ -> do
              -- Plan 0.11: collect + assemble per-arch impl files for
              -- imported Strata/Interpretations modules (e.g.
              -- Strata/Interpretations/<interp>/Syscalls.<arch>). Each
              -- one becomes a .o that gets linked into the binary,
              -- providing the `once_<name>` symbols that
              -- `compile-sigOp` calls into.
              implResult <- assembleImplFiles strataDir outputBase arch (buildHost opts) importPaths
              case implResult of
                Left err -> do
                  TIO.putStrLn $ "Impl-file assembly failed: " <> T.pack err
                  exitFailure
                Right implObjs0 -> do
                 -- D320: the Host's `leave` (`once_leave`), linked beside the
                 -- program; which Host is the link's choice, not the compiler's.
                 hostResult <- assembleHost strataDir outputBase arch (buildHost opts)
                 case hostResult of
                  Left err -> do
                    TIO.putStrLn $ "Host assembly failed: " <> T.pack err
                    exitFailure
                  Right hostObj -> do
                    let implObjs = implObjs0 ++ [hostObj]
                    -- Link all .o files (user + impls + Host) to executable
                    script <- hostLinkScript strataDir arch (buildHost opts)
                    linkResult <- link arch script (objPath : implObjs) outputBase
                    case linkResult of
                      Left err -> do
                        TIO.putStrLn $ "Link failed: " <> T.pack err
                        exitFailure
                      Right exePath -> do
                        if buildSaveTemps opts
                          then TIO.putStrLn $ "Generated: " <> T.pack asmPath <> ", " <> T.pack objPath <> ", " <> T.pack exePath
                          else do
                            removeFile asmPath
                            removeFile objPath
                            mapM_ removeFile implObjs
                            TIO.putStrLn $ "Generated: " <> T.pack exePath
                        exitSuccess

        -- unreachable: `Infer` is resolved to Library/Executable above
        Infer -> exitFailure

    Left err -> do
      TIO.putStrLn $ "Compilation error: " <> err
      exitFailure

-- | Print the failure and stop, or go on with the result.
orDie :: String -> Either String a -> IO a
orDie what (Left err) = TIO.putStrLn (T.pack (what ++ ": " ++ err)) >> exitFailure
orDie _    (Right a)  = pure a

-- | D404: several programs in one image. Each is compiled alone; the first
-- keeps `once_main`, program n's becomes `once_program_<n>`; each Interpretation
-- is assembled once, and one Host is linked. Which programs an image can hold
-- is the Host's: it must name `once_program_<n>`, so the compiler knows no
-- platform and a program the Host would never start is refused, not dropped.
runImageBuild :: BuildOptions -> IO ()
runImageBuild opts = do
  let inputs     = buildInput opts : buildPrograms opts
      outputBase = maybe (takeBaseName (buildInput opts)) id (buildOutput opts)
      lastN      = length (buildPrograms opts)
  when (buildMode opts == Library) $
    orDie "Error" (Left "several programs make an executable image, not a library")
  arch <- orDie "Error" (maybe (Left "no backend for this host; use --target") Right
                           (buildTarget opts >>= bridgeArch))
  compiled <- forM (zip [0 :: Int ..] inputs) $ \(n, input) -> do
    source <- TIO.readFile input
    (mod_, strataDir, importPaths) <- orDie "Error" =<< loadAndResolve input (buildStrata opts) source
    unless (Bridge.isProgram mod_) $
      orDie "Error" (Left (input ++ " defines no `main`, so it cannot be a program of an image"))
    emitWarnings (buildRequireLinear opts) arch source mod_
    needs <- orDie "Error" =<< stackNeeds strataDir arch (buildHost opts) importPaths
    asm <- assemblyOf opts arch needs mod_
    asmText <- orDie "Compilation error" (either (Left . T.unpack) Right asm)
    let base    = outputBase ++ ".p" ++ show n
        asmPath = base ++ ".s"
        objPath = base ++ ".o"
    TIO.writeFile asmPath asmText
    _ <- orDie "Assembly failed" =<< assemble arch asmPath objPath
    when (n > 0) $
      orDie "Failed to rename the entry" =<<
        redefineSymbols objPath [(T.pack "once_main", "once_program_" ++ show n)]
    pure (asmPath, objPath, strataDir, importPaths)
  let strataDir = case compiled of
        (_, _, dir, _) : _ -> dir
        []                 -> "."
      hostPath  = hostFile strataDir arch (buildHost opts)
  hostExists <- doesFileExist hostPath
  unless hostExists $
    orDie "Error" (Left ("no Host " ++ buildHost opts ++ " for this target: " ++ hostPath ++ " is missing"))
  -- char8: a Host's comments need not be in the locale's encoding
  hostText <- withFile hostPath ReadMode (\h -> hSetEncoding h char8 >> TIO.hGetContents h)
  forM_ [1 .. lastN] $ \n ->
    unless (T.pack ("once_program_" ++ show n) `T.isInfixOf` hostText) $
      orDie "Error" (Left ("the Host " ++ buildHost opts ++ " has no program " ++ show n
                           ++ ": this image holds more programs than it can start"))
  implObjs <- orDie "Impl-file assembly failed" =<<
    assembleImplFiles strataDir outputBase arch (buildHost opts) (nub (concat [ ps | (_, _, _, ps) <- compiled ]))
  hostObj <- orDie "Host assembly failed" =<< assembleHost strataDir outputBase arch (buildHost opts)
  let programObjs = [ o | (_, o, _, _) <- compiled ]
      temps       = [ a | (a, _, _, _) <- compiled ] ++ programObjs ++ implObjs ++ [hostObj]
  script <- hostLinkScript strataDir arch (buildHost opts)
  exePath <- orDie "Link failed" =<< link arch script (programObjs ++ implObjs ++ [hostObj]) outputBase
  unless (buildSaveTemps opts) $ mapM_ removeFile temps
  TIO.putStrLn $ "Generated: " <> T.pack exePath
  exitSuccess

-- | The Host's source (`Strata/Hosts/<host>/Host.<arch>`).
hostFile :: FilePath -> Bridge.Arch -> String -> FilePath
hostFile strataDir arch host = strataDir </> "Hosts" </> host </> ("Host." ++ archImplExtension arch)

-- | Plan 0.140: a Host with no operating system beneath it (`Bare/<Platform>`)
-- fixes the image's memory layout, by a linker script beside its source
-- (`Strata/Hosts/<host>/link.<arch>.ld`); an OS Host has none, and the
-- linker's default layout is the OS's.
hostLinkScript :: FilePath -> Bridge.Arch -> String -> IO (Maybe FilePath)
hostLinkScript strataDir arch host = do
  let path = strataDir </> "Hosts" </> host </> ("link." ++ archImplExtension arch ++ ".ld")
  exists <- doesFileExist path
  pure (if exists then Just path else Nothing)

-- | D320: assemble the Host (`Strata/Hosts/<host>/Host.<arch>`).
-- Plan 0.125: its object goes beside the output (`<output>.Host.<host>.o`);
-- the Strata tree is only read, so it may live in a read-only install.
assembleHost :: FilePath -> FilePath -> Bridge.Arch -> String -> IO (Either String FilePath)
assembleHost strataDir outputBase arch host = do
  let hostPath = strataDir </> "Hosts" </> host </> ("Host." ++ archImplExtension arch)
  exists <- doesFileExist hostPath
  if not exists
    then pure (Left ("no Host " ++ host ++ " for this target: " ++ hostPath ++ " is missing"))
    else do
      let objPath = outputBase ++ ".Host." ++ map (\c -> if c == '/' then '-' else c) host ++ ".o"
      r <- assemble arch hostPath objPath
      pure (either (\e -> Left ("Failed to assemble " ++ hostPath ++ ": " ++ e)) (const (Right objPath)) r)

-- | Plan 0.11: assemble per-arch impl files for the given list of
-- import paths. Returns the list of `.o` paths produced (same order
-- as input). Skips imports that have no `.<arch>` companion file.
-- Plan 0.125: each object goes beside the output
-- (`<output>.<module path>.o`), never into the Strata tree.
--
-- Plan 0.140 §3.3: the code of an Interpretation is chosen by the Host. An
-- Interpretation under `Interpretations/<E>/…` where `Hosts/<E>` is a Host
-- (`Linux`, `SeL4`) belongs to that environment: it links only under that
-- Host, and its code is beside its signature. Any other (a portable one,
-- `Test/Emit`) takes its code where `implFileFor` finds it.
assembleImplFiles :: FilePath -> FilePath -> Bridge.Arch -> String -> [[T.Text]] -> IO (Either String [FilePath])
assembleImplFiles strataDir outputBase arch host paths = go paths []
  where
    go []           acc = pure (Right (reverse acc))
    go (p : rest)   acc = do
      let parts    = canonicalParts p
          hostRoot = takeWhile (/= '/') host
      owner <- case parts of
        (_ : env : _ : _) -> do
          isHost <- doesDirectoryExist (strataDir </> "Hosts" </> env)
          pure (if isHost then Just env else Nothing)
        _ -> pure Nothing
      case owner of
        Just env | env /= hostRoot ->
          pure (Left ("I." ++ intercalate "." (drop 1 parts) ++ " is an Interpretation of the "
                      ++ env ++ " Host; this image is for the Host " ++ host))
        _ -> do
          implPath <- implFileFor strataDir arch host p
          exists <- doesFileExist implPath
          if not exists
            then go rest acc  -- Skip: no impl for this arch (may be intentional)
            else assembleOne p implPath rest acc

    assembleOne p implPath rest acc = do
          let objPath = outputBase ++ "." ++ intercalate "." (canonicalParts p) ++ ".o"
          asmResult <- assemble arch implPath objPath
          case asmResult of
            Left err  -> pure (Left ("Failed to assemble " ++ implPath ++ ": " ++ err))
            Right _   -> do
              -- Rename each operation's CLEAN symbol (its bare signature name,
              -- as written in the impl file) to the mangled symbol the codegen
              -- calls. `objcopy --redefine-sym` is a no-op on absent symbols, so
              -- an impl that still hard-codes the mangled symbol is untouched.
              ops <- interpOpNames (importPathToFilePath strataDir p)
              let renames = [ (op, SymName.onceSymbolPath (canonicalParts p ++ [T.unpack op]))
                            | op <- ops ]
              redefResult <- redefineSymbols objPath renames
              case redefResult of
                Left err -> pure (Left ("Failed to alias symbols in " ++ implPath ++ ": " ++ err))
                Right _  -> go rest (objPath : acc)

    canonicalParts = interpCanonicalParts

-- | The canonical name segments for an interpretation module: the import
-- path with the `I` → `Interpretations` rule applied (matching
-- importPathToImplPath and what the codegen mangles).
interpCanonicalParts :: [T.Text] -> [String]
interpCanonicalParts pathParts = case map T.unpack pathParts of
  ("I" : rest) -> "Interpretations" : rest
  other        -> other

-- | Plan 0.140 §3.3: the file an Interpretation's code is taken from under a Host: the Host's own
-- (`Hosts/<host>/Interpretations/…/<Module>.<arch>`) when it has one, else the one beside the
-- signature. The link and the declared stack words (`stackNeeds`) both read this file.
implFileFor :: FilePath -> Bridge.Arch -> String -> [T.Text] -> IO FilePath
implFileFor strataDir arch host p = do
  let hostImpl = strataDir </> "Hosts" </> host
                   </> intercalate "/" (interpCanonicalParts p) ++ "." ++ archImplExtension arch
  fromHost <- doesFileExist hostImpl
  pure (if fromHost then hostImpl else importPathToImplPath strataDir arch p)

-- | Plan 0.111 W3 (D798): each callee's declared stack words, the lines `#once stack <name> <words>`
-- of the imported interpretations' stub files for this arch and Host, by the operation's canonical name (the
-- module's path, then the name). That the stub keeps within them is its author's premise
-- (`CPU.Implements.within`); `formal/scripts/stub-abi-sweep.py` measures the shipped stubs against
-- them. There is no default: a declared operation the stub file defines (one the program can link)
-- without its line is refused, naming it.
stackNeeds :: FilePath -> Bridge.Arch -> String -> [[T.Text]] -> IO (Either String [([T.Text], Integer)])
stackNeeds strataDir arch host paths = fmap (fmap concat . sequence) (mapM one paths)
  where
    one p = do
      implPath <- implFileFor strataDir arch host p
      exists <- doesFileExist implPath
      if not exists
        then pure (Right [])
        else do
          -- char8: a stub's comments need not be in the locale's encoding (as the Host's)
          src <- withFile implPath ReadMode (\h -> hSetEncoding h char8 >> TIO.hGetContents h)
          ops <- map (T.dropWhileEnd (== ':')) <$> interpOpNames (importPathToFilePath strataDir p)
          let ls       = T.lines src
              declared = [ (n, read (T.unpack w) :: Integer)
                         | l <- ls, [h, k, n, w] <- [T.words l]
                         , h == T.pack "#once", k == T.pack "stack", not (T.null w), T.all isDigit w ]
              code     = [ l | l <- ls, not (T.pack "#" `T.isPrefixOf` T.stripStart l) ]
              ident c  = isAlphaNum c || c == '_'
              defines op = any (\l -> op `elem` T.split (not . ident) l) code
              missing  = [ op | op <- ops, defines op, op `notElem` map fst declared ]
              parts    = map T.pack (interpCanonicalParts p)
          pure $ case missing of
            [] -> Right [ (parts ++ [n], w) | (n, w) <- declared ]
            ms -> Left (implPath ++ ": no `#once stack <name> <words>` line for "
                        ++ intercalate ", " (map T.unpack ms)
                        ++ " (a callee's stack words are declared beside its code; plan 0.111 W3)")

-- | Extract an interpretation module's operation names — the `signature <name>`
-- declarations in its `.once` file. These are the external SigOps whose symbols
-- the companion impl file provides. Missing/unreadable file ⇒ no ops.
interpOpNames :: FilePath -> IO [T.Text]
interpOpNames oncePath = do
  exists <- doesFileExist oncePath
  if not exists
    then pure []
    else do
      contents <- TIO.readFile oncePath
      pure [ name
           | l <- T.lines contents
           , kw : name : _ <- [T.words l]
           , kw == T.pack "signature" ]

-- | Rewrite symbol names in an object file in place (`objcopy --redefine-sym`).
-- Honors the OBJCOPY env var, else "objcopy". An empty rename list is skipped.
redefineSymbols :: FilePath -> [(T.Text, String)] -> IO (Either String ())
redefineSymbols _       []      = pure (Right ())
redefineSymbols objPath renames = do
  objcopy <- maybe "objcopy" id <$> lookupEnv "OBJCOPY"
  let args = concat [ ["--redefine-sym", T.unpack clean ++ "=" ++ mangled]
                    | (clean, mangled) <- renames ]
             ++ [objPath]   -- single file ⇒ objcopy edits it in place
  result <- try $ readProcessWithExitCode objcopy args ""
  case result of
    Left (e :: SomeException) ->
      pure $ Left $ "objcopy error: " ++ show e
    Right (exitCode, _stdout, stderr) ->
      case exitCode of
        ExitSuccess   -> pure $ Right ()
        ExitFailure _ -> pure $ Left $ "objcopy failed (" ++ objcopy ++ "): " ++ stderr

------------------------------------------------------------------------
-- Assembler/Linker Invocation
------------------------------------------------------------------------

-- | Plan 0.57: per-arch assembler/linker flags. x86-32 uses the NATIVE
-- as/ld with 32-bit flags; x86-64 uses defaults; riscv64 goes through the
-- cross toolchain selected via the AS/LD env vars (no extra flags here).
archAsFlags :: Bridge.Arch -> [String]
archAsFlags Bridge.X86_32 = ["--32"]
archAsFlags _             = []

archLdFlags :: Bridge.Arch -> [String]
archLdFlags Bridge.X86_32  = ["-m", "elf_i386"]
-- D472: no linker relaxation on riscv64. A `.bss` symbol near the global
-- pointer (the program's allocator record) would have its `lla` relaxed to a
-- `gp`-relative add, and no Host sets `gp`: the code addresses what it says.
archLdFlags Bridge.RiscV64 = ["--no-relax"]
archLdFlags _              = []

-- | Assemble a .s file to .o using the system assembler
-- Checks AS environment variable, falls back to "as"
assemble :: Bridge.Arch -> FilePath -> FilePath -> IO (Either String FilePath)
assemble arch asmFile objFile = do
  as <- maybe "as" id <$> lookupEnv "AS"
  result <- try $ readProcessWithExitCode as (archAsFlags arch ++ [asmFile, "-o", objFile]) ""
  case result of
    Left (e :: SomeException) ->
      pure $ Left $ "Assembler error: " ++ show e
    Right (exitCode, _stdout, stderr) ->
      case exitCode of
        ExitSuccess -> pure $ Right objFile
        ExitFailure _ -> pure $ Left $ "Assembly failed (" ++ as ++ "): " ++ stderr

-- | Link object files to an executable using the system linker, with the
-- Host's linker script when it has one (`hostLinkScript`).
-- Checks LD environment variable, falls back to "ld"
link :: Bridge.Arch -> Maybe FilePath -> [FilePath] -> FilePath -> IO (Either String FilePath)
link arch script objFiles output = do
  ld <- maybe "ld" id <$> lookupEnv "LD"
  let args = archLdFlags arch ++ maybe [] (\t -> ["-T", t]) script ++ objFiles ++ ["-o", output]
  result <- try $ readProcessWithExitCode ld args ""
  case result of
    Left (e :: SomeException) ->
      pure $ Left $ "Linker error: " ++ show e
    Right (exitCode, _stdout, stderr) ->
      case exitCode of
        ExitSuccess -> pure $ Right output
        ExitFailure _ -> pure $ Left $ "Linking failed (" ++ ld ++ "): " ++ stderr

------------------------------------------------------------------------
-- AST-level Import Resolution (drives verified Agda resolver)
------------------------------------------------------------------------

-- | Map an import path (`["I","Foo","Bar"]`) to its disk
-- location, applying the `I` → `Interpretations` prefix rule.
importPathToFilePath :: FilePath -> [T.Text] -> FilePath
importPathToFilePath strataDir pathParts =
  let mapped = case map T.unpack pathParts of
        ("I" : rest) -> "Interpretations" : rest
        other        -> other
  in strataDir </> intercalate "/" mapped ++ ".once"

-- | Plan 0.11: per-arch implementation file extension.
-- For each Bridge.Arch, returns the file extension used by
-- Strata/Interpretations/<...>.<ext> companion files providing
-- runtime symbol implementations.
archImplExtension :: Bridge.Arch -> String
archImplExtension Bridge.X86_64  = "x86_64"
archImplExtension Bridge.X86_32  = "x86_32"
archImplExtension Bridge.RiscV64 = "riscv64"

-- | Plan 0.11: map an import path to its per-arch implementation file
-- (e.g. `["I","Foo","Bar"]` + X86_64 →
-- `Strata/Interpretations/Foo/Bar.x86_64`).
importPathToImplPath :: FilePath -> Bridge.Arch -> [T.Text] -> FilePath
importPathToImplPath strataDir arch pathParts =
  let mapped = case map T.unpack pathParts of
        ("I" : rest) -> "Interpretations" : rest
        other        -> other
  in strataDir </> intercalate "/" mapped ++ "." ++ archImplExtension arch

-- | Find the Strata directory (containing Interpretations/) by walking
-- up from the input file, then up from the CWD (a project's own Strata
-- wins). Plan 0.125: then the installed copy, `<bindir>/../share/once/Strata`
-- (where a package puts it). Falls back to ./Strata.
findStrataDir :: FilePath -> Maybe FilePath -> IO FilePath
findStrataDir inputPath mStrataOpt = case mStrataOpt of
  Just dir -> pure dir
  Nothing  -> do
    absInputPath <- makeAbsolute inputPath
    let inputDir = takeDirectory absInputPath
    mFromInput <- findStrataUp inputDir
    case mFromInput of
      Just dir -> pure dir
      Nothing  -> do
        cwd <- getCurrentDirectory
        mFromCwd <- findStrataUp cwd
        case mFromCwd of
          Just dir -> pure dir
          Nothing  -> do
            exeDir <- takeDirectory <$> getExecutablePath
            let installed = takeDirectory exeDir </> "share" </> "once" </> "Strata"
            isStrata <- doesDirectoryExist (installed </> "Interpretations")
            pure (if isStrata then installed else "Strata")
  where
    findStrataUp :: FilePath -> IO (Maybe FilePath)
    findStrataUp dir = do
      let candidate = dir </> "Strata"
      -- Interpretation-agnostic sentinel: a Strata dir is identified by its
      -- `Interpretations/` subtree, never by any specific interpretation.
      exists <- doesDirectoryExist (candidate </> "Interpretations")
      if exists
        then pure (Just candidate)
        else if dir == "/" || dir == "."
          then pure Nothing
          else findStrataUp (takeDirectory dir)

-- | Resolve imports at the AST level: parse the user's source via
-- Agda, recursively parse + resolve transitive imports, call Agda's
-- verified `resolveImports` with the populated ModuleMap, return the
-- resolved module ready for `compileFromModule`.
--
-- Import cycles are detected during the recursive descent (any path
-- visited twice on the same chain triggers an error).
loadAndResolve :: FilePath -> Maybe FilePath -> T.Text
               -> IO (Either String (Bridge.Resolved, FilePath, [[T.Text]]))
loadAndResolve inputPath mStrataOpt source = do
  strataDir <- findStrataDir inputPath mStrataOpt
  case Bridge.parseSource source of
    Left err      -> pure (Left (T.unpack err))
    Right userMod -> do
      mapResult <- buildModuleMap strataDir [] (Bridge.moduleImports userMod)
      case mapResult of
        Left err     -> pure (Left err)
        Right modMap ->
          case Bridge.resolveImports modMap userMod of
            Left err    -> pure (Left (T.unpack err))
            Right flat  -> pure (Right (flat, strataDir, map fst modMap))
  where
    -- | Recursively load all transitive imports. Returns a ModuleMap of
    -- the modules as written (the Spec's `ModuleMap`); each is resolved
    -- against its own imports to check it, so a single call to the Agda
    -- resolver at the top suffices.
    --
    -- The `inProgress` list is the chain of paths currently being
    -- resolved; re-entering one means a cycle.
    buildModuleMap
      :: FilePath
      -> [[T.Text]]                         -- ^ in-progress (cycle detection)
      -> [Bridge.ImportRef]
      -> IO (Either String [([T.Text], Bridge.Module)])
    buildModuleMap _         _           []           = pure (Right [])
    buildModuleMap strataDir inProgress  (imp : rest) = do
      let path = Bridge.importPath imp
      if path `elem` inProgress
        then pure (Left ("Import cycle detected at: " ++ showPath path))
        else do
          -- Load + parse this module
          let filePath = importPathToFilePath strataDir path
          exists <- doesFileExist filePath
          if not exists
            then pure (Left ("Import error: module not found: " ++ filePath))
            else do
              moduleSource <- TIO.readFile filePath
              case Bridge.parseSource moduleSource of
                Left err   -> pure (Left ("Parse error in imported module " ++ filePath ++ ": " ++ T.unpack err))
                Right subM -> do
                  -- Recurse for subM's own imports FIRST, so when we
                  -- resolve subM itself, modMap is complete.
                  subResult <- buildModuleMap strataDir (path : inProgress)
                                              (Bridge.moduleImports subM)
                  case subResult of
                    Left err      -> pure (Left err)
                    Right subMap  ->
                      case Bridge.resolveImports subMap subM of
                        Left err     -> pure (Left (T.unpack err))
                        Right _ -> do
                          -- Continue with siblings, carrying this
                          -- module's entry + sub-deps.
                          tailResult <- buildModuleMap strataDir inProgress rest
                          case tailResult of
                            Left err       -> pure (Left err)
                            Right tailMap  ->
                              pure (Right ((path, subM) : subMap ++ tailMap))

    showPath :: [T.Text] -> String
    showPath = intercalate "." . map T.unpack
