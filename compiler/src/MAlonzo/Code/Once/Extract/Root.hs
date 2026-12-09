{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Extract.Root where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses
import qualified MAlonzo.Code.Once.Compile
import qualified MAlonzo.Code.Once.Extract.Names
import qualified MAlonzo.Code.Once.Format
import qualified MAlonzo.Code.Once.IR
import qualified MAlonzo.Code.Once.Inspect
import qualified MAlonzo.Code.Once.LinCore.Compile.Driver
import qualified MAlonzo.Code.Once.Measure
import qualified MAlonzo.Code.Once.Parser
import qualified MAlonzo.Code.Once.Parser.Module.Core
import qualified MAlonzo.Code.Once.Parser.Module.Resolve
import qualified MAlonzo.Code.Once.Spec.Surface.Syntax
import qualified MAlonzo.Code.Once.Target.Arch
import qualified MAlonzo.Code.Once.Warnings

-- Once.Extract.Root.Runs
d_Runs_6 = ()
data T_Runs_6
  = C_constructor_72 (MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (MAlonzo.Code.Once.Spec.Surface.Syntax.T_Module_64 ->
                      [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14])
                     (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                      [MAlonzo.Code.Agda.Builtin.String.T_String_6])
                     (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                      Maybe MAlonzo.Code.Agda.Builtin.String.T_String_6)
                     (MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      Maybe MAlonzo.Code.Once.IR.T_IR_16)
                     ([MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
                      MAlonzo.Code.Once.Spec.Surface.Syntax.T_Module_64 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
                      MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
                      MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      [MAlonzo.Code.Agda.Builtin.String.T_String_6])
                     (Bool ->
                      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
                      Bool ->
                      MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
                      MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (Bool ->
                      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
                      Bool ->
                      MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
                      MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (Bool ->
                      MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (Bool ->
                      MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (Bool ->
                      Bool ->
                      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
                      Bool ->
                      MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
                      MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                     (Bool ->
                      Bool ->
                      MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
                      MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
                      MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
-- Once.Extract.Root.Runs.parse-source
d_parse'45'source_40 ::
  T_Runs_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_parse'45'source_40 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.module-imports
d_module'45'imports_42 ::
  T_Runs_6 ->
  MAlonzo.Code.Once.Spec.Surface.Syntax.T_Module_64 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_module'45'imports_42 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.import-path
d_import'45'path_44 ::
  T_Runs_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_import'45'path_44 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.import-alias
d_import'45'alias_46 ::
  T_Runs_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.String.T_String_6
d_import'45'alias_46 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.main-ir
d_main'45'ir_48 ::
  T_Runs_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16
d_main'45'ir_48 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.resolve-imports
d_resolve'45'imports_50 ::
  T_Runs_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Surface.Syntax.T_Module_64 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_resolve'45'imports_50 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.warnings
d_warnings_52 ::
  T_Runs_6 ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_warnings_52 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.assembly
d_assembly_54 ::
  T_Runs_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assembly_54 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.assembly-unchecked
d_assembly'45'unchecked_56 ::
  T_Runs_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assembly'45'unchecked_56 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.signatures
d_signatures_58 ::
  T_Runs_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_signatures_58 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.check
d_check_60 ::
  T_Runs_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_check_60 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.dump-ir
d_dump'45'ir_62 ::
  T_Runs_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_dump'45'ir_62 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.stats
d_stats_64 ::
  T_Runs_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stats_64 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.format
d_format_66 ::
  T_Runs_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_format_66 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.assembly-vcode
d_assembly'45'vcode_68 ::
  T_Runs_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assembly'45'vcode_68 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.Runs.dump-core-vcode
d_dump'45'core'45'vcode_70 ::
  T_Runs_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_dump'45'core'45'vcode_70 v0
  = case coe v0 of
      C_constructor_72 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
        -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Extract.Root.runs
d_runs_74 :: T_Runs_6
d_runs_74
  = coe
      C_constructor_72 (coe MAlonzo.Code.Once.Parser.d_parseStrict_74)
      (coe MAlonzo.Code.Once.Extract.Names.d_module'45'imports_20)
      (coe MAlonzo.Code.Once.Extract.Names.d_import'45'path_24)
      (coe MAlonzo.Code.Once.Extract.Names.d_import'45'alias_28)
      (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282)
      (coe MAlonzo.Code.Once.Parser.Module.Resolve.d_resolveImports_884)
      (coe MAlonzo.Code.Once.Warnings.d_warningsFor_410)
      (coe MAlonzo.Code.Once.LinCore.Compile.Driver.d_assemblyCore_148)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.Driver.d_assemblyCore'7512'_276)
      (coe MAlonzo.Code.Once.Inspect.d_signatures_40)
      (coe MAlonzo.Code.Once.Inspect.d_check_48)
      (coe MAlonzo.Code.Once.Inspect.d_dumpIR_68)
      (\ v0 v1 -> coe MAlonzo.Code.Once.Measure.du_statsOf_112 v1)
      (coe MAlonzo.Code.Once.Format.d_formatSource_14)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.Driver.d_assemblyCore'7515'_534)
      (coe MAlonzo.Code.Once.LinCore.Compile.Driver.d_dumpCore'7515'_524)
