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

module MAlonzo.Code.Once.LinCore.Compile.Driver where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses
import qualified MAlonzo.Code.Once.CCC.Codegen.ImageExterns
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Compile
import qualified MAlonzo.Code.Once.Compile.Source
import qualified MAlonzo.Code.Once.CompileSrc
import qualified MAlonzo.Code.Once.IR
import qualified MAlonzo.Code.Once.LinCore.Bridge.Program.Build
import qualified MAlonzo.Code.Once.LinCore.Compile.ImageAndFile
import qualified MAlonzo.Code.Once.LinCore.Core.Show
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline
import qualified MAlonzo.Code.Once.LinCore.Inline.Defs
import qualified MAlonzo.Code.Once.Parser.Module.Core
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.Arch
import qualified MAlonzo.Code.Once.Target.Backend
import qualified MAlonzo.Code.Once.Target.Backends

-- Once.LinCore.Compile.Driver.fileOf
d_fileOf_20 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf_20 v0 v1 v2 v3 ~v4 v5 v6 v7
  = du_fileOf_20 v0 v1 v2 v3 v5 v6 v7
du_fileOf_20 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
du_fileOf_20 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_fileAt_90
      (coe v3) (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
         (coe v4) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe
            MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_imageAt_12
            (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
               (coe v4) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
            (coe v5) (coe v6)))
-- Once.LinCore.Compile.Driver.toFileOf
d_toFileOf_38 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 -> AgdaAny -> AgdaAny
d_toFileOf_38 v0 v1 = coe seq (coe v0) (coe v1)
-- Once.LinCore.Compile.Driver.mainAt
d_mainAt_50 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt_50 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_38 (coe v0)
                       (coe
                          du_fileOf_20
                          (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))
                          (coe v1) (coe v2)
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                          (coe v3) (coe v6) (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe
                ("internal error: the sources have no main the program has"
                 ::
                 Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.srcsAt
d_srcsAt_74 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt_74 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_mainAt_50 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAt
d_coreAt_94 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt_94 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_srcsAt_74 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_38 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfter
d_coreAfter_114 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter_114 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_coreAt_94 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreFileOf
d_coreFileOf_136 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreFileOf_136 v0 v1 v2 v3 v4
  = coe
      d_coreAfter_114 (coe v0) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v0) (coe v4))
-- Once.LinCore.Compile.Driver.assemblyCore
d_assemblyCore_148 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyCore_148 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v3)
      (coe d_coreFileOf_136 (coe v3) (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.Compile.Driver.fileOfᵘ
d_fileOf'7512'_172 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7512'_172 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_fileAt'7512'_110
      (coe v3) (coe v0) (coe v1) (coe v2) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
         (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe
            MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_imageAt_12
            (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
               (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
            (coe v6) (coe v7)))
-- Once.LinCore.Compile.Driver.mainAtᵘ
d_mainAt'7512'_192 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7512'_192 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_38 (coe v0)
                       (coe
                          d_fileOf'7512'_172
                          (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))
                          (coe v1) (coe v2)
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'gp_64 (coe v0))
                          (coe v3) (coe v6) (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe
                ("internal error: the sources have no main the program has"
                 ::
                 Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.srcsAtᵘ
d_srcsAt'7512'_216 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7512'_216 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_mainAt'7512'_192 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAtᵘ
d_coreAt'7512'_236 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7512'_236 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_srcsAt'7512'_216 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_38 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterᵘ
d_coreAfter'7512'_256 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7512'_256 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_coreAt'7512'_236 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.assemblyCoreᵘ
d_assemblyCore'7512'_276 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyCore'7512'_276 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v3)
      (coe
         d_coreAfter'7512'_256 (coe v3) (coe v1) (coe v2) (coe v4)
         (coe
            MAlonzo.Code.Once.Compile.d_checkModule_1398
            (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v0) (coe v3) (coe v4)))
-- Once.LinCore.Compile.Driver.fileOfᵛ
d_fileOf'7515'_298 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515'_298 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''8321'_354 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
         (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v6) (coe v7)
-- Once.LinCore.Compile.Driver._.fileOfᵛ₂
d_fileOf'7515''8322'_328 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3418] ->
  AgdaAny
d_fileOf'7515''8322'_328 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10
                         v11 v12 v13 v14 v15
  = du_fileOf'7515''8322'_328 v8 v9 v10 v11 v12 v13 v14 v15
du_fileOf'7515''8322'_328 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3418] ->
  AgdaAny
du_fileOf'7515''8322'_328 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_fileAt'7515'_222
      (coe v3) (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6)
      (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe v7))
-- Once.LinCore.Compile.Driver._.fileOfᵛ₁
d_fileOf'7515''8321'_354 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515''8321'_354 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10
                         v11 v12 v13 v14 v15
  = du_fileOf'7515''8321'_354 v8 v9 v10 v11 v12 v13 v14 v15
du_fileOf'7515''8321'_354 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
du_fileOf'7515''8321'_354 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''8322'_328 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v5) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_192
         (coe v3)
         (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_38 (coe v0))
         (coe v4) (coe v5) (coe v6) (coe v7))
-- Once.LinCore.Compile.Driver.mainAtᵛ
d_mainAt'7515'_374 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7515'_374 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_38 (coe v0)
                       (coe
                          d_fileOf'7515'_298
                          (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))
                          (coe v1) (coe v2)
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'gp_64 (coe v0))
                          (coe v3) (coe v6) (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe
                ("internal error: the sources have no main the program has"
                 ::
                 Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.vcodeSrcs
d_vcodeSrcs_396 ::
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_vcodeSrcs_396 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v0)
      (coe v1)
-- Once.LinCore.Compile.Driver.srcsAtᵛ
d_srcsAt'7515'_404 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7515'_404 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_mainAt'7515'_374 (coe v0) (coe v1) (coe v2)
             (coe d_vcodeSrcs_396 (coe v3) (coe v5))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportMain
d_reportMain_428 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportMain_428 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_reportAtV_184
                       (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                          (coe v1) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe v4) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe ("--report: the module has no main" :: Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportAtᵛ
d_reportAt'7515'_442 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportAt'7515'_442 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v2
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> coe
             d_reportMain_428 (coe v0) (coe d_vcodeSrcs_396 (coe v1) (coe v3))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.report-core
d_report'45'core_466 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_report'45'core_466 ~v0 ~v1 ~v2 ~v3 ~v4 = du_report'45'core_466
du_report'45'core_466 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_report'45'core_466
  = coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
-- Once.LinCore.Compile.Driver.reportAfter
d_reportAfter_478 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportAfter_478 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_reportAt'7515'_442 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportᵛ
d_report'7515'_494 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_report'7515'_494 v0 v1 v2 v3
  = coe
      d_reportAfter_478 (coe v2) (coe v0) (coe v3)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.Compile.Driver.coreAtᵛ
d_coreAt'7515'_506 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7515'_506 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_srcsAt'7515'_404 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_38 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterᵛ
d_coreAfter'7515'_530 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7515'_530 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v5
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> coe
             d_coreAt'7515'_506 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.fileOfᵛᵘ
d_fileOf'7515''7512'_564 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515''7512'_564 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''7512''8321'_590 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
         (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.Compile.Driver._.fileOfᵛᵘ₂
d_fileOf'7515''7512''8322'_584 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3418] ->
  AgdaAny
d_fileOf'7515''7512''8322'_584 v0 v1 v2 v3 ~v4 ~v5 v6 v7 v8 v9
  = du_fileOf'7515''7512''8322'_584 v0 v1 v2 v3 v6 v7 v8 v9
du_fileOf'7515''7512''8322'_584 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3418] ->
  AgdaAny
du_fileOf'7515''7512''8322'_584 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_fileAt'7515''7512'_242
      (coe v3) (coe v0) (coe v1) (coe v2) (coe v6) (coe v4) (coe v5)
      (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe v7))
-- Once.LinCore.Compile.Driver._.fileOfᵛᵘ₁
d_fileOf'7515''7512''8321'_590 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> AgdaAny
d_fileOf'7515''7512''8321'_590 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_fileOf'7515''7512''8321'_590 v0 v1 v2 v3 v4 v6 v7 v8
du_fileOf'7515''7512''8321'_590 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> AgdaAny
du_fileOf'7515''7512''8321'_590 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''7512''8322'_584 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v5) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_192
         (coe v3)
         (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_38 (coe v0))
         (coe v4) (coe v7) (coe v5) (coe v6))
-- Once.LinCore.Compile.Driver.mainAtᵛᵘ
d_mainAt'7515''7512'_598 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7515''7512'_598 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_38 (coe v0)
                       (coe
                          d_fileOf'7515''7512'_564
                          (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))
                          (coe v1) (coe v2)
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'gp_64 (coe v0))
                          (coe v3) (coe v6) (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe
                ("internal error: the sources have no main the program has"
                 ::
                 Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.srcsAtᵛᵘ
d_srcsAt'7515''7512'_622 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7515''7512'_622 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_mainAt'7515''7512'_598 (coe v0) (coe v1) (coe v2)
             (coe d_vcodeSrcs_396 (coe v3) (coe v5))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAtᵛᵘ
d_coreAt'7515''7512'_646 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7515''7512'_646 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_srcsAt'7515''7512'_622 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_38 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterᵛᵘ
d_coreAfter'7515''7512'_670 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7515''7512'_670 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v5
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> coe
             d_coreAt'7515''7512'_646 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.assemblyᵛᵘ
d_assembly'7515''7512'_694 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assembly'7515''7512'_694 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v4)
      (coe
         d_coreAfter'7515''7512'_670 (coe v4) (coe v1) (coe v2) (coe v3)
         (coe v5)
         (coe
            MAlonzo.Code.Once.Compile.d_checkModule_1398
            (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v0) (coe v4) (coe v5)))
-- Once.LinCore.Compile.Driver.coreTextMain
d_coreTextMain_710 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreTextMain_710 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       MAlonzo.Code.Data.String.Base.d_concat_28
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe ("-- the bridge's core\n" :: Data.Text.Text))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Show.d_showDefs_1092
                                (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                         (coe v1)
                                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1346
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                         (coe v1)
                                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe ("main = " :: Data.Text.Text))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Show.d_showTm_928
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                            (coe
                                               MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                               (coe v0))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                               (coe v1)
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1346
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                            (coe
                                               MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                               (coe v0))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                               (coe v1)
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1646
                                         (coe
                                            MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1348
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                               (coe
                                                  MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                  (coe v1)
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                         (coe v4) (coe v5)))
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                      (coe ("\n\n-- after CoreOpt\n" :: Data.Text.Text))
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Show.d_showDefs_1092
                                            (coe
                                               MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                               (coe v0))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                  (coe
                                                     MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                     (coe v1)
                                                     (coe
                                                        MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46
                                               (coe
                                                  MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                        (coe v1)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1346
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                        (coe v1)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                            (coe ("main = " :: Data.Text.Text))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Show.d_showTm_928
                                                  (coe
                                                     MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                        (coe
                                                           MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                           (coe v0))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                           (coe v1)
                                                           (coe
                                                              MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1346
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1346
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1646
                                                        (coe
                                                           MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                           (coe v0))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1348
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                                              (coe
                                                                 MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                                 (coe v0))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                                                                 (coe v1)
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                        (coe v4) (coe v5))))
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                  (coe ("\n" :: Data.Text.Text))
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe ("--dump-core: the module has no main" :: Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreTextᵛ
d_coreText'7515'_732 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreText'7515'_732 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v2
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> coe
             d_coreTextMain_710 (coe v0)
             (coe
                MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v1)
                (coe v3))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterText
d_coreAfterText_746 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfterText_746 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_coreText'7515'_732 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.dumpCoreᵛ
d_dumpCore'7515'_762 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_dumpCore'7515'_762 v0 v1 v2 v3
  = coe
      d_coreAfterText_746 (coe v2) (coe v0) (coe v3)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.Compile.Driver.assemblyCoreᵛ
d_assemblyCore'7515'_772 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyCore'7515'_772 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v4)
      (coe
         d_coreAfter'7515'_530 (coe v4) (coe v2) (coe v3) (coe v0) (coe v5)
         (coe
            MAlonzo.Code.Once.Compile.d_checkModule_1398
            (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v4) (coe v5)))
-- Once.LinCore.Compile.Driver.Path
d_Path_786 = ()
newtype T_Path_786 = C_vcode_788 Bool
-- Once.LinCore.Compile.Driver.Setting
d_Setting_790 = ()
data T_Setting_790
  = C_setting_804 T_Path_786
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 Bool
-- Once.LinCore.Compile.Driver.Setting.path
d_path_798 :: T_Setting_790 -> T_Path_786
d_path_798 v0
  = case coe v0 of
      C_setting_804 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.Setting.alloc
d_alloc_800 ::
  T_Setting_790 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396
d_alloc_800 v0
  = case coe v0 of
      C_setting_804 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.Setting.inlineAlloc
d_inlineAlloc_802 :: T_Setting_790 -> Bool
d_inlineAlloc_802 v0
  = case coe v0 of
      C_setting_804 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreFileAt
d_coreFileAt_808 ::
  T_Setting_790 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreFileAt_808 v0 v1 v2 v3
  = case coe v0 of
      C_setting_804 v4 v5 v6
        -> case coe v4 of
             C_vcode_788 v7
               -> coe
                    d_coreAfter'7515'_530 (coe v2) (coe v5) (coe v6) (coe v7) (coe v3)
                    (coe
                       MAlonzo.Code.Once.Compile.d_checkModule_1398
                       (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.assemblyAt
d_assemblyAt_822 ::
  T_Setting_790 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyAt_822 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v2)
      (coe d_coreFileAt_808 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.Compile.Driver.assemblyFlags
d_assemblyFlags_842 ::
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyFlags_842 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v0
      then if coe v1
             then coe
                    d_assemblyCore'7512'_276 (coe v5) (coe v3) (coe v4) (coe v6)
                    (coe v7)
             else coe
                    d_assemblyCore_148 (coe v5) (coe v3) (coe v4) (coe v6) (coe v7)
      else (if coe v1
              then coe
                     d_assembly'7515''7512'_694 (coe v5) (coe v3) (coe v4) (coe v2)
                     (coe v6) (coe v7)
              else coe
                     d_assemblyAt_822
                     (coe C_setting_804 (coe C_vcode_788 (coe v2)) (coe v3) (coe v4))
                     (coe v5) (coe v6) (coe v7))
-- Once.LinCore.Compile.Driver.settingOrder
d_settingOrder_892 ::
  T_Setting_790 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_settingOrder_892 v0 ~v1 v2 = du_settingOrder_892 v0 v2
du_settingOrder_892 ::
  T_Setting_790 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
du_settingOrder_892 v0 v1
  = case coe v0 of
      C_setting_804 v2 v3 v4
        -> case coe v2 of
             C_vcode_788 v5
               -> coe
                    MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                    (coe
                       MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v5)
                       (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.settingImage
d_settingImage_908 ::
  T_Setting_790 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_750 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3418]
d_settingImage_908 v0 v1 v2 v3 v4 v5 v6
  = case coe v0 of
      C_setting_804 v7 v8 v9
        -> case coe v7 of
             C_vcode_788 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_192
                    (coe v1) (coe v2) (coe v3)
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                       (coe
                          MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v10)
                          (coe v4))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    (coe v5) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.settingCellCopies
d_settingCellCopies_930 ::
  T_Setting_790 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> [Integer]
d_settingCellCopies_930 v0 v1 v2 v3 v4
  = case coe v0 of
      C_setting_804 v5 v6 v7
        -> case coe v5 of
             C_vcode_788 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_cellCopiesV_324
                    (coe v1)
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1632
                       (coe
                          MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v8)
                          (coe v2))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    (coe v3) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
