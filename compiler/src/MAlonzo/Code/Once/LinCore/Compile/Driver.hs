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
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.ABI.Window
import qualified MAlonzo.Code.Once.Target.Arch
import qualified MAlonzo.Code.Once.Target.Backend
import qualified MAlonzo.Code.Once.Target.Backends

-- Once.LinCore.Compile.Driver.fileOf
d_fileOf_22 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf_22 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_fileOf_22 v0 v1 v2 v3 v4 v6 v7 v8
du_fileOf_22 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
du_fileOf_22 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_fileAt_92
      (coe v4) (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
         (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe
            MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_imageAt_12
            (coe v4)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
               (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
            (coe v6) (coe v7)))
-- Once.LinCore.Compile.Driver.toFileOf
d_toFileOf_42 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 -> AgdaAny -> AgdaAny
d_toFileOf_42 v0 v1 = coe seq (coe v0) (coe v1)
-- Once.LinCore.Compile.Driver.mainAt
d_mainAt_54 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt_54 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_42 (coe v0)
                       (coe
                          du_fileOf_22
                          (coe
                             MAlonzo.Code.Once.Target.ABI.Window.d_rooms'45'of_18 (coe v0)
                             (coe v1))
                          (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))
                          (coe v2) (coe v3)
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                          (coe v4) (coe v7) (coe v8)))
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
d_srcsAt_82 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt_82 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_mainAt_54 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAt
d_coreAt_106 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt_106 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_srcsAt_82 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_42 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfter
d_coreAfter_130 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter_130 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v5
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> coe
             d_coreAt_106 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreFileOf
d_coreFileOf_156 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreFileOf_156 v0 v1 v2 v3 v4 v5
  = coe
      d_coreAfter_130 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v2) (coe v0) (coe v5))
-- Once.LinCore.Compile.Driver.assemblyCore
d_assemblyCore_172 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyCore_172 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v3)
      (coe
         d_coreFileOf_156 (coe v3) (coe v4) (coe v0) (coe v1) (coe v2)
         (coe v5))
-- Once.LinCore.Compile.Driver.fileOfᵘ
d_fileOf'7512'_198 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7512'_198 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_fileAt'7512'_114
      (coe v3) (coe v0) (coe v1) (coe v2) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
         (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe
            MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_imageAt_12
            (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
               (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
            (coe v6) (coe v7)))
-- Once.LinCore.Compile.Driver.mainAtᵘ
d_mainAt'7512'_218 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7512'_218 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_42 (coe v0)
                       (coe
                          d_fileOf'7512'_198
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
d_srcsAt'7512'_242 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7512'_242 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_mainAt'7512'_218 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAtᵘ
d_coreAt'7512'_262 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7512'_262 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_srcsAt'7512'_242 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_42 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterᵘ
d_coreAfter'7512'_282 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7512'_282 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_coreAt'7512'_262 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.assemblyCoreᵘ
d_assemblyCore'7512'_302 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyCore'7512'_302 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v3)
      (coe
         d_coreAfter'7512'_282 (coe v3) (coe v1) (coe v2) (coe v4)
         (coe
            MAlonzo.Code.Once.Compile.d_checkModule_1398
            (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v0) (coe v3) (coe v4)))
-- Once.LinCore.Compile.Driver.fileOfᵛ
d_fileOf'7515'_326 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515'_326 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      du_fileOf'7515''8321'_384 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
         (coe v6) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v7) (coe v8)
-- Once.LinCore.Compile.Driver._.fileOfᵛ₂
d_fileOf'7515''8322'_358 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  AgdaAny
d_fileOf'7515''8322'_358 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
                         v11 v12 v13 v14 v15 v16
  = du_fileOf'7515''8322'_358 v0 v9 v10 v11 v12 v13 v14 v15 v16
du_fileOf'7515''8322'_358 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  AgdaAny
du_fileOf'7515''8322'_358 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_fileAt'7515'_226
      (coe v4) (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe v7) (coe v8)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe v8))
-- Once.LinCore.Compile.Driver._.fileOfᵛ₁
d_fileOf'7515''8321'_384 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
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
d_fileOf'7515''8321'_384 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
                         v11 v12 v13 v14 v15 v16
  = du_fileOf'7515''8321'_384 v0 v9 v10 v11 v12 v13 v14 v15 v16
du_fileOf'7515''8321'_384 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
du_fileOf'7515''8321'_384 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      du_fileOf'7515''8322'_358 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4) (coe v6) (coe v7) (coe v8)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_196
         (coe v4)
         (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_38 (coe v1))
         (coe v5) (coe v6) (coe v7) (coe v8))
-- Once.LinCore.Compile.Driver.mainAtᵛ
d_mainAt'7515'_404 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7515'_404 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_42 (coe v0)
                       (coe
                          d_fileOf'7515'_326
                          (coe
                             MAlonzo.Code.Once.Target.ABI.Window.d_rooms'45'of_18 (coe v0)
                             (coe v1))
                          (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))
                          (coe v2) (coe v3)
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                          (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'gp_64 (coe v0))
                          (coe v4) (coe v7) (coe v8)))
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
d_vcodeSrcs_430 ::
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_vcodeSrcs_430 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v0)
      (coe v1)
-- Once.LinCore.Compile.Driver.srcsAtᵛ
d_srcsAt'7515'_438 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7515'_438 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v5
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> coe
             d_mainAt'7515'_404 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe d_vcodeSrcs_430 (coe v4) (coe v6))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportMain
d_reportMain_466 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportMain_466 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_reportAtV_188
                       (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                          (coe v1) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe v4) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe ("--report: the module has no main" :: Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportAtᵛ
d_reportAt'7515'_480 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportAt'7515'_480 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v2
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> coe
             d_reportMain_466 (coe v0) (coe d_vcodeSrcs_430 (coe v1) (coe v3))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportAfter
d_reportAfter_494 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportAfter_494 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_reportAt'7515'_480 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportᵛ
d_report'7515'_510 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_report'7515'_510 v0 v1 v2 v3
  = coe
      d_reportAfter_494 (coe v2) (coe v0) (coe v3)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.Compile.Driver.coreAtᵛ
d_coreAt'7515'_522 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7515'_522 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             d_srcsAt'7515'_438 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_42 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterᵛ
d_coreAfter'7515'_550 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7515'_550 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7 -> coe v6
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
        -> coe
             d_coreAt'7515'_522 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.fileOfᵛᵘ
d_fileOf'7515''7512'_588 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515''7512'_588 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''7512''8321'_614 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
         (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.Compile.Driver._.fileOfᵛᵘ₂
d_fileOf'7515''7512''8322'_608 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  AgdaAny
d_fileOf'7515''7512''8322'_608 v0 v1 v2 v3 ~v4 ~v5 v6 v7 v8 v9
  = du_fileOf'7515''7512''8322'_608 v0 v1 v2 v3 v6 v7 v8 v9
du_fileOf'7515''7512''8322'_608 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  AgdaAny
du_fileOf'7515''7512''8322'_608 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_fileAt'7515''7512'_248
      (coe v3) (coe v0) (coe v1) (coe v2) (coe v6) (coe v4) (coe v5)
      (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe v7))
-- Once.LinCore.Compile.Driver._.fileOfᵛᵘ₁
d_fileOf'7515''7512''8321'_614 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> AgdaAny
d_fileOf'7515''7512''8321'_614 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_fileOf'7515''7512''8321'_614 v0 v1 v2 v3 v4 v6 v7 v8
du_fileOf'7515''7512''8321'_614 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> AgdaAny
du_fileOf'7515''7512''8321'_614 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''7512''8322'_608 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v5) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_196
         (coe v3)
         (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_38 (coe v0))
         (coe v4) (coe v7) (coe v5) (coe v6))
-- Once.LinCore.Compile.Driver.mainAtᵛᵘ
d_mainAt'7515''7512'_622 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7515''7512'_622 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_42 (coe v0)
                       (coe
                          d_fileOf'7515''7512'_588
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
d_srcsAt'7515''7512'_646 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7515''7512'_646 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_mainAt'7515''7512'_622 (coe v0) (coe v1) (coe v2)
             (coe d_vcodeSrcs_430 (coe v3) (coe v5))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAtᵛᵘ
d_coreAt'7515''7512'_670 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7515''7512'_670 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_srcsAt'7515''7512'_646 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_42 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterᵛᵘ
d_coreAfter'7515''7512'_694 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7515''7512'_694 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v5
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> coe
             d_coreAt'7515''7512'_670 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.assemblyᵛᵘ
d_assembly'7515''7512'_718 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assembly'7515''7512'_718 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v4)
      (coe
         d_coreAfter'7515''7512'_694 (coe v4) (coe v1) (coe v2) (coe v3)
         (coe v5)
         (coe
            MAlonzo.Code.Once.Compile.d_checkModule_1398
            (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v0) (coe v4) (coe v5)))
-- Once.LinCore.Compile.Driver.coreTextMain
d_coreTextMain_734 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreTextMain_734 v0 v1 v2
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
                                MAlonzo.Code.Once.LinCore.Core.Show.d_showDefs_1086
                                (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                         (coe v1)
                                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                         (coe v1)
                                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe ("main = " :: Data.Text.Text))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Show.d_showTm_922
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                            (coe
                                               MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                               (coe v0))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                               (coe v1)
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                            (coe
                                               MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                               (coe v0))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                               (coe v1)
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
                                         (coe
                                            MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                               (coe
                                                  MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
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
                                            MAlonzo.Code.Once.LinCore.Core.Show.d_showDefs_1086
                                            (coe
                                               MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                               (coe v0))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                  (coe
                                                     MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                                     (coe v1)
                                                     (coe
                                                        MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46
                                               (coe
                                                  MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                                        (coe v1)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                                        (coe v1)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                            (coe ("main = " :: Data.Text.Text))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Show.d_showTm_922
                                                  (coe
                                                     MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                        (coe
                                                           MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                           (coe v0))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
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
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
                                                        (coe
                                                           MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                           (coe v0))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                                                              (coe
                                                                 MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                                 (coe v0))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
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
d_coreText'7515'_756 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreText'7515'_756 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v2
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> coe
             d_coreTextMain_734 (coe v0)
             (coe
                MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v1)
                (coe v3))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterText
d_coreAfterText_770 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfterText_770 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_coreText'7515'_756 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.dumpCoreᵛ
d_dumpCore'7515'_786 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_dumpCore'7515'_786 v0 v1 v2 v3
  = coe
      d_coreAfterText_770 (coe v2) (coe v0) (coe v3)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.Compile.Driver.Path
d_Path_796 = ()
newtype T_Path_796 = C_vcode_798 Bool
-- Once.LinCore.Compile.Driver.Setting
d_Setting_800 = ()
data T_Setting_800
  = C_setting_814 T_Path_796
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 Bool
-- Once.LinCore.Compile.Driver.Setting.path
d_path_808 :: T_Setting_800 -> T_Path_796
d_path_808 v0
  = case coe v0 of
      C_setting_814 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.Setting.alloc
d_alloc_810 ::
  T_Setting_800 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396
d_alloc_810 v0
  = case coe v0 of
      C_setting_814 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.Setting.inlineAlloc
d_inlineAlloc_812 :: T_Setting_800 -> Bool
d_inlineAlloc_812 v0
  = case coe v0 of
      C_setting_814 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreFileAt
d_coreFileAt_818 ::
  T_Setting_800 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreFileAt_818 v0 v1 v2 v3 v4
  = case coe v0 of
      C_setting_814 v5 v6 v7
        -> case coe v5 of
             C_vcode_798 v8
               -> coe
                    d_coreAfter'7515'_550 (coe v2) (coe v3) (coe v6) (coe v7) (coe v8)
                    (coe v4)
                    (coe
                       MAlonzo.Code.Once.Compile.d_checkModule_1398
                       (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.assemblyAt
d_assemblyAt_836 ::
  T_Setting_800 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyAt_836 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v2)
      (coe d_coreFileAt_818 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.Compile.Driver.assemblyFlags
d_assemblyFlags_858 ::
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyFlags_858 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = if coe v0
      then if coe v1
             then coe
                    d_assemblyCore'7512'_302 (coe v5) (coe v3) (coe v4) (coe v6)
                    (coe v8)
             else coe
                    d_assemblyCore_172 (coe v5) (coe v3) (coe v4) (coe v6) (coe v7)
                    (coe v8)
      else (if coe v1
              then coe
                     d_assembly'7515''7512'_718 (coe v5) (coe v3) (coe v4) (coe v2)
                     (coe v6) (coe v8)
              else coe
                     d_assemblyAt_836
                     (coe C_setting_814 (coe C_vcode_798 (coe v2)) (coe v3) (coe v4))
                     (coe v5) (coe v6) (coe v7) (coe v8))
-- Once.LinCore.Compile.Driver.settingOrder
d_settingOrder_916 ::
  T_Setting_800 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_settingOrder_916 v0 ~v1 v2 = du_settingOrder_916 v0 v2
du_settingOrder_916 ::
  T_Setting_800 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
du_settingOrder_916 v0 v1
  = case coe v0 of
      C_setting_814 v2 v3 v4
        -> case coe v2 of
             C_vcode_798 v5
               -> coe
                    MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                    (coe
                       MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v5)
                       (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.settingImage
d_settingImage_932 ::
  T_Setting_800 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_788 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_settingImage_932 v0 v1 v2 v3 v4 v5 v6
  = case coe v0 of
      C_setting_814 v7 v8 v9
        -> case coe v7 of
             C_vcode_798 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_196
                    (coe v1) (coe v2) (coe v3)
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                       (coe
                          MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v10)
                          (coe v4))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    (coe v5) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.settingCellCopies
d_settingCellCopies_954 ::
  T_Setting_800 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> [Integer]
d_settingCellCopies_954 v0 v1 v2 v3 v4
  = case coe v0 of
      C_setting_814 v5 v6 v7
        -> case coe v5 of
             C_vcode_798 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_cellCopiesV_322
                    (coe v1)
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1626
                       (coe
                          MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_578 (coe v8)
                          (coe v2))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    (coe v3) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
