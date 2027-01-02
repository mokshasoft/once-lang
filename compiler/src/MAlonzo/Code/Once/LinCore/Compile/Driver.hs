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
import qualified MAlonzo.Code.Once.LinCore.Compile.RegisterOpsAt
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

-- Once.LinCore.Compile.Driver.toFileOf
d_toFileOf_10 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 -> AgdaAny -> AgdaAny
d_toFileOf_10 v0 v1 = coe seq (coe v0) (coe v1)
-- Once.LinCore.Compile.Driver.fileOfᵛ
d_fileOf'7515'_30 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515'_30 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      du_fileOf'7515''8321'_88 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
         (coe v6) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v7) (coe v8)
-- Once.LinCore.Compile.Driver._.fileOfᵛ₂
d_fileOf'7515''8322'_62 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  AgdaAny
d_fileOf'7515''8322'_62 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
                        v11 v12 v13 v14 v15 v16
  = du_fileOf'7515''8322'_62 v0 v9 v10 v11 v12 v13 v14 v15 v16
du_fileOf'7515''8322'_62 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  AgdaAny
du_fileOf'7515''8322'_62 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_fileAt'7515'_230
      (coe v4) (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe v7) (coe v8)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe v8))
-- Once.LinCore.Compile.Driver._.fileOfᵛ₁
d_fileOf'7515''8321'_88 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515''8321'_88 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
                        v11 v12 v13 v14 v15 v16
  = du_fileOf'7515''8321'_88 v0 v9 v10 v11 v12 v13 v14 v15 v16
du_fileOf'7515''8321'_88 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
du_fileOf'7515''8321'_88 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      du_fileOf'7515''8322'_62 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4) (coe v6) (coe v7) (coe v8)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_194
         (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.Compile.RegisterOpsAt.d_opsAt_10 (coe v3)
            (coe v2)
            (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_40 (coe v1)))
         (coe v5) (coe v6) (coe v7) (coe v8))
-- Once.LinCore.Compile.Driver.mainAtᵛ
d_mainAt'7515'_108 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7515'_108 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_10 (coe v0)
                       (coe
                          d_fileOf'7515'_30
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
d_vcodeSrcs_134 ::
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_vcodeSrcs_134 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_692 (coe v0)
      (coe v1)
-- Once.LinCore.Compile.Driver.srcsAtᵛ
d_srcsAt'7515'_142 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7515'_142 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v5
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> coe
             d_mainAt'7515'_108 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe d_vcodeSrcs_134 (coe v4) (coe v6))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportMain
d_reportMain_170 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportMain_170 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_reportAtV_186
                       (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
                          (coe v1) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe v4) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe ("--report: the module has no main" :: Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportAtᵛ
d_reportAt'7515'_184 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportAt'7515'_184 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v2
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> coe
             d_reportMain_170 (coe v0) (coe d_vcodeSrcs_134 (coe v1) (coe v3))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportAfter
d_reportAfter_198 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_reportAfter_198 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_reportAt'7515'_184 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.reportᵛ
d_report'7515'_214 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_report'7515'_214 v0 v1 v2 v3
  = coe
      d_reportAfter_198 (coe v2) (coe v0) (coe v3)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.Compile.Driver.coreAtᵛ
d_coreAt'7515'_226 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7515'_226 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             d_srcsAt'7515'_142 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_10 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_36
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterᵛ
d_coreAfter'7515'_254 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7515'_254 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7 -> coe v6
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
        -> coe
             d_coreAt'7515'_226 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.fileOfᵛᵘ
d_fileOf'7515''7512'_292 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515''7512'_292 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''7512''8321'_318 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
         (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.Compile.Driver._.fileOfᵛᵘ₂
d_fileOf'7515''7512''8322'_312 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  AgdaAny
d_fileOf'7515''7512''8322'_312 v0 v1 v2 v3 ~v4 ~v5 v6 v7 v8 v9
  = du_fileOf'7515''7512''8322'_312 v0 v1 v2 v3 v6 v7 v8 v9
du_fileOf'7515''7512''8322'_312 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  AgdaAny
du_fileOf'7515''7512''8322'_312 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_fileAt'7515''7512'_252
      (coe v3) (coe v0) (coe v1) (coe v2) (coe v6) (coe v4) (coe v5)
      (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe v7))
-- Once.LinCore.Compile.Driver._.fileOfᵛᵘ₁
d_fileOf'7515''7512''8321'_318 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> AgdaAny
d_fileOf'7515''7512''8321'_318 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_fileOf'7515''7512''8321'_318 v0 v1 v2 v3 v4 v6 v7 v8
du_fileOf'7515''7512''8321'_318 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> AgdaAny
du_fileOf'7515''7512''8321'_318 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''7512''8322'_312 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v5) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_194
         (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Compile.RegisterOpsAt.d_opsAt_10 (coe v2)
            (coe v1)
            (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_40 (coe v0)))
         (coe v4) (coe v7) (coe v5) (coe v6))
-- Once.LinCore.Compile.Driver.mainAtᵛᵘ
d_mainAt'7515''7512'_326 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7515''7512'_326 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_10 (coe v0)
                       (coe
                          d_fileOf'7515''7512'_292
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
d_srcsAt'7515''7512'_350 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7515''7512'_350 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_mainAt'7515''7512'_326 (coe v0) (coe v1) (coe v2)
             (coe d_vcodeSrcs_134 (coe v3) (coe v5))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAtᵛᵘ
d_coreAt'7515''7512'_374 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7515''7512'_374 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_srcsAt'7515''7512'_350 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_10 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_36
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterᵛᵘ
d_coreAfter'7515''7512'_398 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7515''7512'_398 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v5
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> coe
             d_coreAt'7515''7512'_374 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.assemblyᵛᵘ
d_assembly'7515''7512'_422 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assembly'7515''7512'_422 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v4)
      (coe
         d_coreAfter'7515''7512'_398 (coe v4) (coe v1) (coe v2) (coe v3)
         (coe v5)
         (coe
            MAlonzo.Code.Once.Compile.d_checkModule_1398
            (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v0) (coe v4) (coe v5)))
-- Once.LinCore.Compile.Driver.coreTextMain
d_coreTextMain_438 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreTextMain_438 v0 v1 v2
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
                                MAlonzo.Code.Once.LinCore.Core.Show.d_showDefs_1130
                                (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
                                         (coe v1)
                                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe ("main = " :: Data.Text.Text))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Show.d_showTm_966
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
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
                                               (coe v1)
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1714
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
                                                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                            MAlonzo.Code.Once.LinCore.Core.Show.d_showDefs_1130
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
                                                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
                                                        (coe v1)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                            (coe ("main = " :: Data.Text.Text))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Show.d_showTm_966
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
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1714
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
                                                                 MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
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
d_coreText'7515'_460 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreText'7515'_460 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v2
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> coe
             d_coreTextMain_438 (coe v0)
             (coe
                MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_692 (coe v1)
                (coe v3))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreAfterText
d_coreAfterText_474 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfterText_474 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_coreText'7515'_460 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.dumpCoreᵛ
d_dumpCore'7515'_490 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_dumpCore'7515'_490 v0 v1 v2 v3
  = coe
      d_coreAfterText_474 (coe v2) (coe v0) (coe v3)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.Compile.Driver.Path
d_Path_500 = ()
newtype T_Path_500 = C_vcode_502 Bool
-- Once.LinCore.Compile.Driver.Setting
d_Setting_504 = ()
data T_Setting_504
  = C_setting_518 T_Path_500
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 Bool
-- Once.LinCore.Compile.Driver.Setting.path
d_path_512 :: T_Setting_504 -> T_Path_500
d_path_512 v0
  = case coe v0 of
      C_setting_518 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.Setting.alloc
d_alloc_514 ::
  T_Setting_504 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94
d_alloc_514 v0
  = case coe v0 of
      C_setting_518 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.Setting.inlineAlloc
d_inlineAlloc_516 :: T_Setting_504 -> Bool
d_inlineAlloc_516 v0
  = case coe v0 of
      C_setting_518 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.coreFileAt
d_coreFileAt_522 ::
  T_Setting_504 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreFileAt_522 v0 v1 v2 v3 v4
  = case coe v0 of
      C_setting_518 v5 v6 v7
        -> case coe v5 of
             C_vcode_502 v8
               -> coe
                    d_coreAfter'7515'_254 (coe v2) (coe v3) (coe v6) (coe v7) (coe v8)
                    (coe v4)
                    (coe
                       MAlonzo.Code.Once.Compile.d_checkModule_1398
                       (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.assemblyAt
d_assemblyAt_540 ::
  T_Setting_504 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyAt_540 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v2)
      (coe d_coreFileAt_522 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.Compile.Driver.assemblyFlags
d_assemblyFlags_560 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyFlags_560 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v0
      then coe
             d_assembly'7515''7512'_422 (coe v4) (coe v2) (coe v3) (coe v1)
             (coe v5) (coe v7)
      else coe
             d_assemblyAt_540
             (coe C_setting_518 (coe C_vcode_502 (coe v1)) (coe v2) (coe v3))
             (coe v4) (coe v5) (coe v6) (coe v7)
-- Once.LinCore.Compile.Driver.settingOrder
d_settingOrder_590 ::
  T_Setting_504 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_settingOrder_590 v0 ~v1 v2 = du_settingOrder_590 v0 v2
du_settingOrder_590 ::
  T_Setting_504 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
du_settingOrder_590 v0 v1
  = case coe v0 of
      C_setting_518 v2 v3 v4
        -> case coe v2 of
             C_vcode_502 v5
               -> coe
                    MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
                    (coe
                       MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_692 (coe v5)
                       (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.settingImage
d_settingImage_606 ::
  T_Setting_504 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_settingImage_606 v0 v1 v2 v3 v4 v5 v6
  = case coe v0 of
      C_setting_518 v7 v8 v9
        -> case coe v7 of
             C_vcode_502 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_194
                    (coe v1)
                    (coe
                       MAlonzo.Code.Once.LinCore.Compile.RegisterOpsAt.d_opsAt_10 (coe v9)
                       (coe v8) (coe v2))
                    (coe v3)
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
                       (coe
                          MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_692 (coe v10)
                          (coe v4))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    (coe v5) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Driver.settingCellCopies
d_settingCellCopies_628 ::
  T_Setting_504 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> [Integer]
d_settingCellCopies_628 v0 v1 v2 v3 v4
  = case coe v0 of
      C_setting_518 v5 v6 v7
        -> case coe v5 of
             C_vcode_502 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_cellCopiesV_326
                    (coe v1)
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1700
                       (coe
                          MAlonzo.Code.Once.LinCore.Inline.Defs.d_inlineDefs_692 (coe v8)
                          (coe v2))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    (coe v3) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
