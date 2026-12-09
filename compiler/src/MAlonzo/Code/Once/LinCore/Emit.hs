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

module MAlonzo.Code.Once.LinCore.Emit where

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
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.CoreOpt
import qualified MAlonzo.Code.Once.LinCore.ExprBuild
import qualified MAlonzo.Code.Once.LinCore.ExprImage
import qualified MAlonzo.Code.Once.LinCore.InlineDefs
import qualified MAlonzo.Code.Once.LinCore.ShowCore
import qualified MAlonzo.Code.Once.Parser.Module.Core
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.Arch
import qualified MAlonzo.Code.Once.Target.Backend
import qualified MAlonzo.Code.Once.Target.Backends

-- Once.LinCore.Emit.fileOf
d_fileOf_18 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf_18 v0 v1 v2 v3 ~v4 v5 v6 v7
  = du_fileOf_18 v0 v1 v2 v3 v5 v6 v7
du_fileOf_18 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
du_fileOf_18 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.ExprImage.du_fileAt_88 (coe v3) (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518 (coe v4)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe
            MAlonzo.Code.Once.LinCore.ExprImage.du_imageAt_10 (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518 (coe v4)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
            (coe v5) (coe v6)))
-- Once.LinCore.Emit.toFileOf
d_toFileOf_36 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 -> AgdaAny -> AgdaAny
d_toFileOf_36 v0 v1 = coe seq (coe v0) (coe v1)
-- Once.LinCore.Emit.mainAt
d_mainAt_48 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt_48 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_36 (coe v0)
                       (coe
                          du_fileOf_18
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
-- Once.LinCore.Emit.srcsAt
d_srcsAt_72 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt_72 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_mainAt_48 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreAt
d_coreAt_92 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt_92 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_srcsAt_72 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_36 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreAfter
d_coreAfter_112 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter_112 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_coreAt_92 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreFileOf
d_coreFileOf_134 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreFileOf_134 v0 v1 v2 v3 v4
  = coe
      d_coreAfter_112 (coe v0) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v0) (coe v4))
-- Once.LinCore.Emit.assemblyCore
d_assemblyCore_146 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyCore_146 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v3)
      (coe d_coreFileOf_134 (coe v3) (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.Emit.fileOfᵘ
d_fileOf'7512'_170 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7512'_170 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.ExprImage.d_fileAt'7512'_108 (coe v3)
      (coe v0) (coe v1) (coe v2) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518 (coe v5)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe
            MAlonzo.Code.Once.LinCore.ExprImage.du_imageAt_10 (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518 (coe v5)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
            (coe v6) (coe v7)))
-- Once.LinCore.Emit.mainAtᵘ
d_mainAt'7512'_190 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7512'_190 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_36 (coe v0)
                       (coe
                          d_fileOf'7512'_170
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
-- Once.LinCore.Emit.srcsAtᵘ
d_srcsAt'7512'_214 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7512'_214 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_mainAt'7512'_190 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreAtᵘ
d_coreAt'7512'_234 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7512'_234 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             d_srcsAt'7512'_214 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_36 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreAfterᵘ
d_coreAfter'7512'_254 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7512'_254 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_coreAt'7512'_234 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.assemblyCoreᵘ
d_assemblyCore'7512'_274 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyCore'7512'_274 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v3)
      (coe
         d_coreAfter'7512'_254 (coe v3) (coe v1) (coe v2) (coe v4)
         (coe
            MAlonzo.Code.Once.Compile.d_checkModule_1398
            (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v0) (coe v3) (coe v4)))
-- Once.LinCore.Emit.fileOfᵛ
d_fileOf'7515'_296 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
d_fileOf'7515'_296 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''8321'_352 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518 (coe v5)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v6) (coe v7)
-- Once.LinCore.Emit._.fileOfᵛ₂
d_fileOf'7515''8322'_326 ::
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  AgdaAny
d_fileOf'7515''8322'_326 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10
                         v11 v12 v13 v14 v15
  = du_fileOf'7515''8322'_326 v8 v9 v10 v11 v12 v13 v14 v15
du_fileOf'7515''8322'_326 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  AgdaAny
du_fileOf'7515''8322'_326 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.ExprImage.d_fileAt'7515'_204 (coe v3)
      (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.ImageExterns.d_image'45'externs_52
         (coe v7))
-- Once.LinCore.Emit._.fileOfᵛ₁
d_fileOf'7515''8321'_352 ::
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
d_fileOf'7515''8321'_352 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10
                         v11 v12 v13 v14 v15
  = du_fileOf'7515''8321'_352 v8 v9 v10 v11 v12 v13 v14 v15
du_fileOf'7515''8321'_352 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> AgdaAny
du_fileOf'7515''8321'_352 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOf'7515''8322'_326 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v5) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.ExprImage.d_imageAtV_174 (coe v3)
         (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_38 (coe v0))
         (coe v4) (coe v5) (coe v6) (coe v7))
-- Once.LinCore.Emit.mainAtᵛ
d_mainAt'7515'_372 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mainAt'7515'_372 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       d_toFileOf_36 (coe v0)
                       (coe
                          d_fileOf'7515'_296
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
-- Once.LinCore.Emit.srcsAtᵛ
d_srcsAt'7515'_396 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_srcsAt'7515'_396 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v4
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_mainAt'7515'_372 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.InlineDefs.d_inlineDefs_504 (coe v3)
                (coe v5))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreAtᵛ
d_coreAt'7515'_420 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  Maybe MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAt'7515'_420 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_srcsAt'7515'_396 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                d_toFileOf_36 (coe v0)
                (coe
                   MAlonzo.Code.Once.Target.Backend.d_empty_34
                   (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreAfterᵛ
d_coreAfter'7515'_444 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfter'7515'_444 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6 -> coe v5
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> coe
             d_coreAt'7515'_420 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe MAlonzo.Code.Once.Compile.d_moduleToIR_1282 (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreTextMain
d_coreTextMain_470 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreTextMain_470 v0 v1 v2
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
                                MAlonzo.Code.Once.LinCore.ShowCore.du_showDefs_966
                                (coe
                                   MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
                                   (coe
                                      MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518
                                         (coe v1)
                                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                (coe
                                   MAlonzo.Code.Once.LinCore.ExprBuild.d_defs_1342
                                   (coe
                                      MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348
                                      (coe
                                         MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                         (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518
                                         (coe v1)
                                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe ("main = " :: Data.Text.Text))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.ShowCore.du_showTm_894
                                      (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                      (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                      (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.ExprBuild.du_mainCore_1532
                                         (coe
                                            MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.ExprBuild.d_rs_1344
                                            (coe
                                               MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348
                                               (coe
                                                  MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518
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
                                            MAlonzo.Code.Once.LinCore.ShowCore.du_showDefs_966
                                            (coe
                                               MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348
                                                  (coe
                                                     MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518
                                                     (coe v1)
                                                     (coe
                                                        MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.d_optDefs_1896
                                               (coe
                                                  MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518
                                                        (coe v1)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.ExprBuild.d_defs_1342
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518
                                                        (coe v1)
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                            (coe ("main = " :: Data.Text.Text))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.ShowCore.du_showTm_894
                                                  (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                                  (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                                  (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.d_opt_1786
                                                     (coe
                                                        MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348
                                                           (coe
                                                              MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                                     (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                                     (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.ExprBuild.du_mainCore_1532
                                                        (coe
                                                           MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                           (coe v0))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.ExprBuild.d_rs_1344
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348
                                                              (coe
                                                                 MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62
                                                                 (coe v0))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.ExprBuild.du_srcOrder_1518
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
-- Once.LinCore.Emit.coreTextᵛ
d_coreText'7515'_492 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreText'7515'_492 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v2
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> coe
             d_coreTextMain_470 (coe v0)
             (coe
                MAlonzo.Code.Once.LinCore.InlineDefs.d_inlineDefs_504 (coe v1)
                (coe v3))
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.coreAfterText
d_coreAfterText_506 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  Bool ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_coreAfterText_506 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             d_coreText'7515'_492 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
                (coe MAlonzo.Code.Once.IR.C_Heap_8)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Emit.dumpCoreᵛ
d_dumpCore'7515'_522 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_dumpCore'7515'_522 v0 v1 v2 v3
  = coe
      d_coreAfterText_506 (coe v2) (coe v0) (coe v3)
      (coe
         MAlonzo.Code.Once.Compile.d_checkModule_1398
         (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.Emit.assemblyCoreᵛ
d_assemblyCore'7515'_532 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_assemblyCore'7515'_532 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.Compile.d_printResult_1410 (coe v4)
      (coe
         d_coreAfter'7515'_444 (coe v4) (coe v2) (coe v3) (coe v0) (coe v5)
         (coe
            MAlonzo.Code.Once.Compile.d_checkModule_1398
            (coe MAlonzo.Code.Once.IR.C_Heap_8) (coe v1) (coe v4) (coe v5)))
