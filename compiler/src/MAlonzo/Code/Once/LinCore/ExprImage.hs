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

module MAlonzo.Code.Once.LinCore.ExprImage where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses
import qualified MAlonzo.Code.Once.CCC.Codegen.RoomChecks
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Compile.Source
import qualified MAlonzo.Code.Once.LinCore.CopyFree
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.CoreOptL
import qualified MAlonzo.Code.Once.LinCore.ExprBuild
import qualified MAlonzo.Code.Once.LinCore.Image
import qualified MAlonzo.Code.Once.LinCore.ImageBlocks
import qualified MAlonzo.Code.Once.LinCore.Keys
import qualified MAlonzo.Code.Once.LinCore.Linear
import qualified MAlonzo.Code.Once.LinCore.Loader
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VEmit
import qualified MAlonzo.Code.Once.LinCore.VLower
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.Backend

-- Once.LinCore.ExprImage.imageAt
d_imageAt_10 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_imageAt_10 v0 ~v1 v2 v3 v4 = du_imageAt_10 v0 v2 v3 v4
du_imageAt_10 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_imageAt_10 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Lower.du_image_3318 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.Loader.d_bw_6)
      (coe
         MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.ExprBuild.d_defs_1342
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.ExprBuild.du_mainCore_1532 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_rs_1344
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
               (coe v1)))
         (coe v2) (coe v3))
      (coe MAlonzo.Code.Once.LinCore.Loader.d_ldConst_10)
      (coe
         MAlonzo.Code.Once.LinCore.Keys.d_univ_2954 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Loader.d_bw_6)
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
               (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_defs_1342
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
               (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.du_mainCore_1532 (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_rs_1344
               (coe
                  MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
                  (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.ExprImage.blocksAt
d_blocksAt_20 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
d_blocksAt_20 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.ImageBlocks.du_imageBlocks_70
      (coe
         MAlonzo.Code.Once.LinCore.Keys.d_univ_2954 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Loader.d_bw_6)
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
               (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_defs_1342
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
               (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.du_mainCore_1532 (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_rs_1344
               (coe
                  MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
                  (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.ExprImage.imageAtˣ
d_imageAt'739'_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_imageAt'739'_28 v0 ~v1 v2 v3 v4 v5
  = du_imageAt'739'_28 v0 v2 v3 v4 v5
du_imageAt'739'_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_imageAt'739'_28 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_142
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_402
         (coe v1) (coe du_imageAt_10 (coe v0) (coe v2) (coe v3) (coe v4)))
      (coe du_imageAt_10 (coe v0) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.ExprImage.imageAtᶜ
d_imageAt'7580'_40 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_imageAt'7580'_40 v0 ~v1 v2 v3 v4 v5
  = du_imageAt'7580'_40 v0 v2 v3 v4 v5
du_imageAt'7580'_40 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_imageAt'7580'_40 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_142
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_402
         (coe v1)
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_194
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_286
               (coe du_imageAt_10 (coe v0) (coe v2) (coe v3) (coe v4)))
            (coe du_imageAt_10 (coe v0) (coe v2) (coe v3) (coe v4))))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_194
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_286
            (coe du_imageAt_10 (coe v0) (coe v2) (coe v3) (coe v4)))
         (coe du_imageAt_10 (coe v0) (coe v2) (coe v3) (coe v4)))
-- Once.LinCore.ExprImage.imageAtₘ
d_imageAt'8344'_54 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_imageAt'8344'_54 v0 v1
  = if coe v1
      then \ v2 v3 v4 v5 v6 ->
             coe du_imageAt'739'_28 (coe v0) v3 v4 v5 v6
      else (\ v2 v3 v4 v5 v6 ->
              coe du_imageAt'7580'_40 (coe v0) v3 v4 v5 v6)
-- Once.LinCore.ExprImage.ofImageₘ
d_ofImage'8344'_56 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_ofImage'8344'_56 ~v0 v1 v2 v3 = du_ofImage'8344'_56 v1 v2 v3
du_ofImage'8344'_56 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_ofImage'8344'_56 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_142
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_402
                (coe v1) (coe v2))
             v2
      else coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_142
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_402
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_194
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_286
                      (coe v2))
                   (coe v2)))
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_194
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_286
                   (coe v2))
                (coe v2))
-- Once.LinCore.ExprImage.fileOfImage
d_fileOfImage_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileOfImage_70 ~v0 v1 v2 v3 v4 v5 v6
  = du_fileOfImage_70 v1 v2 v3 v4 v5 v6
du_fileOfImage_70 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
du_fileOfImage_70 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v0
      (MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_166
         (coe du_ofImage'8344'_56 (coe v2) (coe v1) (coe v3)))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v0))
         (coe v4))
      v5
-- Once.LinCore.ExprImage.fileAt
d_fileAt_88 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt_88 v0 v1 v2 v3 ~v4 v5 v6 v7 v8
  = du_fileAt_88 v0 v1 v2 v3 v5 v6 v7 v8
du_fileAt_88 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
du_fileAt_88 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_fileOfImage_70 (coe v1) (coe v2) (coe v3)
      (coe du_imageAt_10 (coe v0) (coe v4) (coe v5) (coe v6))
      (coe d_blocksAt_20 (coe v0) (coe v4) (coe v5) (coe v6)) (coe v7)
-- Once.LinCore.ExprImage.fileAtᵘ
d_fileAt'7512'_108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7512'_108 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v1
      (coe d_imageAt'8344'_54 v0 v3 v4 v2 v5 v6 v7)
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v1))
         (coe d_blocksAt_20 (coe v0) (coe v5) (coe v6) (coe v7)))
      v8
-- Once.LinCore.ExprImage.InlineOp
d_InlineOp_124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_InlineOp_124 = erased
-- Once.LinCore.ExprImage.imageU
d_imageU_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Keys.T_Univ_2620 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_imageU_134 v0 v1 v2 v3 v4 v5 v6 ~v7
  = du_imageU_134 v0 v1 v2 v3 v4 v5 v6
du_imageU_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Keys.T_Univ_2620 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_imageU_134 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VEmit.d_progC_1508 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.Loader.d_ldConst_10) (coe v2)
      (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VLower.du_mainV_4412 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Loader.d_bw_6) (coe v3) (coe v4)
         (coe v5) (coe v6))
      (coe
         MAlonzo.Code.Once.LinCore.VLower.du_vprog_4418 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Loader.d_bw_6) (coe v3) (coe v4)
         (coe v5) (coe v6))
-- Once.LinCore.ExprImage.imageV
d_imageV_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_imageV_150 v0 v1 v2 v3 v4 v5
  = coe
      du_imageU_134 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Keys.d_univ_2954 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Loader.d_bw_6) (coe v3) (coe v4)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v5))
-- Once.LinCore.ExprImage.imageT
d_imageT_162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.ExprBuild.T_ETProg_1332 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_imageT_162 v0 v1 v2 v3 v4 v5
  = coe
      d_imageV_150 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340 (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOptL.d_optDefs_1414 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340 (coe v3))
         (coe MAlonzo.Code.Once.LinCore.ExprBuild.d_defs_1342 (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOptL.d_opt_1260 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340 (coe v3))
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.du_mainCore_1532 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.ExprBuild.d_rs_1344 (coe v3))
            (coe v4) (coe v5)))
-- Once.LinCore.ExprImage.imageAtV
d_imageAtV_174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_550 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_imageAtV_174 v0 v1 v2 v3 v4 v5
  = coe
      d_imageT_162 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
         (coe v3))
      (coe v4) (coe v5)
-- Once.LinCore.ExprImage.expandO
d_expandO_184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_expandO_184 ~v0 v1 v2 = du_expandO_184 v1 v2
du_expandO_184 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_expandO_184 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_142
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_402
         (coe v0) (coe v1))
      v1
-- Once.LinCore.ExprImage.expandV
d_expandV_190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
d_expandV_190 ~v0 v1 v2 v3 = du_expandV_190 v1 v2 v3
du_expandV_190 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994]
du_expandV_190 v0 v1 v2
  = if coe v0
      then coe du_expandO_184 (coe v1) (coe v2)
      else coe
             du_expandO_184 (coe v1)
             (coe
                MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_194
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_286
                   (coe v2))
                (coe v2))
-- Once.LinCore.ExprImage.fileAtᵛ
d_fileAt'7515'_204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7515'_204 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v1
      (MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_166
         (coe du_expandV_190 (coe v3) (coe v2) (coe v7)))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v1))
         (coe d_blocksAt_20 (coe v0) (coe v4) (coe v5) (coe v6)))
      v8
-- Once.LinCore.ExprImage.linearSites
d_linearSites_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_linearSites_222 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe d_perDef_244 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v1)
-- Once.LinCore.ExprImage._.lc
d_lc_232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> Bool
d_lc_232 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Keys.d_lct_2664
      (coe
         MAlonzo.Code.Once.LinCore.Keys.d_univ_2954 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Loader.d_bw_6)
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
               (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.d_defs_1342
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
               (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe
            MAlonzo.Code.Once.LinCore.ExprBuild.du_mainCore_1532 (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_rs_1344
               (coe
                  MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
                  (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.ExprImage._.nameOf
d_nameOf_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nameOf_234 ~v0 ~v1 ~v2 ~v3 v4 = du_nameOf_234 v4
du_nameOf_234 ::
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nameOf_234 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      ("." :: Data.Text.Text)
      (MAlonzo.Code.Once.Spec.Name.d_parts_10
         (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v0)))
-- Once.LinCore.ExprImage._.vars
d_vars_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_vars_238 ~v0 ~v1 ~v2 ~v3 v4 = du_vars_238 v4
du_vars_238 ::
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_vars_238 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      (", " :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v1 ->
               coe
                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                 ("#" :: Data.Text.Text)
                 (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v1)))
         (coe v0))
-- Once.LinCore.ExprImage._.perDef
d_perDef_244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_perDef_244 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v5 ->
            case coe v5 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                -> coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe du_nameOf_234 (coe v4))
                     (coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                        (": " :: Data.Text.Text)
                        (coe
                           MAlonzo.Code.Data.String.Base.d__'43''43'__20 v6
                           (coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe MAlonzo.Code.Data.List.Base.du_null_262 (coe v7))
                              (coe ("" :: Data.Text.Text))
                              (coe
                                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                 (" (variables " :: Data.Text.Text)
                                 (coe
                                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                    (coe du_vars_238 (coe v7)) (")" :: Data.Text.Text))))))
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         MAlonzo.Code.Once.LinCore.Linear.du_sites_362 (coe v0)
         (coe d_lc_232 (coe v0) (coe v1) (coe v2) (coe v3))
         (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Once.Compile.Source.d_n_26
            (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v4)))
         (coe
            MAlonzo.Code.Once.Compile.Source.d_Γ_28
            (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v4)))
         (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v4))
         (coe
            MAlonzo.Code.Once.Compile.Source.d_expr_38
            (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v4))))
-- Once.LinCore.ExprImage.cellCopyIdx
d_cellCopyIdx_258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_cellCopyIdx_258 ~v0 v1 v2 = du_cellCopyIdx_258 v1 v2
du_cellCopyIdx_258 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_cellCopyIdx_258 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> let v6
                        = coe
                            du_cellCopyIdx_258 (coe v3)
                            (coe addInt (coe (1 :: Integer)) (coe v1)) in
                  coe
                    (case coe v5 of
                       MAlonzo.Code.Once.LinCore.Image.C_kcopy_1078
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Image.C_bsig_1008 v8 v9 v10
                                -> case coe v8 of
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                                       -> coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CopyFree.du_cells_762
                                                  (coe v11))
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                  (coe v1)
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                            (coe
                                               du_cellCopyIdx_258 (coe v3)
                                               (coe addInt (coe (1 :: Integer)) (coe v1)))
                                     _ -> coe v6
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.ExprImage.cellCopies
d_cellCopies_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> [Integer]
d_cellCopies_278 v0 v1 v2 v3
  = coe
      du_cellCopyIdx_258
      (coe
         MAlonzo.Code.Once.LinCore.Keys.du_allK_2942
         (coe
            MAlonzo.Code.Once.LinCore.Keys.d_univ_2954 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Loader.d_bw_6)
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_L_1340
               (coe
                  MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
                  (coe v1)))
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.d_defs_1342
               (coe
                  MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
                  (coe v1)))
            (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
            (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
            (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
            (coe
               MAlonzo.Code.Once.LinCore.ExprBuild.du_mainCore_1532 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.ExprBuild.d_rs_1344
                  (coe
                     MAlonzo.Code.Once.LinCore.ExprBuild.d_exprTable_1348 (coe v0)
                     (coe v1)))
               (coe v2) (coe v3))))
      (coe (0 :: Integer))
