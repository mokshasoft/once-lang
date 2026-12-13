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

module MAlonzo.Code.Once.LinCore.Compile.ImageAndFile where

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
import qualified MAlonzo.Code.Once.LinCore.Bridge.Program.Build
import qualified MAlonzo.Code.Once.LinCore.Compile.Loader
import qualified MAlonzo.Code.Once.LinCore.Compile.Report
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline
import qualified MAlonzo.Code.Once.LinCore.Image.ArithBlocks
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Linearity.CopyFree
import qualified MAlonzo.Code.Once.LinCore.Linearity.Linear
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.Backend

-- Once.LinCore.Compile.ImageAndFile.imageAt
d_imageAt_12 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_imageAt_12 v0 ~v1 v2 v3 v4 = du_imageAt_12 v0 v2 v3 v4
du_imageAt_12 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
du_imageAt_12 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Lower.du_image_3306 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
            (coe v0) (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
            (coe v0) (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
         (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
               (coe v0) (coe v1)))
         (coe v2) (coe v3))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2946 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
               (coe v0) (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
               (coe v0) (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                  (coe v0) (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.blocksAt
d_blocksAt_22 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
d_blocksAt_22 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.ArithBlocks.du_imageBlocks_72
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2946 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
               (coe v0) (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
               (coe v0) (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                  (coe v0) (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.imageAtˣ
d_imageAt'739'_30 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_imageAt'739'_30 v0 ~v1 v2 v3 v4 v5
  = du_imageAt'739'_30 v0 v2 v3 v4 v5
du_imageAt'739'_30 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
du_imageAt'739'_30 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_142
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_402
         (coe v1) (coe du_imageAt_12 (coe v0) (coe v2) (coe v3) (coe v4)))
      (coe du_imageAt_12 (coe v0) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.Compile.ImageAndFile.imageAtᶜ
d_imageAt'7580'_42 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_imageAt'7580'_42 v0 ~v1 v2 v3 v4 v5
  = du_imageAt'7580'_42 v0 v2 v3 v4 v5
du_imageAt'7580'_42 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
du_imageAt'7580'_42 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_142
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_402
         (coe v1)
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_194
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_286
               (coe du_imageAt_12 (coe v0) (coe v2) (coe v3) (coe v4)))
            (coe du_imageAt_12 (coe v0) (coe v2) (coe v3) (coe v4))))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_194
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_286
            (coe du_imageAt_12 (coe v0) (coe v2) (coe v3) (coe v4)))
         (coe du_imageAt_12 (coe v0) (coe v2) (coe v3) (coe v4)))
-- Once.LinCore.Compile.ImageAndFile.imageAtₘ
d_imageAt'8344'_56 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_imageAt'8344'_56 v0 v1
  = if coe v1
      then \ v2 v3 v4 v5 v6 ->
             coe du_imageAt'739'_30 (coe v0) v3 v4 v5 v6
      else (\ v2 v3 v4 v5 v6 ->
              coe du_imageAt'7580'_42 (coe v0) v3 v4 v5 v6)
-- Once.LinCore.Compile.ImageAndFile.ofImageₘ
d_ofImage'8344'_58 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_ofImage'8344'_58 ~v0 v1 v2 v3 = du_ofImage'8344'_58 v1 v2 v3
du_ofImage'8344'_58 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
du_ofImage'8344'_58 v0 v1 v2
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
-- Once.LinCore.Compile.ImageAndFile.fileOfImage
d_fileOfImage_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileOfImage_72 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_fileOfImage_72 v1 v2 v3 v4 v5 v6 v7
du_fileOfImage_72 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
du_fileOfImage_72 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v1
      (MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_228
         (coe v0) (coe du_ofImage'8344'_58 (coe v3) (coe v2) (coe v4)))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v1))
         (coe v5))
      v6
-- Once.LinCore.Compile.ImageAndFile.fileAt
d_fileAt_92 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt_92 v0 v1 v2 v3 v4 ~v5 v6 v7 v8 v9
  = du_fileAt_92 v0 v1 v2 v3 v4 v6 v7 v8 v9
du_fileAt_92 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
du_fileAt_92 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      du_fileOfImage_72 (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_imageAt_12 (coe v0) (coe v5) (coe v6) (coe v7))
      (coe d_blocksAt_22 (coe v0) (coe v5) (coe v6) (coe v7)) (coe v8)
-- Once.LinCore.Compile.ImageAndFile.fileAtᵘ
d_fileAt'7512'_114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7512'_114 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v1
      (coe d_imageAt'8344'_56 v0 v3 v4 v2 v5 v6 v7)
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v1))
         (coe d_blocksAt_22 (coe v0) (coe v5) (coe v6) (coe v7)))
      v8
-- Once.LinCore.Compile.ImageAndFile.InlineOp
d_InlineOp_130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_InlineOp_130 = erased
-- Once.LinCore.Compile.ImageAndFile.imageU
d_imageU_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_788 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2612 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_imageU_140 v0 v1 v2 v3 v4 v5 v6 ~v7
  = du_imageU_140 v0 v1 v2 v3 v4 v5 v6
du_imageU_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_788 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2612 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
du_imageU_140 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_1646 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
      (coe v2) (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeFns_5340
         (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe v3) (coe v4) (coe v5) (coe v6))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_5332
         (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe v3) (coe v4) (coe v5) (coe v6))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_5338
         (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe v3) (coe v4) (coe v5) (coe v6))
-- Once.LinCore.Compile.ImageAndFile.imageV
d_imageV_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_788 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_imageV_156 v0 v1 v2 v3 v4 v5
  = coe
      du_imageU_140 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2946 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v3)
         (coe v4) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5))
-- Once.LinCore.Compile.ImageAndFile.imageT
d_imageT_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_788 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1330 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_imageT_168 v0 v1 v2 v3 v4 v5
  = coe
      d_imageV_156 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338 (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338 (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
            (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338 (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
            (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342 (coe v3))
            (coe v4) (coe v5)))
-- Once.LinCore.Compile.ImageAndFile.univT
d_univT_180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1330 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2612
d_univT_180 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2946 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
            (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
            (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342 (coe v1))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.reportAtV
d_reportAtV_188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_reportAtV_188 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Compile.Report.du_reportText_220 (coe v0)
      (coe
         d_univT_180 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
            (coe v0) (coe v1))
         (coe v2) (coe v3))
-- Once.LinCore.Compile.ImageAndFile.imageAtV
d_imageAtV_196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_788 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_imageAtV_196 v0 v1 v2 v3 v4 v5
  = coe
      d_imageT_168 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
         (coe v0) (coe v3))
      (coe v4) (coe v5)
-- Once.LinCore.Compile.ImageAndFile.expandO
d_expandO_206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_expandO_206 ~v0 v1 v2 = du_expandO_206 v1 v2
du_expandO_206 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
du_expandO_206 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_142
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_402
         (coe v0) (coe v1))
      v1
-- Once.LinCore.Compile.ImageAndFile.expandV
d_expandV_212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
d_expandV_212 ~v0 v1 v2 v3 = du_expandV_212 v1 v2 v3
du_expandV_212 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468]
du_expandV_212 v0 v1 v2
  = if coe v0
      then coe du_expandO_206 (coe v1) (coe v2)
      else coe
             du_expandO_206 (coe v1)
             (coe
                MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_194
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_286
                   (coe v2))
                (coe v2))
-- Once.LinCore.Compile.ImageAndFile.fileAtᵛ
d_fileAt'7515'_226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7515'_226 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v2
      (MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_228
         (coe v1) (coe du_expandV_212 (coe v4) (coe v3) (coe v8)))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v2))
         (coe d_blocksAt_22 (coe v0) (coe v5) (coe v6) (coe v7)))
      v9
-- Once.LinCore.Compile.ImageAndFile.fileAtᵛᵘ
d_fileAt'7515''7512'_248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_396 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3468] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7515''7512'_248 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v1
      (coe du_expandV_212 (coe v3) (coe v2) (coe v7))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v1))
         (coe d_blocksAt_22 (coe v0) (coe v4) (coe v5) (coe v6)))
      v8
-- Once.LinCore.Compile.ImageAndFile.linearSites
d_linearSites_266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_linearSites_266 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe d_perDef_288 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v1)
-- Once.LinCore.Compile.ImageAndFile._.lc
d_lc_276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lc_276 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_2656
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2946 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
               (coe v0) (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
               (coe v0) (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                  (coe v0) (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile._.nameOf
d_nameOf_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nameOf_278 ~v0 ~v1 ~v2 ~v3 v4 = du_nameOf_278 v4
du_nameOf_278 ::
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nameOf_278 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      ("." :: Data.Text.Text)
      (MAlonzo.Code.Once.Spec.Name.d_parts_10
         (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v0)))
-- Once.LinCore.Compile.ImageAndFile._.vars
d_vars_282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_vars_282 ~v0 ~v1 ~v2 ~v3 v4 = du_vars_282 v4
du_vars_282 ::
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_vars_282 v0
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
-- Once.LinCore.Compile.ImageAndFile._.perDef
d_perDef_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_perDef_288 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v5 ->
            case coe v5 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                -> coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe du_nameOf_278 (coe v4))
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
                                    (coe du_vars_282 (coe v7)) (")" :: Data.Text.Text))))))
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         MAlonzo.Code.Once.LinCore.Linearity.Linear.du_sites_362 (coe v0)
         (coe d_lc_276 (coe v0) (coe v1) (coe v2) (coe v3))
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
-- Once.LinCore.Compile.ImageAndFile.cellCopyIdx
d_cellCopyIdx_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_cellCopyIdx_302 ~v0 v1 v2 = du_cellCopyIdx_302 v1 v2
du_cellCopyIdx_302 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_cellCopyIdx_302 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> let v6
                        = coe
                            du_cellCopyIdx_302 (coe v3)
                            (coe addInt (coe (1 :: Integer)) (coe v1)) in
                  coe
                    (case coe v5 of
                       MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1078
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1004 v8 v9 v10
                                -> case coe v8 of
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                                       -> coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_cells_758
                                                  (coe v11))
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                  (coe v1)
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                            (coe
                                               du_cellCopyIdx_302 (coe v3)
                                               (coe addInt (coe (1 :: Integer)) (coe v1)))
                                     _ -> coe v6
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.ImageAndFile.cellCopiesV
d_cellCopiesV_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> [Integer]
d_cellCopiesV_322 v0 v1 v2 v3
  = coe
      du_cellCopyIdx_302
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_2934
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2946 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                  (coe v0) (coe v1)))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                     (coe v0) (coe v1)))
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                     (coe v0) (coe v1))))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1338
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                     (coe v0) (coe v1)))
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1340
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                     (coe v0) (coe v1)))
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1640
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1342
                     (coe
                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1346
                        (coe v0) (coe v1)))
                  (coe v2) (coe v3)))))
      (coe (0 :: Integer))
