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
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Dead
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Sink
import qualified MAlonzo.Code.Once.LinCore.VCode.Show
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.Backend

-- Once.LinCore.Compile.ImageAndFile.blocksAt
d_blocksAt_12 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
d_blocksAt_12 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.ArithBlocks.du_imageBlocks_72
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
               (coe v0) (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
               (coe v0) (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1656
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                  (coe v0) (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.ofImageₘ
d_ofImage'8344'_18 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
d_ofImage'8344'_18 ~v0 v1 v2 v3 = du_ofImage'8344'_18 v1 v2 v3
du_ofImage'8344'_18 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
du_ofImage'8344'_18 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_146
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_406
                (coe v1) (coe v2))
             v2
      else coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_146
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_406
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_210
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_290
                      (coe v2))
                   (coe v2)))
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_210
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_290
                   (coe v2))
                (coe v2))
-- Once.LinCore.Compile.ImageAndFile.fileOfImage
d_fileOfImage_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileOfImage_32 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_fileOfImage_32 v1 v2 v3 v4 v5 v6 v7
du_fileOfImage_32 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
du_fileOfImage_32 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v1
      (MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_dom_212
         (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_272
            (coe v0) (coe du_ofImage'8344'_18 (coe v3) (coe v2) (coe v4))))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v1))
         (coe v5))
      v6
-- Once.LinCore.Compile.ImageAndFile.InlineOp
d_InlineOp_48 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_InlineOp_48 = erased
-- Once.LinCore.Compile.ImageAndFile.imageU
d_imageU_58 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_798 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2650 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
d_imageU_58 v0 v1 v2 v3 v4 v5 v6 ~v7
  = du_imageU_58 v0 v1 v2 v3 v4 v5 v6
du_imageU_58 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_798 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2650 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
du_imageU_58 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_1984 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
      (coe v2) (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeFns_6806
         (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe v3) (coe v4) (coe v5) (coe v6))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadB_396 (coe v0)
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               (\ v7 ->
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_392
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_566 (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2128
                          (coe v0) (coe v7)))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_6804
               (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
               (coe v3) (coe v4) (coe v5) (coe v6)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_392 (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_566 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2128
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_6798
                     (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                     (coe v3) (coe v4) (coe v5) (coe v6))))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadB_396 (coe v0)
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22
               (coe
                  (\ v7 ->
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_392
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_566 (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2128
                             (coe v0) (coe v7)))))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_6804
                  (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                  (coe v3) (coe v4) (coe v5) (coe v6))))
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               (\ v7 ->
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_392
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_566 (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2128
                          (coe v0) (coe v7)))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_6804
               (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
               (coe v3) (coe v4) (coe v5) (coe v6))))
-- Once.LinCore.Compile.ImageAndFile.imageV
d_imageV_80 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_798 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
d_imageV_80 v0 v1 v2 v3 v4 v5
  = coe
      du_imageU_58 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v3)
         (coe v4) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5))
-- Once.LinCore.Compile.ImageAndFile.imageT
d_imageT_92 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_798 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
d_imageT_92 v0 v1 v2 v3 v4 v5
  = coe
      d_imageV_80 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1656
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358 (coe v3))
            (coe v4) (coe v5)))
-- Once.LinCore.Compile.ImageAndFile.univT
d_univT_104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2650
d_univT_104 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1656
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358 (coe v1))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.vcodeV
d_vcodeV_112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_vcodeV_112 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("\n-- VCode (simplified, sunk)\n" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Show.du_showF_408
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadB_396 (coe v0)
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22
                  (coe
                     (\ v4 ->
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_392
                          (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_566 (coe v0)
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2128
                                (coe v0) (coe v4)))))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_6804
                     (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                     (coe v1) (coe v2) (coe v3)
                     (coe
                        MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
                        (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                        (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_392 (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_566 (coe v0)
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2128
                        (coe v0)
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_6798
                           (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                           (coe v1) (coe v2) (coe v3)
                           (coe
                              MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
                              (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                              (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                              (coe v3))))))))
         (coe
            MAlonzo.Code.Data.String.Base.d_concat_28
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22
               (coe
                  (\ v4 ->
                     coe
                       MAlonzo.Code.Once.LinCore.VCode.Show.du_showF_408
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadB_396 (coe v0)
                          (coe
                             MAlonzo.Code.Data.List.Base.du_map_22
                             (coe
                                (\ v5 ->
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_392
                                     (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_566
                                        (coe v0)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2128
                                           (coe v0) (coe v5)))))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_6804
                                (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                (coe v1) (coe v2) (coe v3)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
                                   (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                                   (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))))
                          (coe v4))))
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22
                  (coe
                     (\ v4 ->
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_392
                          (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_566 (coe v0)
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2128
                                (coe v0) (coe v4)))))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_6804
                     (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                     (coe v1) (coe v2) (coe v3)
                     (coe
                        MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
                        (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                        (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                        (coe v3)))))))
-- Once.LinCore.Compile.ImageAndFile.vcodeT
d_vcodeT_132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_vcodeT_132 v0 v1 v2 v3
  = coe
      d_vcodeV_112 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1656
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358 (coe v1))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.reportAtV
d_reportAtV_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_reportAtV_140 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (coe
         MAlonzo.Code.Once.LinCore.Compile.Report.du_reportText_222 (coe v0)
         (coe
            d_univT_104 (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
               (coe v0) (coe v1))
            (coe v2) (coe v3)))
      (d_vcodeT_132
         (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
            (coe v0) (coe v1))
         (coe v2) (coe v3))
-- Once.LinCore.Compile.ImageAndFile.imageAtV
d_imageAtV_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_798 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
d_imageAtV_148 v0 v1 v2 v3 v4 v5
  = coe
      d_imageT_92 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
         (coe v0) (coe v3))
      (coe v4) (coe v5)
-- Once.LinCore.Compile.ImageAndFile.expandO
d_expandO_158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
d_expandO_158 ~v0 v1 v2 = du_expandO_158 v1 v2
du_expandO_158 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
du_expandO_158 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_146
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_406
         (coe v0) (coe v1))
      v1
-- Once.LinCore.Compile.ImageAndFile.expandV
d_expandV_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
d_expandV_164 ~v0 v1 v2 v3 = du_expandV_164 v1 v2 v3
du_expandV_164 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532]
du_expandV_164 v0 v1 v2
  = if coe v0
      then coe du_expandO_158 (coe v1) (coe v2)
      else coe
             du_expandO_158 (coe v1)
             (coe
                MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_210
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_290
                   (coe v2))
                (coe v2))
-- Once.LinCore.Compile.ImageAndFile.fileAtᵛ
d_fileAt'7515'_178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7515'_178 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v2
      (MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_dom_212
         (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_272
            (coe v1) (coe du_expandV_164 (coe v4) (coe v3) (coe v8))))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v2))
         (coe d_blocksAt_12 (coe v0) (coe v5) (coe v6) (coe v7)))
      v9
-- Once.LinCore.Compile.ImageAndFile.fileAtᵛᵘ
d_fileAt'7515''7512'_200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_400 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3532] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7515''7512'_200 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v1
      (coe du_expandV_164 (coe v3) (coe v2) (coe v7))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v1))
         (coe d_blocksAt_12 (coe v0) (coe v4) (coe v5) (coe v6)))
      v8
-- Once.LinCore.Compile.ImageAndFile.linearSites
d_linearSites_218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_linearSites_218 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe d_perDef_240 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v1)
-- Once.LinCore.Compile.ImageAndFile._.lc
d_lc_228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lc_228 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_2694
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
               (coe v0) (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
               (coe v0) (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1656
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                  (coe v0) (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile._.nameOf
d_nameOf_230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nameOf_230 ~v0 ~v1 ~v2 ~v3 v4 = du_nameOf_230 v4
du_nameOf_230 ::
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nameOf_230 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      ("." :: Data.Text.Text)
      (MAlonzo.Code.Once.Spec.Name.d_parts_10
         (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v0)))
-- Once.LinCore.Compile.ImageAndFile._.vars
d_vars_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_vars_234 ~v0 ~v1 ~v2 ~v3 v4 = du_vars_234 v4
du_vars_234 ::
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_vars_234 v0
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
d_perDef_240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_perDef_240 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v5 ->
            case coe v5 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                -> coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe du_nameOf_230 (coe v4))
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
                                    (coe du_vars_234 (coe v7)) (")" :: Data.Text.Text))))))
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         MAlonzo.Code.Once.LinCore.Linearity.Linear.du_sites_362 (coe v0)
         (coe d_lc_228 (coe v0) (coe v1) (coe v2) (coe v3))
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
d_cellCopyIdx_254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_cellCopyIdx_254 ~v0 v1 v2 = du_cellCopyIdx_254 v1 v2
du_cellCopyIdx_254 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_cellCopyIdx_254 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> let v6
                        = coe
                            du_cellCopyIdx_254 (coe v3)
                            (coe addInt (coe (1 :: Integer)) (coe v1)) in
                  coe
                    (case coe v5 of
                       MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1112
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1038 v8 v9 v10
                                -> case coe v8 of
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                                       -> coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_cells_774
                                                  (coe v11))
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                  (coe v1)
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                            (coe
                                               du_cellCopyIdx_254 (coe v3)
                                               (coe addInt (coe (1 :: Integer)) (coe v1)))
                                     _ -> coe v6
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.ImageAndFile.cellCopiesV
d_cellCopiesV_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> [Integer]
d_cellCopiesV_274 v0 v1 v2 v3
  = coe
      du_cellCopyIdx_254
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_2972
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2984 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                  (coe v0) (coe v1)))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                     (coe v0) (coe v1)))
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                     (coe v0) (coe v1))))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                     (coe v0) (coe v1)))
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                     (coe v0) (coe v1)))
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1656
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358
                     (coe
                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                        (coe v0) (coe v1)))
                  (coe v2) (coe v3)))))
      (coe (0 :: Integer))
