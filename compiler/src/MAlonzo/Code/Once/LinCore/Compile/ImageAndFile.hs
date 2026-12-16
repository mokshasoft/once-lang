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
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Properties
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
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Z90ZfJoin
import qualified MAlonzo.Code.Once.LinCore.VCode.Show
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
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
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2986 (coe v0)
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
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1724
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
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
d_ofImage'8344'_18 ~v0 v1 v2 v3 = du_ofImage'8344'_18 v1 v2 v3
du_ofImage'8344'_18 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
du_ofImage'8344'_18 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_168
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_418
                (coe v1) (coe v2))
             v2
      else coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_168
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_418
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_220
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_298
                      (coe v2))
                   (coe v2)))
             (MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_220
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_298
                   (coe v2))
                (coe v2))
-- Once.LinCore.Compile.ImageAndFile.fileOfImage
d_fileOfImage_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileOfImage_32 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_fileOfImage_32 v1 v2 v3 v4 v5 v6 v7
du_fileOfImage_32 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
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
-- Once.LinCore.Compile.ImageAndFile.isPool
d_isPool_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  Bool
d_isPool_50 ~v0 v1 = du_isPool_50 v1
du_isPool_50 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  Bool
du_isPool_50 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_414
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_416
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.ImageAndFile.opsAt
d_opsAt_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868
d_opsAt_52 ~v0 v1 v2 v3 = du_opsAt_52 v1 v2 v3
du_opsAt_52 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868
du_opsAt_52 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_constructor_930
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_inline_904 (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_inlineL_910 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_mem'45'opnd_912 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_imm'45'opnd_914 (coe v2))
      (coe v0) (coe du_isPool_50 (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_align'45'1_920 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_sig'45'clob_922 (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rkill_928 (coe v2))
-- Once.LinCore.Compile.ImageAndFile.sizesK
d_sizesK_64 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_sizesK_64 ~v0 v1 = du_sizesK_64 v1
du_sizesK_64 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_sizesK_64 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v2 v3
           -> let v4 = coe du_sizesK_64 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                     -> coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                          (coe du_sizesK_64 (coe v3))
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                     -> coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                          (coe du_sizesK_64 (coe v3))
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v5 v6 v7
                     -> coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                          (coe du_sizesK_64 (coe v3))
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.Compile.ImageAndFile.sizesF
d_sizesF_92 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [Integer]
d_sizesF_92 ~v0 v1 = du_sizesF_92 v1
du_sizesF_92 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [Integer]
du_sizesF_92 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_sizesK_64
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246
         (coe
            (\ v1 ->
               coe
                 du_sizesK_64
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v1))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)))
-- Once.LinCore.Compile.ImageAndFile.listAt
d_listAt_98 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Integer -> Integer
d_listAt_98 ~v0 v1 v2 = du_listAt_98 v1 v2
du_listAt_98 :: Bool -> Integer -> Integer
du_listAt_98 v0 v1 = if coe v0 then coe v1 else coe (0 :: Integer)
-- Once.LinCore.Compile.ImageAndFile.ownLists
d_ownLists_104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] -> Bool
d_ownLists_104 ~v0 v1 v2 = du_ownLists_104 v1 v2
du_ownLists_104 ::
  Bool -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] -> Bool
du_ownLists_104 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v0))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_fits'45'slab_312
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (coe
               MAlonzo.Code.Data.List.Base.du_deduplicate_882
               (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
               (coe
                  MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_sizesF_92)
                  (coe v1)))))
-- Once.LinCore.Compile.ImageAndFile.passA
d_passA_110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_passA_110 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadA_432 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.d_sinkF_606 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_simpF_2310
            (coe v0) (coe v1)))
-- Once.LinCore.Compile.ImageAndFile.passB
d_passB_116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  Bool ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
   [Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214]) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] -> AgdaAny) ->
  [Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] -> AgdaAny
d_passB_116 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_passB_116 v0 v2 v3 v4 v5 v6 v7
du_passB_116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
   [Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214]) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] -> AgdaAny) ->
  [Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] -> AgdaAny
du_passB_116 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_choose_134 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe
         du_ownLists_104 (coe v1)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v6)))
-- Once.LinCore.Compile.ImageAndFile._.choose
d_choose_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  Bool ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
   [Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214]) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] -> AgdaAny) ->
  [Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  Bool -> AgdaAny
d_choose_134 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_choose_134 v0 v3 v4 v5 v6 v7 v8
du_choose_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
   [Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214]) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] -> AgdaAny) ->
  [Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  Bool -> AgdaAny
du_choose_134 v0 v1 v2 v3 v4 v5 v6
  = coe
      v2
      (MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadB_436
         (coe v0) (coe du_listAt_98 (coe v6)) (coe v5) (coe v4))
      (coe
         v1
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadB_436 (coe v0)
               (coe du_listAt_98 (coe v6)) (coe v5))
            (coe v5))
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               MAlonzo.Code.Data.Maybe.Base.du_map_64
               (coe
                  (\ v7 ->
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Dead.d_deadB_436
                       (coe v0) (coe du_listAt_98 (coe v6)) (coe v5)
                       (coe d_passA_110 (coe v0) (coe v7)))))
            (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.imageU
d_imageU_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2652 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
d_imageU_148 v0 v1 v2 v3 v4 v5 v6 ~v7
  = du_imageU_148 v0 v1 v2 v3 v4 v5 v6
du_imageU_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2652 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
du_imageU_148 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_passB_116 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_one'45'list_918 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_pickLoops_2198
         (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
         (coe v2) (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_2242 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
         (coe v2) (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeFns_8212
            (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
            (coe v3) (coe v4) (coe v5) (coe v6)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vloops_8202
         (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe v3) (coe v4) (coe v5) (coe v6))
      (coe
         d_passA_110 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_8204
            (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
            (coe v3) (coe v4) (coe v5) (coe v6)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22 (coe d_passA_110 (coe v0))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_8210
            (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
            (coe v3) (coe v4) (coe v5) (coe v6)))
-- Once.LinCore.Compile.ImageAndFile.imageV
d_imageV_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
d_imageV_164 v0 v1 v2 v3 v4 v5
  = coe
      du_imageU_148 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2986 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v3)
         (coe v4) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5))
-- Once.LinCore.Compile.ImageAndFile.imageT
d_imageT_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
d_imageT_176 v0 v1 v2 v3 v4 v5
  = coe
      d_imageV_164 (coe v0) (coe v1) (coe v2)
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
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1724
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358 (coe v3))
            (coe v4) (coe v5)))
-- Once.LinCore.Compile.ImageAndFile.univT
d_univT_188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2652
d_univT_188 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2986 (coe v0)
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
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1724
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358 (coe v1))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.vcodeV
d_vcodeV_196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_vcodeV_196 v0 v1 v2 v3
  = coe
      du_passB_116 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe
         MAlonzo.Code.Data.List.Base.du_zipWith_104
         (coe MAlonzo.Code.Data.Maybe.Base.du_fromMaybe_46))
      (coe
         (\ v4 v5 ->
            coe
              MAlonzo.Code.Data.String.Base.d__'43''43'__20
              ("\n-- VCode (simplified, sunk)\n" :: Data.Text.Text)
              (coe
                 MAlonzo.Code.Data.String.Base.d__'43''43'__20 (coe du_sh_206 v4)
                 (coe
                    MAlonzo.Code.Data.String.Base.d_concat_28
                    (coe
                       MAlonzo.Code.Data.List.Base.du_map_22 (coe du_sh_206) (coe v5))))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vloops_8202
         (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe v1) (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2986 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
      (coe
         d_passA_110 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_8204
            (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
            (coe v1) (coe v2) (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2986 (coe v0)
               (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
               (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22 (coe d_passA_110 (coe v0))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_8210
            (coe v0) (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
            (coe v1) (coe v2) (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2986 (coe v0)
               (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
               (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))))
-- Once.LinCore.Compile.ImageAndFile._.sh
d_sh_206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_sh_206 ~v0 ~v1 ~v2 ~v3 = du_sh_206
du_sh_206 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_sh_206 = coe MAlonzo.Code.Once.LinCore.VCode.Show.du_showF_472
-- Once.LinCore.Compile.ImageAndFile.vcodeT
d_vcodeT_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_vcodeT_222 v0 v1 v2 v3
  = coe
      d_vcodeV_196 (coe v0)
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
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1724
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358 (coe v1))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile.reportAtV
d_reportAtV_230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_reportAtV_230 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (coe
         MAlonzo.Code.Once.LinCore.Compile.Report.du_reportText_222 (coe v0)
         (coe
            d_univT_188 (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
               (coe v0) (coe v1))
            (coe v2) (coe v3)))
      (d_vcodeT_222
         (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
            (coe v0) (coe v1))
         (coe v2) (coe v3))
-- Once.LinCore.Compile.ImageAndFile.imageAtV
d_imageAtV_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_868 ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
d_imageAtV_238 v0 v1 v2 v3 v4 v5
  = coe
      d_imageT_176 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
         (coe v0) (coe v3))
      (coe v4) (coe v5)
-- Once.LinCore.Compile.ImageAndFile.expandO
d_expandO_248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
d_expandO_248 ~v0 v1 v2 = du_expandO_248 v1 v2
du_expandO_248 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
du_expandO_248 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_168
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_classes_418
         (coe v0) (coe v1))
      v1
-- Once.LinCore.Compile.ImageAndFile.expandV
d_expandV_254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
d_expandV_254 ~v0 v1 v2 v3 = du_expandV_254 v1 v2 v3
du_expandV_254 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
du_expandV_254 v0 v1 v2
  = if coe v0
      then coe du_expandO_248 (coe v1) (coe v2)
      else coe
             du_expandO_248 (coe v1)
             (coe
                MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_outline_220
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.d_dsizes_298
                   (coe v2))
                (coe v2))
-- Once.LinCore.Compile.ImageAndFile.joinV
d_joinV_264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
d_joinV_264 ~v0 v1 v2 = du_joinV_264 v1 v2
du_joinV_264 ::
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680]
du_joinV_264 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Z90ZfJoin.d_zfJoin_170
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_mem'45'opnd_912
         (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_38 (coe v0)))
      (coe v1)
-- Once.LinCore.Compile.ImageAndFile.fileAtᵛ
d_fileAt'7515'_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7515'_274 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v2
      (MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_dom_212
         (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_272
            (coe v1)
            (coe
               du_expandV_254 (coe v4) (coe v3)
               (coe du_joinV_264 (coe v2) (coe v8)))))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v2))
         (coe d_blocksAt_12 (coe v0) (coe v5) (coe v6) (coe v7)))
      v9
-- Once.LinCore.Compile.ImageAndFile.fileAtᵛᵘ
d_fileAt'7515''7512'_296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_412 ->
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3680] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> AgdaAny
d_fileAt'7515''7512'_296 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.Target.Backend.d_file_32 v1
      (coe
         du_expandV_254 (coe v3) (coe v2)
         (coe du_joinV_264 (coe v1) (coe v7)))
      (coe
         MAlonzo.Code.Once.Target.Backend.du_file'45'table_44
         (coe MAlonzo.Code.Once.Target.Backend.d_payload_30 (coe v1))
         (coe d_blocksAt_12 (coe v0) (coe v4) (coe v5) (coe v6)))
      v8
-- Once.LinCore.Compile.ImageAndFile.linearSites
d_linearSites_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_linearSites_314 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe d_perDef_336 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v1)
-- Once.LinCore.Compile.ImageAndFile._.lc
d_lc_324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lc_324 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_2696
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2986 (coe v0)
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
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1724
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358
               (coe
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                  (coe v0) (coe v1)))
            (coe v2) (coe v3)))
-- Once.LinCore.Compile.ImageAndFile._.nameOf
d_nameOf_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nameOf_326 ~v0 ~v1 ~v2 ~v3 v4 = du_nameOf_326 v4
du_nameOf_326 ::
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nameOf_326 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      ("." :: Data.Text.Text)
      (MAlonzo.Code.Once.Spec.Name.d_parts_10
         (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v0)))
-- Once.LinCore.Compile.ImageAndFile._.vars
d_vars_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_vars_330 ~v0 ~v1 ~v2 ~v3 v4 = du_vars_330 v4
du_vars_330 ::
  [Integer] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_vars_330 v0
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
d_perDef_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_perDef_336 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v5 ->
            case coe v5 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                -> coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe du_nameOf_326 (coe v4))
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
                                    (coe du_vars_330 (coe v7)) (")" :: Data.Text.Text))))))
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         MAlonzo.Code.Once.LinCore.Linearity.Linear.du_sites_362 (coe v0)
         (coe d_lc_324 (coe v0) (coe v1) (coe v2) (coe v3))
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
d_cellCopyIdx_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_cellCopyIdx_350 ~v0 v1 v2 = du_cellCopyIdx_350 v1 v2
du_cellCopyIdx_350 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_cellCopyIdx_350 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> let v6
                        = coe
                            du_cellCopyIdx_350 (coe v3)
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
                                               du_cellCopyIdx_350 (coe v3)
                                               (coe addInt (coe (1 :: Integer)) (coe v1)))
                                     _ -> coe v6
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.ImageAndFile.cellCopiesV
d_cellCopiesV_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> [Integer]
d_cellCopiesV_370 v0 v1 v2 v3
  = coe
      du_cellCopyIdx_350
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_2974
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_2986 (coe v0)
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
                  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1724
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358
                     (coe
                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                        (coe v0) (coe v1)))
                  (coe v2) (coe v3)))))
      (coe (0 :: Integer))
