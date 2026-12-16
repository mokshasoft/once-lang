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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Sink where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Compile.Sink._.VBlock
d_VBlock_30 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Sink._.VCode
d_VCode_34 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Sink._.VFun
d_VFun_36 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Sink._.VIns
d_VIns_40 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Sink._.VBlock.body
d_body_246 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_246 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VBlock.params
d_params_248 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_248 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.blocks
d_blocks_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.entry
d_entry_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.frame
d_frame_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.name
d_name_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.params
d_params_272 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_272 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.retw
d_retw_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.Sink.pureE
d_pureE_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureE_330 ~v0 ~v1 v2 = du_pureE_330 v2
du_pureE_330 ::
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureE_330 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.Kind
d_Kind_332 a0 = ()
data T_Kind_332 = C_k'45'pure_334 | C_k'45'load_336 | C_k'45'no_338
-- Once.LinCore.VCode.Compile.Sink.pureK
d_pureK_340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool -> T_Kind_332
d_pureK_340 ~v0 v1 = du_pureK_340 v1
du_pureK_340 :: Bool -> T_Kind_332
du_pureK_340 v0
  = if coe v0 then coe C_k'45'pure_334 else coe C_k'45'no_338
-- Once.LinCore.VCode.Compile.Sink.kindI
d_kindI_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> T_Kind_332
d_kindI_342 ~v0 v1 = du_kindI_342 v1
du_kindI_342 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> T_Kind_332
du_kindI_342 v0
  = let v1 = coe C_k'45'no_338 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe C_k'45'load_336
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
           -> coe C_k'45'pure_334
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe C_k'45'pure_334
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe C_k'45'pure_334
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
           -> coe C_k'45'pure_334
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe
                du_pureK_340
                (coe
                   du_pureE_330
                   (coe
                      MAlonzo.Code.Once.SigOp.Info.du_effect_216
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2))))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe C_k'45'pure_334
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe C_k'45'pure_334
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.callI
d_callI_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_callI_384 ~v0 v1 = du_callI_384 v1
du_callI_384 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_callI_384 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.memW
d_memW_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_memW_402 ~v0 v1 = du_memW_402 v1
du_memW_402 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_memW_402 v0
  = let v1 = coe du_callI_384 (coe v0) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.anyIn
d_anyIn_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_anyIn_426 ~v0 v1 v2 = du_anyIn_426 v1 v2
du_anyIn_426 :: [Integer] -> [Integer] -> Bool
du_anyIn_426 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v2 v1))
      (coe v0)
-- Once.LinCore.VCode.Compile.Sink.passK
d_passK_434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Kind_332 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_passK_434 ~v0 v1 v2 v3 = du_passK_434 v1 v2 v3
du_passK_434 ::
  T_Kind_332 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_passK_434 v0 v1 v2
  = case coe v0 of
      C_k'45'pure_334
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   du_anyIn_426
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332 (coe v1))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330
                      (coe v2))))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe
                      du_anyIn_426
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332 (coe v2))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330
                         (coe v1))))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         du_anyIn_426
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332 (coe v2))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332
                            (coe v1))))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_callI_384 (coe v2)))))
      C_k'45'load_336
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_passK_434 (coe C_k'45'pure_334) (coe v1) (coe v2))
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memW_402 (coe v2)))
      C_k'45'no_338 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.usesK
d_usesK_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
d_usesK_448 ~v0 v1 = du_usesK_448 v1
du_usesK_448 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
du_usesK_448 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330 (coe v1))
             (coe du_usesK_448 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.keeps
d_keeps_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
d_keeps_470 ~v0 v1 v2 v3 v4 = du_keeps_470 v1 v2 v3 v4
du_keeps_470 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
du_keeps_470 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v4 ->
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v4 v0)
              (coe
                 MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v4
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330
                       (coe v2)))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v4
                    (coe du_usesK_448 (coe v3))))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330 (coe v1))
-- Once.LinCore.VCode.Compile.Sink.constI
d_constI_482 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_constI_482 ~v0 v1 = du_constI_482 v1
du_constI_482 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_constI_482 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.constK
d_constK_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
d_constK_498 ~v0 v1 = du_constK_498 v1
du_constK_498 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
du_constK_498 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_constI_482 (coe v1)) (coe du_constK_498 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.place
d_place_520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_place_520 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v2)
              (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v5 v6
           -> coe
                d_placeIf_522 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe du_passK_434 (coe du_kindI_342 (coe v2)) (coe v2) (coe v5))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe du_keeps_470 (coe v1) (coe v2) (coe v5) (coe v6))
                      (coe
                         MAlonzo.Code.Data.List.Base.du_null_262
                         (coe du_constI_482 (coe v5)))))
                (coe v2) (coe v5) (coe v6)
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Sink.placeIf
d_placeIf_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_placeIf_522 v0 v1 v2 v3 v4 v5
  = if coe v2
      then coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v4)
             (coe d_place_520 (coe v0) (coe v1) (coe v3) (coe v5))
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v3)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v4)
                (coe v5))
-- Once.LinCore.VCode.Compile.Sink.sinkC
d_sinkC_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_sinkC_554 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v3 v4
        -> coe
             d_place_520 (coe v0) (coe v1) (coe v3)
             (coe d_sinkC_554 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v3 v4 v5 v6 v7
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.sinkB
d_sinkB_586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190
d_sinkB_586 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v2))
      (coe
         d_sinkC_554 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v2)))
-- Once.LinCore.VCode.Compile.Sink.sinkG
d_sinkG_592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_sinkG_592 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v1))
      (coe
         d_sinkC_554 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe d_sinkB_586 (coe v0) (coe v2))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v1))
-- Once.LinCore.VCode.Compile.Sink.sinkF
d_sinkF_598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_sinkF_598 v0 v1
  = coe
      d_sinkG_592 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_constK_498
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v2 ->
                  coe
                    du_constK_498
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v2))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1))))
