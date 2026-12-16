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
d_body_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_body_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VBlock.params
d_params_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 -> [AgdaAny]
d_params_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.blocks
d_blocks_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_blocks_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.entry
d_entry_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_entry_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.frame
d_frame_272 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_frame_272 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.name
d_name_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.params
d_params_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [AgdaAny]
d_params_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.retw
d_retw_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_retw_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0)
-- Once.LinCore.VCode.Compile.Sink.pureE
d_pureE_338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureE_338 ~v0 ~v1 v2 = du_pureE_338 v2
du_pureE_338 ::
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureE_338 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.Kind
d_Kind_340 a0 = ()
data T_Kind_340 = C_k'45'pure_342 | C_k'45'load_344 | C_k'45'no_346
-- Once.LinCore.VCode.Compile.Sink.pureK
d_pureK_348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool -> T_Kind_340
d_pureK_348 ~v0 v1 = du_pureK_348 v1
du_pureK_348 :: Bool -> T_Kind_340
du_pureK_348 v0
  = if coe v0 then coe C_k'45'pure_342 else coe C_k'45'no_346
-- Once.LinCore.VCode.Compile.Sink.kindI
d_kindI_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> T_Kind_340
d_kindI_350 ~v0 v1 = du_kindI_350 v1
du_kindI_350 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> T_Kind_340
du_kindI_350 v0
  = let v1 = coe C_k'45'no_346 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe C_k'45'load_344
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
           -> coe C_k'45'pure_342
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe C_k'45'pure_342
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe C_k'45'pure_342
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
           -> coe C_k'45'pure_342
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe
                du_pureK_348
                (coe
                   du_pureE_338
                   (coe
                      MAlonzo.Code.Once.SigOp.Info.du_effect_216
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2))))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe C_k'45'pure_342
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe C_k'45'pure_342
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.callI
d_callI_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_callI_392 ~v0 v1 = du_callI_392 v1
du_callI_392 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_callI_392 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.memW
d_memW_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_memW_410 ~v0 v1 = du_memW_410 v1
du_memW_410 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_memW_410 v0
  = let v1 = coe du_callI_392 (coe v0) in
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
d_anyIn_434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_anyIn_434 ~v0 v1 v2 = du_anyIn_434 v1 v2
du_anyIn_434 :: [Integer] -> [Integer] -> Bool
du_anyIn_434 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v2 v1))
      (coe v0)
-- Once.LinCore.VCode.Compile.Sink.passK
d_passK_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Kind_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_passK_442 ~v0 v1 v2 v3 = du_passK_442 v1 v2 v3
du_passK_442 ::
  T_Kind_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_passK_442 v0 v1 v2
  = case coe v0 of
      C_k'45'pure_342
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   du_anyIn_434
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_340 (coe v1))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_338
                      (coe v2))))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe
                      du_anyIn_434
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_340 (coe v2))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_338
                         (coe v1))))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         du_anyIn_434
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_340 (coe v2))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_340
                            (coe v1))))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_callI_392 (coe v2)))))
      C_k'45'load_344
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_passK_442 (coe C_k'45'pure_342) (coe v1) (coe v2))
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memW_410 (coe v2)))
      C_k'45'no_346 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.usesK
d_usesK_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_usesK_456 ~v0 v1 = du_usesK_456 v1
du_usesK_456 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_usesK_456 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_338 (coe v1))
             (coe du_usesK_456 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.keeps
d_keeps_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
d_keeps_478 ~v0 v1 v2 v3 v4 = du_keeps_478 v1 v2 v3 v4
du_keeps_478 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
du_keeps_478 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v4 ->
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v4 v0)
              (coe
                 MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v4
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_338
                       (coe v2)))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v4
                    (coe du_usesK_456 (coe v3))))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_338 (coe v1))
-- Once.LinCore.VCode.Compile.Sink.constI
d_constI_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_constI_490 ~v0 v1 = du_constI_490 v1
du_constI_490 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_constI_490 v0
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
d_constK_506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_constK_506 ~v0 v1 = du_constK_506 v1
du_constK_506 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_constK_506 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_constI_490 (coe v1)) (coe du_constK_506 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.place
d_place_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_place_528 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v2)
              (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v5 v6
           -> coe
                d_placeIf_530 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe du_passK_442 (coe du_kindI_350 (coe v2)) (coe v2) (coe v5))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe du_keeps_478 (coe v1) (coe v2) (coe v5) (coe v6))
                      (coe
                         MAlonzo.Code.Data.List.Base.du_null_262
                         (coe du_constI_490 (coe v5)))))
                (coe v2) (coe v5) (coe v6)
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Sink.placeIf
d_placeIf_530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_placeIf_530 v0 v1 v2 v3 v4 v5
  = if coe v2
      then coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v4)
             (coe d_place_528 (coe v0) (coe v1) (coe v3) (coe v5))
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v3)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v4)
                (coe v5))
-- Once.LinCore.VCode.Compile.Sink.sinkC
d_sinkC_562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_sinkC_562 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v3 v4
        -> coe
             d_place_528 (coe v0) (coe v1) (coe v3)
             (coe d_sinkC_562 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v3 v4 v5 v6 v7
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.sinkB
d_sinkB_594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198
d_sinkB_594 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v2))
      (coe
         d_sinkC_562 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v2)))
-- Once.LinCore.VCode.Compile.Sink.sinkG
d_sinkG_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_sinkG_600 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_242
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v1))
      (coe
         d_sinkC_562 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe d_sinkB_594 (coe v0) (coe v2))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v1))
-- Once.LinCore.VCode.Compile.Sink.sinkF
d_sinkF_606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_sinkF_606 v0 v1
  = coe
      d_sinkG_600 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_constK_506
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v1)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v2 ->
                  coe
                    du_constK_506
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v2))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1))))
