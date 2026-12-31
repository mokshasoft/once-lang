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
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.WordSig
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Sink._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Sink._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Sink._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Sink._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Sink._.VBlock.body
d_body_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VBlock.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.arms
d_arms_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.blocks
d_blocks_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.entry
d_entry_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.frame
d_frame_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.name
d_name_282 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_282 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.params
d_params_284 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_284 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Compile.Sink._.VFun.retw
d_retw_286 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_286 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Compile.Sink.Kind
d_Kind_354 a0 = ()
data T_Kind_354 = C_k'45'pure_356 | C_k'45'no_358
-- Once.LinCore.VCode.Compile.Sink.pureK
d_pureK_360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool -> T_Kind_354
d_pureK_360 ~v0 v1 = du_pureK_360 v1
du_pureK_360 :: Bool -> T_Kind_354
du_pureK_360 v0
  = if coe v0 then coe C_k'45'pure_356 else coe C_k'45'no_358
-- Once.LinCore.VCode.Compile.Sink.kindI
d_kindI_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> T_Kind_354
d_kindI_362 ~v0 v1 = du_kindI_362 v1
du_kindI_362 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> T_Kind_354
du_kindI_362 v0
  = let v1 = coe C_k'45'no_358 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe C_k'45'pure_356
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe C_k'45'pure_356
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
           -> coe C_k'45'pure_356
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe
                du_pureK_360
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.WordSig.du_wordSig_42
                   (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.loadI
d_loadI_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_loadI_384 ~v0 v1 = du_loadI_384 v1
du_loadI_384 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_loadI_384 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.callI
d_callI_394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_callI_394 ~v0 v1 = du_callI_394 v1
du_callI_394 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_callI_394 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Sink.anyIn
d_anyIn_418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_anyIn_418 ~v0 v1 v2 = du_anyIn_418 v1 v2
du_anyIn_418 :: [Integer] -> [Integer] -> Bool
du_anyIn_418 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v2 v1))
      (coe v0)
-- Once.LinCore.VCode.Compile.Sink.constI
d_constI_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_constI_426 ~v0 v1 = du_constI_426 v1
du_constI_426 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_constI_426 v0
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
-- Once.LinCore.VCode.Compile.Sink.passK
d_passK_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Kind_354 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_passK_442 ~v0 v1 v2 v3 = du_passK_442 v1 v2 v3
du_passK_442 ::
  T_Kind_354 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_passK_442 v0 v1 v2
  = case coe v0 of
      C_k'45'pure_356
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   du_anyIn_418
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368 (coe v1))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
                      (coe v2))))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe
                      du_anyIn_418
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368 (coe v2))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
                         (coe v1))))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         du_anyIn_418
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368 (coe v2))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
                            (coe v1))))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe
                            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                            (coe du_callI_394 (coe v2))
                            (coe
                               MAlonzo.Code.Data.List.Base.du_null_262
                               (coe du_constI_426 (coe v1)))))
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe du_loadI_384 (coe v2))))))
      C_k'45'no_358 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.usesK
d_usesK_452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesK_452 ~v0 v1 = du_usesK_452 v1
du_usesK_452 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_usesK_452 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366 (coe v1))
             (coe du_usesK_452 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.keeps
d_keeps_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_keeps_474 ~v0 v1 v2 v3 v4 = du_keeps_474 v1 v2 v3 v4
du_keeps_474 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_keeps_474 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v4 ->
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v4 v0)
              (coe
                 MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v4
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
                       (coe v2)))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v4
                    (coe du_usesK_452 (coe v3))))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366 (coe v1))
-- Once.LinCore.VCode.Compile.Sink.constK
d_constK_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_constK_486 ~v0 v1 = du_constK_486 v1
du_constK_486 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_constK_486 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_constI_426 (coe v1)) (coe du_constK_486 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.trades
d_trades_508 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_trades_508 ~v0 v1 v2 = du_trades_508 v1 v2
du_trades_508 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_trades_508 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_isPure_518 (coe du_kindI_362 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.List.Base.du_null_262
            (coe du_constI_426 (coe v1)))
         (coe
            eqInt
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (coe
                  MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                  (\ v2 ->
                     MAlonzo.Code.Data.Bool.Base.d_not_22
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v2 v0))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
                     (coe v1))))
            (coe (1 :: Integer))))
-- Once.LinCore.VCode.Compile.Sink._.isPure
d_isPure_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  T_Kind_354 -> Bool
d_isPure_518 ~v0 ~v1 ~v2 v3 = du_isPure_518 v3
du_isPure_518 :: T_Kind_354 -> Bool
du_isPure_518 v0
  = case coe v0 of
      C_k'45'pure_356 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_k'45'no_358 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.hops
d_hops_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_hops_522 ~v0 v1 v2 v3 v4 = du_hops_522 v1 v2 v3 v4
du_hops_522 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_hops_522 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe du_trades_508 (coe v0) (coe v1))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Data.List.Base.du_null_262
               (coe du_constI_426 (coe v1)))))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_anyIn_418 (coe du_constI_426 (coe v2))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
               (coe v3)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_passK_442 (coe du_kindI_362 (coe v1)) (coe v1) (coe v2))
            (coe du_passK_442 (coe du_kindI_362 (coe v1)) (coe v1) (coe v3))))
-- Once.LinCore.VCode.Compile.Sink.place
d_place_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_place_532 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
              (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
           -> let v7
                    = d_placeIf_534
                        (coe v0) (coe v1)
                        (coe
                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                           (coe du_passK_442 (coe du_kindI_362 (coe v2)) (coe v2) (coe v5))
                           (coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe
                                 MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                 (coe du_keeps_474 (coe v1) (coe v2) (coe v5) (coe v6))
                                 (coe du_trades_508 (coe v1) (coe v2)))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du_null_262
                                 (coe du_constI_426 (coe v5)))))
                        (coe v2) (coe v5) (coe v6) in
              coe
                (case coe v6 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
                     -> coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe du_hops_522 (coe v1) (coe v2) (coe v5) (coe v8))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v5)
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v8)
                                (coe d_place_532 (coe v0) (coe v1) (coe v2) (coe v9))))
                          (coe
                             d_placeIf_534 (coe v0) (coe v1)
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                (coe du_passK_442 (coe du_kindI_362 (coe v2)) (coe v2) (coe v5))
                                (coe
                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                   (coe
                                      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                      (coe du_keeps_474 (coe v1) (coe v2) (coe v5) (coe v6))
                                      (coe du_trades_508 (coe v1) (coe v2)))
                                   (coe
                                      MAlonzo.Code.Data.List.Base.du_null_262
                                      (coe du_constI_426 (coe v5)))))
                             (coe v2) (coe v5) (coe v6))
                   _ -> coe v7)
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Sink.placeIf
d_placeIf_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_placeIf_534 v0 v1 v2 v3 v4 v5
  = if coe v2
      then coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v4)
             (coe d_place_532 (coe v0) (coe v1) (coe v3) (coe v5))
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v4)
                (coe v5))
-- Once.LinCore.VCode.Compile.Sink.sinkC
d_sinkC_576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_sinkC_576 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_loadI_384 (coe v3))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                (coe d_sinkT_578 (coe v0) (coe v1) (coe v4)))
             (coe
                d_place_532 (coe v0) (coe v1) (coe v3)
                (coe d_sinkC_576 (coe v0) (coe v1) (coe v4)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Sink.sinkT
d_sinkT_578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_sinkT_578 v0 v1 v2
  = let v3 = d_sinkC_576 (coe v0) (coe v1) (coe v2) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v4)
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe du_loadI_384 (coe v4))
                   (coe d_sinkT_578 (coe v0) (coe v1) (coe v5))
                   (coe d_sinkC_576 (coe v0) (coe v1) (coe v5)))
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Sink.sinkB
d_sinkB_620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_sinkB_620 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
      (coe
         d_sinkC_576 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
-- Once.LinCore.VCode.Compile.Sink.sinkG
d_sinkG_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_sinkG_626 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun'8242'_260
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v1))
      (coe
         d_sinkC_576 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe d_sinkB_620 (coe v0) (coe v2))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Sink.sinkF
d_sinkF_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_sinkF_632 v0 v1
  = coe
      d_sinkG_626 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_constK_486
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v2 ->
                  coe
                    du_constK_486
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))))
