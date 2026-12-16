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

module MAlonzo.Code.Once.LinCore.VCode.Compile.SameOp where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Sink
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Target.Symbol

-- Once.LinCore.VCode.Compile.SameOp._.VBlock
d_VBlock_30 a0 a1 = ()
-- Once.LinCore.VCode.Compile.SameOp._.VCode
d_VCode_34 a0 a1 = ()
-- Once.LinCore.VCode.Compile.SameOp._.VFun
d_VFun_36 a0 a1 = ()
-- Once.LinCore.VCode.Compile.SameOp._.VIns
d_VIns_40 a0 a1 = ()
-- Once.LinCore.VCode.Compile.SameOp._.VBlock.body
d_body_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.SameOp._.VBlock.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.SameOp._.VFun.blocks
d_blocks_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.SameOp._.VFun.entry
d_entry_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.SameOp._.VFun.frame
d_frame_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.SameOp._.VFun.name
d_name_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.SameOp._.VFun.params
d_params_282 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_282 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.SameOp._.VFun.retw
d_retw_284 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_284 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.SameOp.Key
d_Key_354 a0 = ()
data T_Key_354 = C_nm_356 Integer | C_lt_358 Integer
-- Once.LinCore.VCode.Compile.SameOp.sameK
d_sameK_360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Key_354 -> T_Key_354 -> Bool
d_sameK_360 ~v0 v1 v2 = du_sameK_360 v1 v2
du_sameK_360 :: T_Key_354 -> T_Key_354 -> Bool
du_sameK_360 v0 v1
  = case coe v0 of
      C_nm_356 v2
        -> case coe v1 of
             C_nm_356 v3 -> coe eqInt (coe v2) (coe v3)
             C_lt_358 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_lt_358 v2
        -> case coe v1 of
             C_nm_356 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_lt_358 v3 -> coe eqInt (coe v2) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameOp.sameKs
d_sameKs_378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Key_354] -> [T_Key_354] -> Bool
d_sameKs_378 ~v0 v1 v2 = du_sameKs_378 v1 v2
du_sameKs_378 :: [T_Key_354] -> [T_Key_354] -> Bool
du_sameKs_378 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe du_sameK_360 (coe v2) (coe v4))
                    (coe du_sameKs_378 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameOp.Fact
d_Fact_388 a0 = ()
data T_Fact_388
  = C_num_394 Integer Integer |
    C_ans_402 Integer MAlonzo.Code.Agda.Builtin.String.T_String_6
              [T_Key_354]
-- Once.LinCore.VCode.Compile.SameOp.keyOf
d_keyOf_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_388] -> Integer -> T_Key_354
d_keyOf_404 ~v0 v1 v2 = du_keyOf_404 v1 v2
du_keyOf_404 :: [T_Fact_388] -> Integer -> T_Key_354
du_keyOf_404 v0 v1
  = case coe v0 of
      [] -> coe C_nm_356 (coe v1)
      (:) v2 v3
        -> case coe v2 of
             C_num_394 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1)) (coe C_lt_358 (coe v5))
                    (coe du_keyOf_404 (coe v3) (coe v1))
             C_ans_402 v4 v5 v6 -> coe du_keyOf_404 (coe v3) (coe v1)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameOp.find
d_find_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_388] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [T_Key_354] -> Maybe Integer
d_find_426 ~v0 v1 v2 v3 = du_find_426 v1 v2 v3
du_find_426 ::
  [T_Fact_388] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [T_Key_354] -> Maybe Integer
du_find_426 v0 v1 v2
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> case coe v3 of
             C_num_394 v5 v6 -> coe du_find_426 (coe v4) (coe v1) (coe v2)
             C_ans_402 v5 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Data.String.Properties.d__'61''61'__86 (coe v6)
                          (coe v1))
                       (coe du_sameKs_378 (coe v7) (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_find_426 (coe v4) (coe v1) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameOp.reads
d_reads_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> T_Key_354 -> Bool
d_reads_454 ~v0 v1 v2 = du_reads_454 v1 v2
du_reads_454 :: [Integer] -> T_Key_354 -> Bool
du_reads_454 v0 v1
  = case coe v1 of
      C_nm_356 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v0
      C_lt_358 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameOp.keepF
d_keepF_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> T_Fact_388 -> Bool
d_keepF_464 ~v0 v1 v2 = du_keepF_464 v1 v2
du_keepF_464 :: [Integer] -> T_Fact_388 -> Bool
du_keepF_464 v0 v1
  = case coe v1 of
      C_num_394 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d_not_22
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v0)
      C_ans_402 v2 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v0))
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Data.Bool.ListAction.du_any_14
                   (coe du_reads_454 (coe v0)) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameOp.so
d_so_480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_388] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_so_480 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                     (coe
                        d_so_480 (coe v0)
                        (coe
                           MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                           (coe
                              du_keepF_464
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_352
                                 (coe v3)))
                           v1)
                        (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v6 v7 v8
                  -> case coe v6 of
                       MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                         -> case coe v8 of
                              _ | coe geqInt (coe v8) (coe (0 :: Integer)) ->
                                  coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                                    (coe
                                       d_so_480 (coe v0)
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                          (coe C_num_394 (coe v7) (coe v8))
                                          (coe
                                             MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                                             (coe
                                                du_keepF_464
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                   (coe v7)
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                             v1))
                                       (coe v4))
                              _ -> coe v5
                       _ -> coe v5
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v6 v7 v8
                  -> case coe v8 of
                       (:) v9 v10
                         -> case coe v10 of
                              []
                                -> coe
                                     d_step_510 (coe v0) (coe v1) (coe v6) (coe v7) (coe v9)
                                     (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.du_pureE_350
                                        (coe
                                           MAlonzo.Code.Once.SigOp.Info.du_effect_216
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694
                                              (coe v6))))
                                     (coe
                                        MAlonzo.Code.Data.List.Base.du_map_22
                                        (coe du_keyOf_404 (coe v1)) (coe v7))
                              _ -> coe v5
                       _ -> coe v5
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameOp._.name
d_name_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_388] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_name_496 ~v0 ~v1 v2 ~v3 ~v4 ~v5 = du_name_496 v2
du_name_496 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_name_496 v0
  = coe
      MAlonzo.Code.Once.Target.Symbol.d_once'45'symbol'45'path_74
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_name_116
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
-- Once.LinCore.VCode.Compile.SameOp._.new
d_new_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_388] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [T_Key_354] -> [T_Fact_388]
d_new_498 ~v0 v1 v2 ~v3 v4 ~v5 v6 = du_new_498 v1 v2 v4 v6
du_new_498 ::
  [T_Fact_388] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer -> [T_Key_354] -> [T_Fact_388]
du_new_498 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_any_14
         (coe
            du_reads_454
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         (coe v3))
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (coe
            du_keepF_464
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         v0)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe C_ans_402 (coe v2) (coe du_name_496 (coe v1)) (coe v3))
         (coe
            MAlonzo.Code.Data.List.Base.du_filter'7495'_674
            (coe
               du_keepF_464
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
            v0))
-- Once.LinCore.VCode.Compile.SameOp._.known
d_known_502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_388] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [T_Key_354] ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_known_502 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v4) (coe v8))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_readAs_2190
                (coe v4) (coe v8)
                (coe
                   d_so_480 (coe v0)
                   (coe
                      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                      (coe
                         du_keepF_464
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                      v1)
                   (coe v5)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             (coe
                d_so_480 (coe v0)
                (coe du_new_498 (coe v1) (coe v2) (coe v4) (coe v6)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.SameOp._.step
d_step_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Fact_388] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Bool ->
  [T_Key_354] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_step_510 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v6
      then coe
             d_known_502 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v7)
             (coe du_find_426 (coe v1) (coe du_name_496 (coe v2)) (coe v7))
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             (coe
                d_so_480 (coe v0)
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (coe
                      du_keepF_464
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                   v1)
                (coe v5))
-- Once.LinCore.VCode.Compile.SameOp.sameOpF
d_sameOpF_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_sameOpF_554 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v1))
      (coe
         d_so_480 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
                 (coe
                    d_so_480 (coe v0)
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v1))
