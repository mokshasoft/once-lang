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

module MAlonzo.Code.Once.LinCore.VCode.Compile.ListBack where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.ListBack._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ListBack._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ListBack._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ListBack._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ListBack._.VBlock.body
d_body_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VBlock.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.blocks
d_blocks_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.entry
d_entry_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.frame
d_frame_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.name
d_name_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.params
d_params_282 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_282 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.retw
d_retw_284 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_284 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Place.code
d_code_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_350 ~v0 v1 v2 v3 = du_code_350 v1 v2 v3
du_code_350 ::
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_code_350 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
             (coe du_code_350 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
             (coe addInt (coe v0) (coe v3)) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v3)
             (coe addInt (coe v0) (coe v4)) (coe v5)
             (coe addInt (coe v0) (coe v6)) (coe v7)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3 -> coe v1 v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Place.blocks
d_blocks_372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_372 ~v0 v1 v2 = du_blocks_372 v1 v2
du_blocks_372 ::
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_372 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
              (coe
                 du_code_350 (coe v0) (coe v1)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
-- Once.LinCore.VCode.Compile.ListBack.Cell
d_Cell_376 a0 = ()
data T_Cell_376 = C_consumed_378 | C_putBack_382 Integer
-- Once.LinCore.VCode.Compile.ListBack.Walk.m
d_m_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_m_402 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_m_402 v6
du_m_402 :: Integer -> Integer
du_m_402 v0 = coe v0
-- Once.LinCore.VCode.Compile.ListBack.Walk.q
d_q_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_q_404 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_q_404 v6
du_q_404 :: Integer -> Integer
du_q_404 v0 = coe addInt (coe (1 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk.a
d_a_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_a_406 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_a_406 v6
du_a_406 :: Integer -> Integer
du_a_406 v0 = coe addInt (coe (2 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk.z
d_z_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_z_408 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_z_408 v6
du_z_408 :: Integer -> Integer
du_z_408 v0 = coe addInt (coe (3 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk.plain
d_plain_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_plain_410 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_plain_410 v9
du_plain_410 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_plain_410 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_plain_410 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v5 v6 v7 v8
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v5 v6 v7
                     -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.ListBack.Walk.whole
d_whole_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_whole_450 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_whole_450 v1 v8
du_whole_450 ::
  T_Cell_376 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_whole_450 v0 v1 = coe du_by_456 (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk._.by
d_by_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_376 -> Bool
d_by_456 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 = du_by_456 v8 v9
du_by_456 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_376 -> Bool
du_by_456 v0 v1
  = case coe v1 of
      C_consumed_378
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_plain_410
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
             (coe
                MAlonzo.Code.Data.List.Base.du_foldr_216
                (coe
                   (\ v2 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe
                           du_plain_410
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
      C_putBack_382 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Walk.round
d_round_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer -> [Integer] -> [Integer]
d_round_464 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_round_464 v1 v9 v10 v11
du_round_464 ::
  T_Cell_376 -> Integer -> Integer -> [Integer] -> [Integer]
du_round_464 v0 v1 v2 v3
  = coe du_by_476 (coe v1) (coe v2) (coe v3) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk._.by
d_by_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer -> [Integer] -> T_Cell_376 -> [Integer]
d_by_476 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11 v12
  = du_by_476 v9 v10 v11 v12
du_by_476 ::
  Integer -> Integer -> [Integer] -> T_Cell_376 -> [Integer]
du_by_476 v0 v1 v2 v3
  = case coe v3 of
      C_consumed_378
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v2)
      C_putBack_382 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Walk.done
d_done_480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_done_480 ~v0 v1 v2 v3 ~v4 ~v5 v6 ~v7 v8
  = du_done_480 v1 v2 v3 v6 v8
du_done_480 ::
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_done_480 v0 v1 v2 v3 v4
  = coe
      du_by_486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk._.by
d_by_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_376 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_by_486 ~v0 v1 v2 v3 ~v4 ~v5 v6 ~v7 v8 v9
  = du_by_486 v1 v2 v3 v6 v8 v9
du_by_486 ::
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_376 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_by_486 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_consumed_378
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_whole_450 (coe v0) (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                (coe du_z_408 (coe v3)) (coe v1))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)))
      C_putBack_382 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v1)
             (coe MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace.du_link_354)
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Walk.params
d_params_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_params_490 ~v0 v1 v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8
  = du_params_490 v1 v2 v5
du_params_490 :: T_Cell_376 -> Integer -> [Integer] -> [Integer]
du_params_490 v0 v1 v2 = coe du_by_496 (coe v1) (coe v2) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk._.by
d_by_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_376 -> [Integer]
d_by_496 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 v9 = du_by_496 v2 v5 v9
du_by_496 :: Integer -> [Integer] -> T_Cell_376 -> [Integer]
du_by_496 v0 v1 v2
  = case coe v2 of
      C_consumed_378
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)
      C_putBack_382 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Walk.when
d_when_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_when_500 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_when_500 v9 v10 v11
du_when_500 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_when_500 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
             (coe v2)
      else coe v2
-- Once.LinCore.VCode.Compile.ListBack.Walk.nilB
d_nilB_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_nilB_510 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_nilB_510
du_nilB_510 :: Integer
du_nilB_510 = coe (5 :: Integer)
-- Once.LinCore.VCode.Compile.ListBack.Walk.consB
d_consB_512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_consB_512 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 = du_consB_512 v7
du_consB_512 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_consB_512 v0
  = coe
      addInt (coe du_nilB_510)
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268
         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
-- Once.LinCore.VCode.Compile.ListBack.Walk.N.blocks
d_blocks_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_518 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8
  = du_blocks_518 v1 v2 v6 v8
du_blocks_518 ::
  T_Cell_376 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_518 v0 v1 v2 v3
  = coe
      du_blocks_372 (coe du_nilB_510)
      (coe
         (\ v4 ->
            coe
              du_when_500 (coe du_whole_450 (coe v0) (coe v3))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                 (coe du_a_406 (coe v2)) (coe v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
                 (coe (4 :: Integer)) (coe v4) (coe (2 :: Integer))
                 (coe du_round_464 (coe v0) (coe v2) (coe v1) (coe v4)))))
-- Once.LinCore.VCode.Compile.ListBack.Walk.N.code
d_code_520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_520 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8
  = du_code_520 v1 v2 v6 v8
du_code_520 ::
  T_Cell_376 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_code_520 v0 v1 v2 v3
  = coe
      du_code_350 (coe du_nilB_510)
      (coe
         (\ v4 ->
            coe
              du_when_500 (coe du_whole_450 (coe v0) (coe v3))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                 (coe du_a_406 (coe v2)) (coe v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
                 (coe (4 :: Integer)) (coe v4) (coe (2 :: Integer))
                 (coe du_round_464 (coe v0) (coe v2) (coe v1) (coe v4)))))
-- Once.LinCore.VCode.Compile.ListBack.Walk.C.blocks
d_blocks_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_526 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 ~v8
  = du_blocks_526 v1 v2 v6 v7
du_blocks_526 ::
  T_Cell_376 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_526 v0 v1 v2 v3
  = coe
      du_blocks_372 (coe du_consB_512 (coe v3))
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
              (coe du_q_404 (coe v2)) (coe (3 :: Integer)) (coe v4)
              (coe (2 :: Integer))
              (coe
                 du_round_464 (coe v0) (coe du_q_404 (coe v2)) (coe v1) (coe v4))))
-- Once.LinCore.VCode.Compile.ListBack.Walk.C.code
d_code_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_528 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 ~v8
  = du_code_528 v1 v2 v6 v7
du_code_528 ::
  T_Cell_376 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_code_528 v0 v1 v2 v3
  = coe
      du_code_350 (coe du_consB_512 (coe v3))
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
              (coe du_q_404 (coe v2)) (coe (3 :: Integer)) (coe v4)
              (coe (2 :: Integer))
              (coe
                 du_round_464 (coe v0) (coe du_q_404 (coe v2)) (coe v1) (coe v4))))
-- Once.LinCore.VCode.Compile.ListBack.Walk.loads
d_loads_530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_loads_530 ~v0 ~v1 v2 v3 v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_loads_530 v2 v3 v4 v9
du_loads_530 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_loads_530 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                 (coe addInt (coe v2) (coe v4)) (coe v0)
                 (coe addInt (coe (1 :: Integer)) (coe v4)))))
      (coe v3) (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v1)
-- Once.LinCore.VCode.Compile.ListBack.Walk.es
d_es_538 ::
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_es_538 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 ~v7 = du_es_538 v4 v5
du_es_538 :: [Integer] -> Integer -> [Integer]
du_es_538 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe addInt (coe addInt (coe (4 :: Integer)) (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.d_upTo_402
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VCode.Compile.ListBack.Walk.entry
d_entry_542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_542 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_entry_542 v2 v6
du_entry_542 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_entry_542 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 (coe v1)
         (coe (0 :: Integer)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0)
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe (1 :: Integer))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.ListBack.Walk.blocks
d_blocks_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_544 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_blocks_544 v1 v2 v3 v4 v5 v6 v7 v8
du_blocks_544 ::
  T_Cell_376 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_544 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_code_350 (coe du_nilB_510)
            (coe
               (\ v8 ->
                  coe
                    du_when_500 (coe du_whole_450 (coe v0) (coe v7))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                       (coe du_a_406 (coe v5)) (coe v5))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v5)
                       (coe (4 :: Integer)) (coe v8) (coe (2 :: Integer))
                       (coe du_round_464 (coe v0) (coe v5) (coe v1) (coe v8)))))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v6))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                  (coe du_q_404 (coe v5)) (coe v1)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace.du_link_354))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v1)
                     (coe MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace.du_link_354)
                     (coe v5))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v5) (coe v1))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v1)
                           (coe du_q_404 (coe v5)))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v1)
                           (coe (0 :: Integer))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                           (coe (1 :: Integer))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
               (coe du_params_490 (coe v0) (coe v1) (coe v4))
               (coe
                  du_loads_530 (coe v1) (coe v2) (coe v3)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                        (coe du_q_404 (coe v5)) (coe v1)
                        (coe MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace.du_link_354))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                        (coe du_done_480 (coe v0) (coe v1) (coe v2) (coe v5) (coe v7))
                        (coe
                           du_code_350 (coe du_consB_512 (coe v6))
                           (coe
                              (\ v8 ->
                                 coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                                   (coe du_q_404 (coe v5)) (coe (3 :: Integer)) (coe v8)
                                   (coe (2 :: Integer))
                                   (coe
                                      du_round_464 (coe v0) (coe du_q_404 (coe v5)) (coe v1)
                                      (coe v8))))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v7)))))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                  (coe
                     MAlonzo.Code.Data.List.Base.du_map_22
                     (coe addInt (coe addInt (coe (4 :: Integer)) (coe v5)))
                     (coe
                        MAlonzo.Code.Data.List.Base.d_upTo_402
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)))
                  (coe
                     du_when_500 (coe du_whole_450 (coe v0) (coe v7))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                        (coe du_a_406 (coe v5)) (coe du_z_408 (coe v5))
                        (coe addInt (coe (1 :: Integer)) (coe v2)))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                        (coe
                           MAlonzo.Code.Data.List.Base.du_map_22
                           (coe addInt (coe addInt (coe (4 :: Integer)) (coe v5)))
                           (coe
                              MAlonzo.Code.Data.List.Base.d_upTo_402
                              (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                     (coe
                        MAlonzo.Code.Data.List.Base.du_map_22
                        (coe addInt (coe addInt (coe (4 :: Integer)) (coe v5)))
                        (coe
                           MAlonzo.Code.Data.List.Base.d_upTo_402
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                        (coe
                           MAlonzo.Code.Data.List.Base.du_map_22
                           (coe addInt (coe addInt (coe (4 :: Integer)) (coe v5)))
                           (coe
                              MAlonzo.Code.Data.List.Base.d_upTo_402
                              (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)))))
                  (coe
                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                     (coe
                        du_blocks_372 (coe du_nilB_510)
                        (\ v8 ->
                           coe
                             du_when_500 (coe du_whole_450 (coe v0) (coe v7))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_a_406 (coe v5)) (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v5)
                                (coe (4 :: Integer)) (coe v8) (coe (2 :: Integer))
                                (coe du_round_464 (coe v0) (coe v5) (coe v1) (coe v8))))
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v6)))
                     (coe
                        du_blocks_372 (coe du_consB_512 (coe v6))
                        (\ v8 ->
                           coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                             (coe du_q_404 (coe v5)) (coe (3 :: Integer)) (coe v8)
                             (coe (2 :: Integer))
                             (coe
                                du_round_464 (coe v0) (coe du_q_404 (coe v5)) (coe v1) (coe v8)))
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252
                           (coe v7))))))))
