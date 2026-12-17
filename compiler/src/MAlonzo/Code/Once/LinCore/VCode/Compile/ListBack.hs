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
d_body_242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VBlock.params
d_params_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.blocks
d_blocks_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.entry
d_entry_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.frame
d_frame_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.name
d_name_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.params
d_params_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack._.VFun.retw
d_retw_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Place.code
d_code_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_336 ~v0 v1 v2 v3 = du_code_336 v1 v2 v3
du_code_336 ::
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_code_336 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
             (coe du_code_336 (coe v0) (coe v1) (coe v4))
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
d_blocks_358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_358 ~v0 v1 v2 = du_blocks_358 v1 v2
du_blocks_358 ::
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_358 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
              (coe
                 du_code_336 (coe v0) (coe v1)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
-- Once.LinCore.VCode.Compile.ListBack.Cell
d_Cell_362 a0 = ()
data T_Cell_362 = C_consumed_364 | C_putBack_368 Integer
-- Once.LinCore.VCode.Compile.ListBack.Walk.m
d_m_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_m_388 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_m_388 v6
du_m_388 :: Integer -> Integer
du_m_388 v0 = coe v0
-- Once.LinCore.VCode.Compile.ListBack.Walk.q
d_q_390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_q_390 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_q_390 v6
du_q_390 :: Integer -> Integer
du_q_390 v0 = coe addInt (coe (1 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk.a
d_a_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_a_392 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_a_392 v6
du_a_392 :: Integer -> Integer
du_a_392 v0 = coe addInt (coe (2 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk.z
d_z_394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_z_394 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_z_394 v6
du_z_394 :: Integer -> Integer
du_z_394 v0 = coe addInt (coe (3 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk.plain
d_plain_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_plain_396 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_plain_396 v9
du_plain_396 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_plain_396 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_plain_396 (coe v3) in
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
d_whole_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_whole_436 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_whole_436 v1 v8
du_whole_436 ::
  T_Cell_362 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_whole_436 v0 v1 = coe du_by_442 (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk._.by
d_by_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_362 -> Bool
d_by_442 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 = du_by_442 v8 v9
du_by_442 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_362 -> Bool
du_by_442 v0 v1
  = case coe v1 of
      C_consumed_364
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_plain_396
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
             (coe
                MAlonzo.Code.Data.List.Base.du_foldr_216
                (coe
                   (\ v2 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe
                           du_plain_396
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
      C_putBack_368 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Walk.round
d_round_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer -> [Integer] -> [Integer]
d_round_450 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_round_450 v1 v9 v10 v11
du_round_450 ::
  T_Cell_362 -> Integer -> Integer -> [Integer] -> [Integer]
du_round_450 v0 v1 v2 v3
  = coe du_by_462 (coe v1) (coe v2) (coe v3) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk._.by
d_by_462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer -> [Integer] -> T_Cell_362 -> [Integer]
d_by_462 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11 v12
  = du_by_462 v9 v10 v11 v12
du_by_462 ::
  Integer -> Integer -> [Integer] -> T_Cell_362 -> [Integer]
du_by_462 v0 v1 v2 v3
  = case coe v3 of
      C_consumed_364
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v2)
      C_putBack_368 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Walk.done
d_done_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_done_466 ~v0 v1 v2 v3 ~v4 ~v5 v6 ~v7 v8
  = du_done_466 v1 v2 v3 v6 v8
du_done_466 ::
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_done_466 v0 v1 v2 v3 v4
  = coe
      du_by_472 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk._.by
d_by_472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_362 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_by_472 ~v0 v1 v2 v3 ~v4 ~v5 v6 ~v7 v8 v9
  = du_by_472 v1 v2 v3 v6 v8 v9
du_by_472 ::
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_362 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_by_472 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_consumed_364
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_whole_436 (coe v0) (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                (coe du_z_394 (coe v3)) (coe v1))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)))
      C_putBack_368 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v1)
             (coe MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace.du_link_340)
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Walk.params
d_params_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_params_476 ~v0 v1 v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8
  = du_params_476 v1 v2 v5
du_params_476 :: T_Cell_362 -> Integer -> [Integer] -> [Integer]
du_params_476 v0 v1 v2 = coe du_by_482 (coe v1) (coe v2) (coe v0)
-- Once.LinCore.VCode.Compile.ListBack.Walk._.by
d_by_482 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Cell_362 -> [Integer]
d_by_482 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 v9 = du_by_482 v2 v5 v9
du_by_482 :: Integer -> [Integer] -> T_Cell_362 -> [Integer]
du_by_482 v0 v1 v2
  = case coe v2 of
      C_consumed_364
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)
      C_putBack_368 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ListBack.Walk.when
d_when_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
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
d_when_486 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_when_486 v9 v10 v11
du_when_486 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_when_486 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
             (coe v2)
      else coe v2
-- Once.LinCore.VCode.Compile.ListBack.Walk.nilB
d_nilB_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_nilB_496 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_nilB_496
du_nilB_496 :: Integer
du_nilB_496 = coe (5 :: Integer)
-- Once.LinCore.VCode.Compile.ListBack.Walk.consB
d_consB_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_consB_498 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 = du_consB_498 v7
du_consB_498 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_consB_498 v0
  = coe
      addInt (coe du_nilB_496)
      (coe
         MAlonzo.Code.Data.List.Base.du_length_268
         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
-- Once.LinCore.VCode.Compile.ListBack.Walk.N.blocks
d_blocks_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_504 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8
  = du_blocks_504 v1 v2 v6 v8
du_blocks_504 ::
  T_Cell_362 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_504 v0 v1 v2 v3
  = coe
      du_blocks_358 (coe du_nilB_496)
      (coe
         (\ v4 ->
            coe
              du_when_486 (coe du_whole_436 (coe v0) (coe v3))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                 (coe du_a_392 (coe v2)) (coe v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
                 (coe (4 :: Integer)) (coe v4) (coe (2 :: Integer))
                 (coe du_round_450 (coe v0) (coe v2) (coe v1) (coe v4)))))
-- Once.LinCore.VCode.Compile.ListBack.Walk.N.code
d_code_506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_506 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 ~v7 v8
  = du_code_506 v1 v2 v6 v8
du_code_506 ::
  T_Cell_362 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_code_506 v0 v1 v2 v3
  = coe
      du_code_336 (coe du_nilB_496)
      (coe
         (\ v4 ->
            coe
              du_when_486 (coe du_whole_436 (coe v0) (coe v3))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                 (coe du_a_392 (coe v2)) (coe v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
                 (coe (4 :: Integer)) (coe v4) (coe (2 :: Integer))
                 (coe du_round_450 (coe v0) (coe v2) (coe v1) (coe v4)))))
-- Once.LinCore.VCode.Compile.ListBack.Walk.C.blocks
d_blocks_512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_512 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 ~v8
  = du_blocks_512 v1 v2 v6 v7
du_blocks_512 ::
  T_Cell_362 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_512 v0 v1 v2 v3
  = coe
      du_blocks_358 (coe du_consB_498 (coe v3))
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
              (coe du_q_390 (coe v2)) (coe (3 :: Integer)) (coe v4)
              (coe (2 :: Integer))
              (coe
                 du_round_450 (coe v0) (coe du_q_390 (coe v2)) (coe v1) (coe v4))))
-- Once.LinCore.VCode.Compile.ListBack.Walk.C.code
d_code_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_514 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 ~v8
  = du_code_514 v1 v2 v6 v7
du_code_514 ::
  T_Cell_362 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_code_514 v0 v1 v2 v3
  = coe
      du_code_336 (coe du_consB_498 (coe v3))
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
              (coe du_q_390 (coe v2)) (coe (3 :: Integer)) (coe v4)
              (coe (2 :: Integer))
              (coe
                 du_round_450 (coe v0) (coe du_q_390 (coe v2)) (coe v1) (coe v4))))
-- Once.LinCore.VCode.Compile.ListBack.Walk.loads
d_loads_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_loads_516 ~v0 ~v1 v2 v3 v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_loads_516 v2 v3 v4 v9
du_loads_516 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_loads_516 v0 v1 v2 v3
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
d_es_524 ::
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_es_524 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 ~v7 = du_es_524 v4 v5
du_es_524 :: [Integer] -> Integer -> [Integer]
du_es_524 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe addInt (coe addInt (coe (4 :: Integer)) (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.d_upTo_402
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VCode.Compile.ListBack.Walk.entry
d_entry_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_528 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 = du_entry_528 v2 v6
du_entry_528 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_entry_528 v0 v1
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
d_blocks_530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_530 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_blocks_530 v1 v2 v3 v4 v5 v6 v7 v8
du_blocks_530 ::
  T_Cell_362 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_530 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_code_336 (coe du_nilB_496)
            (coe
               (\ v8 ->
                  coe
                    du_when_486 (coe du_whole_436 (coe v0) (coe v7))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                       (coe du_a_392 (coe v5)) (coe v5))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v5)
                       (coe (4 :: Integer)) (coe v8) (coe (2 :: Integer))
                       (coe du_round_450 (coe v0) (coe v5) (coe v1) (coe v8)))))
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
                  (coe du_q_390 (coe v5)) (coe v1)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace.du_link_340))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v1)
                     (coe MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace.du_link_340)
                     (coe v5))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v5) (coe v1))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v1)
                           (coe du_q_390 (coe v5)))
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
               (coe du_params_476 (coe v0) (coe v1) (coe v4))
               (coe
                  du_loads_516 (coe v1) (coe v2) (coe v3)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                        (coe du_q_390 (coe v5)) (coe v1)
                        (coe MAlonzo.Code.Once.LinCore.VCode.Compile.InPlace.du_link_340))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                        (coe du_done_466 (coe v0) (coe v1) (coe v2) (coe v5) (coe v7))
                        (coe
                           du_code_336 (coe du_consB_498 (coe v6))
                           (coe
                              (\ v8 ->
                                 coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                                   (coe du_q_390 (coe v5)) (coe (3 :: Integer)) (coe v8)
                                   (coe (2 :: Integer))
                                   (coe
                                      du_round_450 (coe v0) (coe du_q_390 (coe v5)) (coe v1)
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
                     du_when_486 (coe du_whole_436 (coe v0) (coe v7))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                        (coe du_a_392 (coe v5)) (coe du_z_394 (coe v5))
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
                        du_blocks_358 (coe du_nilB_496)
                        (\ v8 ->
                           coe
                             du_when_486 (coe du_whole_436 (coe v0) (coe v7))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_a_392 (coe v5)) (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v5)
                                (coe (4 :: Integer)) (coe v8) (coe (2 :: Integer))
                                (coe du_round_450 (coe v0) (coe v5) (coe v1) (coe v8))))
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v6)))
                     (coe
                        du_blocks_358 (coe du_consB_498 (coe v6))
                        (\ v8 ->
                           coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                             (coe du_q_390 (coe v5)) (coe (3 :: Integer)) (coe v8)
                             (coe (2 :: Integer))
                             (coe
                                du_round_450 (coe v0) (coe du_q_390 (coe v5)) (coe v1) (coe v8)))
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252
                           (coe v7))))))))
