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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Order where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Order._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Order._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Order._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Order._.VBlock.body
d_body_242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VBlock.params
d_params_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.blocks
d_blocks_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.entry
d_entry_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.frame
d_frame_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.name
d_name_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.params
d_params_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.Order._.VFun.retw
d_retw_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.Order.succsK
d_succsK_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_succsK_336 ~v0 v1 = du_succsK_336 v1
du_succsK_336 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_succsK_336 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_succsK_336 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.succsAt
d_succsAt_358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_succsAt_358 ~v0 v1 v2 = du_succsAt_358 v1 v2
du_succsAt_358 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_succsAt_358 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_succsK_336
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_704
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Order.firstFree
d_firstFree_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Maybe Integer
d_firstFree_366 ~v0 v1 v2 = du_firstFree_366 v1 v2
du_firstFree_366 :: [Integer] -> [Integer] -> Maybe Integer
du_firstFree_366 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v0)
             (coe du_firstFree_366 (coe v0) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.goOn
d_goOn_376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer]
d_goOn_376 ~v0 v1 v2 = du_goOn_376 v1 v2
du_goOn_376 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer]
du_goOn_376 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Bool.ListAction.du_any_14
              (coe
                 (\ v3 ->
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v3
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)))))
              (coe du_succsAt_358 (coe v0) (coe v2))))
-- Once.LinCore.VCode.Compile.Order.reached
d_reached_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> [Integer] -> Bool
d_reached_386 ~v0 v1 v2 v3 v4 v5 = du_reached_386 v1 v2 v3 v4 v5
du_reached_386 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> [Integer] -> Bool
du_reached_386 v0 v1 v2 v3 v4
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v5 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                (:) v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6 v4)
                       (coe du_reached_386 (coe v5) (coe v1) (coe v2) (coe v7) (coe v4))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe eqInt (coe v6) (coe v2))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                          (coe
                             du_reached_386 (coe v5) (coe v1) (coe v2)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                (coe du_succsAt_358 (coe v1) (coe v6)) (coe v7))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6) (coe v4))))
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Order.loops
d_loops_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> Integer -> Bool
d_loops_416 ~v0 v1 v2 v3 = du_loops_416 v1 v2 v3
du_loops_416 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> Integer -> Bool
du_loops_416 v0 v1 v2
  = coe
      du_reached_386
      (coe
         addInt
         (coe
            addInt
            (coe
               addInt (coe (1 :: Integer))
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
      (coe v0) (coe v2)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Order.leaves
d_leaves_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> Bool
d_leaves_424 ~v0 v1 v2 v3 = du_leaves_424 v1 v2 v3
du_leaves_424 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> Bool
du_leaves_424 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v1 v2)
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_any_14
         (coe
            (\ v3 ->
               MAlonzo.Code.Data.Bool.Base.d_not_22
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v3 v2)))
         (coe du_succsAt_358 (coe v0) (coe v1)))
-- Once.LinCore.VCode.Compile.Order.back
d_back_434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer]
d_back_434 ~v0 v1 v2 = du_back_434 v1 v2
du_back_434 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer]
du_back_434 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (coe
         (\ v2 ->
            coe
              du_jumps_444 (coe v0) (coe v1) (coe v2)
              (coe du_succsAt_358 (coe v0) (coe v2))))
-- Once.LinCore.VCode.Compile.Order._.jumps
d_jumps_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Integer -> [Integer] -> Bool
d_jumps_444 ~v0 v1 v2 v3 v4 = du_jumps_444 v1 v2 v3 v4
du_jumps_444 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Integer -> [Integer] -> Bool
du_jumps_444 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         (:) v5 v6
           -> case coe v6 of
                []
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_leaves_424 (coe v0) (coe v5) (coe v1))
                       (coe du_loops_416 (coe v0) (coe v5) (coe v2))
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Order.nextOf
d_nextOf_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> Maybe Integer
d_nextOf_456 ~v0 v1 v2 v3 = du_nextOf_456 v1 v2 v3
du_nextOf_456 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> Maybe Integer
du_nextOf_456 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe du_firstFree_366 (coe v1) (coe du_back_434 v0 v1 v2))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
         (coe du_firstFree_366 (coe v1) (coe du_goOn_376 v0 v1 v2))
         (coe du_firstFree_366 (coe v1) (coe v2)))
-- Once.LinCore.VCode.Compile.Order.cut
d_cut_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cut_464 ~v0 v1 v2 v3 = du_cut_464 v1 v2 v3
du_cut_464 ::
  Integer ->
  [Integer] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cut_464 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v3) (coe v0))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Data.List.Base.du_reverse_444
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v1)))
                   (coe v4)))
             (coe
                du_cut_464 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.turn
d_turn_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> [Integer] -> Maybe [Integer]
d_turn_478 ~v0 v1 v2 v3 = du_turn_478 v1 v2 v3
du_turn_478 :: Integer -> Integer -> [Integer] -> Maybe [Integer]
du_turn_478 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_cut_464 (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2))
      (coe
         (\ v3 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 du_cut_464 (coe v0)
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)))
              (coe
                 (\ v4 ->
                    coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
                         (coe
                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))))))
-- Once.LinCore.VCode.Compile.Order.closes
d_closes_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> Bool
d_closes_490 ~v0 v1 v2 v3 = du_closes_490 v1 v2 v3
du_closes_490 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> Bool
du_closes_490 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v1
                (coe du_succsAt_358 (coe v0) (coe v3)))
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_any_14
                (coe
                   (\ v5 ->
                      coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v5 v2))
                (coe du_succsAt_358 (coe v0) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.turnIf
d_turnIf_506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> Integer -> [Integer] -> Maybe [Integer]
d_turnIf_506 ~v0 v1 v2 v3 v4 = du_turnIf_506 v1 v2 v3 v4
du_turnIf_506 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> Integer -> [Integer] -> Maybe [Integer]
du_turnIf_506 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_cut_464 (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3))
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 du_closes_490 (coe v0) (coe v2)
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4)))
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
              (coe du_turn_478 (coe v1) (coe v2) (coe v3))))
-- Once.LinCore.VCode.Compile.Order.turned
d_turned_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer]
d_turned_518 ~v0 v1 v2 v3 = du_turned_518 v1 v2 v3
du_turned_518 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer]
du_turned_518 v0 v1 v2
  = case coe v1 of
      (:) v3 v4
        -> case coe v4 of
             (:) v5 v6
               -> case coe v6 of
                    []
                      -> coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v3 v2)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v5 v2))
                           (coe
                              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v7 -> v7) v2
                              (coe
                                 MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                                 (coe du_turnIf_506 (coe v0) (coe v3) (coe v5) (coe v2))
                                 (coe du_turnIf_506 (coe v0) (coe v5) (coe v3) (coe v2))))
                           (coe v2)
                    _ -> coe v2
             _ -> coe v2
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Order.rolled
d_rolled_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> [Integer] -> [Integer]
d_rolled_536 ~v0 v1 v2 v3 v4 = du_rolled_536 v1 v2 v3 v4
du_rolled_536 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> [Integer] -> [Integer]
du_rolled_536 v0 v1 v2 v3
  = case coe v2 of
      (:) v4 v5
        -> case coe v5 of
             []
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_leaves_424 (coe v0) (coe v4) (coe v3))
                       (coe du_loops_416 (coe v0) (coe v4) (coe v1)))
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v6 ->
                          coe
                            du_at_550 (coe v0) (coe v4) (coe v3)
                            (coe
                               MAlonzo.Code.Data.List.Base.du_reverse_444
                               (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v6)))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6)))
                       v3 (coe du_cut_464 (coe v4) (coe v5) (coe v3)))
                    (coe v3)
             _ -> coe v3
      _ -> coe v3
-- Once.LinCore.VCode.Compile.Order._.at
d_at_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> [Integer]
d_at_550 ~v0 v1 ~v2 v3 v4 v5 v6 = du_at_550 v1 v3 v4 v5 v6
du_at_550 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> [Integer]
du_at_550 v0 v1 v2 v3 v4
  = case coe v3 of
      (:) v5 v6
        -> case coe v6 of
             (:) v7 v8
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v7
                          (coe du_succsAt_358 (coe v0) (coe v1)))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d_not_22
                          (coe du_closes_490 (coe v0) (coe v1) (coe v4))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe MAlonzo.Code.Data.List.Base.du_reverse_444 v6) (coe v4)))
                    (coe v2)
             _ -> coe v2
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Order.walk
d_walk_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Maybe Integer -> [Integer]
d_walk_572 v0 v1 v2 v3 v4
  = case coe v1 of
      0 -> coe MAlonzo.Code.Data.List.Base.du_reverse_444 v3
      _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (case coe v4 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                  -> coe
                       du_on_598 (coe v0) (coe v5) (coe v2)
                       (coe
                          du_rolled_536 (coe v2) (coe v6)
                          (coe du_succsAt_358 (coe v2) (coe v6))
                          (coe
                             du_turned_518 (coe v2) (coe du_succsAt_358 (coe v2) (coe v6))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6) (coe v3))))
                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                  -> coe MAlonzo.Code.Data.List.Base.du_reverse_444 v3
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Order._.on
d_on_598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Integer -> [Integer] -> [Integer]
d_on_598 v0 v1 v2 ~v3 ~v4 v5 = du_on_598 v0 v1 v2 v5
du_on_598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
du_on_598 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             d_walk_572 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                (coe
                   du_nextOf_456 (coe v2) (coe v3)
                   (coe du_succsAt_358 (coe v2) (coe v4)))
                (coe
                   du_firstFree_366 (coe v3)
                   (coe
                      MAlonzo.Code.Data.List.Base.d_upTo_402
                      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.posOf
d_posOf_604 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_posOf_604 ~v0 v1 v2 v3 = du_posOf_604 v1 v2 v3
du_posOf_604 :: [Integer] -> Integer -> Integer -> Integer
du_posOf_604 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v3) (coe v2)) (coe v1)
             (coe
                du_posOf_604 (coe v4) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.blocksIn
d_blocksIn_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocksIn_618 ~v0 v1 v2 v3 = du_blocksIn_618 v1 v2 v3
du_blocksIn_618 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocksIn_618 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v5 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v5))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_relK_2008
                        (coe v0)
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v5))))
                  (coe du_blocksIn_618 (coe v0) (coe v1) (coe v4)))
             (coe du_blocksIn_618 (coe v0) (coe v1) (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_704
                (coe v1) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Order.orderWith
d_orderWith_634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_orderWith_634 ~v0 v1 v2 = du_orderWith_634 v1 v2
du_orderWith_634 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_orderWith_634 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_relK_2008
         (coe du_posOf_604 (coe v1) (coe (0 :: Integer)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe
         du_blocksIn_618 (coe du_posOf_604 (coe v1) (coe (0 :: Integer)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
         (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
-- Once.LinCore.VCode.Compile.Order.orderOf
d_orderOf_640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_orderOf_640 v0 v1
  = coe
      d_walk_572 (coe v0)
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         du_firstFree_366 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_succsK_336
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
            (coe
               MAlonzo.Code.Data.List.Base.d_upTo_402
               (coe
                  MAlonzo.Code.Data.List.Base.du_length_268
                  (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))))))
-- Once.LinCore.VCode.Compile.Order.permOK
d_permOK_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_permOK_644 ~v0 v1 v2 = du_permOK_644 v1 v2
du_permOK_644 :: Integer -> [Integer] -> Bool
du_permOK_644 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18
         (coe (\ v2 -> ltInt (coe v2) (coe v0))) (coe v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v1) (coe v0))
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18
            (coe
               (\ v2 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v1))
            (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v0)))
-- Once.LinCore.VCode.Compile.Order.orderIf
d_orderIf_654 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_orderIf_654 ~v0 v1 v2 = du_orderIf_654 v1 v2
du_orderIf_654 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_orderIf_654 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_permOK_644
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
         (coe v1))
      (coe du_orderWith_634 (coe v0) (coe v1)) (coe v0)
-- Once.LinCore.VCode.Compile.Order.orderF
d_orderF_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_orderF_660 v0 v1
  = coe du_orderIf_654 (coe v1) (coe d_orderOf_640 (coe v0) (coe v1))
