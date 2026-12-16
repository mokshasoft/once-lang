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

module MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads where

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
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.LoopHeads._.VBlock
d_VBlock_18 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.LoopHeads._.VCode
d_VCode_22 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun
d_VFun_24 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.LoopHeads._.VIns
d_VIns_28 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.LoopHeads._.VBlock.body
d_body_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VBlock.params
d_params_246 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_246 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.blocks
d_blocks_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.entry
d_entry_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.frame
d_frame_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.name
d_name_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.params
d_params_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.retw
d_retw_272 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_272 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads.classesK
d_classesK_338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_classesK_338 ~v0 v1 v2 = du_classesK_338 v1 v2
du_classesK_338 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_classesK_338 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4 = coe du_classesK_338 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_338 (coe v0) (coe v3))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_338 (coe v0) (coe v3))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v7)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_338 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.callsK
d_callsK_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_callsK_380 ~v0 ~v1 v2 = du_callsK_380 v2
du_callsK_380 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_callsK_380 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3 = coe du_callsK_380 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v4 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.grow
d_grow_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) -> [Integer] -> [Integer] -> [Integer]
d_grow_428 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      0 -> coe v5
      _ -> let v6 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v4 of
                [] -> coe v5
                (:) v7 v8
                  -> coe
                       du_more_456 (coe v0) (coe v1) (coe v6) (coe v3) (coe v8) (coe v5)
                       (coe
                          MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                          (\ v9 ->
                             MAlonzo.Code.Data.Bool.Base.d_not_22
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v9 v5))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                             (coe v3 v7) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.LoopHeads._.more
d_more_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> [Integer]
d_more_456 v0 v1 v2 v3 ~v4 v5 v6 v7
  = du_more_456 v0 v1 v2 v3 v5 v6 v7
du_more_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  [Integer] -> [Integer] -> [Integer] -> [Integer]
du_more_456 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_grow_428 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4) (coe v6))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v5) (coe v6))
-- Once.LinCore.VCode.Compile.LoopHeads.reaches
d_reaches_462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]]
d_reaches_462 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v3 ->
            d_from_470
              (coe v0) (coe v1) (coe v2)
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsC_1286
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe v2)
-- Once.LinCore.VCode.Compile.LoopHeads._.from
d_from_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_from_470 v0 v1 v2 v3
  = coe
      d_grow_428 (coe v0) (coe v1)
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsOf_1308
         (coe v2))
      (coe v3) (coe v3)
-- Once.LinCore.VCode.Compile.LoopHeads.nthL
d_nthL_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) -> [[Integer]] -> Integer -> [Integer]
d_nthL_476 ~v0 ~v1 v2 v3 = du_nthL_476 v2 v3
du_nthL_476 :: [[Integer]] -> Integer -> [Integer]
du_nthL_476 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nthL_476 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.loopOf
d_loopOf_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) -> [[Integer]] -> Integer -> [Integer]
d_loopOf_490 ~v0 ~v1 v2 v3 = du_loopOf_490 v2 v3
du_loopOf_490 :: [[Integer]] -> Integer -> [Integer]
du_loopOf_490 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v1
           (coe du_nthL_476 (coe v0) (coe v2)))
      (coe du_nthL_476 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.Loop
d_Loop_498 a0 a1 = ()
data T_Loop_498 = C_loop_508 [Integer] [Integer]
-- Once.LinCore.VCode.Compile.LoopHeads.Loop.body
d_body_504 :: T_Loop_498 -> [Integer]
d_body_504 v0
  = case coe v0 of
      C_loop_508 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.Loop.lists
d_lists_506 :: T_Loop_498 -> [Integer]
d_lists_506 v0
  = case coe v0 of
      C_loop_508 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.codeAt
d_codeAt_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_codeAt_510 ~v0 ~v1 v2 v3 = du_codeAt_510 v2 v3
du_codeAt_510 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_codeAt_510 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_704
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.mkLoop
d_mkLoop_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Maybe T_Loop_498
d_mkLoop_516 ~v0 v1 v2 v3 = du_mkLoop_516 v1 v2 v3
du_mkLoop_516 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Maybe T_Loop_498
du_mkLoop_516 v0 v1 v2
  = coe
      du_mk_526 (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                 (coe
                    du_classesK_338 (coe v0) (coe du_codeAt_510 (coe v1) (coe v3)))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2))
-- Once.LinCore.VCode.Compile.LoopHeads._.mk
d_mk_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer] -> Maybe T_Loop_498
d_mk_526 ~v0 ~v1 v2 ~v3 v4 v5 = du_mk_526 v2 v4 v5
du_mk_526 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> Maybe T_Loop_498
du_mk_526 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_any_14
                (coe
                   (\ v5 -> coe du_callsK_380 (coe du_codeAt_510 (coe v0) (coe v5))))
                (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_loop_508 (coe v1) (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.loopsFrom
d_loopsFrom_542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] -> [Integer] -> [Integer] -> [T_Loop_498]
d_loopsFrom_542 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6 v4)
             (coe
                d_loopsFrom_542 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7))
             (coe
                du_here_572 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe du_loopOf_490 (coe v3) (coe v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.add
d_add_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] ->
  [Integer] ->
  Integer ->
  [Integer] -> [Integer] -> Maybe T_Loop_498 -> [T_Loop_498]
d_add_564 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_add_564 v0 v1 v2 v3 v4 v6 v7 v8
du_add_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] ->
  [Integer] ->
  [Integer] -> [Integer] -> Maybe T_Loop_498 -> [T_Loop_498]
du_add_564 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
             (coe
                d_loopsFrom_542 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6) (coe v4))
                (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_loopsFrom_542 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6) (coe v4))
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.here
d_here_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] ->
  [Integer] -> Integer -> [Integer] -> [Integer] -> [T_Loop_498]
d_here_572 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_here_572 v0 v1 v2 v3 v4 v6 v7
du_here_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] -> [Integer] -> [Integer] -> [Integer] -> [T_Loop_498]
du_here_572 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_add_564 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe du_mkLoop_516 (coe v1) (coe v2) (coe v6))
-- Once.LinCore.VCode.Compile.LoopHeads.New
d_New_576 a0 a1 = ()
data T_New_576
  = C_new_586 Integer
              [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
-- Once.LinCore.VCode.Compile.LoopHeads.New.nl
d_nl_582 :: T_New_576 -> Integer
d_nl_582 v0
  = case coe v0 of
      C_new_586 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.New.nbs
d_nbs_584 ::
  T_New_576 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_nbs_584 v0
  = case coe v0 of
      C_new_586 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.put
d_put_588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_put_588 ~v0 ~v1 v2 v3 = du_put_588 v2 v3
du_put_588 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_put_588 v0 v1
  = case coe v1 of
      C_new_586 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                C_new_586 (coe addInt (coe (1 :: Integer)) (coe v2))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.pushesK
d_pushesK_596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_pushesK_596 ~v0 ~v1 v2 = du_pushesK_596 v2
du_pushesK_596 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_pushesK_596 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3 = coe du_pushesK_596 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.allocsK
d_allocsK_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_allocsK_632 ~v0 ~v1 v2 = du_allocsK_632 v2
du_allocsK_632 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_allocsK_632 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3 = coe du_allocsK_632 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.hd
d_hd_670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool -> Integer -> [Integer] -> [Integer] -> Integer -> Integer
d_hd_670 ~v0 v1 ~v2 v3 ~v4 ~v5 v6 = du_hd_670 v1 v3 v6
du_hd_670 :: (Integer -> Integer) -> Integer -> Integer -> Integer
du_hd_670 v0 v1 v2 = coe addInt (coe v0 v2) (coe v1)
-- Once.LinCore.VCode.Compile.LoopHeads.One.takes
d_takes_674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_takes_674 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_takes_674 v3 v5 v6
du_takes_674 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_takes_674 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v3 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150
                 (coe addInt (coe v0) (coe v3)) (coe v3))))
      (coe v2) (coe v1)
-- Once.LinCore.VCode.Compile.LoopHeads.One.gives
d_gives_676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_gives_676 ~v0 ~v1 v2 v3 ~v4 v5 v6 = du_gives_676 v2 v3 v5 v6
du_gives_676 ::
  Bool ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_gives_676 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156
                 (coe addInt (coe v1) (coe v4)) (coe v4))))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170) (coe v3))
         (coe v3))
      (coe v2)
-- Once.LinCore.VCode.Compile.LoopHeads.One.fresh
d_fresh_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_fresh_690 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 v7 = du_fresh_690 v2 v6 v7
du_fresh_690 ::
  Bool ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_fresh_690 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 (coe v1)
         (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v1)
         (coe v2))
-- Once.LinCore.VCode.Compile.LoopHeads.One.inK
d_inK_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inK_696 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_inK_696 v1 v2 v3 v4 v5 v6 v7
du_inK_696 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inK_696 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
        -> coe
             du_inI_698 (coe v0) (coe v1) (coe v2) (coe v7)
             (coe
                du_inK_696 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v7 v3)
                (coe v5) (coe du_gives_676 (coe v1) (coe v2) (coe v4) (coe v5)))
             (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v7 v8 v9 v10 v11
        -> coe
             du_outB_776 (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
             (coe
                du_outE_758 (coe v1) (coe v2) (coe v3) (coe v4) (coe v8) (coe v9)
                (coe v6))
             (coe v10) (coe v11)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_gives_676 (coe v1) (coe v2) (coe v4) (coe v5)) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.inI
d_inI_698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inI_698 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 = du_inI_698 v1 v2 v3 v6 v7
du_inI_698 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inI_698 v0 v1 v2 v3 v4
  = let v5
          = case coe v4 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                -> coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                        (coe v5))
                     (coe v6)
              _ -> MAlonzo.RTE.mazUnreachableError in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v6 v7
           -> case coe v4 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                  -> coe
                       du_splitJ_728 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
                       (coe
                          du_put_588
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v8))
                          (coe v9))
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v6 v7
           -> case coe v4 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v6)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3718)
                             (coe du_hd_670 (coe v0) (coe v2) (coe v7)))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_hd_670 (coe v0) (coe v2) (coe v7)) (coe v6))
                             (coe v8)))
                       (coe v9)
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v6 v7 v8
           -> case coe v4 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v7)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3718)
                             (coe du_hd_670 (coe v0) (coe v2) (coe v8)))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_hd_670 (coe v0) (coe v2) (coe v8)) (coe v6))
                             (coe v9)))
                       (coe v10)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitF
d_splitF_712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_576 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitF_712 ~v0 v1 ~v2 v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 v10 v11
  = du_splitF_712 v1 v3 v7 v10 v11
du_splitF_712 ::
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitF_712 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                (coe du_hd_670 (coe v0) (coe v1) (coe v2)) (coe v5)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitU
d_splitU_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_576 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitU_720 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 ~v8 ~v9 v10 v11
  = du_splitU_720 v1 v2 v3 v6 v7 v10 v11
du_splitU_720 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitU_720 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> coe
             du_splitF_712 (coe v0) (coe v2) (coe v4) (coe v7)
             (coe
                du_put_588
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                      (coe du_fresh_690 (coe v1) (coe v3) (coe v4))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v5)
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitJ
d_splitJ_728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_576 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitJ_728 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 ~v8 ~v9 v10
  = du_splitJ_728 v1 v2 v3 v6 v7 v10
du_splitJ_728 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitJ_728 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             du_splitU_720 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe
                du_put_588
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v3)
                         (coe du_hd_670 (coe v0) (coe v2) (coe v4)))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                            (coe du_hd_670 (coe v0) (coe v2) (coe v4)) (coe v3)
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3718))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v6)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.outE
d_outE_758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_outE_758 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_outE_758 v2 v3 v4 v5 v6 v7 v8
du_outE_758 ::
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_outE_758 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v4 v2)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
         (coe v6))
      (coe
         du_at_770
         (coe
            du_put_588
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  du_gives_676 (coe v0) (coe v1) (coe v3)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4)
                     (coe v5))))
            (coe v6)))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.at
d_at_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  T_New_576 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_770 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_at_770 v9
du_at_770 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_770 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.outB
d_outB_776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_outB_776 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9
  = du_outB_776 v2 v3 v4 v5 v6 v7 v8 v9
du_outB_776 ::
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_outB_776 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_both_794 (coe v4) (coe v10) (coe v11)
                    (coe
                       du_outE_758 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6) (coe v7)
                       (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.both
d_both_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  T_New_576 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_794 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_both_794 v6 v7 v8 v12
du_both_794 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_794 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0) (coe v1)
                       (coe v2) (coe v6) (coe v7))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toE
d_toE_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toE_832 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_toE_832 v3 v4 v5 v6 v7 v8
du_toE_832 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toE_832 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v3 v1)
      (coe
         du_at_844
         (coe
            du_put_588
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  du_takes_674 (coe v0) (coe v2)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3)
                     (coe v4))))
            (coe v5)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
         (coe v5))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.at
d_at_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  T_New_576 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_844 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_at_844 v9
du_at_844 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_844 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toB
d_toB_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toB_850 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_toB_850 v3 v4 v5 v6 v7 v8 v9
du_toB_850 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toB_850 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_both_868 (coe v3) (coe v9) (coe v10)
                    (coe
                       du_toE_832 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.both
d_both_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  T_New_576 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_868 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_both_868 v6 v7 v8 v12
du_both_868 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_868 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0) (coe v1)
                       (coe v2) (coe v6) (coe v7))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toI
d_toI_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toI_876 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_toI_876 v6 v7
du_toI_876 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toI_876 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toK
d_toK_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toK_884 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 = du_toK_884 v3 v4 v5 v6 v7
du_toK_884 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toK_884 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
        -> coe
             du_toI_876 (coe v5)
             (coe du_toK_884 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v5 v1)
                (coe du_takes_674 (coe v0) (coe v2) (coe v3)) (coe v3))
             (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v5 v6 v7 v8 v9
        -> coe
             du_toB_850 (coe v0) (coe v1) (coe v2) (coe v5)
             (coe
                du_toE_832 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v4))
             (coe v8) (coe v9)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.consB
d_consB_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_916 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8
  = du_consB_916 v6 v7 v8
du_consB_916 ::
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_916 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v0)
                   (coe v2))
                (coe v3))
             (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.blocks
d_blocks_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  T_New_576 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blocks_926 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v7 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7) (coe v8)
      (:) v9 v10
        -> coe
             du_step_944 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v9) (coe v10)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6 v4)
                (coe
                   du_inK_696 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v9))
                   (coe v8))
                (coe
                   du_toK_884 (coe v3) (coe v4) (coe v5)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v9))
                   (coe v8)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.step
d_step_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  T_New_576 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_944 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10
  = du_step_944 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10
du_step_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_step_944 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
        -> coe
             du_consB_916
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
             (coe
                d_blocks_926 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe addInt (coe (1 :: Integer)) (coe v6)) (coe v8) (coe v11))
             (coe v10)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.fn
d_fn_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_fn_950 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_entry_966 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6)
      (coe
         du_toK_884 (coe v3) (coe v4) (coe v5)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v6))
         (coe
            C_new_586
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v6)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.done
d_done_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_done_958 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 = du_done_958 v6 v7 v8
du_done_958 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_done_958 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0))
             (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                (coe d_nbs_584 (coe v4)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.entry
d_entry_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_entry_966 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
        -> coe
             du_done_958 (coe v6) (coe v8)
             (coe
                d_blocks_926 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe (0 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v6))
                (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.headsL
d_headsL_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [T_Loop_498] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_headsL_972 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             C_loop_508 v6 v7
               -> coe
                    d_headsL_972 (coe v0) (coe v1) (coe v5)
                    (coe
                       d_fn_950 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Data.Bool.ListAction.du_any_14
                             (coe
                                (\ v8 ->
                                   coe
                                     du_pushesK_596
                                     (coe
                                        du_codeAt_510
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252
                                           (coe v3))
                                        (coe v8))))
                             (coe v6))
                          (coe
                             MAlonzo.Code.Data.Bool.ListAction.du_any_14
                             (coe
                                (\ v8 ->
                                   coe
                                     du_allocsK_632
                                     (coe
                                        du_codeAt_510
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252
                                           (coe v3))
                                        (coe v8))))
                             (coe v6)))
                       (coe
                          addInt (coe (1 :: Integer))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_2096
                             (coe v3)))
                       (coe v6) (coe v7) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.headsF
d_headsF_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_headsF_988 v0 v1 v2
  = coe
      d_headsL_972 (coe v0) (coe v1)
      (coe
         d_loopsFrom_542 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2))
         (coe
            d_reaches_462 (coe v0) (coe v1)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Data.List.Base.d_upTo_402
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))))
      (coe v2)
