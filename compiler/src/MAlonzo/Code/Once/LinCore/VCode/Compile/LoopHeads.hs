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
import qualified MAlonzo.Code.Data.Nat.Base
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
d_classesK_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_classesK_336 ~v0 v1 v2 = du_classesK_336 v1 v2
du_classesK_336 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_classesK_336 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4 = coe du_classesK_336 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_336 (coe v0) (coe v3))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_336 (coe v0) (coe v3))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v7)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_336 (coe v0) (coe v3))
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
d_callsK_378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_callsK_378 ~v0 ~v1 v2 = du_callsK_378 v2
du_callsK_378 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_callsK_378 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3 = coe du_callsK_378 (coe v2) in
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
d_grow_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) -> [Integer] -> [Integer] -> [Integer]
d_grow_426 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      0 -> coe v5
      _ -> let v6 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v4 of
                [] -> coe v5
                (:) v7 v8
                  -> coe
                       du_more_454 (coe v0) (coe v1) (coe v6) (coe v3) (coe v8) (coe v5)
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
d_more_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> [Integer]
d_more_454 v0 v1 v2 v3 ~v4 v5 v6 v7
  = du_more_454 v0 v1 v2 v3 v5 v6 v7
du_more_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  [Integer] -> [Integer] -> [Integer] -> [Integer]
du_more_454 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_grow_426 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4) (coe v6))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v5) (coe v6))
-- Once.LinCore.VCode.Compile.LoopHeads.quietSuccs
d_quietSuccs_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_quietSuccs_460 ~v0 ~v1 v2 = du_quietSuccs_460 v2
du_quietSuccs_460 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_quietSuccs_460 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_callsK_378 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsC_1298
            (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.LoopHeads.allSuccs
d_allSuccs_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_allSuccs_464 ~v0 ~v1 v2 = du_allSuccs_464 v2
du_allSuccs_464 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_allSuccs_464 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsC_1298
         (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.LoopHeads.reaches
d_reaches_468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]]
d_reaches_468 v0 v1 v2 v3
  = coe
      du_go_492 (coe v0) (coe v1) (coe v3)
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v4 ->
               coe
                 v2 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))))
         (coe v3))
-- Once.LinCore.VCode.Compile.LoopHeads._.at
d_at_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] -> Integer -> [Integer]
d_at_478 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_at_478 v4 v5
du_at_478 :: [[Integer]] -> Integer -> [Integer]
du_at_478 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_at_478 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.go
d_go_492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [Integer]) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] -> [[Integer]]
d_go_492 v0 v1 ~v2 v3 v4 = du_go_492 v0 v1 v3 v4
du_go_492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] -> [[Integer]]
du_go_492 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v4 ->
            d_grow_426
              (coe v0) (coe v1)
              (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
              (coe du_at_478 (coe v3)) (coe v4) (coe v4)))
      (coe v3)
-- Once.LinCore.VCode.Compile.LoopHeads.nthL
d_nthL_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) -> [[Integer]] -> Integer -> [Integer]
d_nthL_500 ~v0 ~v1 v2 v3 = du_nthL_500 v2 v3
du_nthL_500 :: [[Integer]] -> Integer -> [Integer]
du_nthL_500 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nthL_500 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.loopOf
d_loopOf_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) -> [[Integer]] -> Integer -> [Integer]
d_loopOf_514 ~v0 ~v1 v2 v3 = du_loopOf_514 v2 v3
du_loopOf_514 :: [[Integer]] -> Integer -> [Integer]
du_loopOf_514 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v1
           (coe du_nthL_500 (coe v0) (coe v2)))
      (coe du_nthL_500 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.Loop
d_Loop_522 a0 a1 = ()
data T_Loop_522 = C_loop_532 [Integer] [Integer]
-- Once.LinCore.VCode.Compile.LoopHeads.Loop.body
d_body_528 :: T_Loop_522 -> [Integer]
d_body_528 v0
  = case coe v0 of
      C_loop_532 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.Loop.lists
d_lists_530 :: T_Loop_522 -> [Integer]
d_lists_530 v0
  = case coe v0 of
      C_loop_532 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.codeAt
d_codeAt_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_codeAt_534 ~v0 ~v1 v2 v3 = du_codeAt_534 v2 v3
du_codeAt_534 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_codeAt_534 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_704
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.mkLoop
d_mkLoop_540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Maybe T_Loop_522
d_mkLoop_540 ~v0 v1 v2 v3 = du_mkLoop_540 v1 v2 v3
du_mkLoop_540 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Maybe T_Loop_522
du_mkLoop_540 v0 v1 v2
  = coe
      du_mk_550 (coe v2)
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                 (coe
                    du_classesK_336 (coe v0) (coe du_codeAt_534 (coe v1) (coe v3)))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2))
-- Once.LinCore.VCode.Compile.LoopHeads._.mk
d_mk_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer] -> Maybe T_Loop_522
d_mk_550 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_mk_550 v4 v5
du_mk_550 :: [Integer] -> [Integer] -> Maybe T_Loop_522
du_mk_550 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_loop_532 (coe v0) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.entered
d_entered_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_entered_564 ~v0 ~v1 v2 v3 v4 = du_entered_564 v2 v3 v4
du_entered_564 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
du_entered_564 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v3 v4 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v3 v2)
              (coe v4)
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
                 (coe du_into_576 (coe v2) (coe du_codeAt_534 (coe v1) (coe v3)))
                 (coe v4))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
         (coe du_into_576 (coe v2) (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Data.List.Base.d_upTo_402
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
-- Once.LinCore.VCode.Compile.LoopHeads._.into
d_into_576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_into_576 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_into_576 v4 v5
du_into_576 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_into_576 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsC_1298
         (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.holds
d_holds_586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> Bool
d_holds_586 ~v0 ~v1 v2 v3 v4 = du_holds_586 v2 v3 v4
du_holds_586 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> Bool
du_holds_586 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_any_14
            (coe
               (\ v3 -> coe du_callsK_378 (coe du_codeAt_534 (coe v0) (coe v3))))
            (coe v1)))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
         (coe (1 :: Integer)))
-- Once.LinCore.VCode.Compile.LoopHeads.loopsFrom
d_loopsFrom_596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] ->
  [[Integer]] -> [Integer] -> [Integer] -> [T_Loop_522]
d_loopsFrom_596 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      [] -> coe v7
      (:) v8 v9
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v8 v6)
             (coe
                d_loopsFrom_596 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v9))
             (coe
                d_here_634 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v8) (coe v9) (coe du_loopOf_514 (coe v4) (coe v8)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.add
d_add_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] ->
  [[Integer]] ->
  [Integer] ->
  Integer ->
  [Integer] -> [Integer] -> Maybe T_Loop_522 -> [T_Loop_522]
d_add_626 v0 v1 v2 v3 v4 v5 v6 ~v7 v8 v9 v10
  = du_add_626 v0 v1 v2 v3 v4 v5 v6 v8 v9 v10
du_add_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] ->
  [[Integer]] ->
  [Integer] ->
  [Integer] -> [Integer] -> Maybe T_Loop_522 -> [T_Loop_522]
du_add_626 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v10)
             (coe
                d_loopsFrom_596 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5)
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v8) (coe v6))
                (coe v7))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_loopsFrom_596 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v8) (coe v6))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.here
d_here_634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] ->
  [[Integer]] ->
  [Integer] -> Integer -> [Integer] -> [Integer] -> [T_Loop_522]
d_here_634 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_add_626 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v8) (coe v9)
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            du_holds_586 (coe v3) (coe du_loopOf_514 (coe v5) (coe v7))
            (coe du_entered_564 (coe v2) (coe v3) (coe v9)))
         (coe du_mkLoop_540 (coe v1) (coe v3) (coe v9))
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
-- Once.LinCore.VCode.Compile.LoopHeads.New
d_New_638 a0 a1 = ()
data T_New_638
  = C_new_648 Integer
              [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
-- Once.LinCore.VCode.Compile.LoopHeads.New.nl
d_nl_644 :: T_New_638 -> Integer
d_nl_644 v0
  = case coe v0 of
      C_new_648 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.New.nbs
d_nbs_646 ::
  T_New_638 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_nbs_646 v0
  = case coe v0 of
      C_new_648 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.put
d_put_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_put_650 ~v0 ~v1 v2 v3 = du_put_650 v2 v3
du_put_650 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_put_650 v0 v1
  = case coe v1 of
      C_new_648 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                C_new_648 (coe addInt (coe (1 :: Integer)) (coe v2))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.pushesK
d_pushesK_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_pushesK_658 ~v0 ~v1 v2 = du_pushesK_658 v2
du_pushesK_658 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_pushesK_658 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3 = coe du_pushesK_658 (coe v2) in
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
d_allocsK_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_allocsK_694 ~v0 ~v1 v2 = du_allocsK_694 v2
du_allocsK_694 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_allocsK_694 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3 = coe du_allocsK_694 (coe v2) in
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
d_hd_732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool -> Integer -> [Integer] -> [Integer] -> Integer -> Integer
d_hd_732 ~v0 v1 ~v2 v3 ~v4 ~v5 v6 = du_hd_732 v1 v3 v6
du_hd_732 :: (Integer -> Integer) -> Integer -> Integer -> Integer
du_hd_732 v0 v1 v2 = coe addInt (coe v0 v2) (coe v1)
-- Once.LinCore.VCode.Compile.LoopHeads.One.takes
d_takes_736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_takes_736 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_takes_736 v3 v5 v6
du_takes_736 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_takes_736 v0 v1 v2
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
d_gives_738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_gives_738 ~v0 ~v1 v2 v3 ~v4 v5 v6 = du_gives_738 v2 v3 v5 v6
du_gives_738 ::
  Bool ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_gives_738 v0 v1 v2 v3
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
d_fresh_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_fresh_752 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 v7 = du_fresh_752 v2 v6 v7
du_fresh_752 ::
  Bool ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_fresh_752 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 (coe v1)
         (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v1)
         (coe v2))
-- Once.LinCore.VCode.Compile.LoopHeads.One.inK
d_inK_758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inK_758 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_inK_758 v1 v2 v3 v4 v5 v6 v7
du_inK_758 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inK_758 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
        -> coe
             du_inI_760 (coe v0) (coe v1) (coe v2) (coe v7)
             (coe
                du_inK_758 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v7 v3)
                (coe v5) (coe du_gives_738 (coe v1) (coe v2) (coe v4) (coe v5)))
             (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v7 v8 v9 v10 v11
        -> coe
             du_outB_838 (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
             (coe
                du_outE_820 (coe v1) (coe v2) (coe v3) (coe v4) (coe v8) (coe v9)
                (coe v6))
             (coe v10) (coe v11)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_gives_738 (coe v1) (coe v2) (coe v4) (coe v5)) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.inI
d_inI_760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inI_760 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 = du_inI_760 v1 v2 v3 v6 v7
du_inI_760 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inI_760 v0 v1 v2 v3 v4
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
                       du_splitJ_790 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
                       (coe
                          du_put_650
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
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3728)
                             (coe du_hd_732 (coe v0) (coe v2) (coe v7)))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_hd_732 (coe v0) (coe v2) (coe v7)) (coe v6))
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
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3728)
                             (coe du_hd_732 (coe v0) (coe v2) (coe v8)))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_hd_732 (coe v0) (coe v2) (coe v8)) (coe v6))
                             (coe v9)))
                       (coe v10)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitF
d_splitF_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_638 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitF_774 ~v0 v1 ~v2 v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 v10 v11
  = du_splitF_774 v1 v3 v7 v10 v11
du_splitF_774 ::
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitF_774 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                (coe du_hd_732 (coe v0) (coe v1) (coe v2)) (coe v5)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitU
d_splitU_782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_638 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitU_782 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 ~v8 ~v9 v10 v11
  = du_splitU_782 v1 v2 v3 v6 v7 v10 v11
du_splitU_782 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitU_782 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> coe
             du_splitF_774 (coe v0) (coe v2) (coe v4) (coe v7)
             (coe
                du_put_650
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                      (coe du_fresh_752 (coe v1) (coe v3) (coe v4))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v5)
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitJ
d_splitJ_790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitJ_790 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 ~v8 ~v9 v10
  = du_splitJ_790 v1 v2 v3 v6 v7 v10
du_splitJ_790 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitJ_790 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             du_splitU_782 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe
                du_put_650
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v3)
                         (coe du_hd_732 (coe v0) (coe v2) (coe v4)))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                            (coe du_hd_732 (coe v0) (coe v2) (coe v4)) (coe v3)
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3728))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v6)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.outE
d_outE_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_outE_820 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_outE_820 v2 v3 v4 v5 v6 v7 v8
du_outE_820 ::
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_outE_820 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v4 v2)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
         (coe v6))
      (coe
         du_at_832
         (coe
            du_put_650
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  du_gives_738 (coe v0) (coe v1) (coe v3)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4)
                     (coe v5))))
            (coe v6)))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.at
d_at_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_832 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_at_832 v9
du_at_832 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_832 v0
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
d_outB_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_outB_838 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9
  = du_outB_838 v2 v3 v4 v5 v6 v7 v8 v9
du_outB_838 ::
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_outB_838 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_both_856 (coe v4) (coe v10) (coe v11)
                    (coe
                       du_outE_820 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6) (coe v7)
                       (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.both
d_both_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  T_New_638 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_856 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_both_856 v6 v7 v8 v12
du_both_856 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_856 v0 v1 v2 v3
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
d_toE_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toE_894 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_toE_894 v3 v4 v5 v6 v7 v8
du_toE_894 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toE_894 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v3 v1)
      (coe
         du_at_906
         (coe
            du_put_650
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  du_takes_736 (coe v0) (coe v2)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3)
                     (coe v4))))
            (coe v5)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
         (coe v5))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.at
d_at_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_906 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_at_906 v9
du_at_906 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_906 v0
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
d_toB_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toB_912 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_toB_912 v3 v4 v5 v6 v7 v8 v9
du_toB_912 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toB_912 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_both_930 (coe v3) (coe v9) (coe v10)
                    (coe
                       du_toE_894 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.both
d_both_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  T_New_638 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_both_930 v6 v7 v8 v12
du_both_930 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_930 v0 v1 v2 v3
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
d_toI_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toI_938 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_toI_938 v6 v7
du_toI_938 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toI_938 v0 v1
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
d_toK_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toK_946 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 = du_toK_946 v3 v4 v5 v6 v7
du_toK_946 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toK_946 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
        -> coe
             du_toI_938 (coe v5)
             (coe du_toK_946 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v5 v1)
                (coe du_takes_736 (coe v0) (coe v2) (coe v3)) (coe v3))
             (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v5 v6 v7 v8 v9
        -> coe
             du_toB_912 (coe v0) (coe v1) (coe v2) (coe v5)
             (coe
                du_toE_894 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v4))
             (coe v8) (coe v9)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.consB
d_consB_978 ::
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
d_consB_978 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8
  = du_consB_978 v6 v7 v8
du_consB_978 ::
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_978 v0 v1 v2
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
d_blocks_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  T_New_638 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blocks_988 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v7 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7) (coe v8)
      (:) v9 v10
        -> coe
             du_step_1006 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v9) (coe v10)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6 v4)
                (coe
                   du_inK_758 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v9))
                   (coe v8))
                (coe
                   du_toK_946 (coe v3) (coe v4) (coe v5)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v9))
                   (coe v8)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.step
d_step_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_1006 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10
  = du_step_1006 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10
du_step_1006 ::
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
du_step_1006 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
        -> coe
             du_consB_978
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
             (coe
                d_blocks_988 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe addInt (coe (1 :: Integer)) (coe v6)) (coe v8) (coe v11))
             (coe v10)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.fn
d_fn_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_fn_1012 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_entry_1028 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6)
      (coe
         du_toK_946 (coe v3) (coe v4) (coe v5)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v6))
         (coe
            C_new_648
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v6)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.done
d_done_1020 ::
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
d_done_1020 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8
  = du_done_1020 v6 v7 v8
du_done_1020 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_done_1020 v0 v1 v2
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
                (coe d_nbs_646 (coe v4)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.entry
d_entry_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_entry_1028 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
        -> coe
             du_done_1020 (coe v6) (coe v8)
             (coe
                d_blocks_988 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe (0 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v6))
                (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.headsL
d_headsL_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [T_Loop_522] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_headsL_1034 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             C_loop_532 v6 v7
               -> coe
                    d_headsL_1034 (coe v0) (coe v1) (coe v5)
                    (coe
                       d_fn_1012 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Data.Bool.ListAction.du_any_14
                             (coe
                                (\ v8 ->
                                   coe
                                     du_pushesK_658
                                     (coe
                                        du_codeAt_534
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
                                     du_allocsK_694
                                     (coe
                                        du_codeAt_534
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
d_headsF_1050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_headsF_1050 v0 v1 v2
  = coe
      d_headsL_1034 (coe v0) (coe v1)
      (coe
         d_loopsFrom_596 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v2))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2))
         (coe
            d_reaches_468 (coe v0) (coe v1) (coe du_quietSuccs_460)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))
         (coe
            d_reaches_468 (coe v0) (coe v1) (coe du_allSuccs_464)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Data.List.Base.d_upTo_402
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))))
      (coe v2)
