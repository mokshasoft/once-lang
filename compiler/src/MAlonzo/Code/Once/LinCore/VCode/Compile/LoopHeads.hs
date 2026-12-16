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
d_body_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_body_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VBlock.params
d_params_240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 -> [AgdaAny]
d_params_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.blocks
d_blocks_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_blocks_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.entry
d_entry_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_entry_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.frame
d_frame_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_frame_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.name
d_name_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.params
d_params_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [AgdaAny]
d_params_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.retw
d_retw_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_retw_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads.classesK
d_classesK_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
d_classesK_326 ~v0 v1 v2 = du_classesK_326 v1 v2
du_classesK_326 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> [Integer]
du_classesK_326 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v2 v3
        -> let v4 = coe du_classesK_326 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_320
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_326 (coe v0) (coe v3))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_320
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_326 (coe v0) (coe v3))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_320
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v7)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_326 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.callsK
d_callsK_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
d_callsK_368 ~v0 ~v1 v2 = du_callsK_368 v2
du_callsK_368 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
du_callsK_368 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> let v3 = coe du_callsK_368 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v4 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.grow
d_grow_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) -> [Integer] -> [Integer] -> [Integer]
d_grow_408 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      0 -> coe v5
      _ -> let v6 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v4 of
                [] -> coe v5
                (:) v7 v8
                  -> coe
                       du_more_436 (coe v0) (coe v1) (coe v6) (coe v3) (coe v8) (coe v5)
                       (coe
                          MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                          (\ v9 ->
                             MAlonzo.Code.Data.Bool.Base.d_not_22
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v9 v5))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_320
                             (coe v3 v7) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.LoopHeads._.more
d_more_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> [Integer]
d_more_436 v0 v1 v2 v3 ~v4 v5 v6 v7
  = du_more_436 v0 v1 v2 v3 v5 v6 v7
du_more_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  [Integer] -> [Integer] -> [Integer] -> [Integer]
du_more_436 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_grow_408 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4) (coe v6))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v5) (coe v6))
-- Once.LinCore.VCode.Compile.LoopHeads.reaches
d_reaches_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [[Integer]]
d_reaches_442 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v3 ->
            d_from_450
              (coe v0) (coe v1) (coe v2)
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_320
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsC_1110
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v3)))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe v2)
-- Once.LinCore.VCode.Compile.LoopHeads._.from
d_from_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [Integer]
d_from_450 v0 v1 v2 v3
  = coe
      d_grow_408 (coe v0) (coe v1)
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsOf_1132
         (coe v2))
      (coe v3) (coe v3)
-- Once.LinCore.VCode.Compile.LoopHeads.nthL
d_nthL_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) -> [[Integer]] -> Integer -> [Integer]
d_nthL_456 ~v0 ~v1 v2 v3 = du_nthL_456 v2 v3
du_nthL_456 :: [[Integer]] -> Integer -> [Integer]
du_nthL_456 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nthL_456 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.loopOf
d_loopOf_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) -> [[Integer]] -> Integer -> [Integer]
d_loopOf_470 ~v0 ~v1 v2 v3 = du_loopOf_470 v2 v3
du_loopOf_470 :: [[Integer]] -> Integer -> [Integer]
du_loopOf_470 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v1
           (coe du_nthL_456 (coe v0) (coe v2)))
      (coe du_nthL_456 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.Loop
d_Loop_478 a0 a1 = ()
data T_Loop_478 = C_loop_488 [Integer] [Integer]
-- Once.LinCore.VCode.Compile.LoopHeads.Loop.body
d_body_484 :: T_Loop_478 -> [Integer]
d_body_484 v0
  = case coe v0 of
      C_loop_488 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.Loop.lists
d_lists_486 :: T_Loop_478 -> [Integer]
d_lists_486 v0
  = case coe v0 of
      C_loop_488 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.codeAt
d_codeAt_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_codeAt_490 ~v0 ~v1 v2 v3 = du_codeAt_490 v2 v3
du_codeAt_490 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_codeAt_490 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v2))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_674
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.mkLoop
d_mkLoop_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> Maybe T_Loop_478
d_mkLoop_496 ~v0 v1 v2 v3 = du_mkLoop_496 v1 v2 v3
du_mkLoop_496 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> Maybe T_Loop_478
du_mkLoop_496 v0 v1 v2
  = coe
      du_mk_506 (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_320
                 (coe
                    du_classesK_326 (coe v0) (coe du_codeAt_490 (coe v1) (coe v3)))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2))
-- Once.LinCore.VCode.Compile.LoopHeads._.mk
d_mk_506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [Integer] -> [Integer] -> Maybe T_Loop_478
d_mk_506 ~v0 ~v1 v2 ~v3 v4 v5 = du_mk_506 v2 v4 v5
du_mk_506 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [Integer] -> [Integer] -> Maybe T_Loop_478
du_mk_506 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_any_14
                (coe
                   (\ v5 -> coe du_callsK_368 (coe du_codeAt_490 (coe v0) (coe v5))))
                (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_loop_488 (coe v1) (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.loopsFrom
d_loopsFrom_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [[Integer]] -> [Integer] -> [Integer] -> [T_Loop_478]
d_loopsFrom_522 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v6 v4)
             (coe
                d_loopsFrom_522 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7))
             (coe
                du_here_552 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe du_loopOf_470 (coe v3) (coe v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.add
d_add_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [[Integer]] ->
  [Integer] ->
  Integer ->
  [Integer] -> [Integer] -> Maybe T_Loop_478 -> [T_Loop_478]
d_add_544 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_add_544 v0 v1 v2 v3 v4 v6 v7 v8
du_add_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [[Integer]] ->
  [Integer] ->
  [Integer] -> [Integer] -> Maybe T_Loop_478 -> [T_Loop_478]
du_add_544 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
             (coe
                d_loopsFrom_522 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6) (coe v4))
                (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_loopsFrom_522 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6) (coe v4))
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.here
d_here_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [[Integer]] ->
  [Integer] -> Integer -> [Integer] -> [Integer] -> [T_Loop_478]
d_here_552 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_here_552 v0 v1 v2 v3 v4 v6 v7
du_here_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  [[Integer]] -> [Integer] -> [Integer] -> [Integer] -> [T_Loop_478]
du_here_552 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_add_544 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe du_mkLoop_496 (coe v1) (coe v2) (coe v6))
-- Once.LinCore.VCode.Compile.LoopHeads.New
d_New_556 a0 a1 = ()
data T_New_556
  = C_new_566 Integer
              [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
-- Once.LinCore.VCode.Compile.LoopHeads.New.nl
d_nl_562 :: T_New_556 -> Integer
d_nl_562 v0
  = case coe v0 of
      C_new_566 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.New.nbs
d_nbs_564 ::
  T_New_556 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_nbs_564 v0
  = case coe v0 of
      C_new_566 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.put
d_put_568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_put_568 ~v0 ~v1 v2 v3 = du_put_568 v2 v3
du_put_568 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_put_568 v0 v1
  = case coe v1 of
      C_new_566 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                C_new_566 (coe addInt (coe (1 :: Integer)) (coe v2))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.pushesK
d_pushesK_576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
d_pushesK_576 ~v0 ~v1 v2 = du_pushesK_576 v2
du_pushesK_576 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
du_pushesK_576 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> let v3 = coe du_pushesK_576 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.allocsK
d_allocsK_608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
d_allocsK_608 ~v0 ~v1 v2 = du_allocsK_608 v2
du_allocsK_608 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Bool
du_allocsK_608 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> let v3 = coe du_allocsK_608 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.hd
d_hd_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool -> Integer -> [Integer] -> [Integer] -> Integer -> Integer
d_hd_646 ~v0 v1 ~v2 v3 ~v4 ~v5 v6 = du_hd_646 v1 v3 v6
du_hd_646 :: (Integer -> Integer) -> Integer -> Integer -> Integer
du_hd_646 v0 v1 v2 = coe addInt (coe v0 v2) (coe v1)
-- Once.LinCore.VCode.Compile.LoopHeads.One.takes
d_takes_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_takes_650 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_takes_650 v3 v5 v6
du_takes_650 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_takes_650 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v3 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150
                 (coe addInt (coe v0) (coe v3)) (coe v3))))
      (coe v2) (coe v1)
-- Once.LinCore.VCode.Compile.LoopHeads.One.gives
d_gives_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_gives_652 ~v0 ~v1 v2 v3 ~v4 v5 v6 = du_gives_652 v2 v3 v5 v6
du_gives_652 ::
  Bool ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_gives_652 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156
                 (coe addInt (coe v1) (coe v4)) (coe v4))))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170) (coe v3))
         (coe v3))
      (coe v2)
-- Once.LinCore.VCode.Compile.LoopHeads.One.fresh
d_fresh_666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_fresh_666 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 v7 = du_fresh_666 v2 v6 v7
du_fresh_666 ::
  Bool ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_fresh_666 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 (coe v1)
         (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v1)
         (coe v2))
-- Once.LinCore.VCode.Compile.LoopHeads.One.inK
d_inK_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inK_672 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_inK_672 v1 v2 v3 v4 v5 v6 v7
du_inK_672 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inK_672 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v7 v8
        -> coe
             du_inI_674 (coe v0) (coe v1) (coe v2) (coe v7)
             (coe
                du_inK_672 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v7 v3)
                (coe v5) (coe du_gives_652 (coe v1) (coe v2) (coe v4) (coe v5)))
             (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v7 v8 v9 v10 v11
        -> coe
             du_outB_752 (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
             (coe
                du_outE_734 (coe v1) (coe v2) (coe v3) (coe v4) (coe v8) (coe v9)
                (coe v6))
             (coe v10) (coe v11)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_gives_652 (coe v1) (coe v2) (coe v4) (coe v5)) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.inI
d_inI_674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inI_674 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 = du_inI_674 v1 v2 v3 v6 v7
du_inI_674 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inI_674 v0 v1 v2 v3 v4
  = let v5
          = case coe v4 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                -> coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v3)
                        (coe v5))
                     (coe v6)
              _ -> MAlonzo.RTE.mazUnreachableError in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v6 v7
           -> case coe v4 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                  -> coe
                       du_splitJ_704 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
                       (coe
                          du_put_568
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v8))
                          (coe v9))
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v6 v7
           -> case coe v4 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v6)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3710)
                             (coe du_hd_646 (coe v0) (coe v2) (coe v7)))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_hd_646 (coe v0) (coe v2) (coe v7)) (coe v6))
                             (coe v8)))
                       (coe v9)
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v6 v7 v8
           -> case coe v4 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v7)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3710)
                             (coe du_hd_646 (coe v0) (coe v2) (coe v8)))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_hd_646 (coe v0) (coe v2) (coe v8)) (coe v6))
                             (coe v9)))
                       (coe v10)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitF
d_splitF_688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_New_556 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitF_688 ~v0 v1 ~v2 v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 v10 v11
  = du_splitF_688 v1 v3 v7 v10 v11
du_splitF_688 ::
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitF_688 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190
                (coe du_hd_646 (coe v0) (coe v1) (coe v2)) (coe v5)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitU
d_splitU_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_New_556 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitU_696 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 ~v8 ~v9 v10 v11
  = du_splitU_696 v1 v2 v3 v6 v7 v10 v11
du_splitU_696 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitU_696 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> coe
             du_splitF_688 (coe v0) (coe v2) (coe v4) (coe v7)
             (coe
                du_put_568
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                      (coe du_fresh_666 (coe v1) (coe v3) (coe v4))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 (coe v5)
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitJ
d_splitJ_704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_New_556 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitJ_704 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 ~v8 ~v9 v10
  = du_splitJ_704 v1 v2 v3 v6 v7 v10
du_splitJ_704 ::
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitJ_704 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             du_splitU_696 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe
                du_put_568
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v3)
                         (coe du_hd_646 (coe v0) (coe v2) (coe v4)))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                            (coe du_hd_646 (coe v0) (coe v2) (coe v4)) (coe v3)
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3710))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 (coe v6)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.outE
d_outE_734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_outE_734 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_outE_734 v2 v3 v4 v5 v6 v7 v8
du_outE_734 ::
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_outE_734 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v4 v2)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
         (coe v6))
      (coe
         du_at_746
         (coe
            du_put_568
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  du_gives_652 (coe v0) (coe v1) (coe v3)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 (coe v4)
                     (coe v5))))
            (coe v6)))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.at
d_at_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  T_New_556 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_746 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_at_746 v9
du_at_746 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_746 v0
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
d_outB_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_outB_752 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9
  = du_outB_752 v2 v3 v4 v5 v6 v7 v8 v9
du_outB_752 ::
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_outB_752 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_both_770 (coe v4) (coe v10) (coe v11)
                    (coe
                       du_outE_734 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6) (coe v7)
                       (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.both
d_both_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  T_New_556 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_770 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_both_770 v6 v7 v8 v12
du_both_770 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_770 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 (coe v0) (coe v1)
                       (coe v2) (coe v6) (coe v7))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toE
d_toE_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toE_808 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_toE_808 v3 v4 v5 v6 v7 v8
du_toE_808 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toE_808 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v3 v1)
      (coe
         du_at_820
         (coe
            du_put_568
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  du_takes_650 (coe v0) (coe v2)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 (coe v3)
                     (coe v4))))
            (coe v5)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
         (coe v5))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.at
d_at_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  T_New_556 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_820 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_at_820 v9
du_at_820 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_820 v0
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
d_toB_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toB_826 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_toB_826 v3 v4 v5 v6 v7 v8 v9
du_toB_826 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toB_826 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_both_844 (coe v3) (coe v9) (coe v10)
                    (coe
                       du_toE_808 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.both
d_both_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  T_New_556 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_844 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_both_844 v6 v7 v8 v12
du_both_844 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_844 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 (coe v0) (coe v1)
                       (coe v2) (coe v6) (coe v7))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toI
d_toI_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toI_852 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_toI_852 v6 v7
du_toI_852 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toI_852 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v0)
                (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toK
d_toK_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toK_860 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 = du_toK_860 v3 v4 v5 v6 v7
du_toK_860 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toK_860 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v5 v6
        -> coe
             du_toI_852 (coe v5)
             (coe du_toK_860 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v5 v1)
                (coe du_takes_650 (coe v0) (coe v2) (coe v3)) (coe v3))
             (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v5 v6 v7 v8 v9
        -> coe
             du_toB_826 (coe v0) (coe v1) (coe v2) (coe v5)
             (coe
                du_toE_808 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v4))
             (coe v8) (coe v9)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.consB
d_consB_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_892 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8
  = du_consB_892 v6 v7 v8
du_consB_892 ::
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_892 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210 (coe v0)
                   (coe v2))
                (coe v3))
             (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.blocks
d_blocks_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  T_New_556 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blocks_902 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v7 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7) (coe v8)
      (:) v9 v10
        -> coe
             du_step_920 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v9) (coe v10)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_314 v6 v4)
                (coe
                   du_inK_672 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v9))
                   (coe v8))
                (coe
                   du_toK_860 (coe v3) (coe v4) (coe v5)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v9))
                   (coe v8)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.step
d_step_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  T_New_556 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_920 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10
  = du_step_920 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10
du_step_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_step_920 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
        -> coe
             du_consB_892
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v7))
             (coe
                d_blocks_902 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe addInt (coe (1 :: Integer)) (coe v6)) (coe v8) (coe v11))
             (coe v10)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.fn
d_fn_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_fn_926 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_entry_942 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6)
      (coe
         du_toK_860 (coe v3) (coe v4) (coe v5)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v6))
         (coe
            C_new_566
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v6)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.done
d_done_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_done_934 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 = du_done_934 v6 v7 v8
du_done_934 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_done_934 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_242
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0))
             (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                (coe d_nbs_564 (coe v4)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.entry
d_entry_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_entry_942 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
        -> coe
             du_done_934 (coe v6) (coe v8)
             (coe
                d_blocks_902 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe (0 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v6))
                (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.headsL
d_headsL_948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [T_Loop_478] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_headsL_948 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             C_loop_488 v6 v7
               -> coe
                    d_headsL_948 (coe v0) (coe v1) (coe v5)
                    (coe
                       d_fn_926 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Data.Bool.ListAction.du_any_14
                             (coe
                                (\ v8 ->
                                   coe
                                     du_pushesK_576
                                     (coe
                                        du_codeAt_490
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238
                                           (coe v3))
                                        (coe v8))))
                             (coe v6))
                          (coe
                             MAlonzo.Code.Data.Bool.ListAction.du_any_14
                             (coe
                                (\ v8 ->
                                   coe
                                     du_allocsK_608
                                     (coe
                                        du_codeAt_490
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238
                                           (coe v3))
                                        (coe v8))))
                             (coe v6)))
                       (coe
                          addInt (coe (1 :: Integer))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1978
                             (coe v3)))
                       (coe v6) (coe v7) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.headsF
d_headsF_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_headsF_964 v0 v1 v2
  = coe
      d_headsL_948 (coe v0) (coe v1)
      (coe
         d_loopsFrom_522 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2))
         (coe
            d_reaches_442 (coe v0) (coe v1)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Data.List.Base.d_upTo_402
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2)))))
      (coe v2)
