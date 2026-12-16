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
d_body_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VBlock.params
d_params_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.blocks
d_blocks_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.entry
d_entry_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.frame
d_frame_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.name
d_name_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.params
d_params_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads._.VFun.retw
d_retw_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.LoopHeads.classesK
d_classesK_318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
d_classesK_318 ~v0 v1 v2 = du_classesK_318 v1 v2
du_classesK_318 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
du_classesK_318 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v2 v3
        -> let v4 = coe du_classesK_318 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_318 (coe v0) (coe v3))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_318 (coe v0) (coe v3))
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v7)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe du_classesK_318 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.callsK
d_callsK_360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
d_callsK_360 ~v0 ~v1 v2 = du_callsK_360 v2
du_callsK_360 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
du_callsK_360 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> let v3 = coe du_callsK_360 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v4 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.grow
d_grow_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer -> (Integer -> [Integer]) -> [Integer] -> [Integer]
d_grow_400 v0 v1 v2 v3 v4
  = case coe v2 of
      0 -> coe v4
      _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_growS_416 (coe v0) (coe v1) (coe v5) (coe v3) (coe v4)
                (coe
                   MAlonzo.Code.Data.List.Base.du_foldr_216
                   (coe
                      (\ v6 ->
                         coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                           (coe v3 v6)))
                   (coe v4) (coe v4)))
-- Once.LinCore.VCode.Compile.LoopHeads._.growS
d_growS_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  [Integer] ->
  Integer ->
  (Integer -> [Integer]) -> [Integer] -> [Integer] -> [Integer]
d_growS_416 v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_growS_416 v0 v1 v5 v6 v7 v8
du_growS_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) -> [Integer] -> [Integer] -> [Integer]
du_growS_416 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v5)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
      (coe v4)
      (coe d_grow_400 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
-- Once.LinCore.VCode.Compile.LoopHeads.reaches
d_reaches_430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [[Integer]]
d_reaches_430 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v3 ->
            d_grow_400
              (coe v0) (coe v1)
              (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsOf_1116
                 (coe v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_succsC_1094
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v3)))))
      (coe v2)
-- Once.LinCore.VCode.Compile.LoopHeads.nthL
d_nthL_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) -> [[Integer]] -> Integer -> [Integer]
d_nthL_436 ~v0 ~v1 v2 v3 = du_nthL_436 v2 v3
du_nthL_436 :: [[Integer]] -> Integer -> [Integer]
du_nthL_436 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nthL_436 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.loopOf
d_loopOf_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) -> [[Integer]] -> Integer -> [Integer]
d_loopOf_450 ~v0 ~v1 v2 v3 = du_loopOf_450 v2 v3
du_loopOf_450 :: [[Integer]] -> Integer -> [Integer]
du_loopOf_450 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v1
           (coe du_nthL_436 (coe v0) (coe v2)))
      (coe du_nthL_436 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.Loop
d_Loop_458 a0 a1 = ()
data T_Loop_458 = C_loop_468 [Integer] [Integer]
-- Once.LinCore.VCode.Compile.LoopHeads.Loop.body
d_body_464 :: T_Loop_458 -> [Integer]
d_body_464 v0
  = case coe v0 of
      C_loop_468 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.Loop.lists
d_lists_466 :: T_Loop_458 -> [Integer]
d_lists_466 v0
  = case coe v0 of
      C_loop_468 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.codeAt
d_codeAt_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_codeAt_470 ~v0 ~v1 v2 v3 = du_codeAt_470 v2 v3
du_codeAt_470 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_codeAt_470 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v2))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_658
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LoopHeads.mkLoop
d_mkLoop_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [Integer] -> Maybe T_Loop_458
d_mkLoop_476 ~v0 v1 v2 v3 = du_mkLoop_476 v1 v2 v3
du_mkLoop_476 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [Integer] -> Maybe T_Loop_458
du_mkLoop_476 v0 v1 v2
  = coe
      du_mk_486 (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                 (coe
                    du_classesK_318 (coe v0) (coe du_codeAt_470 (coe v1) (coe v3)))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2))
-- Once.LinCore.VCode.Compile.LoopHeads._.mk
d_mk_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [Integer] -> [Integer] -> [Integer] -> Maybe T_Loop_458
d_mk_486 ~v0 ~v1 v2 ~v3 v4 v5 = du_mk_486 v2 v4 v5
du_mk_486 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [Integer] -> [Integer] -> Maybe T_Loop_458
du_mk_486 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_any_14
                (coe
                   (\ v5 -> coe du_callsK_360 (coe du_codeAt_470 (coe v0) (coe v5))))
                (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_loop_468 (coe v1) (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.loopsFrom
d_loopsFrom_502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [[Integer]] -> [Integer] -> [Integer] -> [T_Loop_458]
d_loopsFrom_502 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v6 v4)
             (coe
                d_loopsFrom_502 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7))
             (coe
                du_here_532 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe du_loopOf_450 (coe v3) (coe v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.add
d_add_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [[Integer]] ->
  [Integer] ->
  Integer ->
  [Integer] -> [Integer] -> Maybe T_Loop_458 -> [T_Loop_458]
d_add_524 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_add_524 v0 v1 v2 v3 v4 v6 v7 v8
du_add_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [[Integer]] ->
  [Integer] ->
  [Integer] -> [Integer] -> Maybe T_Loop_458 -> [T_Loop_458]
du_add_524 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
             (coe
                d_loopsFrom_502 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6) (coe v4))
                (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_loopsFrom_502 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6) (coe v4))
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads._.here
d_here_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [[Integer]] ->
  [Integer] -> Integer -> [Integer] -> [Integer] -> [T_Loop_458]
d_here_532 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_here_532 v0 v1 v2 v3 v4 v6 v7
du_here_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [[Integer]] -> [Integer] -> [Integer] -> [Integer] -> [T_Loop_458]
du_here_532 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_add_524 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe du_mkLoop_476 (coe v1) (coe v2) (coe v6))
-- Once.LinCore.VCode.Compile.LoopHeads.New
d_New_536 a0 a1 = ()
data T_New_536
  = C_new_546 Integer
              [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
-- Once.LinCore.VCode.Compile.LoopHeads.New.nl
d_nl_542 :: T_New_536 -> Integer
d_nl_542 v0
  = case coe v0 of
      C_new_546 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.New.nbs
d_nbs_544 ::
  T_New_536 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_nbs_544 v0
  = case coe v0 of
      C_new_546 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.put
d_put_548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_put_548 ~v0 ~v1 v2 v3 = du_put_548 v2 v3
du_put_548 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_put_548 v0 v1
  = case coe v1 of
      C_new_546 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                C_new_546 (coe addInt (coe (1 :: Integer)) (coe v2))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.hd
d_hd_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
d_hd_564 ~v0 v1 v2 ~v3 ~v4 v5 = du_hd_564 v1 v2 v5
du_hd_564 :: (Integer -> Integer) -> Integer -> Integer -> Integer
du_hd_564 v0 v1 v2 = coe addInt (coe v0 v2) (coe v1)
-- Once.LinCore.VCode.Compile.LoopHeads.One.takes
d_takes_568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_takes_568 ~v0 ~v1 v2 ~v3 v4 v5 = du_takes_568 v2 v4 v5
du_takes_568 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_takes_568 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v3 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150
                 (coe addInt (coe v0) (coe v3)) (coe v3))))
      (coe v2) (coe v1)
-- Once.LinCore.VCode.Compile.LoopHeads.One.gives
d_gives_570 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_gives_570 ~v0 ~v1 v2 ~v3 v4 v5 = du_gives_570 v2 v4 v5
du_gives_570 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_gives_570 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v3 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156
                 (coe addInt (coe v0) (coe v3)) (coe v3))))
      (coe v2) (coe v1)
-- Once.LinCore.VCode.Compile.LoopHeads.One.inK
d_inK_584 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inK_584 ~v0 v1 v2 v3 v4 v5 v6 = du_inK_584 v1 v2 v3 v4 v5 v6
du_inK_584 ::
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inK_584 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v6 v7
        -> coe
             du_inI_586 (coe v0) (coe v1) (coe v6)
             (coe
                du_inK_584 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v6 v2)
                (coe v4) (coe du_gives_570 (coe v1) (coe v3) (coe v4)))
             (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v6 v7 v8 v9 v10
        -> coe
             du_outB_664 (coe v1) (coe v2) (coe v3) (coe v6)
             (coe
                du_outE_646 (coe v1) (coe v2) (coe v3) (coe v7) (coe v8) (coe v5))
             (coe v9) (coe v10)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_gives_570 (coe v1) (coe v3) (coe v4)) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.inI
d_inI_586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inI_586 ~v0 v1 v2 ~v3 ~v4 v5 v6 = du_inI_586 v1 v2 v5 v6
du_inI_586 ::
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inI_586 v0 v1 v2 v3
  = let v4
          = case coe v3 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                -> coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v2)
                        (coe v4))
                     (coe v5)
              _ -> MAlonzo.RTE.mazUnreachableError in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
           -> case coe v3 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                  -> coe
                       du_splitJ_616 (coe v0) (coe v1) (coe v5) (coe v6)
                       (coe
                          du_put_548
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v7))
                          (coe v8))
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
           -> case coe v3 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v5)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3706)
                             (coe du_hd_564 (coe v0) (coe v1) (coe v6)))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_hd_564 (coe v0) (coe v1) (coe v6)) (coe v5))
                             (coe v7)))
                       (coe v8)
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v5 v6 v7
           -> case coe v3 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v6)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3706)
                             (coe du_hd_564 (coe v0) (coe v1) (coe v7)))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                (coe du_hd_564 (coe v0) (coe v1) (coe v7)) (coe v5))
                             (coe v8)))
                       (coe v9)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitF
d_splitF_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_New_536 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitF_600 ~v0 v1 v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 v9 v10
  = du_splitF_600 v1 v2 v6 v9 v10
du_splitF_600 ::
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitF_600 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182
                (coe du_hd_564 (coe v0) (coe v1) (coe v2)) (coe v5)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitU
d_splitU_608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_New_536 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitU_608 ~v0 v1 v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9 v10
  = du_splitU_608 v1 v2 v5 v6 v9 v10
du_splitU_608 ::
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitU_608 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             du_splitF_600 (coe v0) (coe v1) (coe v3) (coe v6)
             (coe
                du_put_548
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v2)
                         (coe v3))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 (coe v4)
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.splitJ
d_splitJ_616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_New_536 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitJ_616 ~v0 v1 v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9
  = du_splitJ_616 v1 v2 v5 v6 v9
du_splitJ_616 ::
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitJ_616 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_splitU_608 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe
                du_put_548
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v2)
                         (coe du_hd_564 (coe v0) (coe v1) (coe v3)))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                            (coe du_hd_564 (coe v0) (coe v1) (coe v3)) (coe v2)
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3706))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 (coe v5)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.outE
d_outE_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_outE_646 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_outE_646 v2 v3 v4 v5 v6 v7
du_outE_646 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_outE_646 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v3 v1)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
         (coe v5))
      (coe
         du_at_658
         (coe
            du_put_548
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  du_gives_570 (coe v0) (coe v2)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 (coe v3)
                     (coe v4))))
            (coe v5)))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.at
d_at_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  T_New_536 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_658 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_at_658 v8
du_at_658 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_658 v0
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
d_outB_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_outB_664 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_outB_664 v2 v3 v4 v5 v6 v7 v8
du_outB_664 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_outB_664 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_both_682 (coe v3) (coe v9) (coe v10)
                    (coe
                       du_outE_646 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.both
d_both_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  T_New_536 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_682 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 ~v8 ~v9 ~v10 v11
  = du_both_682 v5 v6 v7 v11
du_both_682 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_682 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 (coe v0) (coe v1)
                       (coe v2) (coe v6) (coe v7))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toE
d_toE_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toE_720 ~v0 ~v1 v2 v3 v4 v5 v6 v7 = du_toE_720 v2 v3 v4 v5 v6 v7
du_toE_720 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] -> T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toE_720 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v3 v1)
      (coe
         du_at_732
         (coe
            du_put_548
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  du_takes_568 (coe v0) (coe v2)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 (coe v3)
                     (coe v4))))
            (coe v5)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
         (coe v5))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.at
d_at_732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  T_New_536 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_732 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_at_732 v8
du_at_732 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_732 v0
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
d_toB_738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toB_738 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_toB_738 v2 v3 v4 v5 v6 v7 v8
du_toB_738 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toB_738 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_both_756 (coe v3) (coe v9) (coe v10)
                    (coe
                       du_toE_720 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.both
d_both_756 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  T_New_536 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_756 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 ~v8 ~v9 ~v10 v11
  = du_both_756 v5 v6 v7 v11
du_both_756 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_756 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 (coe v0) (coe v1)
                       (coe v2) (coe v6) (coe v7))
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toI
d_toI_764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toI_764 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_toI_764 v5 v6
du_toI_764 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toI_764 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v0)
                (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.toK
d_toK_772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_toK_772 ~v0 ~v1 v2 v3 v4 v5 v6 = du_toK_772 v2 v3 v4 v5 v6
du_toK_772 ::
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_toK_772 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v5 v6
        -> coe
             du_toI_764 (coe v5)
             (coe du_toK_772 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v5 v1)
                (coe du_takes_568 (coe v0) (coe v2) (coe v3)) (coe v3))
             (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v5 v6 v7 v8 v9
        -> coe
             du_toB_738 (coe v0) (coe v1) (coe v2) (coe v5)
             (coe
                du_toE_720 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v4))
             (coe v8) (coe v9)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.consB
d_consB_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_804 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_consB_804 v5 v6 v7
du_consB_804 ::
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_804 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202 (coe v0)
                   (coe v2))
                (coe v3))
             (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.blocks
d_blocks_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  T_New_536 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blocks_814 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v7)
      (:) v8 v9
        -> coe
             du_step_832 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v8) (coe v9)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v5 v3)
                (coe
                   du_inK_584 (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v8))
                   (coe v7))
                (coe
                   du_toK_772 (coe v2) (coe v3) (coe v4)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v8))
                   (coe v7)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.step
d_step_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  T_New_536 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_832 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9
  = du_step_832 v0 v1 v2 v3 v4 v5 v6 v7 v9
du_step_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_step_832 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
        -> coe
             du_consB_804
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v6))
             (coe
                d_blocks_814 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v7) (coe v10))
             (coe v9)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One.fn
d_fn_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_fn_838 v0 v1 v2 v3 v4 v5
  = coe
      d_entry_854 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         du_toK_772 (coe v2) (coe v3) (coe v4)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v5))
         (coe
            C_new_546
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v5)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.LoopHeads.One._.done
d_done_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_done_846 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_done_846 v5 v6 v7
du_done_846 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_done_846 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0))
             (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3)
                (coe d_nbs_544 (coe v4)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.One._.entry
d_entry_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_entry_854 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> coe
             du_done_846 (coe v5) (coe v7)
             (coe
                d_blocks_814 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe (0 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v5))
                (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.headsL
d_headsL_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [T_Loop_458] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_headsL_860 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             C_loop_468 v6 v7
               -> coe
                    d_headsL_860 (coe v0) (coe v1) (coe v5)
                    (coe
                       d_fn_838 (coe v0) (coe v1)
                       (coe
                          addInt (coe (1 :: Integer))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1962
                             (coe v3)))
                       (coe v6) (coe v7) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopHeads.headsF
d_headsF_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_headsF_872 v0 v1 v2
  = coe
      d_headsL_860 (coe v0) (coe v1)
      (coe
         d_loopsFrom_502 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2))
         (coe
            d_reaches_430 (coe v0) (coe v1)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Data.List.Base.d_upTo_402
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2)))))
      (coe v2)
