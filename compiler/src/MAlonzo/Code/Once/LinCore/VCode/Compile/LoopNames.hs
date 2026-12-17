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

module MAlonzo.Code.Once.LinCore.VCode.Compile.LoopNames where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.LoopNames._.VBlock
d_VBlock_18 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.LoopNames._.VCode
d_VCode_22 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.LoopNames._.VFun
d_VFun_24 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.LoopNames._.VIns
d_VIns_28 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.LoopNames._.VBlock.body
d_body_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.VBlock.params
d_params_246 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_246 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.VFun.blocks
d_blocks_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.VFun.entry
d_entry_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.VFun.frame
d_frame_266 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_266 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.VFun.name
d_name_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.VFun.params
d_params_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.VFun.retw
d_retw_272 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_272 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.Writes
d_Writes_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> ()
d_Writes_330 = erased
-- Once.LinCore.VCode.Compile.LoopNames._.New
d_New_376 a0 a1 = ()
-- Once.LinCore.VCode.Compile.LoopNames._.New.nbs
d_nbs_396 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_nbs_396 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.d_nbs_646
      (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.New.nl
d_nl_398 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  Integer
d_nl_398 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.d_nl_644 (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames.quietLoops
d_quietLoops_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] -> [Integer] -> [Integer] -> [[Integer]]
d_quietLoops_400 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6 v4)
             (coe
                d_quietLoops_400 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7))
             (coe
                du_here_422 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.du_loopOf_514
                   (coe v3) (coe v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames._.here
d_here_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] ->
  [Integer] -> Integer -> [Integer] -> [Integer] -> [[Integer]]
d_here_422 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_here_422 v0 v1 v2 v3 v4 v6 v7
du_here_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]] -> [Integer] -> [Integer] -> [Integer] -> [[Integer]]
du_here_422 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      []
        -> coe
             d_quietLoops_400 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5)
      (:) v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_any_14
                (coe
                   (\ v9 ->
                      coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.du_callsK_378
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.du_codeAt_534
                           (coe v2) (coe v9))))
                (coe v6))
             (coe
                d_quietLoops_400 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                   (coe
                      MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v8) (coe v4)))
                (coe v5))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                (coe
                   d_quietLoops_400 (coe v0) (coe v1) (coe v2) (coe v3)
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v8) (coe v4)))
                   (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.calls
d_calls_430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_calls_430 ~v0 ~v1 ~v2 v3 = du_calls_430 v3
du_calls_430 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_calls_430 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v4 v5 v6
                  -> coe (1 :: Integer)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v4 v5 v6 v7
                  -> coe (1 :: Integer)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v4 v5 v6
                  -> coe (1 :: Integer)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.LoopNames.crossF
d_crossF_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_crossF_460 ~v0 ~v1 v2 v3 = du_crossF_460 v2 v3
du_crossF_460 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_crossF_460 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe (\ v2 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2)))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_both_940
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_cross_700
                    (\ v3 v4 -> coe du_calls_430 v4) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_732
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_cross_700
            (\ v2 v3 -> coe du_calls_430 v3) (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_732
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
-- Once.LinCore.VCode.Compile.LoopNames.One.σ
d_σ_484 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
d_σ_484 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 v7 v8 = du_σ_484 v5 v7 v8
du_σ_484 :: [Integer] -> Integer -> Integer -> Integer
du_σ_484 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v2 v0)
      (coe addInt (coe v1) (coe v2)) (coe v2)
-- Once.LinCore.VCode.Compile.LoopNames.One.liveAt
d_liveAt_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] -> Integer -> [Integer] -> Integer -> [Integer]
d_liveAt_488 ~v0 ~v1 v2 v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_liveAt_488 v2 v3 v8 v9
du_liveAt_488 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer]
du_liveAt_488 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v4 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v4 v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_342
         (coe v0 v3) (coe v1 v3))
-- Once.LinCore.VCode.Compile.LoopNames.One.entering
d_entering_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entering_496 ~v0 ~v1 v2 v3 v4 v5 ~v6 v7 v8 v9
  = du_entering_496 v2 v3 v4 v5 v7 v8 v9
du_entering_496 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_entering_496 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v5 v2)
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                    (coe du_σ_484 (coe v3) (coe v4) (coe v7)) (coe v7))))
         (coe v6) (coe du_liveAt_488 (coe v0) (coe v1) (coe v3) (coe v5)))
      (coe v6)
-- Once.LinCore.VCode.Compile.LoopNames.One.leaving
d_leaving_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_leaving_498 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9
  = du_leaving_498 v2 v3 v4 v5 v6 v7 v8 v9
du_leaving_498 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_leaving_498 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6 v2)
      (coe v7)
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v8 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v8)
                    (coe du_σ_484 (coe v3) (coe v5) (coe v8)))))
         (coe v7) (coe du_liveAt_488 (coe v0) (coe v1) (coe v4) (coe v6)))
-- Once.LinCore.VCode.Compile.LoopNames.One.isJmp
d_isJmp_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_isJmp_516 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_isJmp_516 v8
du_isJmp_516 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_isJmp_516 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.LoopNames.One.side
d_side_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_side_524 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
  = du_side_524 v8 v9 v10 v11
du_side_524 ::
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_side_524 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_isJmp_516
         (coe
            v0 v1
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v1)
               (coe v2))))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
         (coe v3))
      (coe
         du_at_538
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.du_put_650
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  v0 v1
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v1)
                     (coe v2))))
            (coe v3)))
-- Once.LinCore.VCode.Compile.LoopNames.One._.at
d_at_538 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_538 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
  = du_at_538 v12
du_at_538 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_538 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.One.edges
d_edges_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_edges_544 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10
  = du_edges_544 v8 v9 v10
du_edges_544 ::
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_edges_544 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             du_on_558 (coe v3) (coe du_edges_544 (coe v0) (coe v4) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0 v3 v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe
             du_first_602 (coe v0) (coe v3) (coe v6) (coe v7)
             (coe du_side_524 (coe v0) (coe v4) (coe v5) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.One._.on
d_on_558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_on_558 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 v12
  = du_on_558 v9 v12
du_on_558 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_on_558 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.One._.second
d_second_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_second_590 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
             ~v13 ~v14 v15 v16 v17
  = du_second_590 v9 v15 v16 v17
du_second_590 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_second_590 v0 v1 v2 v3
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
-- Once.LinCore.VCode.Compile.LoopNames.One._.first
d_first_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_first_602 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 ~v10 ~v11 v12 v13
            ~v14 v15
  = du_first_602 v8 v9 v12 v13 v15
du_first_602 ::
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_first_602 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    du_second_590 (coe v1) (coe v7) (coe v8)
                    (coe du_side_524 (coe v0) (coe v2) (coe v3) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.One.consB
d_consB_620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_620 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10
  = du_consB_620 v8 v9 v10
du_consB_620 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_620 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v0)
                   (coe v1))
                (coe v3))
             (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.One.blocks
d_blocks_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blocks_630 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v10)
      (:) v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v8 v4)
             (coe
                du_step_648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v12)
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22
                   (coe du_σ_484 (coe v5) (coe v7))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v11)))
                (coe
                   du_edges_544
                   (coe
                      du_leaving_498 (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                      (coe v7))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renK_546
                      (coe du_σ_484 (coe v5) (coe v7))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v11)))
                   (coe v10)))
             (coe
                du_step_648 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v12)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v11))
                (coe
                   du_edges_544
                   (coe du_entering_496 (coe v2) (coe v3) (coe v4) (coe v5) (coe v7))
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v11))
                   (coe v10)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.One._.step
d_step_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.T_New_638 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_648 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 ~v11 v12 v13
  = du_step_648 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v12 v13
du_step_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_step_648 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
        -> coe
             du_consB_620 (coe v10) (coe v12)
             (coe
                d_blocks_630 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe addInt (coe (1 :: Integer)) (coe v8))
                (coe v9) (coe v13))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.One.fn
d_fn_656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_fn_656 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      d_start_672 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8)
      (coe
         du_edges_544
         (coe du_entering_496 (coe v2) (coe v3) (coe v4) (coe v5) (coe v7))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v8))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.C_new_648
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v8)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.LoopNames.One._.done
d_done_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_done_664 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10
  = du_done_664 v8 v9 v10
du_done_664 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_done_664 v0 v1 v2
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
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.d_nbs_646
                   (coe v4)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.One._.start
d_start_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_start_672 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
        -> coe
             du_done_664 (coe v8) (coe v10)
             (coe
                d_blocks_630 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe (0 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v8))
                (coe v11))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames.namesB
d_namesB_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) -> Integer -> [Integer]
d_namesB_678 ~v0 ~v1 v2 v3 v4 = du_namesB_678 v2 v3 v4
du_namesB_678 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) -> Integer -> [Integer]
du_namesB_678 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
      (coe v1 v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_namesC_850
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.du_codeAt_534
            (coe v0) (coe v2)))
-- Once.LinCore.VCode.Compile.LoopNames.defsB
d_defsB_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) -> Integer -> [Integer]
d_defsB_680 ~v0 ~v1 v2 v3 v4 = du_defsB_680 v2 v3 v4
du_defsB_680 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  (Integer -> [Integer]) -> Integer -> [Integer]
du_defsB_680 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
      (coe v1 v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_defsK_840
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.du_codeAt_534
            (coe v0) (coe v2)))
-- Once.LinCore.VCode.Compile.LoopNames.splitL
d_splitL_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [[Integer]] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_splitL_694 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             d_splitL_694 (coe v0) (coe v1) (coe v5)
             (coe
                du_at_740 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_718
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_932 (coe v0)
                      (coe v3)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_732
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LoopNames._.inR
d_inR_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [[Integer]] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) -> [Integer]
d_inR_708 ~v0 ~v1 v2 ~v3 ~v4 v5 = du_inR_708 v2 v5
du_inR_708 :: [Integer] -> (Integer -> [Integer]) -> [Integer]
du_inR_708 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
              (coe v1 v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v0)
-- Once.LinCore.VCode.Compile.LoopNames._.want
d_want_716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [[Integer]] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer]
d_want_716 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_want_716 v5 v6 v7 v8
du_want_716 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer]
du_want_716 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v4 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v4 v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_332
         (coe v1 v3) (coe v0 v3))
-- Once.LinCore.VCode.Compile.LoopNames._.go
d_go_728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [[Integer]] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_go_728 v0 v1 v2 ~v3 v4 v5 v6 v7 = du_go_728 v0 v1 v2 v4 v5 v6 v7
du_go_728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_go_728 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe MAlonzo.Code.Data.List.Base.du_null_262 (coe v6)))
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18
            (coe
               (\ v7 ->
                  MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                    (coe
                       MAlonzo.Code.Data.List.Base.du_length_268
                       (coe
                          du_want_716 (coe v4) (coe v5)
                          (coe
                             du_inR_708 (coe v2)
                             (coe
                                du_namesB_678
                                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v3))
                                (coe v5)))
                          (coe v7)))
                    (coe v1)))
            (coe v2)))
      (coe
         d_fn_656 (coe v0) (coe v1) (coe v4) (coe v5) (coe v2) (coe v6)
         (coe
            MAlonzo.Code.Data.List.Base.du_filter'7495'_674
            (\ v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v7
                 (coe
                    du_inR_708 (coe v2)
                    (coe
                       du_defsB_680
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v3))
                       (coe v5))))
            v6)
         (coe
            addInt (coe (1 :: Integer))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_2096
               (coe v3)))
         (coe v3))
      (coe v3)
-- Once.LinCore.VCode.Compile.LoopNames._.at
d_at_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [[Integer]] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_at_740 v0 v1 v2 ~v3 v4 v5 v6 = du_at_740 v0 v1 v2 v4 v5 v6
du_at_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_at_740 v0 v1 v2 v3 v4 v5
  = coe
      du_go_728 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_326 v6
              (coe du_crossF_460 (coe v4) (coe v3)))
         (coe
            du_inR_708 (coe v2)
            (coe
               du_namesB_678
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v3))
               (coe v5))))
-- Once.LinCore.VCode.Compile.LoopNames.namesF
d_namesF_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_namesF_748 v0 v1 v2
  = coe
      d_splitL_694 (coe v0) (coe v1)
      (coe
         d_quietLoops_400 (coe v0) (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.d_reaches_468
            (coe v0) (coe (\ v3 -> v3))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.LoopHeads.du_allSuccs_464)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Data.List.Base.d_upTo_402
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v2)))))
      (coe v2)
