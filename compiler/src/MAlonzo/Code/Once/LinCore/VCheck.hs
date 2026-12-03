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

module MAlonzo.Code.Once.LinCore.VCheck where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.VAlloc
import qualified MAlonzo.Code.Once.LinCore.VCode
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCheck._.VBlock
d_VBlock_10 a0 a1 = ()
-- Once.LinCore.VCheck._.VFun
d_VFun_14 a0 a1 = ()
-- Once.LinCore.VCheck._.VBlock.body
d_body_20 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118
d_body_20 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v0)
-- Once.LinCore.VCheck._.VBlock.params
d_params_22 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142 -> [AgdaAny]
d_params_22 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v0)
-- Once.LinCore.VCheck._.VFun.blocks
d_blocks_26 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
d_blocks_26 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)
-- Once.LinCore.VCheck._.VFun.entry
d_entry_28 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118
d_entry_28 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)
-- Once.LinCore.VCheck._.VFun.frame
d_frame_30 :: MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_frame_30 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_frame_174 (coe v0)
-- Once.LinCore.VCheck._.VFun.name
d_name_32 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_32 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v0)
-- Once.LinCore.VCheck._.VFun.params
d_params_34 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> [AgdaAny]
d_params_34 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)
-- Once.LinCore.VCheck._.Edges
d_Edges_38 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_38 = erased
-- Once.LinCore.VCheck.subN
d_subN_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_subN_70 ~v0 v1 v2 = du_subN_70 v1 v2
du_subN_70 :: [Integer] -> [Integer] -> Bool
du_subN_70 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 -> coe MAlonzo.Code.Once.LinCore.VAlloc.du_memN_258 v2 v1))
      (coe v0)
-- Once.LinCore.VCheck.fixB
d_fixB_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] -> Bool
d_fixB_78 ~v0 v1 v2 v3 v4 = du_fixB_78 v1 v2 v3 v4
du_fixB_78 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] -> Bool
du_fixB_78 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_70
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.LinCore.VAlloc.du_walk_450 (coe v0) (coe v1)
                      (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v4))))
                (coe v0 v2))
             (coe
                du_fixB_78 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCheck.apart
d_apart_96 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_apart_96 ~v0 v1 v2 = du_apart_96 v1 v2
du_apart_96 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_apart_96 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 eqInt (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2)))
                 (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))))))
      (coe v1)
-- Once.LinCore.VCheck.checkF
d_checkF_104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  (Integer -> Integer) -> Integer -> Bool
d_checkF_104 ~v0 v1 v2 v3 v4 = du_checkF_104 v1 v2 v3 v4
du_checkF_104 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  (Integer -> Integer) -> Integer -> Bool
du_checkF_104 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_fixB_78
         (coe
            MAlonzo.Code.Once.LinCore.VAlloc.du_lookupL_540
            (coe MAlonzo.Code.Once.LinCore.VAlloc.du_livesF_694 (coe v1)))
         (coe
            MAlonzo.Code.Once.LinCore.VAlloc.du_paramsOf_554
            (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v1)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_apart_96 (coe v2)
            (coe
               MAlonzo.Code.Once.LinCore.VAlloc.d_confl_664
               (coe MAlonzo.Code.Once.LinCore.VAlloc.du_graphOf_702 (coe v1))))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe
                  (\ v4 ->
                     MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe v0) (coe v2 v4)))
               (coe
                  MAlonzo.Code.Once.LinCore.VAlloc.d_cross_668
                  (coe MAlonzo.Code.Once.LinCore.VAlloc.du_graphOf_702 (coe v1))))
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe (\ v4 -> ltInt (coe v2 v4) (coe v3)))
               (coe
                  MAlonzo.Code.Once.LinCore.VAlloc.d_names_662
                  (coe MAlonzo.Code.Once.LinCore.VAlloc.du_graphOf_702 (coe v1))))))
-- Once.LinCore.VCheck.maxN
d_maxN_124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxN_124 ~v0 v1 = du_maxN_124 v1
du_maxN_124 :: [Integer] -> Integer
du_maxN_124 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe ltInt (coe v1) (coe du_maxN_124 (coe v2)))
             (coe du_maxN_124 (coe v2))
             (coe addInt (coe (1 :: Integer)) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCheck.fallback
d_fallback_132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fallback_132 ~v0 v1 v2 = du_fallback_132 v1 v2
du_fallback_132 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fallback_132 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe addInt (coe v0))
      (coe
         addInt
         (coe
            du_maxN_124
            (coe
               MAlonzo.Code.Once.LinCore.VAlloc.d_names_662
               (coe MAlonzo.Code.Once.LinCore.VAlloc.du_graphOf_702 (coe v1))))
         (coe v0))
-- Once.LinCore.VCheck.allocV
d_allocV_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocV_140 ~v0 v1 v2 = du_allocV_140 v1 v2
du_allocV_140 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocV_140 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_checkF_104 (coe v0) (coe v1)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               MAlonzo.Code.Once.LinCore.VAlloc.du_allocF_804 (coe v0) (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VAlloc.du_allocF_804 (coe v0) (coe v1))))
      (coe
         MAlonzo.Code.Once.LinCore.VAlloc.du_allocF_804 (coe v0) (coe v1))
      (coe du_fallback_132 (coe v0) (coe v1))
