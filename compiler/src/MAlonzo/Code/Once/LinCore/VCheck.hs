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
d_VBlock_12 a0 a1 = ()
-- Once.LinCore.VCheck._.VCode
d_VCode_16 a0 a1 = ()
-- Once.LinCore.VCheck._.VFun
d_VFun_18 a0 a1 = ()
-- Once.LinCore.VCheck._.VBlock.body
d_body_32 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118
d_body_32 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v0)
-- Once.LinCore.VCheck._.VBlock.params
d_params_34 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142 -> [AgdaAny]
d_params_34 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v0)
-- Once.LinCore.VCheck._.VFun.blocks
d_blocks_50 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142]
d_blocks_50 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)
-- Once.LinCore.VCheck._.VFun.entry
d_entry_52 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VCode_118
d_entry_52 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)
-- Once.LinCore.VCheck._.VFun.frame
d_frame_54 :: MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Integer
d_frame_54 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_frame_174 (coe v0)
-- Once.LinCore.VCheck._.VFun.name
d_name_56 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_56 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_name_172 (coe v0)
-- Once.LinCore.VCheck._.VFun.params
d_params_58 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> [AgdaAny]
d_params_58 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0)
-- Once.LinCore.VCheck._.Edges
d_Edges_62 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_62 = erased
-- Once.LinCore.VCheck.subN
d_subN_102 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_subN_102 ~v0 v1 v2 = du_subN_102 v1 v2
du_subN_102 :: [Integer] -> [Integer] -> Bool
du_subN_102 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 -> coe MAlonzo.Code.Once.LinCore.VAlloc.du_memN_258 v2 v1))
      (coe v0)
-- Once.LinCore.VCheck.fixB
d_fixB_110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] -> Bool
d_fixB_110 ~v0 v1 v2 v3 v4 = du_fixB_110 v1 v2 v3 v4
du_fixB_110 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] -> Bool
du_fixB_110 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_102
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.LinCore.VAlloc.du_walk_450 (coe v0) (coe v1)
                      (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v4))))
                (coe v0 v2))
             (coe
                du_fixB_110 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCheck.apart
d_apart_128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_apart_128 ~v0 v1 v2 = du_apart_128 v1 v2
du_apart_128 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_apart_128 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 eqInt (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2)))
                 (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))))))
      (coe v1)
-- Once.LinCore.VCheck.Defd.jumpD
d_jumpD_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
d_jumpD_142 ~v0 v1 v2 v3 v4 v5 = du_jumpD_142 v1 v2 v3 v4 v5
du_jumpD_142 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
du_jumpD_142 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_subN_102 (coe v4) (coe v2))
      (coe
         du_subN_102
         (coe
            MAlonzo.Code.Once.LinCore.VAlloc.du_minusN_274 (coe v0 v3)
            (coe v1 v3))
         (coe v2))
-- Once.LinCore.VCheck.Defd.codeD
d_codeD_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 -> Bool
d_codeD_150 ~v0 v1 v2 v3 v4 = du_codeD_150 v1 v2 v3 v4
du_codeD_150 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.T_VCode_118 -> Bool
du_codeD_150 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.C__'10814'__122 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_102
                (coe MAlonzo.Code.Once.LinCore.VAlloc.du_useI_282 (coe v4))
                (coe v2))
             (coe
                du_codeD_150 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VAlloc.du_unionN_264
                   (coe MAlonzo.Code.Once.LinCore.VAlloc.du_defI_284 (coe v4))
                   (coe v2))
                (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.C_jmp_126 v4 v5
        -> coe du_jumpD_142 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.C_brt_134 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe MAlonzo.Code.Once.LinCore.VAlloc.du_memN_258 v4 v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_jumpD_142 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
                (coe du_jumpD_142 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)))
      MAlonzo.Code.Once.LinCore.VCode.C_ret_136 v4
        -> coe du_subN_102 (coe v4) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.C_leave_138
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCheck.Defd.blocksD
d_blocksD_182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] -> Bool
d_blocksD_182 ~v0 v1 v2 v3 v4 = du_blocksD_182 v1 v2 v3 v4
du_blocksD_182 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.T_VBlock_142] -> Bool
du_blocksD_182 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_codeD_150 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VAlloc.du_unionN_264
                   (coe MAlonzo.Code.Once.LinCore.VCode.d_params_150 (coe v4))
                   (coe v0 v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.d_body_152 (coe v4)))
             (coe
                du_blocksD_182 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCheck.definedF
d_definedF_192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Bool
d_definedF_192 ~v0 v1 = du_definedF_192 v1
du_definedF_192 ::
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 -> Bool
du_definedF_192 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_codeD_150
         (coe
            MAlonzo.Code.Once.LinCore.VAlloc.du_lookupL_540
            (coe MAlonzo.Code.Once.LinCore.VAlloc.du_livesF_694 (coe v0)))
         (coe
            MAlonzo.Code.Once.LinCore.VAlloc.du_paramsOf_554
            (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
         (coe MAlonzo.Code.Once.LinCore.VCode.d_params_176 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.d_entry_178 (coe v0)))
      (coe
         du_blocksD_182
         (coe
            MAlonzo.Code.Once.LinCore.VAlloc.du_lookupL_540
            (coe MAlonzo.Code.Once.LinCore.VAlloc.du_livesF_694 (coe v0)))
         (coe
            MAlonzo.Code.Once.LinCore.VAlloc.du_paramsOf_554
            (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.d_blocks_180 (coe v0)))
-- Once.LinCore.VCheck.checkF
d_checkF_202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  (Integer -> Integer) -> Integer -> Bool
d_checkF_202 ~v0 v1 v2 v3 v4 = du_checkF_202 v1 v2 v3 v4
du_checkF_202 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  (Integer -> Integer) -> Integer -> Bool
du_checkF_202 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_fixB_110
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
            du_apart_128 (coe v2)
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
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  MAlonzo.Code.Data.Bool.ListAction.du_all_18
                  (coe (\ v4 -> ltInt (coe v2 v4) (coe v3)))
                  (coe
                     MAlonzo.Code.Once.LinCore.VAlloc.d_names_662
                     (coe MAlonzo.Code.Once.LinCore.VAlloc.du_graphOf_702 (coe v1))))
               (coe du_definedF_192 (coe v1)))))
-- Once.LinCore.VCheck.maxN
d_maxN_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxN_222 ~v0 v1 = du_maxN_222 v1
du_maxN_222 :: [Integer] -> Integer
du_maxN_222 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe ltInt (coe v1) (coe du_maxN_222 (coe v2)))
             (coe du_maxN_222 (coe v2))
             (coe addInt (coe (1 :: Integer)) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCheck.fallback
d_fallback_230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fallback_230 ~v0 v1 v2 = du_fallback_230 v1 v2
du_fallback_230 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fallback_230 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe addInt (coe v0))
      (coe
         addInt
         (coe
            du_maxN_222
            (coe
               MAlonzo.Code.Once.LinCore.VAlloc.d_names_662
               (coe MAlonzo.Code.Once.LinCore.VAlloc.du_graphOf_702 (coe v1))))
         (coe v0))
-- Once.LinCore.VCheck.allocV
d_allocV_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocV_238 ~v0 v1 v2 = du_allocV_238 v1 v2
du_allocV_238 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.T_VFun_158 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocV_238 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_checkF_202 (coe v0) (coe v1)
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
      (coe du_fallback_230 (coe v0) (coe v1))
