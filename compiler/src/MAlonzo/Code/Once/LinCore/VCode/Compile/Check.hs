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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Check where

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
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Check._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Check._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Check._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Check._.VBlock.body
d_body_36 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_36 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VBlock.params
d_params_38 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_38 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.blocks
d_blocks_54 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_54 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.entry
d_entry_56 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_56 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.frame
d_frame_58 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_58 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.name
d_name_60 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_60 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.params
d_params_62 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_62 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.retw
d_retw_64 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_64 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Edges
d_Edges_68 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_68 = erased
-- Once.LinCore.VCode.Compile.Check._.Graph
d_Graph_70 a0 = ()
-- Once.LinCore.VCode.Compile.Check._.Quiet
d_Quiet_74 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Quiet_74 = erased
-- Once.LinCore.VCode.Compile.Check._.Graph.confl
d_confl_100 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_844 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_100 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_858 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.cross
d_cross_102 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_844 ->
  [Integer]
d_cross_102 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_862 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.moves
d_moves_104 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_844 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_104 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_moves_860 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.names
d_names_106 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_844 ->
  [Integer]
d_names_106 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_856 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.xcross
d_xcross_108 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_844 ->
  [Integer]
d_xcross_108 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_xcross_864 (coe v0)
-- Once.LinCore.VCode.Compile.Check.subN
d_subN_130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_subN_130 ~v0 v1 v2 = du_subN_130 v1 v2
du_subN_130 :: [Integer] -> [Integer] -> Bool
du_subN_130 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v2 v1))
      (coe v0)
-- Once.LinCore.VCode.Compile.Check.fixB
d_fixB_138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] -> Bool
d_fixB_138 ~v0 v1 v2 v3 v4 = du_fixB_138 v1 v2 v3 v4
du_fixB_138 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] -> Bool
du_fixB_138 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_130
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walk_654
                      (\ v6 v7 ->
                         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_loud_548)
                      (coe v0) (coe v1)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v4))))
                (coe v0 v2))
             (coe
                du_fixB_138 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.apart
d_apart_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_apart_156 ~v0 v1 v2 = du_apart_156 v1 v2
du_apart_156 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_apart_156 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 eqInt (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2)))
                 (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))))))
      (coe v1)
-- Once.LinCore.VCode.Compile.Check.Defd.jumpD
d_jumpD_170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
d_jumpD_170 ~v0 v1 v2 v3 v4 v5 = du_jumpD_170 v1 v2 v3 v4 v5
du_jumpD_170 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
du_jumpD_170 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_subN_130 (coe v4) (coe v2))
      (coe
         du_subN_130
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_322
            (coe v0 v3) (coe v1 v3))
         (coe v2))
-- Once.LinCore.VCode.Compile.Check.Defd.codeD
d_codeD_178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
d_codeD_178 ~v0 v1 v2 v3 v4 = du_codeD_178 v1 v2 v3 v4
du_codeD_178 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
du_codeD_178 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_130
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330 (coe v4))
                (coe v2))
             (coe
                du_codeD_178 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332 (coe v4))
                   (coe v2))
                (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v4 v5
        -> coe du_jumpD_170 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v4 v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_jumpD_170 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
                (coe du_jumpD_170 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v4
        -> coe du_subN_130 (coe v4) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.Defd.blocksD
d_blocksD_210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] -> Bool
d_blocksD_210 ~v0 v1 v2 v3 v4 = du_blocksD_210 v1 v2 v3 v4
du_blocksD_210 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] -> Bool
du_blocksD_210 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_codeD_178 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_312
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v4))
                   (coe v0 v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v4)))
             (coe
                du_blocksD_210 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.definedL
d_definedL_220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> [Integer]) -> Bool
d_definedL_220 ~v0 v1 v2 = du_definedL_220 v1 v2
du_definedL_220 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> [Integer]) -> Bool
du_definedL_220 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_codeD_178 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_704
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)))
      (coe
         du_blocksD_210 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_704
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
-- Once.LinCore.VCode.Compile.Check.definedF
d_definedF_226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Bool
d_definedF_226 v0 v1
  = coe
      du_definedL_220 (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_690
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_908 (coe v0)
            (coe v1)))
-- Once.LinCore.VCode.Compile.Check.checkG
d_checkG_230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_844 -> Bool
d_checkG_230 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_checkG_230 v1 v2 v3 v4 v5 v6 v7
du_checkG_230 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_844 -> Bool
du_checkG_230 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_fixB_138 (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_704
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_apart_156 (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_858
               (coe v6)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe
                  (\ v7 ->
                     MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe v0) (coe v3 v7)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_862
                  (coe v6)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  MAlonzo.Code.Data.Bool.ListAction.du_all_18
                  (coe
                     (\ v7 ->
                        MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                          (coe MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v1) (coe v0))
                          (coe v3 v7)))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_xcross_864
                     (coe v6)))
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                  (coe
                     MAlonzo.Code.Data.Bool.ListAction.du_all_18
                     (coe (\ v7 -> ltInt (coe v3 v7) (coe v4)))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_856
                        (coe v6)))
                  (coe du_definedL_220 (coe v2) (coe v5))))))
-- Once.LinCore.VCode.Compile.Check.checkF
d_checkF_252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  (Integer -> Integer) -> Integer -> Bool
d_checkF_252 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_checkG_230 (coe v1) (coe v2) (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_690
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_908 (coe v0)
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_916
         (coe v0) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Check.maxN
d_maxN_266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxN_266 ~v0 v1 = du_maxN_266 v1
du_maxN_266 :: [Integer] -> Integer
du_maxN_266 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2 -> coe du_maxStep_276 (coe v1) (coe du_maxN_266 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check._.maxStep
d_maxStep_276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer -> Integer -> Integer
d_maxStep_276 ~v0 ~v1 ~v2 v3 v4 = du_maxStep_276 v3 v4
du_maxStep_276 :: Integer -> Integer -> Integer
du_maxStep_276 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe ltInt (coe v0) (coe v1)) (coe v1)
      (coe addInt (coe (1 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.Check.fallback
d_fallback_282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fallback_282 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe addInt (coe v1))
      (coe
         addInt
         (coe
            du_maxN_266
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_856
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_916
                  (coe v0)
                  (\ v3 v4 ->
                     coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_loud_548)
                  (coe v2))))
         (coe v1))
-- Once.LinCore.VCode.Compile.Check.allocV
d_allocV_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocV_290 v0 v1 v2 v3 v4
  = coe
      du_allocQ_314 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_allocF_1232
         (coe v0) (coe v1) (coe v2)
         (coe v3 (\ v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
         (coe v4))
-- Once.LinCore.VCode.Compile.Check._.allocL
d_allocL_304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocL_304 v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_allocL_304 v0 v5 v6 v7 v8
du_allocL_304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocL_304 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_checkF_252 (coe v0) (coe v1) (coe v2)
         (\ v5 v6 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_loud_548)
         (coe v3) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4)))
      (coe v4) (coe d_fallback_282 (coe v0) (coe v1) (coe v3))
-- Once.LinCore.VCode.Compile.Check._.allocQ
d_allocQ_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocQ_314 v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9
  = du_allocQ_314 v0 v5 v6 v7 v8 v9
du_allocQ_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocQ_314 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_checkF_252 (coe v0) (coe v1) (coe v2)
         (coe
            v3
            (\ v6 ->
               ltInt
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 v5 v6) (coe v1)))
         (coe v4) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v5))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v5)))
      (coe v5)
      (coe
         du_allocL_304 (coe v0) (coe v1) (coe v2) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_allocF_1232
            (coe v0) (coe v1) (coe v2)
            (\ v6 v7 ->
               coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_loud_548)
            (coe v4)))
