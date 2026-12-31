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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_36 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VBlock.params
d_params_38 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_38 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.arms
d_arms_54 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_54 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.blocks
d_blocks_56 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_56 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.entry
d_entry_58 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_58 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.frame
d_frame_60 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_60 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.name
d_name_62 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_62 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.params
d_params_64 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_64 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.retw
d_retw_66 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_66 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Edges
d_Edges_70 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_70 = erased
-- Once.LinCore.VCode.Compile.Check._.Graph
d_Graph_72 a0 = ()
-- Once.LinCore.VCode.Compile.Check._.Writes
d_Writes_76 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Writes_76 = erased
-- Once.LinCore.VCode.Compile.Check._.Graph.confl
d_confl_102 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_892 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_102 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_904 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.cross
d_cross_104 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_892 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_cross_104 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_908 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.moves
d_moves_106 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_892 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_106 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_moves_906 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.names
d_names_108 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_892 ->
  [Integer]
d_names_108 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_902 (coe v0)
-- Once.LinCore.VCode.Compile.Check.subN
d_subN_124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_subN_124 ~v0 v1 v2 = du_subN_124 v1 v2
du_subN_124 :: [Integer] -> [Integer] -> Bool
du_subN_124 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v2 v1))
      (coe v0)
-- Once.LinCore.VCode.Compile.Check.fixB
d_fixB_132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Bool
d_fixB_132 ~v0 v1 v2 v3 v4 = du_fixB_132 v1 v2 v3 v4
du_fixB_132 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Bool
du_fixB_132 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_124
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walk_706
                      (\ v6 v7 ->
                         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_none_612)
                      (coe v0) (coe v1)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))))
                (coe v0 v2))
             (coe
                du_fixB_132 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.apart
d_apart_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_apart_150 ~v0 v1 v2 = du_apart_150 v1 v2
du_apart_150 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_apart_150 v0 v1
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
d_jumpD_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
d_jumpD_164 ~v0 v1 v2 v3 v4 v5 = du_jumpD_164 v1 v2 v3 v4 v5
du_jumpD_164 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
du_jumpD_164 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_subN_124 (coe v4) (coe v2))
      (coe
         du_subN_124
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_358
            (coe v0 v3) (coe v1 v3))
         (coe v2))
-- Once.LinCore.VCode.Compile.Check.Defd.codeD
d_codeD_172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_codeD_172 ~v0 v1 v2 v3 v4 = du_codeD_172 v1 v2 v3 v4
du_codeD_172 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_codeD_172 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_124
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366 (coe v4))
                (coe v2))
             (coe
                du_codeD_172 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_348
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368 (coe v4))
                   (coe v2))
                (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe du_jumpD_164 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v4 v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_jumpD_164 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
                (coe du_jumpD_164 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4
        -> coe du_subN_124 (coe v4) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.Defd.blocksD
d_blocksD_204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Bool
d_blocksD_204 ~v0 v1 v2 v3 v4 = du_blocksD_204 v1 v2 v3 v4
du_blocksD_204 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Bool
du_blocksD_204 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_codeD_172 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_348
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v4))
                   (coe v0 v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))
             (coe
                du_blocksD_204 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.definedL
d_definedL_214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) -> Bool
d_definedL_214 ~v0 v1 v2 = du_definedL_214 v1 v2
du_definedL_214 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> [Integer]) -> Bool
du_definedL_214 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_codeD_172 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_752
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
      (coe
         du_blocksD_204 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_752
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
-- Once.LinCore.VCode.Compile.Check.definedF
d_definedF_220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_definedF_220 v0 v1
  = coe
      du_definedL_214 (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_738
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_952 (coe v0)
            (coe v1)))
-- Once.LinCore.VCode.Compile.Check.checkG
d_checkG_224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_892 -> Bool
d_checkG_224 ~v0 v1 v2 v3 v4 v5 v6
  = du_checkG_224 v1 v2 v3 v4 v5 v6
du_checkG_224 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_892 -> Bool
du_checkG_224 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_fixB_132 (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_752
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_apart_150 (coe v2)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_904
               (coe v5)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe
                  (\ v6 ->
                     MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8851'__236
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6)) (coe v0))
                       (coe v2 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v6)))))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_908
                  (coe v5)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  MAlonzo.Code.Data.Bool.ListAction.du_all_18
                  (coe (\ v6 -> ltInt (coe v2 v6) (coe v3)))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_902
                     (coe v5)))
               (coe du_definedL_214 (coe v1) (coe v4)))))
-- Once.LinCore.VCode.Compile.Check.checkF
d_checkF_242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) -> Integer -> Bool
d_checkF_242 v0 v1 v2 v3 v4 v5
  = coe
      du_checkG_224 (coe v1) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_738
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_952 (coe v0)
            (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_972
         (coe v0) (coe v2) (coe v3))
-- Once.LinCore.VCode.Compile.Check.maxN
d_maxN_254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxN_254 ~v0 v1 = du_maxN_254 v1
du_maxN_254 :: [Integer] -> Integer
du_maxN_254 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2 -> coe du_maxStep_264 (coe v1) (coe du_maxN_254 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check._.maxStep
d_maxStep_264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer -> Integer -> Integer
d_maxStep_264 ~v0 ~v1 ~v2 v3 v4 = du_maxStep_264 v3 v4
du_maxStep_264 :: Integer -> Integer -> Integer
du_maxStep_264 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe ltInt (coe v0) (coe v1)) (coe v1)
      (coe addInt (coe (1 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.Check.fallback
d_fallback_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fallback_270 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe addInt (coe v1))
      (coe
         addInt
         (coe
            du_maxN_254
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_902
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_972
                  (coe v0)
                  (\ v3 v4 ->
                     coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_none_612)
                  (coe v2))))
         (coe v1))
-- Once.LinCore.VCode.Compile.Check.allocV
d_allocV_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocV_278 v0 v1 v2 v3 v4
  = coe
      du_allocQ_302 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_allocF_1748
         (coe v0) (coe v1)
         (coe v3 (\ v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
         (coe v4))
-- Once.LinCore.VCode.Compile.Check._.allocL
d_allocL_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocL_292 v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_allocL_292 v0 v5 v6 v7 v8
du_allocL_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocL_292 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_checkF_242 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4)))
      (coe v4) (coe d_fallback_270 (coe v0) (coe v1) (coe v3))
-- Once.LinCore.VCode.Compile.Check._.allocQ
d_allocQ_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocQ_302 v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9
  = du_allocQ_302 v0 v5 v6 v7 v8 v9
du_allocQ_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  ((Integer -> Bool) ->
   Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocQ_302 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_checkF_242 (coe v0) (coe v1)
         (coe
            v3
            (\ v6 ->
               ltInt
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 v5 v6) (coe v1)))
         (coe v4) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v5))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v5)))
      (coe v5)
      (coe
         du_allocL_292 (coe v0) (coe v1) (coe v2) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_allocF_1748
            (coe v0) (coe v1) (coe v2) (coe v4)))
