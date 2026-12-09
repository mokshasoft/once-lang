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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_body_36 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VBlock.params
d_params_38 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 -> [AgdaAny]
d_params_38 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.blocks
d_blocks_54 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_blocks_54 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_190 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.entry
d_entry_56 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_entry_56 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_188 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.frame
d_frame_58 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_frame_58 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_184 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.name
d_name_60 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_60 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_182 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.params
d_params_62 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> [AgdaAny]
d_params_62 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_186 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Edges
d_Edges_66 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_66 = erased
-- Once.LinCore.VCode.Compile.Check._.Graph
d_Graph_68 a0 = ()
-- Once.LinCore.VCode.Compile.Check._.Graph.confl
d_confl_94 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_704 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_94 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_716 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.cross
d_cross_96 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_704 ->
  [Integer]
d_cross_96 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_720 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.moves
d_moves_98 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_704 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_98 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_moves_718 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.names
d_names_100 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_704 ->
  [Integer]
d_names_100 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_714 (coe v0)
-- Once.LinCore.VCode.Compile.Check.subN
d_subN_116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_subN_116 ~v0 v1 v2 = du_subN_116 v1 v2
du_subN_116 :: [Integer] -> [Integer] -> Bool
du_subN_116 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_266 v2 v1))
      (coe v0)
-- Once.LinCore.VCode.Compile.Check.fixB
d_fixB_124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Bool
d_fixB_124 ~v0 v1 v2 v3 v4 = du_fixB_124 v1 v2 v3 v4
du_fixB_124 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Bool
du_fixB_124 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_116
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walk_526 (coe v0)
                      (coe v1)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v4))))
                (coe v0 v2))
             (coe
                du_fixB_124 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.apart
d_apart_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_apart_142 ~v0 v1 v2 = du_apart_142 v1 v2
du_apart_142 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_apart_142 v0 v1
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
d_jumpD_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
d_jumpD_156 ~v0 v1 v2 v3 v4 v5 = du_jumpD_156 v1 v2 v3 v4 v5
du_jumpD_156 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
du_jumpD_156 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_subN_116 (coe v4) (coe v2))
      (coe
         du_subN_116
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_282
            (coe v0 v3) (coe v1 v3))
         (coe v2))
-- Once.LinCore.VCode.Compile.Check.Defd.codeD
d_codeD_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_codeD_164 ~v0 v1 v2 v3 v4 = du_codeD_164 v1 v2 v3 v4
du_codeD_164 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
du_codeD_164 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_116
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_290 (coe v4))
                (coe v2))
             (coe
                du_codeD_164 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_272
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_292 (coe v4))
                   (coe v2))
                (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v4 v5
        -> coe du_jumpD_156 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_266 v4 v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_jumpD_156 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
                (coe du_jumpD_156 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v4
        -> coe du_subN_116 (coe v4) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.Defd.blocksD
d_blocksD_196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Bool
d_blocksD_196 ~v0 v1 v2 v3 v4 = du_blocksD_196 v1 v2 v3 v4
du_blocksD_196 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Bool
du_blocksD_196 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_codeD_164 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_272
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v4))
                   (coe v0 v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v4)))
             (coe
                du_blocksD_196 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.definedL
d_definedL_206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> [Integer]) -> Bool
d_definedL_206 ~v0 v1 v2 = du_definedL_206 v1 v2
du_definedL_206 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> [Integer]) -> Bool
du_definedL_206 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_codeD_164 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_572
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_190 (coe v0)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_186 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_188 (coe v0)))
      (coe
         du_blocksD_196 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_572
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_190 (coe v0)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_190 (coe v0)))
-- Once.LinCore.VCode.Compile.Check.definedF
d_definedF_212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Bool
d_definedF_212 v0 v1
  = coe
      du_definedL_206 (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_558
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_764 (coe v0)
            (coe v1)))
-- Once.LinCore.VCode.Compile.Check.checkG
d_checkG_216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_704 -> Bool
d_checkG_216 ~v0 v1 v2 v3 v4 v5 v6
  = du_checkG_216 v1 v2 v3 v4 v5 v6
du_checkG_216 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_704 -> Bool
du_checkG_216 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_fixB_124 (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_572
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_190 (coe v1)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_190 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_apart_142 (coe v2)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_716
               (coe v5)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Data.Bool.ListAction.du_all_18
               (coe
                  (\ v6 ->
                     MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe v0) (coe v2 v6)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_720
                  (coe v5)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  MAlonzo.Code.Data.Bool.ListAction.du_all_18
                  (coe (\ v6 -> ltInt (coe v2 v6) (coe v3)))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_714
                     (coe v5)))
               (coe du_definedL_206 (coe v1) (coe v4)))))
-- Once.LinCore.VCode.Compile.Check.checkF
d_checkF_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> Integer) -> Integer -> Bool
d_checkF_234 v0 v1 v2 v3 v4
  = coe
      du_checkG_216 (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_558
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_764 (coe v0)
            (coe v2)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_772
         (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Check.maxN
d_maxN_244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxN_244 ~v0 v1 = du_maxN_244 v1
du_maxN_244 :: [Integer] -> Integer
du_maxN_244 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2 -> coe du_maxStep_254 (coe v1) (coe du_maxN_244 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check._.maxStep
d_maxStep_254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer -> Integer -> Integer
d_maxStep_254 ~v0 ~v1 ~v2 v3 v4 = du_maxStep_254 v3 v4
du_maxStep_254 :: Integer -> Integer -> Integer
du_maxStep_254 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe ltInt (coe v0) (coe v1)) (coe v1)
      (coe addInt (coe (1 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.Check.fallback
d_fallback_260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fallback_260 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe addInt (coe v1))
      (coe
         addInt
         (coe
            du_maxN_244
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_714
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_772
                  (coe v0) (coe v2))))
         (coe v1))
-- Once.LinCore.VCode.Compile.Check.allocV
d_allocV_268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocV_268 v0 v1 v2
  = coe
      du_allocA_278 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_allocF_988 (coe v0)
         (coe v1) (coe v2))
-- Once.LinCore.VCode.Compile.Check._.allocA
d_allocA_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocA_278 v0 ~v1 ~v2 v3 v4 v5 = du_allocA_278 v0 v3 v4 v5
du_allocA_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocA_278 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_checkF_234 (coe v0) (coe v1) (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)))
      (coe v3) (coe d_fallback_260 (coe v0) (coe v1) (coe v2))
