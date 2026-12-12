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
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.entry
d_entry_56 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_entry_56 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.frame
d_frame_58 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_frame_58 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.name
d_name_60 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_60 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.params
d_params_62 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> [AgdaAny]
d_params_62 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.VFun.retw
d_retw_64 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_retw_64 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Edges
d_Edges_68 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_68 = erased
-- Once.LinCore.VCode.Compile.Check._.Graph
d_Graph_70 a0 = ()
-- Once.LinCore.VCode.Compile.Check._.Graph.confl
d_confl_96 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_706 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_96 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_718 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.cross
d_cross_98 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_706 ->
  [Integer]
d_cross_98 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_722 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.moves
d_moves_100 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_706 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_100 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_moves_720 (coe v0)
-- Once.LinCore.VCode.Compile.Check._.Graph.names
d_names_102 ::
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_706 ->
  [Integer]
d_names_102 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_716 (coe v0)
-- Once.LinCore.VCode.Compile.Check.subN
d_subN_118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_subN_118 ~v0 v1 v2 = du_subN_118 v1 v2
du_subN_118 :: [Integer] -> [Integer] -> Bool
du_subN_118 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v2 v1))
      (coe v0)
-- Once.LinCore.VCode.Compile.Check.fixB
d_fixB_126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Bool
d_fixB_126 ~v0 v1 v2 v3 v4 = du_fixB_126 v1 v2 v3 v4
du_fixB_126 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Bool
du_fixB_126 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_118
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walk_528 (coe v0)
                      (coe v1)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v4))))
                (coe v0 v2))
             (coe
                du_fixB_126 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.apart
d_apart_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_apart_144 ~v0 v1 v2 = du_apart_144 v1 v2
du_apart_144 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_apart_144 v0 v1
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
d_jumpD_158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
d_jumpD_158 ~v0 v1 v2 v3 v4 v5 = du_jumpD_158 v1 v2 v3 v4 v5
du_jumpD_158 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> [Integer] -> Integer -> [Integer] -> Bool
du_jumpD_158 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_subN_118 (coe v4) (coe v2))
      (coe
         du_subN_118
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_284
            (coe v0 v3) (coe v1 v3))
         (coe v2))
-- Once.LinCore.VCode.Compile.Check.Defd.codeD
d_codeD_166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_codeD_166 ~v0 v1 v2 v3 v4 = du_codeD_166 v1 v2 v3 v4
du_codeD_166 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
du_codeD_166 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_subN_118
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_292 (coe v4))
                (coe v2))
             (coe
                du_codeD_166 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_274
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_294 (coe v4))
                   (coe v2))
                (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v4 v5
        -> coe du_jumpD_158 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v4 v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_jumpD_158 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
                (coe du_jumpD_158 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v4
        -> coe du_subN_118 (coe v4) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.Defd.blocksD
d_blocksD_198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Bool
d_blocksD_198 ~v0 v1 v2 v3 v4 = du_blocksD_198 v1 v2 v3 v4
du_blocksD_198 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Bool
du_blocksD_198 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_codeD_166 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_274
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v4))
                   (coe v0 v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v4)))
             (coe
                du_blocksD_198 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check.definedL
d_definedL_208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> [Integer]) -> Bool
d_definedL_208 ~v0 v1 v2 = du_definedL_208 v1 v2
du_definedL_208 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> [Integer]) -> Bool
du_definedL_208 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_codeD_166 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_574
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)))
      (coe
         du_blocksD_198 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_574
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
-- Once.LinCore.VCode.Compile.Check.definedF
d_definedF_214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Bool
d_definedF_214 v0 v1
  = coe
      du_definedL_208 (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_560
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_766 (coe v0)
            (coe v1)))
-- Once.LinCore.VCode.Compile.Check.checkG
d_checkG_218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_706 -> Bool
d_checkG_218 ~v0 v1 v2 v3 v4 v5 v6
  = du_checkG_218 v1 v2 v3 v4 v5 v6
du_checkG_218 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> Integer) ->
  Integer ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_706 -> Bool
du_checkG_218 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_fixB_126 (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_574
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_apart_144 (coe v2)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_718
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
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_722
                  (coe v5)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  MAlonzo.Code.Data.Bool.ListAction.du_all_18
                  (coe (\ v6 -> ltInt (coe v2 v6) (coe v3)))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_716
                     (coe v5)))
               (coe du_definedL_208 (coe v1) (coe v4)))))
-- Once.LinCore.VCode.Compile.Check.checkF
d_checkF_236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> Integer) -> Integer -> Bool
d_checkF_236 v0 v1 v2 v3 v4
  = coe
      du_checkG_218 (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_560
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_766 (coe v0)
            (coe v2)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_774
         (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Check.maxN
d_maxN_246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxN_246 ~v0 v1 = du_maxN_246 v1
du_maxN_246 :: [Integer] -> Integer
du_maxN_246 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2 -> coe du_maxStep_256 (coe v1) (coe du_maxN_246 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Check._.maxStep
d_maxStep_256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer -> Integer -> Integer
d_maxStep_256 ~v0 ~v1 ~v2 v3 v4 = du_maxStep_256 v3 v4
du_maxStep_256 :: Integer -> Integer -> Integer
du_maxStep_256 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe ltInt (coe v0) (coe v1)) (coe v1)
      (coe addInt (coe (1 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.Check.fallback
d_fallback_262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fallback_262 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe addInt (coe v1))
      (coe
         addInt
         (coe
            du_maxN_246
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_716
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_774
                  (coe v0) (coe v2))))
         (coe v1))
-- Once.LinCore.VCode.Compile.Check.allocV
d_allocV_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocV_270 v0 v1 v2
  = coe
      du_allocA_280 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_allocF_990 (coe v0)
         (coe v1) (coe v2))
-- Once.LinCore.VCode.Compile.Check._.allocA
d_allocA_280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocA_280 v0 ~v1 ~v2 v3 v4 v5 = du_allocA_280 v0 v3 v4 v5
du_allocA_280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocA_280 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_checkF_236 (coe v0) (coe v1) (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)))
      (coe v3) (coe d_fallback_262 (coe v0) (coe v1) (coe v2))
