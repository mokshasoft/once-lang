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

module MAlonzo.Code.Once.LinCore.VCode.Check.Soundness where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.Base
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Bounds
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.QQuietOps
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Check
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.Placed
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Check.Soundness._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Check.Soundness._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Check.Soundness._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Check.Soundness._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Check.Soundness._.VBlock.body
d_body_46 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_46 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.VBlock.params
d_params_48 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_48 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.VFun.blocks
d_blocks_64 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_64 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.VFun.entry
d_entry_66 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_66 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.VFun.frame
d_frame_68 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_68 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.VFun.name
d_name_70 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_70 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.VFun.params
d_params_72 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_72 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.VFun.retw
d_retw_74 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_74 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.Edges
d_Edges_132 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_132 = erased
-- Once.LinCore.VCode.Check.Soundness._.Writes
d_Writes_134 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Writes_134 = erased
-- Once.LinCore.VCode.Check.Soundness._.blkG
d_blkG_136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkG_136 ~v0 = du_blkG_136
du_blkG_136 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkG_136
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blkG_910
-- Once.LinCore.VCode.Check.Soundness._.blockAt
d_blockAt_138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_blockAt_138 ~v0 = du_blockAt_138
du_blockAt_138 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_blockAt_138
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_722
-- Once.LinCore.VCode.Check.Soundness._.defI
d_defI_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_defI_142 ~v0 = du_defI_142
du_defI_142 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_defI_142
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366
-- Once.LinCore.VCode.Check.Soundness._.graphOf
d_graphOf_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.T_Graph_890
d_graphOf_144 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_970
      (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.memN
d_memN_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_150 ~v0 = du_memN_150
du_memN_150 :: Integer -> [Integer] -> Bool
du_memN_150
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340
-- Once.LinCore.VCode.Check.Soundness._.minusN
d_minusN_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_152 ~v0 = du_minusN_152
du_minusN_152 :: [Integer] -> [Integer] -> [Integer]
du_minusN_152
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_356
-- Once.LinCore.VCode.Check.Soundness._.pairs
d_pairs_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairs_156 ~v0 = du_pairs_156
du_pairs_156 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairs_156
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_pairs_598
-- Once.LinCore.VCode.Check.Soundness._.unionN
d_unionN_160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_unionN_160 ~v0 = du_unionN_160
du_unionN_160 :: [Integer] -> [Integer] -> [Integer]
du_unionN_160
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_346
-- Once.LinCore.VCode.Check.Soundness._.Walk.walk
d_walk_178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_178 ~v0 = du_walk_178
du_walk_178 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_178
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walk_704
-- Once.LinCore.VCode.Check.Soundness._.Walk.walkQ
d_walkQ_184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkQ_184 ~v0 = du_walkQ_184
du_walkQ_184 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkQ_184
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_668
-- Once.LinCore.VCode.Check.Soundness._.apart
d_apart_188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_apart_188 ~v0 = du_apart_188
du_apart_188 ::
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_apart_188
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Check.du_apart_148
-- Once.LinCore.VCode.Check.Soundness._.checkF
d_checkF_190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) -> Integer -> Bool
d_checkF_190 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Check.d_checkF_240 (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.definedF
d_definedF_192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_definedF_192 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Check.d_definedF_218
      (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.fixB
d_fixB_194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Bool
d_fixB_194 ~v0 = du_fixB_194
du_fixB_194 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Bool
du_fixB_194
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Check.du_fixB_130
-- Once.LinCore.VCode.Check.Soundness._.subN
d_subN_196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_subN_196 ~v0 = du_subN_196
du_subN_196 :: [Integer] -> [Integer] -> Bool
du_subN_196
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Check.du_subN_122
-- Once.LinCore.VCode.Check.Soundness._.Defd.blocksD
d_blocksD_200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Bool
d_blocksD_200 ~v0 = du_blocksD_200
du_blocksD_200 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> Bool
du_blocksD_200
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Check.du_blocksD_202
-- Once.LinCore.VCode.Check.Soundness._.Defd.codeD
d_codeD_202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_codeD_202 ~v0 = du_codeD_202
du_codeD_202 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_codeD_202
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Check.du_codeD_170
-- Once.LinCore.VCode.Check.Soundness._.bnd
d_bnd_214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer
d_bnd_214 ~v0 = du_bnd_214
du_bnd_214 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer
du_bnd_214
  = coe MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124
-- Once.LinCore.VCode.Check.Soundness._.BlockIn
d_BlockIn_238 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Check.Soundness._.Pos
d_Pos_240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_Pos_240 = erased
-- Once.LinCore.VCode.Check.Soundness._.Suffix
d_Suffix_242 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Check.Soundness._.prevP
d_prevP_250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_prevP_250 ~v0 = du_prevP_250
du_prevP_250 ::
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_prevP_250 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.du_prevP_416 v3
-- Once.LinCore.VCode.Check.Soundness._.prevS
d_prevS_252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_Suffix_324 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_prevS_252 ~v0 = du_prevS_252
du_prevS_252 ::
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_Suffix_324 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_prevS_252 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.du_prevS_404 v3
-- Once.LinCore.VCode.Check.Soundness.∧-l
d_'8743''45'l_272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_272 = erased
-- Once.LinCore.VCode.Check.Soundness.∧-r
d_'8743''45'r_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_278 = erased
-- Once.LinCore.VCode.Check.Soundness.all-++
d_all'45''43''43'_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  (AgdaAny -> Bool) ->
  [AgdaAny] ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_all'45''43''43'_290 ~v0 ~v1 ~v2 v3 ~v4 v5
  = du_all'45''43''43'_290 v3 v5
du_all'45''43''43'_290 ::
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_all'45''43''43'_290 v0 v1
  = case coe v0 of
      []
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v1)
      (:) v2 v3 -> coe du_all'45''43''43'_290 (coe v3) erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness._.pair
d_pair_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  (AgdaAny -> Bool) ->
  AgdaAny ->
  [AgdaAny] ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pair_314 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_pair_314 v11
du_pair_314 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pair_314 v0 = coe v0
-- Once.LinCore.VCode.Check.Soundness.eqb
d_eqb_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqb_322 = erased
-- Once.LinCore.VCode.Check.Soundness.all-mem
d_all'45'mem_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Bool) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_all'45'mem_336 = erased
-- Once.LinCore.VCode.Check.Soundness._.go
d_go_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Bool) ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_362 = erased
-- Once.LinCore.VCode.Check.Soundness.apartE
d_apartE_372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_apartE_372 ~v0 v1 v2 = du_apartE_372 v1 v2
du_apartE_372 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_apartE_372 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22
      (coe
         eqInt (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
         (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
-- Once.LinCore.VCode.Check.Soundness.pairs-in
d_pairs'45'in_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pairs'45'in_388 = erased
-- Once.LinCore.VCode.Check.Soundness._.h
d_h_418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_h_418 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_h_418 v2 v9
du_h_418 ::
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_h_418 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v0) (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Check.Soundness._.sp
d_sp_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sp_422 ~v0 ~v1 v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_sp_422 v2 v3
du_sp_422 ::
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sp_422 v0 v1
  = coe
      du_all'45''43''43'_290 (coe du_h_418 (coe v0) (coe v1)) erased
-- Once.LinCore.VCode.Check.Soundness._.go
d_go_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_426 = erased
-- Once.LinCore.VCode.Check.Soundness._._.here′
d_here'8242'_434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_here'8242'_434 = erased
-- Once.LinCore.VCode.Check.Soundness.pairs-apart
d_pairs'45'apart_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_pairs'45'apart_456 = erased
-- Once.LinCore.VCode.Check.Soundness._.tT
d_tT_484 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tT_484 = erased
-- Once.LinCore.VCode.Check.Soundness._.bad
d_bad_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_bad_486 = erased
-- Once.LinCore.VCode.Check.Soundness._.absurd
d_absurd_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_absurd_488 = erased
-- Once.LinCore.VCode.Check.Soundness._.inner
d_inner_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_inner_494 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_inner_494 v3 v11
du_inner_494 ::
  [Integer] -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_inner_494 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe eqInt (coe v1) (coe v2))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe v0)
-- Once.LinCore.VCode.Check.Soundness._.pairs-go
d_pairs'45'go_502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pairs'45'go_502 = erased
-- Once.LinCore.VCode.Check.Soundness._._.sp
d_sp_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sp_518 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12 ~v13
         ~v14
  = du_sp_518 v3 v11
du_sp_518 ::
  [Integer] -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sp_518 v0 v1
  = coe
      du_all'45''43''43'_290 (coe du_inner_494 (coe v0) (coe v1)) erased
-- Once.LinCore.VCode.Check.Soundness._._.go
d_go_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_522 = erased
-- Once.LinCore.VCode.Check.Soundness.neb
d_neb_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_neb_536 = erased
-- Once.LinCore.VCode.Check.Soundness._.go
d_go_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_550 = erased
-- Once.LinCore.VCode.Check.Soundness.ge-not-lt
d_ge'45'not'45'lt_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ge'45'not'45'lt_564 = erased
-- Once.LinCore.VCode.Check.Soundness._.go
d_go_578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_578 = erased
-- Once.LinCore.VCode.Check.Soundness.UnionFold.U
d_U_592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   [Integer]) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_U_592 ~v0 v1 v2 v3 = du_U_592 v1 v2 v3
du_U_592 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   [Integer]) ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
du_U_592 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v3 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_346
              (coe v0 v3)))
      (coe v1) (coe v2)
-- Once.LinCore.VCode.Check.Soundness.UnionFold.u-base
d_u'45'base_608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   [Integer]) ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_u'45'base_608 = erased
-- Once.LinCore.VCode.Check.Soundness.UnionFold.u-elem
d_u'45'elem_634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   [Integer]) ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_BlockIn_344 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_u'45'elem_634 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.bs
d_bs_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_bs_672 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_bs_672 v3
du_bs_672 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_bs_672 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Check.Soundness.Sound.ps
d_ps_674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> [Integer]
d_ps_674 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_ps_674 v3
du_ps_674 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_ps_674 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Check.Soundness.Sound.LI
d_LI_676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> [Integer]
d_LI_676 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_LI_676 v0 v3
du_LI_676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> [Integer]
du_LI_676 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_736
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_950 (coe v0)
         (coe v1))
-- Once.LinCore.VCode.Check.Soundness.Sound.Pm
d_Pm_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> [Integer]
d_Pm_678 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_Pm_678 v3
du_Pm_678 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> [Integer]
du_Pm_678 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_750
      (coe du_bs_672 (coe v0))
-- Once.LinCore.VCode.Check.Soundness.Sound._.walk
d_walk_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_682 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_walk_682 v0 v3
du_walk_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_682 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walk_704
      (\ v2 v3 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_none_610)
      (coe du_LI_676 (coe v0) (coe v1)) (coe du_Pm_678 (coe v1))
-- Once.LinCore.VCode.Check.Soundness.Sound.A₁
d_A'8321'_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_A'8321'_684 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_A'8321'_684 v0 v3
du_A'8321'_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_A'8321'_684 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Check.du_fixB_130
      (coe du_LI_676 (coe v0) (coe v1)) (coe du_Pm_678 (coe v1))
      (coe (0 :: Integer)) (coe du_bs_672 (coe v1))
-- Once.LinCore.VCode.Check.Soundness.Sound.A₂
d_A'8322'_686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_A'8322'_686 v0 ~v1 v2 v3 v4 ~v5 ~v6 = du_A'8322'_686 v0 v2 v3 v4
du_A'8322'_686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) -> Bool
du_A'8322'_686 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Check.du_apart_148 (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_confl_902
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_970
            (coe v0) (coe v1) (coe v2)))
-- Once.LinCore.VCode.Check.Soundness.Sound.A₃
d_A'8323'_688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_A'8323'_688 v0 v1 v2 v3 v4 ~v5 ~v6
  = du_A'8323'_688 v0 v1 v2 v3 v4
du_A'8323'_688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) -> Bool
du_A'8323'_688 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_ok_356 (coe v1)
         (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_906
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_970
            (coe v0) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Check.Soundness.Sound.A₄
d_A'8324'_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_A'8324'_690 v0 ~v1 v2 v3 v4 v5 ~v6
  = du_A'8324'_690 v0 v2 v3 v4 v5
du_A'8324'_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) -> Integer -> Bool
du_A'8324'_690 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe (\ v5 -> ltInt (coe v3 v5) (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_names_900
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_970
            (coe v0) (coe v1) (coe v2)))
-- Once.LinCore.VCode.Check.Soundness.Sound.fix-ok
d_fix'45'ok_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fix'45'ok_694 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.apart-ok
d_apart'45'ok_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_apart'45'ok_696 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.cross-ok
d_cross'45'ok_698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cross'45'ok_698 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.names-ok
d_names'45'ok_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_names'45'ok_700 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.def-ok
d_def'45'ok_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_def'45'ok_702 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.ap
d_ap_704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_ap_704 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 = du_ap_704 v4 v7
du_ap_704 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_ap_704 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22
      (coe
         eqInt (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
         (coe v0 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
-- Once.LinCore.VCode.Check.Soundness.Sound.wE
d_wE_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wE_708 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_wE_708 v0 v3
du_wE_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wE_708 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walk_704
      (\ v2 v3 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_none_610)
      (coe du_LI_676 (coe v0) (coe v1)) (coe du_Pm_678 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1))
-- Once.LinCore.VCode.Check.Soundness.Sound.c₁
d_c'8321'_710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_c'8321'_710 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_c'8321'_710 v0 v3
du_c'8321'_710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_c'8321'_710 v0 v1
  = coe
      du_all'45''43''43'_290
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_pairs_598
         (coe du_ps_674 (coe v1))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe du_wE_708 (coe v0) (coe v1))))
      erased
-- Once.LinCore.VCode.Check.Soundness.Sound.c₂
d_c'8322'_712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_c'8322'_712 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_c'8322'_712 v3
du_c'8322'_712 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_c'8322'_712 v0
  = coe
      du_all'45''43''43'_290
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_pairs_598
         (coe du_ps_674 (coe v0)) (coe du_ps_674 (coe v0)))
      erased
-- Once.LinCore.VCode.Check.Soundness.Sound.c₃
d_c'8323'_714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_c'8323'_714 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_c'8323'_714 v0 v3
du_c'8323'_714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_c'8323'_714 v0 v1
  = coe
      du_all'45''43''43'_290
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_wE_708 (coe v0) (coe v1)))
      erased
-- Once.LinCore.VCode.Check.Soundness.Sound.apE
d_apE_716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_apE_716 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.pdist
d_pdist_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_pdist_722 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.dfE
d_dfE_734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dfE_734 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.X
d_X_736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_X_736 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 v8 = du_X_736 v0 v2 v3 v7 v8
du_X_736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_X_736 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.QQuietOps.du_crossW_496
      (coe v1) (coe du_LI_676 (coe v0) (coe v2)) (coe du_Pm_678 (coe v2))
      (coe v1 v3 v4) (coe v4)
-- Once.LinCore.VCode.Check.Soundness.Sound.blocksX
d_blocksX_742 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_blocksX_742 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 v8
  = du_blocksX_742 v0 v2 v3 v7 v8
du_blocksX_742 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_blocksX_742 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v5 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_both_958
              (coe
                 du_X_736 (coe v0) (coe v1) (coe v2)
                 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v5)))))
      (coe v4) (coe v3)
-- Once.LinCore.VCode.Check.Soundness.Sound.suffix-le
d_suffix'45'le_760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_Suffix_324 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_suffix'45'le_760 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10
  = du_suffix'45'le_760 v0 v2 v3 v7 v9 v10
du_suffix'45'le_760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_Suffix_324 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_suffix'45'le_760 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.C_here_330
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v4)
                (coe
                   du_X_736 (coe v0) (coe v1) (coe v2)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.du_prevS_404
                      (coe MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.C_here_330))
                   (coe v3)))
      MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.C_there_338 v6 v9
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe
                MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                (coe
                   MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                (coe
                   MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                   (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Data.List.Base.du_foldr_216
                      (coe MAlonzo.Code.Data.Bool.Base.d__'8744'__30)
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                      (coe
                         MAlonzo.Code.Data.List.Base.du_map_22 (coe eqInt (coe v4))
                         (coe
                            MAlonzo.Code.Data.List.Base.du_filter_648
                            (coe
                               (\ v10 ->
                                  MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                                    (coe
                                       MAlonzo.Code.Data.Bool.Base.d_not_22
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340
                                          v10
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366
                                             (coe v6))))))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_668
                                  (coe v1) (coe du_LI_676 (coe v0) (coe v2))
                                  (coe du_Pm_678 (coe v2))
                                  (coe
                                     v1 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v6)) v3)
                                  (coe v3))))))
                   (coe
                      v1
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.du_prevS_404 (coe v9))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v6)
                         (coe v3)))
                   (coe (0 :: Integer)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v4)
                   (coe
                      du_X_736 (coe v0) (coe v1) (coe v2)
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v6))
                      (coe v3))))
             (coe
                du_suffix'45'le_760 (coe v0) (coe v1) (coe v2)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v6)
                   (coe v3))
                (coe v4) (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.Sound.base-le
d_base'45'le_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_base'45'le_780 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 v8 v9
  = du_base'45'le_780 v0 v2 v3 v7 v8 v9
du_base'45'le_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_base'45'le_780 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      []
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v3)
                (coe v5))
      (:) v6 v7
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe
                du_base'45'le_780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
                (coe v5))
             (coe
                MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                (coe
                   MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                (coe
                   MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                   (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v3)
                   (coe
                      du_X_736 (coe v0) (coe v1) (coe v2)
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6))))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v3)
                   (coe du_blocksX_742 (coe v0) (coe v1) (coe v2) (coe v7) (coe v5))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.Sound.elem-le
d_elem'45'le_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_BlockIn_344 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_elem'45'le_804 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10 v11
  = du_elem'45'le_804 v0 v2 v3 v7 v9 v10 v11
du_elem'45'le_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_BlockIn_344 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_elem'45'le_804 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      (:) v7 v8
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.C_bhere_352
               -> coe
                    MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
                    (coe
                       MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                       (coe
                          MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                    (coe
                       MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                       (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v3)
                       (coe
                          du_X_736 (coe v0) (coe v1) (coe v2)
                          (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v7))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v3)
                       (coe du_blocksX_742 (coe v0) (coe v1) (coe v2) (coe v8) (coe v5)))
             MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.C_bthere_358 v11
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                    (coe
                       du_elem'45'le_804 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                       (coe v5) (coe v11))
                    (coe
                       MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                       (coe
                          MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                          (coe
                             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                       (coe
                          MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                          (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v3)
                          (coe
                             du_X_736 (coe v0) (coe v1) (coe v2)
                             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v7))))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v3)
                          (coe du_blocksX_742 (coe v0) (coe v1) (coe v2) (coe v8) (coe v5))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.Sound.pos-le
d_pos'45'le_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_pos'45'le_834 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 v8 v9
  = du_pos'45'le_834 v0 v2 v3 v7 v8 v9
du_pos'45'le_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_pos'45'le_834 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe
                du_suffix'45'le_760 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v6))
             (coe
                du_base'45'le_780 (coe v0) (coe v1) (coe v2) (coe v4)
                (coe du_bs_672 (coe v2))
                (coe
                   du_X_736 (coe v0) (coe v1) (coe v2)
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v2))))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                      -> coe
                           MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                           (coe
                              du_suffix'45'le_760 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v10))
                           (coe
                              du_elem'45'le_804 (coe v0) (coe v1) (coe v2) (coe v4)
                              (coe du_bs_672 (coe v2))
                              (coe
                                 du_X_736 (coe v0) (coe v1) (coe v2)
                                 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v2)))
                              (coe v9))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.Sound.across
d_across_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_across_856 v0 v1 v2 v3 v4 ~v5 ~v6 v7 v8 v9 v10 ~v11
  = du_across_856 v0 v1 v2 v3 v4 v7 v8 v9 v10
du_across_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_across_856 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_'8851''45'mono'737''45''8804'_3372
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962)
         (coe MAlonzo.Code.Data.Nat.Properties.d_'8851''45'operator_4580)
         (coe v1) (coe du_w_872 (coe v2) (coe v5) (coe v6) (coe v7))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v8)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_906
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_970
                  (coe v0) (coe v2) (coe v3))))
         (coe
            MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
            (coe
               du_at_878 (coe v0) (coe v2) (coe v3) (coe v5) (coe v6) (coe v7)
               (coe v8))
            (coe
               du_pos'45'le_834 (coe v0) (coe v2) (coe v3)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v5)
                  (coe v6))
               (coe v8) (coe v7))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_held_414 (coe v1)
         (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_cross_906
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_graphOf_970
               (coe v0) (coe v2) (coe v3)))
         (coe v8))
-- Once.LinCore.VCode.Check.Soundness.Sound._.w
d_w_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_w_872 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 ~v10 ~v11
  = du_w_872 v2 v7 v8 v9
du_w_872 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Integer
du_w_872 v0 v1 v2 v3
  = coe
      v0
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.du_prevP_416 (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
         (coe v2))
-- Once.LinCore.VCode.Check.Soundness.Sound._.live
d_live_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_live_874 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound._.at
d_at_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_at_878 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 ~v11
  = du_at_878 v0 v2 v3 v7 v8 v9 v10
du_at_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_at_878 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
      (coe
         MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
         (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
      (coe du_w_872 (coe v1) (coe v3) (coe v4) (coe v5))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v6)
         (coe
            du_X_736 (coe v0) (coe v1) (coe v2)
            (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)) (coe v4)))
-- Once.LinCore.VCode.Check.Soundness.Sound.off
d_off_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_off_888 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.blk-apart
d_blk'45'apart_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blk'45'apart_902 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 v9 ~v10 ~v11
                   ~v12
  = du_blk'45'apart_902 v0 v3 v7 v8 v9
du_blk'45'apart_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blk'45'apart_902 v0 v1 v2 v3 v4
  = case coe v3 of
      (:) v5 v6
        -> case coe v4 of
             0 -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                       (coe
                          du_all'45''43''43'_290
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_pairs_598
                             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v5))
                             (coe du_LI_676 v0 v1 v2))
                          erased))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                       (coe
                          du_all'45''43''43'_290
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walk_704
                                (\ v7 v8 ->
                                   coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_none_610)
                                (coe du_LI_676 (coe v0) (coe v1)) (coe du_Pm_678 (coe v1))
                                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v5))))
                          erased))
             _ -> let v7 = subInt (coe v4) (coe (1 :: Integer)) in
                  coe
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             du_blk'45'apart_902 (coe v0) (coe v1)
                             (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v6) (coe v7)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe
                             du_blk'45'apart_902 (coe v0) (coe v1)
                             (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v6) (coe v7))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.Sound.blk-fix
d_blk'45'fix_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_blk'45'fix_950 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.blk-def
d_blk'45'def_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_blk'45'def_984 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.+0
d_'43'0_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'43'0_1012 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.blkA
d_blkA_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkA_1020 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9
  = du_blkA_1020 v0 v3 v7
du_blkA_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkA_1020 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_blk'45'apart_902 (coe v0) (coe v1) (coe (0 :: Integer))
            (coe du_bs_672 (coe v1)) (coe v2)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            du_blk'45'apart_902 (coe v0) (coe v1) (coe (0 :: Integer))
            (coe du_bs_672 (coe v1)) (coe v2)))
-- Once.LinCore.VCode.Check.Soundness.Sound.apartB
d_apartB_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_apartB_1036 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.headB
d_headB_1048 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_headB_1048 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.subB
d_subB_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subB_1072 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.defdB
d_defdB_1092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_defdB_1092 = erased
-- Once.LinCore.VCode.Check.Soundness.Sound.pm-eq
d_pm'45'eq_1106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pm'45'eq_1106 = erased
-- Once.LinCore.VCode.Check.Soundness.blockAt-eq
d_blockAt'45'eq_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_blockAt'45'eq_1130 = erased
-- Once.LinCore.VCode.Check.Soundness.uniqB
d_uniqB_1164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> [Integer] -> Bool
d_uniqB_1164 ~v0 v1 = du_uniqB_1164 v1
du_uniqB_1164 :: [Integer] -> Bool
du_uniqB_1164 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v1 v2))
             (coe du_uniqB_1164 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.all-at
d_all'45'at_1178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_all'45'at_1178 = erased
-- Once.LinCore.VCode.Check.Soundness.tgtOK
d_tgtOK_1200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> Bool
d_tgtOK_1200 ~v0 v1 v2 v3 = du_tgtOK_1200 v1 v2 v3
du_tgtOK_1200 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer] -> Bool
du_tgtOK_1200 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v3 ->
         eqInt
           (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
           (coe
              MAlonzo.Code.Data.List.Base.du_length_268
              (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_722
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Check.Soundness.codeT
d_codeT_1210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_codeT_1210 ~v0 v1 v2 = du_codeT_1210 v1 v2
du_codeT_1210 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_codeT_1210 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe du_codeT_1210 (coe v0) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe du_tgtOK_1200 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_tgtOK_1200 (coe v0) (coe v3) (coe v4))
             (coe du_tgtOK_1200 (coe v0) (coe v5) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.targetsF
d_targetsF_1242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_targetsF_1242 ~v0 v1 = du_targetsF_1242 v1
du_targetsF_1242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_targetsF_1242 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_codeT_1210
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18
         (coe
            (\ v1 ->
               coe
                 du_codeT_1210
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
-- Once.LinCore.VCode.Check.Soundness.tgt-at
d_tgt'45'at_1256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_tgt'45'at_1256 ~v0 v1 v2 ~v3 ~v4 = du_tgt'45'at_1256 v1 v2
du_tgt'45'at_1256 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_tgt'45'at_1256 v0 v1
  = coe
      du_go_1276
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_722
         (coe v0) (coe v1))
      erased
-- Once.LinCore.VCode.Check.Soundness._.go
d_go_1276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1276 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 = du_go_1276 v5 v6
du_go_1276 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1276 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.codeT-suffix
d_codeT'45'suffix_1292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_Suffix_324 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_codeT'45'suffix_1292 = erased
-- Once.LinCore.VCode.Check.Soundness.all-in
d_all'45'in_1310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_BlockIn_344 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_all'45'in_1310 = erased
-- Once.LinCore.VCode.Check.Soundness.codeT-pos
d_codeT'45'pos_1334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_codeT'45'pos_1334 = erased
-- Once.LinCore.VCode.Check.Soundness.lookupF
d_lookupF_1354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lookupF_1354 ~v0 v1 v2 = du_lookupF_1354 v1 v2
du_lookupF_1354 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_lookupF_1354 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v2))
                   (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_lookupF_1354 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.lookupF-eq
d_lookupF'45'eq_1378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lookupF'45'eq_1378 = erased
-- Once.LinCore.VCode.Check.Soundness.retC
d_retC_1404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_retC_1404 ~v0 v1 v2 = du_retC_1404 v1 v2
du_retC_1404 ::
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_retC_1404 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe du_retC_1404 (coe v0) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.retF
d_retF_1438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_retF_1438 ~v0 v1 v2 = du_retF_1438 v1 v2
du_retF_1438 ::
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_retF_1438 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_retC_1404 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18
         (coe
            (\ v2 ->
               coe
                 du_retC_1404 (coe v0)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
-- Once.LinCore.VCode.Check.Soundness.RetAt
d_RetAt_1446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer -> Integer -> ()
d_RetAt_1446 = erased
-- Once.LinCore.VCode.Check.Soundness.retC-suffix
d_retC'45'suffix_1460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_Suffix_324 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_retC'45'suffix_1460 = erased
-- Once.LinCore.VCode.Check.Soundness.ret-ok
d_ret'45'ok_1476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_ret'45'ok_1476 = erased
-- Once.LinCore.VCode.Check.Soundness.ret-at
d_ret'45'at_1492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_ret'45'at_1492 = erased
-- Once.LinCore.VCode.Check.Soundness.RetsBound._.inRegsN
d_inRegsN_1532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer -> Bool
d_inRegsN_1532 ~v0 ~v1 v2 ~v3 = du_inRegsN_1532 v2
du_inRegsN_1532 :: Integer -> Integer -> Bool
du_inRegsN_1532 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_inRegsN_962
      (coe v0)
-- Once.LinCore.VCode.Check.Soundness.RetsBound._.retsC
d_retsC_1534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_retsC_1534 ~v0 ~v1 ~v2 ~v3 = du_retsC_1534
du_retsC_1534 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_retsC_1534
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
-- Once.LinCore.VCode.Check.Soundness.RetsBound._.retsF
d_retsF_1536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retsF_1536 ~v0 ~v1 ~v2 ~v3 = du_retsF_1536
du_retsF_1536 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_retsF_1536
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsF_992
-- Once.LinCore.VCode.Check.Soundness.RetsBound.retsC-le
d_retsC'45'le_1542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_retsC'45'le_1542 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6
  = du_retsC'45'le_1542 v5
du_retsC'45'le_1542 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_retsC'45'le_1542 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_retsC'45'le_1542 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'reflexive_2896
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970 (coe v0))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.RetsBound.retsB-le
d_retsB'45'le_1596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_retsB'45'le_1596 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8
  = du_retsB'45'le_1596 v4 v5 v6 v7
du_retsB'45'le_1596 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_retsB'45'le_1596 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_'8851''45'glb_3394
             (coe
                MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                (coe
                   MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
             (coe
                MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
             (coe v0)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))
             (coe
                MAlonzo.Code.Data.List.Base.du_foldr_216
                (coe
                   (\ v6 ->
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6)))))
                (coe v2) (coe v5))
             (coe
                du_retsC'45'le_1542
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))
             (coe du_retsB'45'le_1596 (coe v0) (coe v5) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.RetsBound.retsF-le
d_retsF'45'le_1622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_retsF'45'le_1622 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6
  = du_retsF'45'le_1622 v4 v5
du_retsF'45'le_1622 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_retsF'45'le_1622 v0 v1
  = coe
      du_retsB'45'le_1596 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         du_retsC'45'le_1542
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
-- Once.LinCore.VCode.Check.Soundness.RetsBound.t-true
d_t'45'true_1632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_t'45'true_1632 = erased
-- Once.LinCore.VCode.Check.Soundness.RetsBound.tf-absurd
d_tf'45'absurd_1636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  () -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_tf'45'absurd_1636 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_tf'45'absurd_1636
du_tf'45'absurd_1636 :: AgdaAny
du_tf'45'absurd_1636 = MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.RetsBound.keeps-go
d_keeps'45'go_1644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_keeps'45'go_1644 = erased
-- Once.LinCore.VCode.Check.Soundness.RetsBound.keeps-rs
d_keeps'45'rs_1670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_keeps'45'rs_1670 = erased
-- Once.LinCore.VCode.Check.Soundness.callOK
d_callOK_1680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] -> [Integer] -> Bool
d_callOK_1680 ~v0 v1 v2 v3 v4 = du_callOK_1680 v1 v2 v3 v4
du_callOK_1680 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] -> [Integer] -> Bool
du_callOK_1680 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
           (coe
              eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
              (coe
                 MAlonzo.Code.Data.List.Base.du_length_268
                 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v4))))
           (coe
              du_retF_1438
              (coe
                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                 (coe MAlonzo.Code.Data.List.Base.du_length_268 v3))
              (coe v4)))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe
         du_lookupF_1354 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
-- Once.LinCore.VCode.Check.Soundness.callI
d_callI_1692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_callI_1692 ~v0 v1 v2 = du_callI_1692 v1 v2
du_callI_1692 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_callI_1692 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v3 v4 v5
           -> coe du_callOK_1680 (coe v0) (coe v3) (coe v4) (coe v5)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v3 v4 v5
           -> coe du_callOK_1680 (coe v0) (coe v3) (coe v4) (coe v5)
         _ -> coe v2)
-- Once.LinCore.VCode.Check.Soundness.callsC
d_callsC_1714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_callsC_1714 ~v0 v1 v2 = du_callsC_1714 v1 v2
du_callsC_1714 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_callsC_1714 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_callI_1692 (coe v0) (coe v2))
             (coe du_callsC_1714 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.callsF
d_callsF_1746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_callsF_1746 ~v0 v1 v2 = du_callsF_1746 v1 v2
du_callsF_1746 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_callsF_1746 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_callsC_1714 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18
         (coe
            (\ v2 ->
               coe
                 du_callsC_1714 (coe v0)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
-- Once.LinCore.VCode.Check.Soundness.callsC-suffix
d_callsC'45'suffix_1760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_Suffix_324 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_callsC'45'suffix_1760 = erased
-- Once.LinCore.VCode.Check.Soundness.calls-at
d_calls'45'at_1784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_calls'45'at_1784 = erased
-- Once.LinCore.VCode.Check.Soundness._.at
d_at_1802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_1802 = erased
-- Once.LinCore.VCode.Check.Soundness.callOK-tgt
d_callOK'45'tgt_1824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_callOK'45'tgt_1824 ~v0 v1 v2 ~v3 ~v4 ~v5
  = du_callOK'45'tgt_1824 v1 v2
du_callOK'45'tgt_1824 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_callOK'45'tgt_1824 v0 v1
  = coe
      du_go_1848
      (coe
         du_lookupF_1354 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
      erased
-- Once.LinCore.VCode.Check.Soundness._.Ok
d_Ok_1840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_Ok_1840 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 = du_Ok_1840 v3 v4 v6
du_Ok_1840 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_Ok_1840 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v0)
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v2))))
      (coe
         du_retF_1438
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
         (coe v2))
-- Once.LinCore.VCode.Check.Soundness._.go
d_go_1848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1848 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 ~v8 = du_go_1848 v6 v7
du_go_1848 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1848 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.call-at
d_call'45'at_1872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_call'45'at_1872 ~v0 v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8
  = du_call'45'at_1872 v1 v3
du_call'45'at_1872 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_call'45'at_1872 v0 v1
  = coe du_callOK'45'tgt_1824 (coe v0) (coe v1)
-- Once.LinCore.VCode.Check.Soundness.callt-at
d_callt'45'at_1904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_callt'45'at_1904 ~v0 v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8
  = du_callt'45'at_1904 v1 v3
du_callt'45'at_1904 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_callt'45'at_1904 v0 v1
  = coe du_callOK'45'tgt_1824 (coe v0) (coe v1)
-- Once.LinCore.VCode.Check.Soundness.allI
d_allI_1922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_allI_1922 ~v0 v1 v2 = du_allI_1922 v1 v2
du_allI_1922 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_allI_1922 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v2)
             (coe du_allI_1922 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Soundness.allIF
d_allIF_1954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_allIF_1954 ~v0 v1 v2 = du_allIF_1954 v1 v2
du_allIF_1954 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_allIF_1954 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_allI_1922 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18
         (coe
            (\ v2 ->
               coe
                 du_allI_1922 (coe v0)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
-- Once.LinCore.VCode.Check.Soundness.allI-suffix
d_allI'45'suffix_1968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Emit.Placed.T_Suffix_324 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allI'45'suffix_1968 = erased
-- Once.LinCore.VCode.Check.Soundness.allI-at
d_allI'45'at_1992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allI'45'at_1992 = erased
-- Once.LinCore.VCode.Check.Soundness.allI-mono
d_allI'45'mono_2032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allI'45'mono_2032 = erased
-- Once.LinCore.VCode.Check.Soundness._.∧-both
d_'8743''45'both_2052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'both_2052 = erased
-- Once.LinCore.VCode.Check.Soundness.allIF-mono
d_allIF'45'mono_2094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allIF'45'mono_2094 = erased
-- Once.LinCore.VCode.Check.Soundness._.∧-both
d_'8743''45'both_2114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'both_2114 = erased
-- Once.LinCore.VCode.Check.Soundness._.go
d_go_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_2122 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.mOf
d_mOf_2158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_mOf_2158 v0 ~v1 v2 v3 v4 v5 = du_mOf_2158 v0 v2 v3 v4 v5
du_mOf_2158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_mOf_2158 v0 v1 v2 v3 v4
  = coe
      addInt (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_allocOf_3010
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
-- Once.LinCore.VCode.Check.Soundness.Valid.writesOf
d_writesOf_2162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_writesOf_2162 v0 ~v1 v2 v3 v4 v5
  = du_writesOf_2162 v0 v2 v3 v4 v5
du_writesOf_2162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_writesOf_2162 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2952
      (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_quiet_2546 (coe v2)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_usesF_944 (coe v4))
         (coe
            (\ v5 ->
               ltInt
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_colOf_3030 v0 v1 v2
                    v3 v4 v5)
                 (coe v1))))
-- Once.LinCore.VCode.Check.Soundness.Valid.validF
d_validF_2168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_validF_2168 v0 ~v1 v2 v3 v4 v5 = du_validF_2168 v0 v2 v3 v4 v5
du_validF_2168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_validF_2168 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Check.d_checkF_240 (coe v0)
         (coe v1)
         (coe du_writesOf_2162 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_colOf_3030 (coe v0)
            (coe v1) (coe v2) (coe v3) (coe v4))
         (coe du_mOf_2158 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.ListAction.du_all_18
            (coe
               (\ v5 ->
                  coe
                    du_uniqB_1164
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v5))))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v4)))
         (coe du_targetsF_1242 (coe v4)))
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.LI
d_LI_2182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> [Integer]
d_LI_2182 v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 = du_LI_2182 v0 v5
du_LI_2182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> [Integer]
du_LI_2182 v0 v1 = coe du_LI_676 (coe v0) (coe v1)
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.Pm
d_Pm_2184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> [Integer]
d_Pm_2184 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 = du_Pm_2184 v5
du_Pm_2184 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> [Integer]
du_Pm_2184 v0 = coe du_Pm_678 (coe v0)
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.across
d_across_2186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_across_2186 v0 ~v1 v2 v3 v4 v5 ~v6
  = du_across_2186 v0 v2 v3 v4 v5
du_across_2186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_across_2186 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_across_856 (coe v0) (coe v1)
      (coe du_writesOf_2162 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_colOf_3030 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4))
      v5 v6 v7 v8
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.apE
d_apE_2188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_apE_2188 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.apart-ok
d_apart'45'ok_2190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_apart'45'ok_2190 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.apartB
d_apartB_2192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_apartB_2192 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.cross-ok
d_cross'45'ok_2194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cross'45'ok_2194 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.def-ok
d_def'45'ok_2196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_def'45'ok_2196 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.defdB
d_defdB_2198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_defdB_2198 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.dfE
d_dfE_2200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dfE_2200 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.fix-ok
d_fix'45'ok_2202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fix'45'ok_2202 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.headB
d_headB_2204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_headB_2204 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.names-ok
d_names'45'ok_2206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_names'45'ok_2206 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.pdist
d_pdist_2208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_pdist_2208 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.pm-eq
d_pm'45'eq_2210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pm'45'eq_2210 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.S.subB
d_subB_2212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subB_2212 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.uniqAt
d_uniqAt_2218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_uniqAt_2218 = erased
-- Once.LinCore.VCode.Check.Soundness.Valid.OfValid.targetsOK
d_targetsOK_2228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_targetsOK_2228 = erased
