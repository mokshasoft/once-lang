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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Membership.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Defs
d_Defs_26 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.LF
d_LF_30 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.LF∙
d_LF'8729'_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_32 ~v0 ~v1 ~v2 = du_LF'8729'_32
du_LF'8729'_32 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_32
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.LTy
d_LTy_34 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Tm
d_Tm_36 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.lentOn
d_lentOn_38 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool
d_lentOn_38 ~v0 ~v1 ~v2 = du_lentOn_38
du_lentOn_38 :: Bool
du_lentOn_38
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.shapeF
d_shapeF_40 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_40 ~v0 ~v1 ~v2 = du_shapeF_40
du_shapeF_40 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_40
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.SV
d_SV_172 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.envOf
d_envOf_174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_envOf_174 ~v0 ~v1 ~v2 = du_envOf_174
du_envOf_174 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_envOf_174
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.normal
d_normal_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_normal_176 v0 ~v1 ~v2 = du_normal_176 v0
du_normal_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_normal_176 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Mt
d_Mt_218 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.MV
d_MV_284 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.er
d_er_320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
d_er_320 v0 v1 ~v2 = du_er_320 v0 v1
du_er_320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
du_er_320 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Layer.layer
d_layer_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layer_326 v0 ~v1 ~v2 = du_layer_326 v0
du_layer_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layer_326 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.kidsOf
d_kidsOf_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_330 v0 ~v1 ~v2 = du_kidsOf_330 v0
du_kidsOf_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_330 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.layIn
d_layIn_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_332 v0 ~v1 ~v2 = du_layIn_332 v0
du_layIn_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layIn_332 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Flat
d_Flat_380 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.RecInv
d_RecInv_382 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Syms
d_Syms_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Syms_386 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Words
d_Words_388 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.layerSyms
d_layerSyms_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layerSyms_398 v0 ~v1 ~v2 = du_layerSyms_398 v0
du_layerSyms_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layerSyms_398 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1560
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.layerSymsS
d_layerSymsS_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layerSymsS_400 v0 ~v1 ~v2 = du_layerSymsS_400 v0
du_layerSymsS_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layerSymsS_400 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.nodeIn
d_nodeIn_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nodeIn_414 v0 ~v1 ~v2 = du_nodeIn_414 v0
du_nodeIn_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nodeIn_414 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.σS
d_σS_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
d_σS_420 ~v0 ~v1 ~v2 = du_σS_420
du_σS_420 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
du_σS_420 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Induction.fold
d_fold_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_fold_442 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 v14 ~v15
           ~v16 v17
  = du_fold_442 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v17
du_fold_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_fold_442 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = let v15
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
              (coe v0) (coe v7) (coe v6) in
    coe
      (let v16
             = \ v16 ->
                 coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                   (coe v0) (coe v7) (coe v11) (coe v6) (coe v10) (coe (0 :: Integer))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                         (coe v0) (coe v6) (coe (0 :: Integer))))
                   (coe v16) (coe (\ v17 v18 -> v18)) in
       coe
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
            (coe v7) (coe v8) (coe v9) (coe v10) (coe v12) (coe v13) (coe v15)
            (coe
               (\ v17 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
            (coe v16) (coe v14)))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Induction.mapL
d_mapL_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOut_1942
d_mapL_444 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 v14 ~v15
           ~v16 v17
  = du_mapL_444 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v17
du_mapL_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOut_1942
du_mapL_444 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = let v15
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
              (coe v0) (coe v7) (coe v6) in
    coe
      (let v16
             = \ v16 ->
                 coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                   (coe v0) (coe v7) (coe v11) (coe v6) (coe v10) (coe (0 :: Integer))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                         (coe v0) (coe v6) (coe (0 :: Integer))))
                   (coe v16) (coe (\ v17 v18 -> v18)) in
       coe
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapL_1994
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
            (coe v7) (coe v8) (coe v9) (coe v10) (coe v12) (coe v13) (coe v15)
            (coe
               (\ v17 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
            (coe v16) (coe v14)))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.InductionB.foldB
d_foldB_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_foldB_474 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13 v14 ~v15
            ~v16 v17
  = du_foldB_474 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v17
du_foldB_474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_foldB_474 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v12) (coe v13)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
         (coe v0) (coe v7) (coe v6))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
         (coe v0) (coe v7) (coe v11) (coe v6) (coe v10) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
               (coe v0) (coe v6) (coe (0 :: Integer)))))
      (coe
         (\ v15 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
              (coe v0) (coe v7) (coe v11) (coe v6) (coe v10) (coe (0 :: Integer))
              (coe
                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                    (coe v0) (coe v6) (coe (0 :: Integer))))
              (coe v15) (coe (\ v16 v17 -> v17))))
      (coe v14)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.InductionB.mapLB
d_mapLB_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOutB_2442
d_mapLB_476 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13 v14 ~v15
            ~v16 v17
  = du_mapLB_476 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v17
du_mapLB_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOutB_2442
du_mapLB_476 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapLB_2494
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v12) (coe v13)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
         (coe v0) (coe v7) (coe v6))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
         (coe v0) (coe v7) (coe v11) (coe v6) (coe v10) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
               (coe v0) (coe v6) (coe (0 :: Integer)))))
      (coe
         (\ v15 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
              (coe v0) (coe v7) (coe v11) (coe v6) (coe v10) (coe (0 :: Integer))
              (coe
                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                    (coe v0) (coe v6) (coe (0 :: Integer))))
              (coe v15) (coe (\ v16 v17 -> v17))))
      (coe v14)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.RecInv.G
d_G_498 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_G_498 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_G_1824
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.RecInv.L
d_L_500 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Layered_1320
d_L_500 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_L_1826
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.RecInv.c
d_c_502 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_502 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_c_1832
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.RecInv.nilS
d_nilS_504 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_504 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.RecInv.nodeS
d_nodeS_506 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeS_506 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.RecInv.wA
d_wA_508 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172
d_wA_508 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_wA_1828
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.RecInv.z
d_z_510 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_510 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_z_1830
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.nth
d_nth_520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () -> [AgdaAny] -> Integer -> Maybe AgdaAny
d_nth_520 ~v0 ~v1 ~v2 = du_nth_520
du_nth_520 :: () -> [AgdaAny] -> Integer -> Maybe AgdaAny
du_nth_520 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.du_nth_1628 v1
      v2
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.SlotsOf.Slot
d_Slot_524 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.SlotsOf.slots
d_slots_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.T_Slot_1918]
d_slots_532 ~v0 ~v1 ~v2 = du_slots_532
du_slots_532 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.T_Slot_1918]
du_slots_532 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.du_slots_1928
      v1 v2 v3
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.flat-uniq
d_flat'45'uniq_546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'uniq_546 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.Slot
d_Slot_572 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.T
d_T_574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_T_574 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_T_574 v3
du_T_574 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_T_574 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.slots
d_slots_580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.T_Slot_1918]
d_slots_580 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_slots_580
du_slots_580 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.T_Slot_1918]
du_slots_580
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.du_slots_1928
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.a₀
d_a'8320'_588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_588 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8
  = du_a'8320'_588 v0 v3
du_a'8320'_588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_588 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
         (coe v0) (coe v1) (coe (0 :: Integer)))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.mapN
d_mapN_592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
d_mapN_592 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_mapN_592 v7 v8 v9 v10 v11 v12
du_mapN_592 ::
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
du_mapN_592 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe v0 v1 v4 v5
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe v5
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> coe v5
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v10 v11
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v14 v15
                      -> coe
                           du_mapN_592 (coe v0) (coe v1) (coe v11) (coe v9) (coe v15)
                           (coe
                              du_mapN_592 (coe v0) (coe v1) (coe v10) (coe v8) (coe v14)
                              (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.mapY
d_mapY_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_mapY_618 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11 v12
  = du_mapY_618 v6 v7 v8 v9 v10 v11 v12
du_mapY_618 ::
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_mapY_618 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe v0 v2 v5 v6
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe v5
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> coe v5
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v9 v10
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v11 v12
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                           (coe
                              du_mapY_618 (coe v0) (coe v1) (coe v2) (coe v11) (coe v9) (coe v15)
                              (coe v6))
                           (coe
                              du_mapY_618 (coe v0) (coe v1) (coe v2) (coe v12) (coe v10)
                              (coe v16)
                              (coe
                                 du_mapN_592 (coe v1) (coe v2) (coe v11) (coe v9) (coe v15)
                                 (coe v6)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.kidsN
d_kidsN_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_kidsN_644 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_kidsN_644 v7 v8 v9 v10 v11 v12
du_kidsN_644 ::
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_kidsN_644 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v10 v11
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v14 v15
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_kidsN_644 (coe v0) (coe v1) (coe v10) (coe v8) (coe v14)
                              (coe v5))
                           (coe
                              du_kidsN_644 (coe v0) (coe v1) (coe v11) (coe v9) (coe v15)
                              (coe
                                 du_mapN_592 (coe v0) (coe v1) (coe v10) (coe v8) (coe v14)
                                 (coe v5)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nodeSyms
d_nodeSyms_668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nodeSyms_668 v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_nodeSyms_668 v0 v3 v5 v6 v7 v8 v9 v10
du_nodeSyms_668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_nodeSyms_668 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1560
      (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
         (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
      (coe v1) (coe v2) (coe (0 :: Integer))
      (coe du_a'8320'_588 (coe v0) (coe v1))
      (coe
         du_mapY_618 (coe v3) (coe v4) (coe v5) (coe v1) (coe v2) (coe v6)
         (coe v7))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.LS
d_LS_688 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  = ()
data T_LS_688
  = C_ls'45'field_710 Integer |
    C_ls'45'kid_718 Integer
                    MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 Integer
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.mb-view
d_mb'45'view_726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_mb'45'view_726 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_mb'45'view_726 v10
du_mb'45'view_726 ::
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_mb'45'view_726 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v2
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nth-++ˡ
d_nth'45''43''43''737'_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  () ->
  [AgdaAny] ->
  [AgdaAny] ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nth'45''43''43''737'_740 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nth-++ʳ
d_nth'45''43''43''691'_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  () ->
  [AgdaAny] ->
  [AgdaAny] ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nth'45''43''43''691'_770 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.layer-i
d_layer'45'i_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layer'45'i_794 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.layer-a
d_layer'45'a_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layer'45'a_844 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.ls-in
d_ls'45'in_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
d_ls'45'in_906 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17
  = case coe v10 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe
             du_by_928 (coe v13) (coe v14)
             (coe du_mb'45'view_726 (coe v6 v8 v13 v14)) (coe v17)
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> coe
             seq (coe v13)
             (coe seq (coe v17) (coe C_ls'45'field_710 (0 :: Integer)))
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v20 v21
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v22 v23
               -> case coe v13 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v26 v27
                      -> coe
                           du_by_994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                           (coe v6) (coe v7) (coe v8) (coe v22) (coe v23) (coe v20) (coe v21)
                           (coe v11) (coe v12) (coe v26) (coe v27) (coe v14) (coe v15)
                           (coe v16)
                           (coe
                              MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8315'_206
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1560
                                 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                                 (coe v22) (coe v20) (coe v11) (coe v12)
                                 (coe
                                    du_mapY_618 (coe v6) (coe v7) (coe v8) (coe v22) (coe v20)
                                    (coe v26) (coe v14)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1560
                                 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                                 (coe v23) (coe v21)
                                 (coe du_i'8242'_988 (coe v0) (coe v22) (coe v11) (coe v12))
                                 (coe du_a'8242'_990 (coe v0) (coe v22) (coe v11) (coe v12))
                                 (coe
                                    du_mapY_618 (coe v6) (coe v7) (coe v8) (coe v23) (coe v21)
                                    (coe v27)
                                    (coe
                                       du_n'8242'_992 (coe v7) (coe v8) (coe v22) (coe v20)
                                       (coe v26) (coe v14))))
                              v17)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.by
d_by_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
d_by_928 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 ~v13
         ~v14 ~v15 v16 v17
  = du_by_928 v11 v12 v16 v17
du_by_928 ::
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
du_by_928 v0 v1 v2 v3
  = coe seq (coe v2) (coe du_byE_940 (coe v0) (coe v1) (coe v3))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._._.byE
d_byE_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
d_byE_940 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 ~v13
          ~v14 ~v15 ~v16 ~v17 ~v18 v19
  = du_byE_940 v11 v12 v19
du_byE_940 ::
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
du_byE_940 v0 v1 v2
  = coe seq (coe v2) (coe C_ls'45'kid_718 (0 :: Integer) v0 v1)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.i′
d_i'8242'_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_i'8242'_988 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
              v13 v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_i'8242'_988 v0 v9 v13 v14
du_i'8242'_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_i'8242'_988 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
            (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.a′
d_a'8242'_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_a'8242'_990 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
              v13 v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_a'8242'_990 v0 v9 v13 v14
du_a'8242'_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_a'8242'_990 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
            (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.n′
d_n'8242'_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_n'8242'_992 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 ~v10 v11 ~v12
              ~v13 ~v14 v15 ~v16 v17 ~v18 ~v19 ~v20
  = du_n'8242'_992 v7 v8 v9 v11 v15 v17
du_n'8242'_992 ::
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
du_n'8242'_992 v0 v1 v2 v3 v4 v5
  = coe
      du_mapN_592 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.by
d_by_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> T_LS_688
d_by_994 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
         v17 v18 v19 ~v20 v21
  = du_by_994
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
      v19 v21
du_by_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> T_LS_688
du_by_994 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
          v17 v18 v19 v20
  = case coe v20 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v21
        -> coe
             d_ls'45'in_906 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v11) (coe v13)
             (coe v14) (coe v15) (coe v17) (coe v18) (coe v19) (coe v21)
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v21
        -> coe
             du_byR_1028 (coe v7) (coe v8) (coe v9) (coe v11) (coe v15)
             (coe v17)
             (coe
                d_ls'45'in_906 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8) (coe v10) (coe v12)
                (coe du_i'8242'_988 (coe v0) (coe v9) (coe v13) (coe v14))
                (coe du_a'8242'_990 (coe v0) (coe v9) (coe v13) (coe v14))
                (coe v16)
                (coe
                   du_n'8242'_992 (coe v7) (coe v8) (coe v9) (coe v11) (coe v15)
                   (coe v17))
                (coe v18) (coe v19) (coe v21))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._._.byL
d_byL_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_LS_688 -> T_LS_688
d_byL_1002 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 v22
  = du_byL_1002 v22
du_byL_1002 :: T_LS_688 -> T_LS_688
du_byL_1002 v0 = coe v0
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._._.byR
d_byR_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_LS_688 -> T_LS_688
d_byR_1028 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 ~v10 v11 ~v12 ~v13
           ~v14 v15 ~v16 v17 ~v18 ~v19 ~v20 ~v21 v22
  = du_byR_1028 v7 v8 v9 v11 v15 v17 v22
du_byR_1028 ::
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_LS_688 -> T_LS_688
du_byR_1028 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C_ls'45'field_710 v7
        -> coe
             C_ls'45'field_710
             (addInt
                (coe
                   MAlonzo.Code.Data.List.Base.du_length_268
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.du_slots_1928
                      (coe v2) (coe v3) (coe v4)))
                (coe v7))
      C_ls'45'kid_718 v7 v8 v9
        -> coe
             C_ls'45'kid_718
             (addInt
                (coe
                   MAlonzo.Code.Data.List.Base.du_length_268
                   (coe
                      du_kidsN_644 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                      (coe v5)))
                (coe v7))
             v8 v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nth-split
d_nth'45'split_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  () ->
  [AgdaAny] ->
  [AgdaAny] ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_nth'45'split_1064 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
                    ~v11 v12 ~v13 v14
  = du_nth'45'split_1064 v10 v12 v14
du_nth'45'split_1064 ::
  [AgdaAny] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_nth'45'split_1064 v0 v1 v2
  = case coe v0 of
      []
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v2)))
      (:) v3 v4
        -> case coe v1 of
             0 -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                          (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
                       (coe v2))
             _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_by_1094 (coe du_nth'45'split_1064 (coe v4) (coe v5) erased))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.by
d_by_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  () ->
  AgdaAny ->
  [AgdaAny] ->
  [AgdaAny] ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_by_1094 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 v16
  = du_by_1094 v16
du_by_1094 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_by_1094 v0
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe MAlonzo.Code.Data.Nat.Base.C_s'8804's_34 v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                      -> coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v5)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nth-lt
d_nth'45'lt_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  () ->
  [AgdaAny] ->
  [AgdaAny] ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nth'45'lt_1114 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.nth-ge
d_nth'45'ge_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  () ->
  [AgdaAny] ->
  [AgdaAny] ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nth'45'ge_1140 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.layIn-n
d_layIn'45'n_1162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layIn'45'n_1162 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.kids-len
d_kids'45'len_1202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids'45'len_1202 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG.kid-slot
d_kid'45'slot_1256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_kid'45'slot_1256 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                   v14 v15 v16 v17 ~v18 ~v19
  = du_kid'45'slot_1256
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
du_kid'45'slot_1256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_kid'45'slot_1256 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17
  = case coe v10 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v20 v21
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v22 v23
               -> case coe v12 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v26 v27
                      -> coe
                           du_by_1322 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                           (coe v6) (coe v7) (coe v8) (coe v22) (coe v23) (coe v20) (coe v21)
                           (coe v11) (coe v26) (coe v27) (coe v13) (coe v14) (coe v15)
                           (coe v16) (coe v17)
                           (coe
                              du_nth'45'split_1064
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                                 (coe v0) (coe v22) (coe v11))
                              (coe v14) erased)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.i′
d_i'8242'_1316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_i'8242'_1316 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
               v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22
  = du_i'8242'_1316 v0 v9 v13
du_i'8242'_1316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer
du_i'8242'_1316 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
         (coe v0) (coe v1) (coe v2))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.n′
d_n'8242'_1318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_n'8242'_1318 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 ~v10 v11 ~v12
               ~v13 v14 ~v15 v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22
  = du_n'8242'_1318 v7 v8 v9 v11 v14 v16
du_n'8242'_1318 ::
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
du_n'8242'_1318 v0 v1 v2 v3 v4 v5
  = coe
      du_mapN_592 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG._.by
d_by_1322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_by_1322 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
          v17 v18 v19 v20 ~v21 ~v22 v23
  = du_by_1322
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
      v19 v20 v23
du_by_1322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_by_1322 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18 v19 v20 v21
  = case coe v21 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v22
        -> coe
             seq (coe v22)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_kid'45'slot_1256 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v11) (coe v13)
                      (coe v14) (coe v16) (coe v17) (coe v18) (coe v19) (coe v20)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            du_kid'45'slot_1256 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                            (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v11) (coe v13)
                            (coe v14) (coe v16) (coe v17) (coe v18) (coe v19) (coe v20))))
                   erased))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v22
        -> case coe v22 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v23 v24
               -> coe
                    seq (coe v24)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          addInt
                          (coe
                             MAlonzo.Code.Data.List.Base.du_length_268
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Slots.du_slots_1928
                                (coe v9) (coe v11) (coe v14)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe
                                du_kid'45'slot_1256 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                (coe v5) (coe v6) (coe v7) (coe v8) (coe v10) (coe v12)
                                (coe du_i'8242'_1316 (coe v0) (coe v9) (coe v13)) (coe v15)
                                (coe
                                   du_n'8242'_1318 (coe v7) (coe v8) (coe v9) (coe v11) (coe v14)
                                   (coe v16))
                                (coe v23) (coe v18) (coe v19) (coe v20))))
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.LS
d_LS_1392 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
          a17 a18 a19 a20 a21 a22 a23
  = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.a₀
d_a'8320'_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_1394 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15
  = du_a'8320'_1394 v0 v6
du_a'8320'_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_1394 v0 v1 = coe du_a'8320'_588 (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.kid-slot
d_kid'45'slot_1396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_kid'45'slot_1396 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13
                   ~v14 v15
  = du_kid'45'slot_1396 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_kid'45'slot_1396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_kid'45'slot_1396 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
  = coe
      du_kid'45'slot_1256 (coe v0) (coe v1) (coe v2) (coe v6) (coe v5)
      (coe v9)
      (coe
         (\ v24 v25 v26 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v27 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v27 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v27) (coe (\ v28 v29 -> v29))))
                 (coe v24) (coe v25) (coe v26))))
      (coe
         (\ v24 v25 v26 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v27 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v27 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v27) (coe (\ v28 v29 -> v29))))
                 (coe v24) (coe v25) (coe v26))))
      (coe v12) v13 v14 v15 v16 v17 v18 v19 v20 v21
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.kids-len
d_kids'45'len_1398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids'45'len_1398 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.kidsN
d_kidsN_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_kidsN_1400 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13 ~v14
             v15
  = du_kidsN_1400 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_kidsN_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_kidsN_1400 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_kidsN_644
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.layIn-n
d_layIn'45'n_1402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layIn'45'n_1402 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.layer-a
d_layer'45'a_1404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layer'45'a_1404 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.layer-i
d_layer'45'i_1406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layer'45'i_1406 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.ls-in
d_ls'45'in_1410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
d_ls'45'in_1410 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13
                ~v14 v15
  = du_ls'45'in_1410 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_ls'45'in_1410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
du_ls'45'in_1410 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      d_ls'45'in_906 (coe v0) (coe v1) (coe v2) (coe v6) (coe v5)
      (coe v9)
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.mapN
d_mapN_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
d_mapN_1414 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13 ~v14
            v15
  = du_mapN_1414 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_mapN_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
du_mapN_1414 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_mapN_592
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.mapY
d_mapY_1416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_mapY_1416 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13 ~v14
            v15
  = du_mapY_1416 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_mapY_1416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_mapY_1416 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_mapY_618
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NV.nodeSyms
d_nodeSyms_1418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nodeSyms_1418 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13
                ~v14 v15
  = du_nodeSyms_1418 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_nodeSyms_1418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_nodeSyms_1418 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_nodeSyms_668 (coe v0) (coe v6) (coe v9)
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVO._.fold
d_fold_1464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_fold_1464 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13 ~v14
            v15
  = du_fold_1464 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_fold_1464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_fold_1464 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = let v13
          = coe
              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
              (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) in
    coe
      (let v14
             = coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176 in
       coe
         (let v15
                = coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0) (coe v13) (coe v6) in
          coe
            (let v16
                   = \ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0) (coe v13) (coe v14) (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18)) in
             coe
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                  (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                  (coe v13) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v15)
                  (coe
                     (\ v17 ->
                        coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                  (coe v16) (coe v12)))))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVO._.mapL
d_mapL_1466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOut_1942
d_mapL_1466 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13 ~v14
            v15
  = du_mapL_1466 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_mapL_1466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOut_1942
du_mapL_1466 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = let v13
          = coe
              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
              (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) in
    coe
      (let v14
             = coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176 in
       coe
         (let v15
                = coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0) (coe v13) (coe v6) in
          coe
            (let v16
                   = \ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0) (coe v13) (coe v14) (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18)) in
             coe
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapL_1994
                  (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                  (coe v13) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v15)
                  (coe
                     (\ v17 ->
                        coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                  (coe v16) (coe v12)))))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVO._.mapN
d_mapN_1488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
d_mapN_1488 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13 ~v14
            v15
  = du_mapN_1488 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_mapN_1488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
du_mapN_1488 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_mapN_592
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVO._.mapY
d_mapY_1490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_mapY_1490 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13 ~v14
            v15
  = du_mapY_1490 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_mapY_1490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_mapY_1490 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_mapY_618
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVO._.nodeSyms
d_nodeSyms_1492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nodeSyms_1492 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13
                ~v14 v15
  = du_nodeSyms_1492 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_nodeSyms_1492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_nodeSyms_1492 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_nodeSyms_668 (coe v0) (coe v6) (coe v9)
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVO._.T
d_T_1496 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_T_1496 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_T_1496 v2
du_T_1496 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_T_1496 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVO.map-eq
d_map'45'eq_1506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_map'45'eq_1506 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                 ~v12 ~v13 ~v14 ~v15 ~v16 v17 v18 ~v19
  = du_map'45'eq_1506 v17 v18
du_map'45'eq_1506 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_map'45'eq_1506 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v4 v5
        -> coe
             seq (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVO.node-mt
d_node'45'mt_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_node'45'mt_1544 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13
                  ~v14 v15 ~v16 v17 v18
  = du_node'45'mt_1544
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15 v17 v18
du_node'45'mt_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_node'45'mt_1544 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                   v14
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_mt_1920
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
         v0 v1 v2
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520)
         v3 v4 v5
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
         v8
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v5))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
               (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                  (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
               (coe v6)))
         v11 v12
         (coe
            MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
            (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_y_1964
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapL_1994
                  (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                     (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                  (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                     (coe v0)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                        (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                     (coe v6))
                  (coe
                     (\ v15 ->
                        coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                  (coe
                     (\ v15 ->
                        coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                          (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                          (coe v6) (coe v9) (coe (0 :: Integer))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                (coe v0) (coe v6) (coe (0 :: Integer))))
                          (coe v15) (coe (\ v16 v17 -> v17))))
                  (coe v12) (coe v6) (coe v9) (coe v13) (coe v14))))
         (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_n'8242'_1966
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapL_1994
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                  (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                     (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                  (coe v6))
               (coe
                  (\ v15 ->
                     coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
               (coe
                  (\ v15 ->
                     coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                          (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                       (coe v6) (coe v9) (coe (0 :: Integer))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                             (coe v0) (coe v6) (coe (0 :: Integer))))
                       (coe v15) (coe (\ v16 v17 -> v17))))
               (coe v12) (coe v6) (coe v9) (coe v13) (coe v14)))
         erased
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
            (coe v5) (coe v12))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
               (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                  (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
               (coe v6) (coe v9) (coe (0 :: Integer))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_a'8320'_1980
                  (coe v0) (coe v6))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_y_1964
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapL_1994
                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                        (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                     (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                        (coe v0)
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                           (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                        (coe v6))
                     (coe
                        (\ v15 ->
                           coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                     (coe
                        (\ v15 ->
                           coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                             (coe v0)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                             (coe v6) (coe v9) (coe (0 :: Integer))
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                   (coe v0) (coe v6) (coe (0 :: Integer))))
                             (coe v15) (coe (\ v16 v17 -> v17))))
                     (coe v12) (coe v6) (coe v9) (coe v13) (coe v14)))
               (coe (\ v15 v16 -> v16)))))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.LS
d_LS_1598 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
          a17 a18 a19 a20 a21 a22 a23
  = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.a₀
d_a'8320'_1600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_1600 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15
  = du_a'8320'_1600 v0 v6
du_a'8320'_1600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_1600 v0 v1 = coe du_a'8320'_588 (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.kid-slot
d_kid'45'slot_1602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_kid'45'slot_1602 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13
                   ~v14 v15
  = du_kid'45'slot_1602 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_kid'45'slot_1602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_kid'45'slot_1602 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
  = coe
      du_kid'45'slot_1256 (coe v0) (coe v1) (coe v2) (coe v6) (coe v5)
      (coe v9)
      (coe
         (\ v24 v25 v26 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v27 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v27) (coe (\ v28 v29 -> v29))))
                 (coe v24) (coe v25) (coe v26))))
      (coe
         (\ v24 v25 v26 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v27 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v27) (coe (\ v28 v29 -> v29))))
                 (coe v24) (coe v25) (coe v26))))
      (coe v12) v13 v14 v15 v16 v17 v18 v19 v20 v21
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.kids-len
d_kids'45'len_1604 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids'45'len_1604 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.kidsN
d_kidsN_1606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_kidsN_1606 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13 ~v14
             v15
  = du_kidsN_1606 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_kidsN_1606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_kidsN_1606 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_kidsN_644
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.layIn-n
d_layIn'45'n_1608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layIn'45'n_1608 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.layer-a
d_layer'45'a_1610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layer'45'a_1610 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.layer-i
d_layer'45'i_1612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_layer'45'i_1612 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.ls-in
d_ls'45'in_1616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
d_ls'45'in_1616 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13
                ~v14 v15
  = du_ls'45'in_1616 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_ls'45'in_1616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> T_LS_688
du_ls'45'in_1616 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      d_ls'45'in_906 (coe v0) (coe v1) (coe v2) (coe v6) (coe v5)
      (coe v9)
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.mapN
d_mapN_1620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
d_mapN_1620 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13 ~v14
            v15
  = du_mapN_1620 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_mapN_1620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
du_mapN_1620 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_mapN_592
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.mapY
d_mapY_1622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_mapY_1622 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13 ~v14
            v15
  = du_mapY_1622 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_mapY_1622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_mapY_1622 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_mapY_618
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVB.nodeSyms
d_nodeSyms_1624 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nodeSyms_1624 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13
                ~v14 v15
  = du_nodeSyms_1624 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_nodeSyms_1624 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_nodeSyms_1624 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_nodeSyms_668 (coe v0) (coe v6) (coe v9)
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVBO._.foldB
d_foldB_1670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_foldB_1670 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13 ~v14
             v15
  = du_foldB_1670 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_foldB_1670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_foldB_1670 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = let v13
          = coe
              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
              (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) in
    coe
      (let v14
             = coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176 in
       coe
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
            (coe v13) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
               (coe v0) (coe v13) (coe v6))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
               (coe v0) (coe v13) (coe v14) (coe v6) (coe v9) (coe (0 :: Integer))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                     (coe v0) (coe v6) (coe (0 :: Integer)))))
            (coe
               (\ v15 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                    (coe v0) (coe v13) (coe v14) (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer))))
                    (coe v15) (coe (\ v16 v17 -> v17))))
            (coe v12)))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVBO._.mapLB
d_mapLB_1672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOutB_2442
d_mapLB_1672 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13 ~v14
             v15
  = du_mapLB_1672 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_mapLB_1672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOutB_2442
du_mapLB_1672 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = let v13
          = coe
              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
              (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) in
    coe
      (let v14
             = coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176 in
       coe
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapLB_2494
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
            (coe v13) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
               (coe v0) (coe v13) (coe v6))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
               (coe v0) (coe v13) (coe v14) (coe v6) (coe v9) (coe (0 :: Integer))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                     (coe v0) (coe v6) (coe (0 :: Integer)))))
            (coe
               (\ v15 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                    (coe v0) (coe v13) (coe v14) (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer))))
                    (coe v15) (coe (\ v16 v17 -> v17))))
            (coe v12)))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVBO._.mapN
d_mapN_1694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
d_mapN_1694 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13 ~v14
            v15
  = du_mapN_1694 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_mapN_1694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
du_mapN_1694 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_mapN_592
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVBO._.mapY
d_mapY_1696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_mapY_1696 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13 ~v14
            v15
  = du_mapY_1696 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_mapY_1696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_mapY_1696 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_mapY_618
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVBO._.nodeSyms
d_nodeSyms_1698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nodeSyms_1698 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13
                ~v14 v15
  = du_nodeSyms_1698 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_nodeSyms_1698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_nodeSyms_1698 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_nodeSyms_668 (coe v0) (coe v6) (coe v9)
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe
         (\ v13 v14 v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v16 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v16) (coe (\ v17 v18 -> v18))))
                 (coe v13) (coe v14) (coe v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVBO._.T
d_T_1702 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_T_1702 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_T_1702 v2
du_T_1702 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_T_1702 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVBO.map-eqB
d_map'45'eqB_1716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_map'45'eqB_1716 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 ~v13 ~v14 ~v15 ~v16 v17 ~v18 ~v19 v20 ~v21
  = du_map'45'eqB_1716 v17 v20
du_map'45'eqB_1716 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_map'45'eqB_1716 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> coe
             seq (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v4 v5
        -> coe
             seq (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.NVBO.node-mtB
d_node'45'mtB_1774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_node'45'mtB_1774 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13
                   ~v14 v15 ~v16 v17 v18
  = du_node'45'mtB_1774
      v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15 v17 v18
du_node'45'mtB_1774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_node'45'mtB_1774 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_mt_1920
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
         v0 v1 v2
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520)
         v3 v4
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))))
            (coe v5))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6)))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
         v8
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))))
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6)))))
               (coe v5)))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
               (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                  (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
               (coe v6)))
         v11
         (coe
            MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
            (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v13) v12)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
            (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_y_2464
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapLB_2494
                  (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                     (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                  (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                     (coe v0)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                        (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                     (coe v6))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                     (coe v0)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                        (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                     (coe v6) (coe v9) (coe (0 :: Integer))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                           (coe v0) (coe v6) (coe (0 :: Integer)))))
                  (coe
                     (\ v15 ->
                        coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                          (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                          (coe v6) (coe v9) (coe (0 :: Integer))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                (coe v0) (coe v6) (coe (0 :: Integer))))
                          (coe v15) (coe (\ v16 v17 -> v17))))
                  (coe v12) (coe v6) (coe v9) (coe v13) (coe v14))))
         (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_n'8242'_2466
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapLB_2494
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                  (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                     (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                  (coe v6))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                     (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                  (coe v6) (coe v9) (coe (0 :: Integer))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                        (coe v0) (coe v6) (coe (0 :: Integer)))))
               (coe
                  (\ v15 ->
                     coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                          (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                       (coe v6) (coe v9) (coe (0 :: Integer))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                             (coe v0) (coe v6) (coe (0 :: Integer))))
                       (coe v15) (coe (\ v16 v17 -> v17))))
               (coe v12) (coe v6) (coe v9) (coe v13) (coe v14)))
         erased
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))))
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6)))))
               (coe v5))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
               (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v13) v12))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
               (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                  (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
               (coe v6) (coe v9) (coe (0 :: Integer))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_a'8320'_2480
                  (coe v0) (coe v6))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_y_2464
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapLB_2494
                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                        (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                     (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                        (coe v0)
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                           (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                        (coe v6))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                        (coe v0)
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                           (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                        (coe v6) (coe v9) (coe (0 :: Integer))
                        (coe
                           MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                              (coe v0) (coe v6) (coe (0 :: Integer)))))
                     (coe
                        (\ v15 ->
                           coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                             (coe v0)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                             (coe v6) (coe v9) (coe (0 :: Integer))
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                   (coe v0) (coe v6) (coe (0 :: Integer))))
                             (coe v15) (coe (\ v16 v17 -> v17))))
                     (coe v12) (coe v6) (coe v9) (coe v13) (coe v14)))
               (coe (\ v15 v16 -> v16)))))
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI
d_FoldI_1796 a0 a1 a2 a3 a4 a5 = ()
data T_FoldI_1796
  = C_constructor_1856 (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
                        MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
                        Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988)
                       (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
                        MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
                        Integer -> Integer)
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                        Integer ->
                        MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312)
                       (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                        MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
                        Integer ->
                        MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.ansF
d_ansF_1830 ::
  T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_ansF_1830 v0
  = case coe v0 of
      C_constructor_1856 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.cntF
d_cntF_1832 ::
  T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> Integer
d_cntF_1832 v0
  = case coe v0 of
      C_constructor_1856 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.z
d_z_1834 ::
  T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_1834 v0
  = case coe v0 of
      C_constructor_1856 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.c
d_c_1836 ::
  T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1836 v0
  = case coe v0 of
      C_constructor_1856 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.nil-mtI
d_nil'45'mtI_1844 ::
  T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_nil'45'mtI_1844 v0
  = case coe v0 of
      C_constructor_1856 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.node-mtI
d_node'45'mtI_1854 ::
  T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_node'45'mtI_1854 v0
  = case coe v0 of
      C_constructor_1856 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own
d_foldI'45'own_1882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_FoldI_1796
d_foldI'45'own_1882 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13
                    ~v14
  = du_foldI'45'own_1882 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12
du_foldI'45'own_1882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_FoldI_1796
du_foldI'45'own_1882 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      C_constructor_1856
      (coe
         (\ v12 v13 v14 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v15 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v15 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v15) (coe (\ v16 v17 -> v17))))
                 (coe v12) (coe v13) (coe v14))))
      (coe
         (\ v12 v13 v14 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    (\ v15 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                 (coe
                    (\ v15 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layer_1708
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v15) (coe (\ v16 v17 -> v17))))
                 (coe v12) (coe v13) (coe v14))))
      (coe v10) (coe v11)
      (\ v12 v13 v14 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nil'45'mt_2240
           (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
           (coe
              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
              (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
           (coe v8)
           (coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_rinv_1838
              v6
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_layered_1324
                 v9)
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
              v10 v11)
           v12 v14)
      (\ v12 v13 v14 v15 ->
         coe
           du_node'45'mt_1544 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
           (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
           v12 v14 v15)
-- Once.LinCore.VCode.Arm.Recursion.NodeVal._.Layered
d_Layered_1905 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent
d_foldI'45'lent_1954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_FoldI_1796
d_foldI'45'lent_1954 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 ~v11 v12
                     v13 ~v14 ~v15
  = du_foldI'45'lent_1954 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v12 v13
du_foldI'45'lent_1954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_FoldI_1796
du_foldI'45'lent_1954 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      C_constructor_1856
      (coe
         (\ v12 v13 v14 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v15 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v15) (coe (\ v16 v17 -> v17))))
                 (coe v12) (coe v13) (coe v14))))
      (coe
         (\ v12 v13 v14 ->
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
                 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nodeIn_1774
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v6))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSymsS_2268
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                    (coe v6) (coe v9) (coe (0 :: Integer))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer)))))
                 (coe
                    (\ v15 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mt'45'layerS_2334
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                         (coe v6) (coe v9) (coe (0 :: Integer))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                               (coe v0) (coe v6) (coe (0 :: Integer))))
                         (coe v15) (coe (\ v16 v17 -> v17))))
                 (coe v12) (coe v13) (coe v14))))
      (coe v10) (coe v11)
      (\ v12 v13 v14 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_nil'45'mtB_2748
           (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
           (coe
              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
              (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
           (coe v8)
           (coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_rinv_1838
              v6
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_layered_1324
                 v9)
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
              v10 v11)
           v12 v14)
      (\ v12 v13 v14 v15 ->
         coe
           du_node'45'mtB_1774 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
           (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
           v12 v14 v15)
