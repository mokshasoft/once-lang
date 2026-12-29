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

module MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoreRun where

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
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.LF
d_LF_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.LTy
d_LTy_13 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.Hold
d_Hold_15 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.Defs
d_Defs_26 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.LF∙
d_LF'8729'_30 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_30 ~v0 ~v1 ~v2 = du_LF'8729'_30
du_LF'8729'_30 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_30
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.Tm
d_Tm_32 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.lentOn
d_lentOn_36 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool
d_lentOn_36 ~v0 ~v1 ~v2 = du_lentOn_36
du_lentOn_36 :: Bool
du_lentOn_36
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.shapeF
d_shapeF_38 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_38 ~v0 ~v1 ~v2 = du_shapeF_38
du_shapeF_38 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_38
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.SV
d_SV_134 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.envOf
d_envOf_136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_envOf_136 ~v0 ~v1 ~v2 = du_envOf_136
du_envOf_136 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_envOf_136
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.normal
d_normal_138 ::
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
d_normal_138 v0 ~v1 ~v2 = du_normal_138 v0
du_normal_138 ::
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
du_normal_138 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.Mt
d_Mt_180 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.MV
d_MV_250 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.kidsOf
d_kidsOf_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_288 v0 ~v1 ~v2 = du_kidsOf_288 v0
du_kidsOf_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_288 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.layIn
d_layIn_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_290 v0 ~v1 ~v2 = du_layIn_290 v0
du_layIn_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layIn_290 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOut
d_RecOut_294 ::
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
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer -> ()
d_RecOut_294 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOutW
d_RecOutW_296 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOutW.nio
d_nio_318 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_318 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOutW.n′
d_n'8242'_320 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  Integer
d_n'8242'_320 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOutW.pl
d_pl_322 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  AgdaAny
d_pl_322 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_pl_1604
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOutW.r0
d_r0_324 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_324 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOutW.run
d_run_326 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074
d_run_326 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_run_1600
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOutW.t
d_t_328 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_328 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_t_1598
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.RecOutW.w
d_w_330 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_w_330 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.Flat
d_Flat_334 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.Syms
d_Syms_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Syms_336 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.σS
d_σS_348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
d_σS_348 ~v0 ~v1 ~v2 = du_σS_348
du_σS_348 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
du_σS_348 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun._.InductionG.mapL
d_mapL_404 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOut_1942
d_mapL_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 ~v14 v15
           ~v16 v17 ~v18 v19
  = du_mapL_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v15 v17 v19
du_mapL_404 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_MapOut_1942
du_mapL_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_mapL_1994
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
      (coe
         (\ v16 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
      (coe v14) (coe v15)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun.layInSyms
d_layInSyms_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layInSyms_426 v0 ~v1 ~v2 v3 v4 v5 v6
  = du_layInSyms_426 v0 v3 v4 v5 v6
du_layInSyms_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layInSyms_426 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) (coe v6)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v6
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v8
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v8)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v7 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v9 v10
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v13 v14
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_layInSyms_426 (coe v0) (coe v9) (coe v7) (coe v3) (coe v13))
                           (coe
                              du_layInSyms_426 (coe v0) (coe v10) (coe v8)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                    (coe v0) (coe v9) (coe v3)))
                              (coe v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun.mt-layIn
d_mt'45'layIn_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_mt'45'layIn_466 v0 ~v1 ~v2 v3 v4 v5 v6 ~v7 v8
  = du_mt'45'layIn_466 v0 v3 v4 v5 v6 v8
du_mt'45'layIn_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_mt'45'layIn_466 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v7
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) (coe v7))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe
                                v5
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
                                      (coe v7)))
                                (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased))
                             erased)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe
             seq (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v7
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v9
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7) (coe v9))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                    (coe
                                       v5
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                                             (coe v9)))
                                       (coe
                                          MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46
                                          erased))
                                    erased)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v8 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v10 v11
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v14 v15
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (coe
                              du_mt'45'layIn_466 (coe v0) (coe v10) (coe v8) (coe v3) (coe v14)
                              (coe
                                 (\ v16 v17 ->
                                    coe
                                      v5 v16
                                      (coe
                                         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''737'_194
                                         (coe
                                            du_layInSyms_426 (coe v0) (coe v10) (coe v8) (coe v3)
                                            (coe v14))
                                         v17))))
                           (coe
                              du_mt'45'layIn_466 (coe v0) (coe v11) (coe v9)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                    (coe v0) (coe v10) (coe v3)))
                              (coe v15)
                              (coe
                                 (\ v16 v17 ->
                                    coe
                                      v5 v16
                                      (coe
                                         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''691'_200
                                         (coe
                                            du_layInSyms_426 (coe v0) (coe v10) (coe v8) (coe v3)
                                            (coe v14))
                                         (coe
                                            du_layInSyms_426 (coe v0) (coe v11) (coe v9)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                                  (coe v0) (coe v10) (coe v3)))
                                            (coe v15))
                                         v17))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun.layInSymsS
d_layInSymsS_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layInSymsS_514 v0 ~v1 ~v2 v3 v4 v5 v6
  = du_layInSymsS_514 v0 v3 v4 v5 v6
du_layInSymsS_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layInSymsS_514 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) (coe v6)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v6
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v8
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v8)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v7 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v9 v10
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v13 v14
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_layInSymsS_514 (coe v0) (coe v9) (coe v7) (coe v3) (coe v13))
                           (coe
                              du_layInSymsS_514 (coe v0) (coe v10) (coe v8)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                    (coe v0) (coe v9) (coe v3)))
                              (coe v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun.mt-layInS
d_mt'45'layInS_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_mt'45'layInS_554 v0 ~v1 ~v2 v3 v4 v5 v6 ~v7 v8
  = du_mt'45'layInS_554 v0 v3 v4 v5 v6 v8
du_mt'45'layInS_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_mt'45'layInS_554 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v7
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) (coe v7))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe
                                v5
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
                                      (coe v7)))
                                (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased))
                             erased)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe
             seq (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v7
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v9
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7) (coe v9))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                    (coe
                                       v5
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                                             (coe v9)))
                                       (coe
                                          MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46
                                          erased))
                                    erased)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v8 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v10 v11
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v14 v15
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (coe
                              du_mt'45'layInS_554 (coe v0) (coe v10) (coe v8) (coe v3) (coe v14)
                              (coe
                                 (\ v16 v17 ->
                                    coe
                                      v5 v16
                                      (coe
                                         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''737'_194
                                         (coe
                                            du_layInSymsS_514 (coe v0) (coe v10) (coe v8) (coe v3)
                                            (coe v14))
                                         v17))))
                           (coe
                              du_mt'45'layInS_554 (coe v0) (coe v11) (coe v9)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                    (coe v0) (coe v10) (coe v3)))
                              (coe v15)
                              (coe
                                 (\ v16 v17 ->
                                    coe
                                      v5 v16
                                      (coe
                                         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''691'_200
                                         (coe
                                            du_layInSymsS_514 (coe v0) (coe v10) (coe v8) (coe v3)
                                            (coe v14))
                                         (coe
                                            du_layInSymsS_514 (coe v0) (coe v11) (coe v9)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                                  (coe v0) (coe v10) (coe v3)))
                                            (coe v15))
                                         v17))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun.walk-run
d_walk'45'run_626 ::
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
d_walk'45'run_626 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13
                  ~v14 v15
  = du_walk'45'run_626 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15
du_walk'45'run_626 ::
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
du_walk'45'run_626 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_fold_1986
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
         (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
            (coe v0) (coe v6) (coe (0 :: Integer))))
      (coe
         (\ v13 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
      (coe
         (\ v13 ->
            coe
              du_mt'45'layIn_466 (coe v0) (coe v6) (coe v9) (coe (0 :: Integer))
              (coe v13) (coe (\ v14 v15 -> v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun.walk-runB
d_walk'45'runB_676 ::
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
d_walk'45'runB_676 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 ~v13
                   ~v14 v15
  = du_walk'45'runB_676 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v15
du_walk'45'runB_676 ::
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
du_walk'45'runB_676 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_foldB_2486
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
         (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
            (coe v0) (coe v6) (coe (0 :: Integer))))
      (coe
         du_layInSymsS_514 (coe v0) (coe v6) (coe v9) (coe (0 :: Integer)))
      (coe
         (\ v13 ->
            coe
              du_mt'45'layInS_554 (coe v0) (coe v6) (coe v9) (coe (0 :: Integer))
              (coe v13) (coe (\ v14 v15 -> v15))))
      (coe v12)
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun.walk-node-mt
d_walk'45'node'45'mt_738 ::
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
d_walk'45'node'45'mt_738 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12
                         ~v13 ~v14 v15 ~v16 v17 v18
  = du_walk'45'node'45'mt_738
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v15 v17 v18
du_walk'45'node'45'mt_738 ::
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
du_walk'45'node'45'mt_738 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                          v13 v14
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
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                  (coe v0) (coe v6) (coe (0 :: Integer)))))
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
                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                        (coe v0) (coe v6) (coe (0 :: Integer))))
                  (coe
                     (\ v15 ->
                        coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                  (coe
                     (\ v15 ->
                        coe
                          du_mt'45'layIn_466 (coe v0) (coe v6) (coe v9) (coe (0 :: Integer))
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
                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                     (coe v0) (coe v6) (coe (0 :: Integer))))
               (coe
                  (\ v15 ->
                     coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
               (coe
                  (\ v15 ->
                     coe
                       du_mt'45'layIn_466 (coe v0) (coe v6) (coe v9) (coe (0 :: Integer))
                       (coe v15) (coe (\ v16 v17 -> v17))))
               (coe v12) (coe v6) (coe v9) (coe v13) (coe v14)))
         erased
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
            (coe v5) (coe v12))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
            (coe
               du_mt'45'layIn_466 (coe v0) (coe v6) (coe v9) (coe (0 :: Integer))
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
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                           (coe v0) (coe v6) (coe (0 :: Integer))))
                     (coe
                        (\ v15 ->
                           coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520))
                     (coe
                        (\ v15 ->
                           coe
                             du_mt'45'layIn_466 (coe v0) (coe v6) (coe v9) (coe (0 :: Integer))
                             (coe v15) (coe (\ v16 v17 -> v17))))
                     (coe v12) (coe v6) (coe v9) (coe v13) (coe v14)))
               (coe (\ v15 v16 -> v16)))))
