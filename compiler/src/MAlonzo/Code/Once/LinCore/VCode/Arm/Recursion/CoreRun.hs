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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Membership.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Events.FreeMonoid
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Events.Spends
import qualified MAlonzo.Code.Once.LinCore.Events.Total
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Defs
d_Defs_52 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Hold
d_Hold_64 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.LF
d_LF_78 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.LF∙
d_LF'8729'_80 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_80 ~v0 ~v1 ~v2 = du_LF'8729'_80
du_LF'8729'_80 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_80
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.LTy
d_LTy_84 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Tm
d_Tm_114 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.foldPick
d_foldPick_178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LoopL_1794
d_foldPick_178 ~v0 ~v1 ~v2 = du_foldPick_178
du_foldPick_178 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LoopL_1794
du_foldPick_178
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_foldPick_1902
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.lentOn
d_lentOn_310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool
d_lentOn_310 ~v0 ~v1 ~v2 = du_lentOn_310
du_lentOn_310 :: Bool
du_lentOn_310
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.shapeF
d_shapeF_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_420 ~v0 ~v1 ~v2 = du_shapeF_420
du_shapeF_420 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_420
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.⟦_⟧
d_'10214'_'10215'_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_'10214'_'10215'_454 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.SV
d_SV_784 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.envOf
d_envOf_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_envOf_786 ~v0 ~v1 ~v2 = du_envOf_786
du_envOf_786 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_envOf_786
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.normal
d_normal_788 ::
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
d_normal_788 v0 ~v1 ~v2 = du_normal_788 v0
du_normal_788 ::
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
du_normal_788 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Asg
d_Asg_830 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Asg₀
d_Asg'8320'_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Asg'8320'_834 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Mt
d_Mt_836 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.NoFn
d_NoFn_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 -> ()
d_NoFn_838 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Asg.at
d_at_862 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> ()
d_at_862 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Asg.cl
d_cl_864 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Total.T__'126'__1866 ->
  AgdaAny -> AgdaAny
d_cl_864 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_cl_1256 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.MV
d_MV_920 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Trace
d_Trace_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Trace_922 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Run
d_Run_958 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RunMap
d_RunMap_960 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RunMapB
d_RunMapB_962 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.ios
d_ios_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
d_ios_984 ~v0 ~v1 ~v2 = du_ios_984
du_ios_984 ::
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
du_ios_984
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_ios_3430
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.PlainM
d_PlainM_1076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 -> ()
d_PlainM_1076 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.PlainMB
d_PlainMB_1078 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMapB_2130 -> ()
d_PlainMB_1078 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.roundsM
d_roundsM_1084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 -> Integer
d_roundsM_1084 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Events.Spends.d_roundsM_678 (coe v0)
      (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.roundsMB
d_roundsMB_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMapB_2130 ->
  Integer
d_roundsMB_1086 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                v15
  = coe
      MAlonzo.Code.Once.LinCore.Events.Spends.du_roundsMB_706 (coe v0)
      (coe v1) (coe v2) v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Recursion
d_Recursion_1090 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.answer
d_answer_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_answer_1094 v0 ~v1 ~v2 = du_answer_1094 v0
du_answer_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_answer_1094 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_answer_872
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.recursion?
d_recursion'63'_1098 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_842
d_recursion'63'_1098 v0 ~v1 ~v2 = du_recursion'63'_1098 v0
du_recursion'63'_1098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_842
du_recursion'63'_1098 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_992
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.widthOf
d_widthOf_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Maybe Integer
d_widthOf_1100 ~v0 ~v1 ~v2 = du_widthOf_1100
du_widthOf_1100 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Maybe Integer
du_widthOf_1100
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.du_widthOf_858
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Layer.layer
d_layer_1104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layer_1104 v0 ~v1 ~v2 = du_layer_1104 v0
du_layer_1104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layer_1104 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Recursion.nils
d_nils_1108 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_842 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_nils_1108 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_nils_852
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Recursion.nodes
d_nodes_1110 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_842 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_nodes_1110 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_nodes_854
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Recursion.width
d_width_1112 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_842 ->
  Integer
d_width_1112 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_width_850
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.flatL
d_flatL_1116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_flatL_1116 ~v0 ~v1 ~v2 = du_flatL_1116
du_flatL_1116 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_flatL_1116
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_904
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.kidsOf
d_kidsOf_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_1118 v0 ~v1 ~v2 = du_kidsOf_1118 v0
du_kidsOf_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_1118 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_890
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.layerOf
d_layerOf_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_layerOf_1122 v0 ~v1 ~v2 = du_layerOf_1122 v0
du_layerOf_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_layerOf_1122 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_914
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOut
d_RecOut_1130 ::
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
d_RecOut_1130 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW
d_RecOutW_1132 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15
  = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.nio
d_nio_1156 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_1156 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.n′
d_n'8242'_1158 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  Integer
d_n'8242'_1158 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.pl
d_pl_1160 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  AgdaAny
d_pl_1160 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_pl_1604
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.r0
d_r0_1162 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_1162 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.run
d_run_1164 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074
d_run_1164 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_run_1600
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.t
d_t_1166 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_1166 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_t_1598
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.w
d_w_1168 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_w_1168 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Words
d_Words_1170 a0 a1 a2 a3 = ()
data T_Words_1170
  = C_w'45'bt_1174 | C_w'45'pair_1180 T_Words_1170 T_Words_1170
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.bind-inv
d_bind'45'inv_1194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  () ->
  Maybe AgdaAny ->
  (AgdaAny -> Maybe AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bind'45'inv_1194 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8
  = du_bind'45'inv_1194 v5
du_bind'45'inv_1194 ::
  Maybe AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bind'45'inv_1194 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.bind-k
d_bind'45'k_1212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  () ->
  Maybe AgdaAny ->
  AgdaAny ->
  (AgdaAny -> Maybe AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bind'45'k_1212 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.∧₁
d_'8743''8321'_1222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8321'_1222 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.∧₂
d_'8743''8322'_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8322'_1230 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.words-of
d_words'45'of_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Words_1170
d_words'45'of_1238 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_words'45'of_1238 v3
du_words'45'of_1238 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_Words_1170
du_words'45'of_1238 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe
             C_w'45'pair_1180 (coe du_words'45'of_1238 (coe v1))
             (coe du_words'45'of_1238 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v1
        -> coe C_w'45'bt_1174
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Flat
d_Flat_1278 a0 a1 a2 a3 = ()
data T_Flat_1278
  = C_f'45'id_1280 | C_f'45'one_1282 | C_f'45'b_1286 |
    C_f'45'pair_1292 T_Flat_1278 T_Flat_1278
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.flat-of
d_flat'45'of_1296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Flat_1278
d_flat'45'of_1296 ~v0 ~v1 ~v2 v3 ~v4 = du_flat'45'of_1296 v3
du_flat'45'of_1296 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_Flat_1278
du_flat'45'of_1296 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe C_f'45'id_1280
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe C_f'45'one_1282
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v1
        -> coe C_f'45'b_1286
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v1 v2
        -> coe
             C_f'45'pair_1292 (coe du_flat'45'of_1296 (coe v1))
             (coe du_flat'45'of_1296 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Layered
d_Layered_1318 a0 a1 a2 a3 a4 = ()
newtype T_Layered_1318 = C_layered_1322 T_Flat_1278
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.layered-of
d_layered'45'of_1328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Layered_1318
d_layered'45'of_1328 v0 ~v1 ~v2 v3 v4 ~v5
  = du_layered'45'of_1328 v0 v3 v4
du_layered'45'of_1328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_Layered_1318
du_layered'45'of_1328 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
        -> coe
             seq (coe v3)
             (coe
                du_go_1344
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_904
                   (coe v4))
                (coe
                   ltInt (coe (1 :: Integer))
                   (coe
                      MAlonzo.Code.Data.List.Base.du_length_268
                      (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_890
                         (coe v0) (coe v4) (coe (0 :: Integer)))))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.go
d_go_1344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Layered_1318
d_go_1344 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11
  = du_go_1344 v6 v7 v8
du_go_1344 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_Layered_1318
du_go_1344 v0 v1 v2
  = coe
      seq (coe v0)
      (coe
         seq (coe v1)
         (coe C_layered_1322 (coe du_flat'45'of_1296 (coe v2))))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.pick-none
d_pick'45'none_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pick'45'none_1394 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Syms
d_Syms_1486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Syms_1486 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.atW
d_atW_1492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> AgdaAny -> ()
d_atW_1492 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.σS₀
d_σS'8320'_1504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> AgdaAny -> ()
d_σS'8320'_1504 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.σS
d_σS_1518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
d_σS_1518 ~v0 ~v1 ~v2 ~v3 = du_σS_1518
du_σS_1518 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
du_σS_1518
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_erAsg_1264
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.noS
d_noS_1524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_noS_1524 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.ansSyms
d_ansSyms_1532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_ansSyms_1532 v0 ~v1 ~v2 v3 v4 v5 v6
  = du_ansSyms_1532 v0 v3 v4 v5 v6
du_ansSyms_1532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_ansSyms_1532 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v5 v6
        -> case coe v2 of
             C_w'45'pair_1180 v9 v10
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v13 v14
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe du_ansSyms_1532 (coe v0) (coe v5) (coe v9) (coe v3) (coe v13))
                           (coe
                              du_ansSyms_1532 (coe v0) (coe v6) (coe v10)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_answer_872
                                    (coe v0) (coe v5) (coe v3)))
                              (coe v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v5
        -> coe
             seq (coe v2)
             (case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v7
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v7)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.layerSyms
d_layerSyms_1558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layerSyms_1558 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_layerSyms_1558 v0 v3 v4 v5 v6 v7 v8 v9
du_layerSyms_1558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layerSyms_1558 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      C_f'45'id_1280
        -> coe du_ansSyms_1532 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
      C_f'45'one_1282 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_f'45'b_1286
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v9
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v11
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v11)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_f'45'pair_1292 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v12 v13
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v16 v17
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_layerSyms_1558 (coe v0) (coe v1) (coe v2) (coe v12) (coe v10)
                              (coe v5) (coe v6) (coe v16))
                           (coe
                              du_layerSyms_1558 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                       (coe v0) (coe v1) (coe v12) (coe v5) (coe v6))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                       (coe v0) (coe v1) (coe v12) (coe v5) (coe v6))))
                              (coe v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.⊆ˡ
d_'8838''737'_1616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_'8838''737'_1616 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_'8838''737'_1616 v3 v6 v7 v8
du_'8838''737'_1616 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_'8838''737'_1616 v0 v1 v2 v3
  = coe
      v1 v2
      (coe
         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''737'_194
         v0 v3)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.⊆ʳ
d_'8838''691'_1636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_'8838''691'_1636 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8
  = du_'8838''691'_1636 v3 v4 v6 v7 v8
du_'8838''691'_1636 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_'8838''691'_1636 v0 v1 v2 v3 v4
  = coe
      v2 v3
      (coe
         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''691'_200
         v0 v1 v4)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.mt-answer
d_mt'45'answer_1658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_mt'45'answer_1658 v0 ~v1 ~v2 v3 v4 v5 v6 ~v7 v8
  = du_mt'45'answer_1658 v0 v3 v4 v5 v6 v8
du_mt'45'answer_1658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_mt'45'answer_1658 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
        -> case coe v2 of
             C_w'45'pair_1180 v10 v11
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v14 v15
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (coe
                              du_mt'45'answer_1658 (coe v0) (coe v6) (coe v10) (coe v3) (coe v14)
                              (coe
                                 du_'8838''737'_1616
                                 (coe
                                    du_ansSyms_1532 (coe v0) (coe v6) (coe v10) (coe v3) (coe v14))
                                 (coe v5)))
                           (coe
                              du_mt'45'answer_1658 (coe v0) (coe v7) (coe v11)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_answer_872
                                    (coe v0) (coe v6) (coe v3)))
                              (coe v15)
                              (coe
                                 du_'8838''691'_1636
                                 (coe
                                    du_ansSyms_1532 (coe v0) (coe v6) (coe v10) (coe v3) (coe v14))
                                 (coe
                                    du_ansSyms_1532 (coe v0) (coe v7) (coe v11)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                       (coe
                                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_answer_872
                                          (coe v0) (coe v6) (coe v3)))
                                    (coe v15))
                                 (coe v5)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v6
        -> coe
             seq (coe v2)
             (case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v8
                  -> coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v8))
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                (coe
                                   v5
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                                         (coe v8)))
                                   (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased))
                                erased)))
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.mt-layer
d_mt'45'layer_1706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_mt'45'layer_1706 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11
  = du_mt'45'layer_1706 v0 v3 v4 v5 v6 v7 v8 v9 v11
du_mt'45'layer_1706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_mt'45'layer_1706 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v4 of
      C_f'45'id_1280
        -> coe
             du_mt'45'answer_1658 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
             (coe v8)
      C_f'45'one_1282
        -> coe
             seq (coe v7)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)
      C_f'45'b_1286
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v10
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v12
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10) (coe v12))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                    (coe
                                       v8
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10)
                                             (coe v12)))
                                       (coe
                                          MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46
                                          erased))
                                    erased)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_f'45'pair_1292 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v13 v14
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v17 v18
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (coe
                              du_mt'45'layer_1706 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                              (coe v5) (coe v6) (coe v17)
                              (coe
                                 du_'8838''737'_1616
                                 (coe
                                    du_layerSyms_1558 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                                    (coe v5) (coe v6) (coe v17))
                                 (coe v8)))
                           (coe
                              du_mt'45'layer_1706 (coe v0) (coe v1) (coe v2) (coe v14) (coe v12)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                       (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                       (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                              (coe v18)
                              (coe
                                 du_'8838''691'_1636
                                 (coe
                                    du_layerSyms_1558 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                                    (coe v5) (coe v6) (coe v17))
                                 (coe
                                    du_layerSyms_1558 (coe v0) (coe v1) (coe v2) (coe v14) (coe v12)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                             (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                             (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                                    (coe v18))
                                 (coe v8)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.nodeIn
d_nodeIn_1772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nodeIn_1772 v0 ~v1 ~v2 v3 v4 = du_nodeIn_1772 v0 v3 v4
du_nodeIn_1772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nodeIn_1772 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
         (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
               (coe v0) (coe v2) (coe (0 :: Integer)))))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv
d_RecInv_1792 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
data T_RecInv_1792
  = C_rinv_1836 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
                T_Layered_1318 T_Words_1170
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.G
d_G_1822 ::
  T_RecInv_1792 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_G_1822 v0
  = case coe v0 of
      C_rinv_1836 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.L
d_L_1824 :: T_RecInv_1792 -> T_Layered_1318
d_L_1824 v0
  = case coe v0 of
      C_rinv_1836 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.wA
d_wA_1826 :: T_RecInv_1792 -> T_Words_1170
d_wA_1826 v0
  = case coe v0 of
      C_rinv_1836 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.z
d_z_1828 ::
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_1828 v0
  = case coe v0 of
      C_rinv_1836 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.c
d_c_1830 ::
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1830 v0
  = case coe v0 of
      C_rinv_1836 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.nilS
d_nilS_1832 ::
  T_RecInv_1792 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1832 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.nodeS
d_nodeS_1834 ::
  T_RecInv_1792 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeS_1834 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.rec-inv
d_rec'45'inv_1854 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_RecInv_1792
d_rec'45'inv_1854 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 ~v10 ~v11
  = du_rec'45'inv_1854 v0 v3 v4 v5 v6 v7 v8 v9
du_rec'45'inv_1854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RecInv_1792
du_rec'45'inv_1854 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      C_rinv_1836
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_bind'45'inv_1194
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_914
               (coe v0) (coe v4))))
      (coe
         du_layered'45'of_1328 (coe v0) (coe v4)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               du_bind'45'inv_1194
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_914
                  (coe v0) (coe v4)))))
      (coe du_words'45'of_1238 (coe v6))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_bind'45'inv_1194
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
               (coe v1) (coe v3) (coe v5) (coe v6) (coe v2) (coe v7)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v3))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_bind'45'inv_1194
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
               (coe v1) (coe v3) (coe v5) (coe v6) (coe v2) (coe v7)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v3))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                  (coe
                     du_nodeIn_1772 (coe v0) (coe v6)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_bind'45'inv_1194
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_914
                              (coe v0) (coe v4)))))))))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.F
d_F_1922 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Flat_1278 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_F_1922 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_F_1922 v2
du_F_1922 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_F_1922 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut
d_MapOut_1930 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
              a16 a17 a18 a19 a20
  = ()
data T_MapOut_1930
  = C_mout_1966 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                Integer [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
                MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 AgdaAny
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.y
d_y_1952 ::
  T_MapOut_1930 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_y_1952 v0
  = case coe v0 of
      C_mout_1966 v1 v2 v3 v4 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.n′
d_n'8242'_1954 :: T_MapOut_1930 -> Integer
d_n'8242'_1954 v0
  = case coe v0 of
      C_mout_1966 v1 v2 v3 v4 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.t
d_t_1956 ::
  T_MapOut_1930 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_1956 v0
  = case coe v0 of
      C_mout_1966 v1 v2 v3 v4 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.rm
d_rm_1958 ::
  T_MapOut_1930 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110
d_rm_1958 v0
  = case coe v0 of
      C_mout_1966 v1 v2 v3 v4 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.nio
d_nio_1960 ::
  T_MapOut_1930 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_1960 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.pl
d_pl_1962 :: T_MapOut_1930 -> AgdaAny
d_pl_1962 v0
  = case coe v0 of
      C_mout_1966 v1 v2 v3 v4 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.r0
d_r0_1964 ::
  T_MapOut_1930 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_1964 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.a₀
d_a'8320'_1968 ::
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
  T_Flat_1278 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_1968 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_a'8320'_1968 v0 v6
du_a'8320'_1968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_1968 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
         (coe v0) (coe v1) (coe (0 :: Integer)))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.fold
d_fold_1974 ::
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
  T_Flat_1278 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_fold_1974 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 v14 ~v15
            ~v16 v17 v18 v19
  = du_fold_1974
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v17 v18 v19
du_fold_1974 ::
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
  T_Flat_1278 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_fold_1974 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v18 v19
        -> case coe v19 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v22
               -> coe
                    seq (coe v22)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.C_rout_1608
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
                                (coe v7))
                             v7 v9
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                             v12 v14
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             v16 erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe v5) (coe v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
                                (coe v7))
                             v7 v9
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                             v12 v14
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             v16 erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe v5) (coe v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cataTrace_1308
                          (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_now_1302)
                          (coe v18)
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                   v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))
                                      (coe v7))
                                   v7 v9
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                   v12 v14
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v16 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe v5) (coe v14))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                   v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))
                                      (coe v7))
                                   v7 v9
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                   v12 v14
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v16 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe v5) (coe v14))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)))))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                v12 v14
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v16 erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata_2336
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             (coe v16))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                v12 v14
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v16 erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                          (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_now_1302)
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inl_2602
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
                                (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'one_2572)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                             (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_run_1918
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                   v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))
                                      (coe v7))
                                   v7 v9
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                   v12 v14
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v16 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe v5) (coe v14))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_pl_1924
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                   v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))
                                      (coe v7))
                                   v7 v9
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                   v12 v14
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v16 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe v5) (coe v14))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)))))))
             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.C_rout_1608
                    (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                          v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
                             (coe v7))
                          v7 v9
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v5))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                             (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                          v13 v14
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_1952
                                (coe
                                   du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16))))
                          (d_n'8242'_1954
                             (coe
                                du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
                          erased
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                             (coe v5) (coe v14))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                             (coe
                                du_mt'45'layer_1706 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
                                (coe (0 :: Integer)) (coe du_a'8320'_1968 (coe v0) (coe v6))
                                (coe
                                   d_y_1952
                                   (coe
                                      du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
                                (coe (\ v23 v24 -> v24))))))
                    (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                          v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
                             (coe v7))
                          v7 v9
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v5))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                             (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                          v13 v14
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_1952
                                (coe
                                   du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16))))
                          (d_n'8242'_1954
                             (coe
                                du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
                          erased
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                             (coe v5) (coe v14))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                             (coe
                                du_mt'45'layer_1706 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
                                (coe (0 :: Integer)) (coe du_a'8320'_1968 (coe v0) (coe v6))
                                (coe
                                   d_y_1952
                                   (coe
                                      du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
                                (coe (\ v23 v24 -> v24))))))
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cataTrace_1308
                       (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_now_1302)
                       (coe v18)
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                   (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                                v13 v14
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_1952
                                      (coe
                                         du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16))))
                                (d_n'8242'_1954
                                   (coe
                                      du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
                                erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      du_mt'45'layer_1706 (coe v0) (coe v7) (coe v11) (coe v6)
                                      (coe v10) (coe (0 :: Integer))
                                      (coe du_a'8320'_1968 (coe v0) (coe v6))
                                      (coe
                                         d_y_1952
                                         (coe
                                            du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v6) (coe v10) (coe v22) (coe v16)))
                                      (coe (\ v23 v24 -> v24))))))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                   (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                                v13 v14
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_1952
                                      (coe
                                         du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16))))
                                (d_n'8242'_1954
                                   (coe
                                      du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
                                erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      du_mt'45'layer_1706 (coe v0) (coe v7) (coe v11) (coe v6)
                                      (coe v10) (coe (0 :: Integer))
                                      (coe du_a'8320'_1968 (coe v0) (coe v6))
                                      (coe
                                         d_y_1952
                                         (coe
                                            du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v6) (coe v10) (coe v22) (coe v16)))
                                      (coe (\ v23 v24 -> v24)))))))
                       (coe
                          d_t_1956
                          (coe
                             du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
                                (coe v7))
                             v7 v9
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                             v13 v14
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_1952
                                   (coe
                                      du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16))))
                             (d_n'8242'_1954
                                (coe
                                   du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))
                             erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe v5) (coe v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   du_mt'45'layer_1706 (coe v0) (coe v7) (coe v11) (coe v6)
                                   (coe v10) (coe (0 :: Integer))
                                   (coe du_a'8320'_1968 (coe v0) (coe v6))
                                   (coe
                                      d_y_1952
                                      (coe
                                         du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16)))
                                   (coe (\ v23 v24 -> v24)))))))
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata_2336
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_1952
                                (coe
                                   du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16))))
                          (coe
                             d_n'8242'_1954
                             (coe
                                du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16))))
                       (d_t_1956
                          (coe
                             du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
                                (coe v7))
                             v7 v9
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                             v13 v14
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_1952
                                   (coe
                                      du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16))))
                             (d_n'8242'_1954
                                (coe
                                   du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))
                             erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe v5) (coe v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   du_mt'45'layer_1706 (coe v0) (coe v7) (coe v11) (coe v6)
                                   (coe v10) (coe (0 :: Integer))
                                   (coe du_a'8320'_1968 (coe v0) (coe v6))
                                   (coe
                                      d_y_1952
                                      (coe
                                         du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16)))
                                   (coe (\ v23 v24 -> v24))))))
                       (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_now_1302)
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inr_2616
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                             (d_y_1952
                                (coe
                                   du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))
                             (d_rm_1958
                                (coe
                                   du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                          (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_run_1918
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                   (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                                v13 v14
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_1952
                                      (coe
                                         du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16))))
                                (d_n'8242'_1954
                                   (coe
                                      du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
                                erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      du_mt'45'layer_1706 (coe v0) (coe v7) (coe v11) (coe v6)
                                      (coe v10) (coe (0 :: Integer))
                                      (coe du_a'8320'_1968 (coe v0) (coe v6))
                                      (coe
                                         d_y_1952
                                         (coe
                                            du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v6) (coe v10) (coe v22) (coe v16)))
                                      (coe (\ v23 v24 -> v24))))))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             d_pl_1962
                             (coe
                                du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_pl_1924
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                   (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                                v13 v14
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_1952
                                      (coe
                                         du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16))))
                                (d_n'8242'_1954
                                   (coe
                                      du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
                                erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      du_mt'45'layer_1706 (coe v0) (coe v7) (coe v11) (coe v6)
                                      (coe v10) (coe (0 :: Integer))
                                      (coe du_a'8320'_1968 (coe v0) (coe v6))
                                      (coe
                                         d_y_1952
                                         (coe
                                            du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v6) (coe v10) (coe v22) (coe v16)))
                                      (coe (\ v23 v24 -> v24))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.mapL
d_mapL_1982 ::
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
  T_Flat_1278 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOut_1930
d_mapL_1982 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 v14 ~v15
            ~v16 v17 v18 v19 v20 v21
  = du_mapL_1982
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v17 v18 v19 v20 v21
du_mapL_1982 ::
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
  T_Flat_1278 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOut_1930
du_mapL_1982 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16 v17 v18
  = case coe v16 of
      C_f'45'id_1280
        -> coe
             C_mout_1966
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
                (coe
                   du_fold_1974 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v17) (coe v18)))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
                (coe
                   du_fold_1974 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v17) (coe v18)))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_t_1598
                (coe
                   du_fold_1974 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v17) (coe v18)))
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'id_2566 v8
                (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_run_1600
                   (coe
                      du_fold_1974 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                      (coe v13) (coe v14) (coe v17) (coe v18))))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_pl_1604
                (coe
                   du_fold_1974 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v17) (coe v18)))
      C_f'45'one_1282
        -> coe
             C_mout_1966 v17 v18
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'one_2572)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_f'45'b_1286
        -> coe
             C_mout_1966 v17 v18
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'b_2580)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_f'45'pair_1292 v21 v22
        -> case coe v15 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v23 v24
               -> case coe v17 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v27 v28
                      -> coe
                           C_mout_1966
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                              (d_y_1952
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (d_y_1952
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                    (coe
                                       d_n'8242'_1954
                                       (coe
                                          du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v23)
                                          (coe v21) (coe v27) (coe v18))))))
                           (d_n'8242'_1954
                              (coe
                                 du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                 (coe
                                    d_n'8242'_1954
                                    (coe
                                       du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v23) (coe v21)
                                       (coe v27) (coe v18)))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 d_t_1956
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (coe
                                 d_t_1956
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                    (coe
                                       d_n'8242'_1954
                                       (coe
                                          du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v23)
                                          (coe v21) (coe v27) (coe v18))))))
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'pair_2640
                              (coe
                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                 (coe
                                    d_y_1952
                                    (coe
                                       du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v23) (coe v21)
                                       (coe v27) (coe v18)))
                                 (coe
                                    d_n'8242'_1954
                                    (coe
                                       du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v23) (coe v21)
                                       (coe v27) (coe v18))))
                              (d_t_1956
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (d_t_1956
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                    (coe
                                       d_n'8242'_1954
                                       (coe
                                          du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v23)
                                          (coe v21) (coe v27) (coe v18)))))
                              (d_rm_1958
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                                    (d_y_1952
                                       (coe
                                          du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v24)
                                          (coe v22) (coe v28)
                                          (coe
                                             d_n'8242'_1954
                                             (coe
                                                du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                                                (coe v14) (coe v23) (coe v21) (coe v27)
                                                (coe v18)))))
                                    (d_rm_1958
                                       (coe
                                          du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v24)
                                          (coe v22) (coe v28)
                                          (coe
                                             d_n'8242'_1954
                                             (coe
                                                du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                                                (coe v14) (coe v23) (coe v21) (coe v27)
                                                (coe v18))))))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 d_pl_1962
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (coe
                                 d_pl_1962
                                 (coe
                                    du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                    (coe
                                       d_n'8242'_1954
                                       (coe
                                          du_mapL_1982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v23)
                                          (coe v21) (coe v27) (coe v18))))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.rec-run
d_rec'45'run_2052 ::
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
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_rec'45'run_2052 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9 v10 v11
  = du_rec'45'run_2052 v0 v1 v2 v3 v4 v5 v7 v8 v9 v10 v11
du_rec'45'run_2052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_rec'45'run_2052 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      C_rinv_1836 v11 v12 v13 v14 v15
        -> case coe v12 of
             C_layered_1322 v19
               -> coe
                    du_fold_1974 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                    (coe v11) (coe v6) (coe v7) (coe v8) (coe v19) (coe v13) (coe v14)
                    (coe v15) (coe v10)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.nil-mt
d_nil'45'mt_2094 ::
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
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_nil'45'mt_2094 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 ~v12 v13
  = du_nil'45'mt_2094 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v13
du_nil'45'mt_2094 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_nil'45'mt_2094 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v9 of
      C_rinv_1836 v12 v13 v14 v15 v16
        -> coe
             seq (coe v13)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_mt_1920
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                   v0 v1 v2 (coe du_σS_1518) v3 v4 v5
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
                      (coe v7))
                   v7 v8
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v5))
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                      (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                   v15 v10
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                   v11 erased
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                      (coe v5) (coe v10))
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.layerSymsS
d_layerSymsS_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layerSymsS_2122 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_layerSymsS_2122 v0 v3 v4 v5 v6 v7 v8 v9
du_layerSymsS_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layerSymsS_2122 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      C_f'45'id_1280
        -> coe du_ansSyms_1532 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
      C_f'45'one_1282 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_f'45'b_1286
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v9
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v11
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v11)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_f'45'pair_1292 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v12 v13
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v16 v17
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_layerSymsS_2122 (coe v0) (coe v1) (coe v2) (coe v12) (coe v10)
                              (coe v5) (coe v6) (coe v16))
                           (coe
                              du_layerSymsS_2122 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                       (coe v0) (coe v1) (coe v12) (coe v5) (coe v6))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                       (coe v0) (coe v1) (coe v12) (coe v5) (coe v6))))
                              (coe v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.mt-layerS
d_mt'45'layerS_2188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_mt'45'layerS_2188 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11
  = du_mt'45'layerS_2188 v0 v3 v4 v5 v6 v7 v8 v9 v11
du_mt'45'layerS_2188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_mt'45'layerS_2188 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v4 of
      C_f'45'id_1280
        -> coe
             du_mt'45'answer_1658 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
             (coe v8)
      C_f'45'one_1282
        -> coe
             seq (coe v7)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)
      C_f'45'b_1286
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v10
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v12
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10) (coe v12))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                    (coe
                                       v8
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10)
                                             (coe v12)))
                                       (coe
                                          MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46
                                          erased))
                                    erased)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_f'45'pair_1292 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v13 v14
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v17 v18
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (coe
                              du_mt'45'layerS_2188 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                              (coe v5) (coe v6) (coe v17)
                              (coe
                                 du_'8838''737'_1616
                                 (coe
                                    du_layerSymsS_2122 (coe v0) (coe v1) (coe v2) (coe v13)
                                    (coe v11) (coe v5) (coe v6) (coe v17))
                                 (coe v8)))
                           (coe
                              du_mt'45'layerS_2188 (coe v0) (coe v1) (coe v2) (coe v14) (coe v12)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                       (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                       (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                              (coe v18)
                              (coe
                                 du_'8838''691'_1636
                                 (coe
                                    du_layerSymsS_2122 (coe v0) (coe v1) (coe v2) (coe v13)
                                    (coe v11) (coe v5) (coe v6) (coe v17))
                                 (coe
                                    du_layerSymsS_2122 (coe v0) (coe v1) (coe v2) (coe v14)
                                    (coe v12)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                             (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
                                             (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                                    (coe v18))
                                 (coe v8)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.F
d_F_2282 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Flat_1278 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_F_2282 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_F_2282 v2
du_F_2282 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_F_2282 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB
d_MapOutB_2290 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15 a16 a17 a18 a19 a20
  = ()
data T_MapOutB_2290
  = C_moutB_2326 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                 Integer [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
                 MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMapB_2130 AgdaAny
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.y
d_y_2312 ::
  T_MapOutB_2290 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_y_2312 v0
  = case coe v0 of
      C_moutB_2326 v1 v2 v3 v4 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.n′
d_n'8242'_2314 :: T_MapOutB_2290 -> Integer
d_n'8242'_2314 v0
  = case coe v0 of
      C_moutB_2326 v1 v2 v3 v4 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.t
d_t_2316 ::
  T_MapOutB_2290 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_2316 v0
  = case coe v0 of
      C_moutB_2326 v1 v2 v3 v4 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.rm
d_rm_2318 ::
  T_MapOutB_2290 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMapB_2130
d_rm_2318 v0
  = case coe v0 of
      C_moutB_2326 v1 v2 v3 v4 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.nio
d_nio_2320 ::
  T_MapOutB_2290 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_2320 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.pl
d_pl_2322 :: T_MapOutB_2290 -> AgdaAny
d_pl_2322 v0
  = case coe v0 of
      C_moutB_2326 v1 v2 v3 v4 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.r0
d_r0_2324 ::
  T_MapOutB_2290 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_2324 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.a₀
d_a'8320'_2328 ::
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
  T_Flat_1278 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_2328 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_a'8320'_2328 v0 v6
du_a'8320'_2328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_2328 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
         (coe v0) (coe v1) (coe (0 :: Integer)))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.foldB
d_foldB_2334 ::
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
  T_Flat_1278 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_foldB_2334 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13 v14
             ~v15 ~v16 v17 v18 v19
  = du_foldB_2334
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v17 v18 v19
du_foldB_2334 ::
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
  T_Flat_1278 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_foldB_2334 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
              v16
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v18 v19
        -> case coe v19 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v22
               -> coe
                    seq (coe v22)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.C_rout_1608
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))))
                                (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6)))
                                (coe v7))
                             v7 v9
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5)))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                             v12
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v14)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             v16 erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))))
                                (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6)))
                                (coe v7))
                             v7 v9
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5)))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                             v12
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v14)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             v16 erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6)))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6)))))
                                      (coe v5)))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                v12
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v14)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v16 erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6)))))
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                      v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'bcata_2396
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             (coe v16))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6)))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6)))))
                                      (coe v5)))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                v12
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v14)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v16 erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6)))))
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                      v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inl_2704
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
                                (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'one_2674)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                             (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_run_1918
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                   v0 v1 v2 (coe du_σS_1518) v3 v4
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6))))
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6)))
                                      (coe v7))
                                   v7 v9
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                               (coe v6)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                     (coe v6)))))
                                         (coe v5)))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                   v12
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                      v14)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v16 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                               (coe v6)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                     (coe v6)))))
                                         (coe v5))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                            (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                         v14))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_pl_1924
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6)))
                                   (coe v7))
                                v7 v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6)))))
                                      (coe v5)))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                v12
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v14)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v16 erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6)))))
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                      v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))))
             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.C_rout_1608
                    (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                          v0 v1 v2 (coe du_σS_1518) v3 v4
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
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))))
                             (coe v5))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6)))
                             (coe v7))
                          v7 v9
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
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6)))))
                                (coe v5)))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                             (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                          v13
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_2312
                                (coe
                                   du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16))))
                          (d_n'8242'_2314
                             (coe
                                du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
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
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6)))))
                                (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                             (coe
                                du_mt'45'layerS_2188 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
                                (coe (0 :: Integer)) (coe du_a'8320'_2328 (coe v0) (coe v6))
                                (coe
                                   d_y_2312
                                   (coe
                                      du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
                                (coe (\ v23 v24 -> v24))))))
                    (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                          v0 v1 v2 (coe du_σS_1518) v3 v4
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
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))))
                             (coe v5))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6)))
                             (coe v7))
                          v7 v9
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
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6)))))
                                (coe v5)))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                             (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                          v13
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_2312
                                (coe
                                   du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16))))
                          (d_n'8242'_2314
                             (coe
                                du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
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
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6)))))
                                (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                             (coe
                                du_mt'45'layerS_2188 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
                                (coe (0 :: Integer)) (coe du_a'8320'_2328 (coe v0) (coe v6))
                                (coe
                                   d_y_2312
                                   (coe
                                      du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
                                (coe (\ v23 v24 -> v24))))))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          d_t_2316
                          (coe
                             du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))))
                                (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6)))
                                (coe v7))
                             v7 v9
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
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5)))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                             v13
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_2312
                                   (coe
                                      du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16))))
                             (d_n'8242'_2314
                                (coe
                                   du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))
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
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   du_mt'45'layerS_2188 (coe v0) (coe v7) (coe v11) (coe v6)
                                   (coe v10) (coe (0 :: Integer))
                                   (coe du_a'8320'_2328 (coe v0) (coe v6))
                                   (coe
                                      d_y_2312
                                      (coe
                                         du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16)))
                                   (coe (\ v23 v24 -> v24)))))))
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'bcata_2396
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_2312
                                (coe
                                   du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16))))
                          (coe
                             d_n'8242'_2314
                             (coe
                                du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16))))
                       (d_t_2316
                          (coe
                             du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))))
                                (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6)))
                                (coe v7))
                             v7 v9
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
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5)))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                             v13
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_2312
                                   (coe
                                      du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16))))
                             (d_n'8242'_2314
                                (coe
                                   du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))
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
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   du_mt'45'layerS_2188 (coe v0) (coe v7) (coe v11) (coe v6)
                                   (coe v10) (coe (0 :: Integer))
                                   (coe du_a'8320'_2328 (coe v0) (coe v6))
                                   (coe
                                      d_y_2312
                                      (coe
                                         du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16)))
                                   (coe (\ v23 v24 -> v24))))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inr_2718
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                             (d_y_2312
                                (coe
                                   du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))
                             (d_rm_2318
                                (coe
                                   du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                          (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_run_1918
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1518) v3 v4
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe v6))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6)))
                                   (coe v7))
                                v7 v9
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
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6)))))
                                      (coe v5)))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                   (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                                v13
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_2312
                                      (coe
                                         du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16))))
                                (d_n'8242'_2314
                                   (coe
                                      du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16)))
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
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe v6)))))
                                      (coe v5))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22)
                                      v14))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      du_mt'45'layerS_2188 (coe v0) (coe v7) (coe v11) (coe v6)
                                      (coe v10) (coe (0 :: Integer))
                                      (coe du_a'8320'_2328 (coe v0) (coe v6))
                                      (coe
                                         d_y_2312
                                         (coe
                                            du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v6) (coe v10) (coe v22) (coe v16)))
                                      (coe (\ v23 v24 -> v24))))))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          d_pl_2322
                          (coe
                             du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v6) (coe v10) (coe v22) (coe v16)))
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_pl_1924
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1518) v3 v4
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe v6))))
                                (coe v5))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v6)))
                                (coe v7))
                             v7 v9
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
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5)))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                (coe du_nodeIn_1772 (coe v0) (coe v7) (coe v6)))
                             v13
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_2312
                                   (coe
                                      du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                      (coe v22) (coe v16))))
                             (d_n'8242'_2314
                                (coe
                                   du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v6) (coe v10) (coe v22)
                                   (coe v16)))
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
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe v6)))))
                                   (coe v5))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v22) v14))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   du_mt'45'layerS_2188 (coe v0) (coe v7) (coe v11) (coe v6)
                                   (coe v10) (coe (0 :: Integer))
                                   (coe du_a'8320'_2328 (coe v0) (coe v6))
                                   (coe
                                      d_y_2312
                                      (coe
                                         du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v6) (coe v10)
                                         (coe v22) (coe v16)))
                                   (coe (\ v23 v24 -> v24)))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.mapLB
d_mapLB_2342 ::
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
  T_Flat_1278 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOutB_2290
d_mapLB_2342 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13 v14
             ~v15 ~v16 v17 v18 v19 v20 v21
  = du_mapLB_2342
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v17 v18 v19 v20 v21
du_mapLB_2342 ::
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
  T_Flat_1278 ->
  T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOutB_2290
du_mapLB_2342 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
              v16 v17 v18
  = case coe v16 of
      C_f'45'id_1280
        -> coe
             C_moutB_2326
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
                (coe
                   du_foldB_2334 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v17) (coe v18)))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
                (coe
                   du_foldB_2334 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v17) (coe v18)))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_t_1598
                (coe
                   du_foldB_2334 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v17) (coe v18)))
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'id_2668 v8
                (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_run_1600
                   (coe
                      du_foldB_2334 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                      (coe v13) (coe v14) (coe v17) (coe v18))))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_pl_1604
                (coe
                   du_foldB_2334 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v17) (coe v18)))
      C_f'45'one_1282
        -> coe
             C_moutB_2326 (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
             v18 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'one_2674)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_f'45'b_1286
        -> coe
             C_moutB_2326 v17 v18
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'b_2682)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_f'45'pair_1292 v21 v22
        -> case coe v15 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v23 v24
               -> case coe v17 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v27 v28
                      -> coe
                           C_moutB_2326
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                              (d_y_2312
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (d_y_2312
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                    (coe
                                       d_n'8242'_2314
                                       (coe
                                          du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v23)
                                          (coe v21) (coe v27) (coe v18))))))
                           (d_n'8242'_2314
                              (coe
                                 du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                 (coe
                                    d_n'8242'_2314
                                    (coe
                                       du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v23) (coe v21)
                                       (coe v27) (coe v18)))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 d_t_2316
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (coe
                                 d_t_2316
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                    (coe
                                       d_n'8242'_2314
                                       (coe
                                          du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v23)
                                          (coe v21) (coe v27) (coe v18))))))
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'pair_2742
                              (coe
                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                 (coe
                                    d_y_2312
                                    (coe
                                       du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v23) (coe v21)
                                       (coe v27) (coe v18)))
                                 (coe
                                    d_n'8242'_2314
                                    (coe
                                       du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v23) (coe v21)
                                       (coe v27) (coe v18))))
                              (d_t_2316
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (d_t_2316
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                    (coe
                                       d_n'8242'_2314
                                       (coe
                                          du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v23)
                                          (coe v21) (coe v27) (coe v18)))))
                              (d_rm_2318
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                                    (d_y_2312
                                       (coe
                                          du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v24)
                                          (coe v22) (coe v28)
                                          (coe
                                             d_n'8242'_2314
                                             (coe
                                                du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                                                (coe v14) (coe v23) (coe v21) (coe v27)
                                                (coe v18)))))
                                    (d_rm_2318
                                       (coe
                                          du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v24)
                                          (coe v22) (coe v28)
                                          (coe
                                             d_n'8242'_2314
                                             (coe
                                                du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                                                (coe v14) (coe v23) (coe v21) (coe v27)
                                                (coe v18))))))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 d_pl_2322
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v23) (coe v21) (coe v27)
                                    (coe v18)))
                              (coe
                                 d_pl_2322
                                 (coe
                                    du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v24) (coe v22) (coe v28)
                                    (coe
                                       d_n'8242'_2314
                                       (coe
                                          du_mapLB_2342 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v23)
                                          (coe v21) (coe v27) (coe v18))))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.rec-runB
d_rec'45'runB_2414 ::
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
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_rec'45'runB_2414 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 ~v9 v10 v11 v12
  = du_rec'45'runB_2414 v0 v1 v2 v3 v4 v5 v7 v8 v10 v11 v12
du_rec'45'runB_2414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_rec'45'runB_2414 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      C_rinv_1836 v11 v12 v13 v14 v15
        -> case coe v12 of
             C_layered_1322 v19
               -> coe
                    du_foldB_2334 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                    (coe v11) (coe v6) (coe v7) (coe v8) (coe v19) (coe v13) (coe v14)
                    (coe v15) (coe v10)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.runB-at
d_runB'45'at_2458 ::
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
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_runB'45'at_2458 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 ~v9 v10 v11 v12 v13
                  v14
  = du_runB'45'at_2458 v0 v1 v2 v3 v4 v5 v7 v8 v10 v11 v12 v13 v14
du_runB'45'at_2458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_runB'45'at_2458 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v10 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v15 v16
        -> coe
             seq (coe v11)
             (coe du_rec'45'runB_2414 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v16 v15 v12)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.nil-mtB
d_nil'45'mtB_2500 ::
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
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_nil'45'mtB_2500 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11 v12 ~v13
                  v14
  = du_nil'45'mtB_2500 v0 v1 v2 v3 v4 v5 v6 v7 v10 v11 v12 v14
du_nil'45'mtB_2500 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RecInv_1792 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_nil'45'mtB_2500 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v9 of
      C_rinv_1836 v12 v13 v14 v15 v16
        -> coe
             seq (coe v13)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_mt_1920
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                   v0 v1 v2 (coe du_σS_1518) v3 v4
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
                      (coe v7))
                   v7 v8
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                     (coe v6)))))
                         (coe v5)))
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                      (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                   v15
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                      v10)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                   v11 erased
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                     (coe v6)))))
                         (coe v5))
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                            (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                         v10))
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Outcome
d_Outcome_3689 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Then
d_Then_3691 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.When
d_When_3693 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Fmap
d_Fmap_3695 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
