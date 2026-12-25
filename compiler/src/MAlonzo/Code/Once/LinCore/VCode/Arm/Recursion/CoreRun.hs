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
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_answer_898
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
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864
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
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864
du_recursion'63'_1098 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_1160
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
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.du_widthOf_884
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
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Recursion.given
d_given_1108 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Answer_858
d_given_1108 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_given_880
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Recursion.nils
d_nils_1110 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_nils_1110 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_nils_876
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Recursion.nodes
d_nodes_1112 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_nodes_1112 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_nodes_878
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.Recursion.width
d_width_1114 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  Integer
d_width_1114 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_width_874
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.flatL
d_flatL_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_flatL_1118 ~v0 ~v1 ~v2 = du_flatL_1118
du_flatL_1118 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_flatL_1118
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.kidsOf
d_kidsOf_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_1120 v0 ~v1 ~v2 = du_kidsOf_1120 v0
du_kidsOf_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_1120 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.layerOf
d_layerOf_1124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_layerOf_1124 v0 ~v1 ~v2 = du_layerOf_1124 v0
du_layerOf_1124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_layerOf_1124 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_906
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOut
d_RecOut_1132 ::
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
d_RecOut_1132 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW
d_RecOutW_1134 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15
  = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.nio
d_nio_1158 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_1158 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.n′
d_n'8242'_1160 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  Integer
d_n'8242'_1160 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.pl
d_pl_1162 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  AgdaAny
d_pl_1162 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_pl_1604
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.r0
d_r0_1164 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_1164 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.run
d_run_1166 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074
d_run_1166 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_run_1600
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.t
d_t_1168 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_1168 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_t_1598
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.RecOutW.w
d_w_1170 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_w_1170 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Words
d_Words_1172 a0 a1 a2 a3 = ()
data T_Words_1172
  = C_w'45'bt_1176 | C_w'45'pair_1182 T_Words_1172 T_Words_1172
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.bind-inv
d_bind'45'inv_1196 ::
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
d_bind'45'inv_1196 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8
  = du_bind'45'inv_1196 v5
du_bind'45'inv_1196 ::
  Maybe AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bind'45'inv_1196 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.bind-k
d_bind'45'k_1214 ::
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
d_bind'45'k_1214 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.∧₁
d_'8743''8321'_1224 ::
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
d_'8743''8321'_1224 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.∧₂
d_'8743''8322'_1232 ::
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
d_'8743''8322'_1232 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.words-of
d_words'45'of_1240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Words_1172
d_words'45'of_1240 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_words'45'of_1240 v3
du_words'45'of_1240 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_Words_1172
du_words'45'of_1240 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe
             C_w'45'pair_1182 (coe du_words'45'of_1240 (coe v1))
             (coe du_words'45'of_1240 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v1
        -> coe C_w'45'bt_1176
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Flat
d_Flat_1280 a0 a1 a2 a3 = ()
data T_Flat_1280
  = C_f'45'id_1282 | C_f'45'one_1284 | C_f'45'b_1288 |
    C_f'45'pair_1294 T_Flat_1280 T_Flat_1280
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.flat-of
d_flat'45'of_1298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Flat_1280
d_flat'45'of_1298 ~v0 ~v1 ~v2 v3 ~v4 = du_flat'45'of_1298 v3
du_flat'45'of_1298 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_Flat_1280
du_flat'45'of_1298 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe C_f'45'id_1282
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe C_f'45'one_1284
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v1
        -> coe C_f'45'b_1288
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v1 v2
        -> coe
             C_f'45'pair_1294 (coe du_flat'45'of_1298 (coe v1))
             (coe du_flat'45'of_1298 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Layered
d_Layered_1320 a0 a1 a2 a3 a4 = ()
newtype T_Layered_1320 = C_layered_1324 T_Flat_1280
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.layered-of
d_layered'45'of_1330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Layered_1320
d_layered'45'of_1330 v0 ~v1 ~v2 v3 v4 ~v5
  = du_layered'45'of_1330 v0 v3 v4
du_layered'45'of_1330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_Layered_1320
du_layered'45'of_1330 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
        -> coe
             seq (coe v3)
             (coe
                du_go_1346
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
                   (coe v4))
                (coe
                   ltInt (coe (1 :: Integer))
                   (coe
                      MAlonzo.Code.Data.List.Base.du_length_268
                      (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                         (coe v0) (coe v4) (coe (0 :: Integer)))))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun._.go
d_go_1346 ::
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Layered_1320
d_go_1346 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11
  = du_go_1346 v6 v7 v8
du_go_1346 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_Layered_1320
du_go_1346 v0 v1 v2
  = coe
      seq (coe v0)
      (coe
         seq (coe v1)
         (coe C_layered_1324 (coe du_flat'45'of_1298 (coe v2))))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.pick-none
d_pick'45'none_1396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pick'45'none_1396 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Syms
d_Syms_1488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Syms_1488 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.atW
d_atW_1494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> AgdaAny -> ()
d_atW_1494 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.σS₀
d_σS'8320'_1506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> AgdaAny -> ()
d_σS'8320'_1506 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.σS
d_σS_1520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
d_σS_1520 ~v0 ~v1 ~v2 ~v3 = du_σS_1520
du_σS_1520 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
du_σS_1520
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_erAsg_1264
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.noS
d_noS_1526 ::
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
d_noS_1526 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.ansSyms
d_ansSyms_1534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_ansSyms_1534 v0 ~v1 ~v2 v3 v4 v5 v6
  = du_ansSyms_1534 v0 v3 v4 v5 v6
du_ansSyms_1534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_ansSyms_1534 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v5 v6
        -> case coe v2 of
             C_w'45'pair_1182 v9 v10
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v13 v14
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe du_ansSyms_1534 (coe v0) (coe v5) (coe v9) (coe v3) (coe v13))
                           (coe
                              du_ansSyms_1534 (coe v0) (coe v6) (coe v10)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_answer_898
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
d_layerSyms_1560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layerSyms_1560 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_layerSyms_1560 v0 v3 v4 v5 v6 v7 v8 v9
du_layerSyms_1560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layerSyms_1560 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      C_f'45'id_1282
        -> coe du_ansSyms_1534 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
      C_f'45'one_1284 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_f'45'b_1288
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
      C_f'45'pair_1294 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v12 v13
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v16 v17
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_layerSyms_1560 (coe v0) (coe v1) (coe v2) (coe v12) (coe v10)
                              (coe v5) (coe v6) (coe v16))
                           (coe
                              du_layerSyms_1560 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                       (coe v0) (coe v1) (coe v12) (coe v5) (coe v6))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                       (coe v0) (coe v1) (coe v12) (coe v5) (coe v6))))
                              (coe v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.⊆ˡ
d_'8838''737'_1618 ::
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
d_'8838''737'_1618 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_'8838''737'_1618 v3 v6 v7 v8
du_'8838''737'_1618 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_'8838''737'_1618 v0 v1 v2 v3
  = coe
      v1 v2
      (coe
         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''737'_194
         v0 v3)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.⊆ʳ
d_'8838''691'_1638 ::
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
d_'8838''691'_1638 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8
  = du_'8838''691'_1638 v3 v4 v6 v7 v8
du_'8838''691'_1638 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_'8838''691'_1638 v0 v1 v2 v3 v4
  = coe
      v2 v3
      (coe
         MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''691'_200
         v0 v1 v4)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.mt-answer
d_mt'45'answer_1660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_mt'45'answer_1660 v0 ~v1 ~v2 v3 v4 v5 v6 ~v7 v8
  = du_mt'45'answer_1660 v0 v3 v4 v5 v6 v8
du_mt'45'answer_1660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_mt'45'answer_1660 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
        -> case coe v2 of
             C_w'45'pair_1182 v10 v11
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v14 v15
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (coe
                              du_mt'45'answer_1660 (coe v0) (coe v6) (coe v10) (coe v3) (coe v14)
                              (coe
                                 du_'8838''737'_1618
                                 (coe
                                    du_ansSyms_1534 (coe v0) (coe v6) (coe v10) (coe v3) (coe v14))
                                 (coe v5)))
                           (coe
                              du_mt'45'answer_1660 (coe v0) (coe v7) (coe v11)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_answer_898
                                    (coe v0) (coe v6) (coe v3)))
                              (coe v15)
                              (coe
                                 du_'8838''691'_1638
                                 (coe
                                    du_ansSyms_1534 (coe v0) (coe v6) (coe v10) (coe v3) (coe v14))
                                 (coe
                                    du_ansSyms_1534 (coe v0) (coe v7) (coe v11)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                       (coe
                                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_answer_898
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
d_mt'45'layer_1708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_mt'45'layer_1708 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11
  = du_mt'45'layer_1708 v0 v3 v4 v5 v6 v7 v8 v9 v11
du_mt'45'layer_1708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_mt'45'layer_1708 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v4 of
      C_f'45'id_1282
        -> coe
             du_mt'45'answer_1660 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
             (coe v8)
      C_f'45'one_1284
        -> coe
             seq (coe v7)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)
      C_f'45'b_1288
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
      C_f'45'pair_1294 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v13 v14
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v17 v18
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (coe
                              du_mt'45'layer_1708 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                              (coe v5) (coe v6) (coe v17)
                              (coe
                                 du_'8838''737'_1618
                                 (coe
                                    du_layerSyms_1560 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                                    (coe v5) (coe v6) (coe v17))
                                 (coe v8)))
                           (coe
                              du_mt'45'layer_1708 (coe v0) (coe v1) (coe v2) (coe v14) (coe v12)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                       (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                       (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                              (coe v18)
                              (coe
                                 du_'8838''691'_1638
                                 (coe
                                    du_layerSyms_1560 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                                    (coe v5) (coe v6) (coe v17))
                                 (coe
                                    du_layerSyms_1560 (coe v0) (coe v1) (coe v2) (coe v14) (coe v12)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                             (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                             (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                                    (coe v18))
                                 (coe v8)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.nodeIn
d_nodeIn_1774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nodeIn_1774 v0 ~v1 ~v2 v3 v4 = du_nodeIn_1774 v0 v3 v4
du_nodeIn_1774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nodeIn_1774 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
         (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
               (coe v0) (coe v2) (coe (0 :: Integer)))))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv
d_RecInv_1794 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
data T_RecInv_1794
  = C_rinv_1838 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
                T_Layered_1320 T_Words_1172
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.G
d_G_1824 ::
  T_RecInv_1794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_G_1824 v0
  = case coe v0 of
      C_rinv_1838 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.L
d_L_1826 :: T_RecInv_1794 -> T_Layered_1320
d_L_1826 v0
  = case coe v0 of
      C_rinv_1838 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.wA
d_wA_1828 :: T_RecInv_1794 -> T_Words_1172
d_wA_1828 v0
  = case coe v0 of
      C_rinv_1838 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.z
d_z_1830 ::
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_1830 v0
  = case coe v0 of
      C_rinv_1838 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.c
d_c_1832 ::
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1832 v0
  = case coe v0 of
      C_rinv_1838 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.nilS
d_nilS_1834 ::
  T_RecInv_1794 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1834 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.RecInv.nodeS
d_nodeS_1836 ::
  T_RecInv_1794 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeS_1836 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.rec-inv
d_rec'45'inv_1856 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_RecInv_1794
d_rec'45'inv_1856 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 ~v10 ~v11
  = du_rec'45'inv_1856 v0 v3 v4 v5 v6 v7 v8 v9
du_rec'45'inv_1856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RecInv_1794
du_rec'45'inv_1856 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      C_rinv_1838
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_bind'45'inv_1196
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_906
               (coe v0) (coe v4))))
      (coe
         du_layered'45'of_1330 (coe v0) (coe v4)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               du_bind'45'inv_1196
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_906
                  (coe v0) (coe v4)))))
      (coe du_words'45'of_1240 (coe v6))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_bind'45'inv_1196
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
            du_bind'45'inv_1196
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
               (coe v1) (coe v3) (coe v5) (coe v6) (coe v2) (coe v7)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v3))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                  (coe
                     du_nodeIn_1774 (coe v0) (coe v6)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_bind'45'inv_1196
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_906
                              (coe v0) (coe v4)))))))))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.F
d_F_1934 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_F_1934 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16
  = du_F_1934 v2
du_F_1934 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_F_1934 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.MapOut
d_MapOut_1942 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
              a16 a17 a18 a19 a20 a21 a22 a23
  = ()
data T_MapOut_1942
  = C_mout_1978 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                Integer [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
                MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 AgdaAny
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.MapOut.y
d_y_1964 ::
  T_MapOut_1942 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_y_1964 v0
  = case coe v0 of
      C_mout_1978 v1 v2 v3 v4 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.MapOut.n′
d_n'8242'_1966 :: T_MapOut_1942 -> Integer
d_n'8242'_1966 v0
  = case coe v0 of
      C_mout_1978 v1 v2 v3 v4 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.MapOut.t
d_t_1968 ::
  T_MapOut_1942 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_1968 v0
  = case coe v0 of
      C_mout_1978 v1 v2 v3 v4 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.MapOut.rm
d_rm_1970 ::
  T_MapOut_1942 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110
d_rm_1970 v0
  = case coe v0 of
      C_mout_1978 v1 v2 v3 v4 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.MapOut.nio
d_nio_1972 ::
  T_MapOut_1942 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_1972 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.MapOut.pl
d_pl_1974 :: T_MapOut_1942 -> AgdaAny
d_pl_1974 v0
  = case coe v0 of
      C_mout_1978 v1 v2 v3 v4 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.MapOut.r0
d_r0_1976 ::
  T_MapOut_1942 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_1976 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.a₀
d_a'8320'_1980 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_1980 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_a'8320'_1980 v0 v6
du_a'8320'_1980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_1980 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
         (coe v0) (coe v1) (coe (0 :: Integer)))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.fold
d_fold_1986 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_fold_1986 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 ~v14 v15
            v16 ~v17 v18 ~v19 v20 v21 v22
  = du_fold_1986
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v15 v16 v18 v20 v21 v22
du_fold_1986 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_fold_1986 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16 v17 v18
  = case coe v17 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v20 v21
        -> case coe v21 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v24
               -> coe
                    seq (coe v24)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.C_rout_1608
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
                             v11 v16
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             v18 erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe v5) (coe v16))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
                             v11 v16
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             v18 erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe v5) (coe v16))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cataTrace_1308
                          (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_now_1302)
                          (coe v20)
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                   v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
                                   v11 v16
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v18 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe v5) (coe v16))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                   v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
                                   v11 v16
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v18 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe v5) (coe v16))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)))))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
                                v11 v16
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v18 erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v16))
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
                             (coe v18))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
                                v11 v16
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v18 erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v16))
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
                                   v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
                                   v11 v16
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v18 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe v5) (coe v16))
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
                                   v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
                                   v11 v16
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v18 erased
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                      (coe v5) (coe v16))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)))))))
             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.C_rout_1608
                    (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                          v0 v1 v2
                          (coe
                             v14
                             (d_y_1964
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18))))
                          v3 v4 v5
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
                             (coe v13))
                          v12 v16
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_1964
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18))))
                          (d_n'8242'_1966
                             (coe
                                du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                                (coe v24) (coe v18)))
                          erased
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                             (coe v5) (coe v16))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                             (coe
                                v15
                                (d_y_1964
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))))))
                    (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                          v0 v1 v2
                          (coe
                             v14
                             (d_y_1964
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18))))
                          v3 v4 v5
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
                             (coe v13))
                          v12 v16
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_1964
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18))))
                          (d_n'8242'_1966
                             (coe
                                du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                                (coe v24) (coe v18)))
                          erased
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                             (coe v5) (coe v16))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                             (coe
                                v15
                                (d_y_1964
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))))))
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cataTrace_1308
                       (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_now_1302)
                       (coe v20)
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2
                                (coe
                                   v14
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                v3 v4 v5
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
                                   (coe v13))
                                v12 v16
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                (d_n'8242'_1966
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))
                                erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v16))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      v15
                                      (d_y_1964
                                         (coe
                                            du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v15) (coe v16) (coe v6) (coe v10) (coe v24)
                                            (coe v18)))))))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2
                                (coe
                                   v14
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                v3 v4 v5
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
                                   (coe v13))
                                v12 v16
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                (d_n'8242'_1966
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))
                                erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v16))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      v15
                                      (d_y_1964
                                         (coe
                                            du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v15) (coe v16) (coe v6) (coe v10) (coe v24)
                                            (coe v18))))))))
                       (coe
                          d_t_1968
                          (coe
                             du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                             (coe v24) (coe v18)))
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2
                             (coe
                                v14
                                (d_y_1964
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18))))
                             v3 v4 v5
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
                                (coe v13))
                             v12 v16
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_1964
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18))))
                             (d_n'8242'_1966
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))
                             erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe v5) (coe v16))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   v15
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))))))
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata_2336
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_1964
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18))))
                          (coe
                             d_n'8242'_1966
                             (coe
                                du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                                (coe v24) (coe v18))))
                       (d_t_1968
                          (coe
                             du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                             (coe v24) (coe v18)))
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2
                             (coe
                                v14
                                (d_y_1964
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18))))
                             v3 v4 v5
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
                                (coe v13))
                             v12 v16
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_1964
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18))))
                             (d_n'8242'_1966
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))
                             erased
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                (coe v5) (coe v16))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   v15
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18)))))))
                       (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_now_1302)
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inr_2616
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                             (d_y_1964
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))
                             (d_rm_1970
                                (coe
                                   du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                          (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_run_1918
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2
                                (coe
                                   v14
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                v3 v4 v5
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
                                   (coe v13))
                                v12 v16
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                (d_n'8242'_1966
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))
                                erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v16))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      v15
                                      (d_y_1964
                                         (coe
                                            du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v15) (coe v16) (coe v6) (coe v10) (coe v24)
                                            (coe v18)))))))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             d_pl_1974
                             (coe
                                du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                                (coe v24) (coe v18)))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_pl_1924
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2
                                (coe
                                   v14
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                v3 v4 v5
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
                                   (coe v13))
                                v12 v16
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_1964
                                      (coe
                                         du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                (d_n'8242'_1966
                                   (coe
                                      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))
                                erased
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_env'45'mt_1172
                                   (coe v5) (coe v16))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      v15
                                      (d_y_1964
                                         (coe
                                            du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v15) (coe v16) (coe v6) (coe v10) (coe v24)
                                            (coe v18)))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionA.mapL
d_mapL_1994 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOut_1942
d_mapL_1994 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 ~v14 v15
            v16 ~v17 v18 ~v19 v20 v21 v22 v23 v24
  = du_mapL_1994
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v15 v16 v18 v20 v21 v22
      v23 v24
du_mapL_1994 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOut_1942
du_mapL_1994 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
             v16 v17 v18 v19 v20
  = case coe v18 of
      C_f'45'id_1282
        -> coe
             C_mout_1978
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
                (coe
                   du_fold_1986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20)))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
                (coe
                   du_fold_1986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20)))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_t_1598
                (coe
                   du_fold_1986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20)))
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'id_2566 v8
                (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_run_1600
                   (coe
                      du_fold_1986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                      (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20))))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_pl_1604
                (coe
                   du_fold_1986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20)))
      C_f'45'one_1284
        -> coe
             C_mout_1978 v19 v20
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'one_2572)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_f'45'b_1288
        -> coe
             C_mout_1978 v19 v20
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'b_2580)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_f'45'pair_1294 v23 v24
        -> case coe v17 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v25 v26
               -> case coe v19 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v29 v30
                      -> coe
                           C_mout_1978
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                              (d_y_1964
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (d_y_1964
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v26)
                                    (coe v24) (coe v30)
                                    (coe
                                       d_n'8242'_1966
                                       (coe
                                          du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v25) (coe v23) (coe v29) (coe v20))))))
                           (d_n'8242'_1966
                              (coe
                                 du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v13) (coe v14) (coe v15) (coe v16) (coe v26) (coe v24)
                                 (coe v30)
                                 (coe
                                    d_n'8242'_1966
                                    (coe
                                       du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                       (coe v25) (coe v23) (coe v29) (coe v20)))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 d_t_1968
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (coe
                                 d_t_1968
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v26)
                                    (coe v24) (coe v30)
                                    (coe
                                       d_n'8242'_1966
                                       (coe
                                          du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v25) (coe v23) (coe v29) (coe v20))))))
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'pair_2640
                              (coe
                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                 (coe
                                    d_y_1964
                                    (coe
                                       du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                       (coe v25) (coe v23) (coe v29) (coe v20)))
                                 (coe
                                    d_n'8242'_1966
                                    (coe
                                       du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                       (coe v25) (coe v23) (coe v29) (coe v20))))
                              (d_t_1968
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (d_t_1968
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v26)
                                    (coe v24) (coe v30)
                                    (coe
                                       d_n'8242'_1966
                                       (coe
                                          du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v25) (coe v23) (coe v29) (coe v20)))))
                              (d_rm_1970
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                                    (d_y_1964
                                       (coe
                                          du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v26) (coe v24) (coe v30)
                                          (coe
                                             d_n'8242'_1966
                                             (coe
                                                du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                                                (coe v14) (coe v15) (coe v16) (coe v25) (coe v23)
                                                (coe v29) (coe v20)))))
                                    (d_rm_1970
                                       (coe
                                          du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v26) (coe v24) (coe v30)
                                          (coe
                                             d_n'8242'_1966
                                             (coe
                                                du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                                                (coe v14) (coe v15) (coe v16) (coe v25) (coe v23)
                                                (coe v29) (coe v20))))))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 d_pl_1974
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (coe
                                 d_pl_1974
                                 (coe
                                    du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v26)
                                    (coe v24) (coe v30)
                                    (coe
                                       d_n'8242'_1966
                                       (coe
                                          du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v25) (coe v23) (coe v29) (coe v20))))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.F
d_F_2082 ::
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
  T_Flat_1280 ->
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_F_2082 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19
  = du_F_2082 v6
du_F_2082 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_F_2082 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.MapOut
d_MapOut_2084 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
              a16 a17 a18 a19 a20 a21 a22
  = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.a₀
d_a'8320'_2088 ::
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
  T_Flat_1280 ->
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
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_2088 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19
  = du_a'8320'_2088 v0 v6
du_a'8320'_2088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_2088 v0 v1 = coe du_a'8320'_1980 (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.fold
d_fold_2090 ::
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
  T_Flat_1280 ->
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
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_fold_2090 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 ~v14 v15
            ~v16 v17 ~v18 v19
  = du_fold_2090
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v15 v17 v19
du_fold_2090 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_fold_2090 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      du_fold_1986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
      (coe v13) (coe (\ v16 -> coe du_σS_1520)) (coe v14) (coe v15)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.mapL
d_mapL_2092 ::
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
  T_Flat_1280 ->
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOut_1942
d_mapL_2092 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 ~v14 v15
            ~v16 v17 ~v18 v19
  = du_mapL_2092
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v15 v17 v19
du_mapL_2092 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOut_1942
du_mapL_2092 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
      (coe v13) (coe (\ v16 -> coe du_σS_1520)) (coe v14) (coe v15)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.MapOut.nio
d_nio_2098 ::
  T_MapOut_1942 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_2098 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.MapOut.n′
d_n'8242'_2100 :: T_MapOut_1942 -> Integer
d_n'8242'_2100 v0 = coe d_n'8242'_1966 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.MapOut.pl
d_pl_2102 :: T_MapOut_1942 -> AgdaAny
d_pl_2102 v0 = coe d_pl_1974 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.MapOut.r0
d_r0_2104 ::
  T_MapOut_1942 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_2104 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.MapOut.rm
d_rm_2106 ::
  T_MapOut_1942 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110
d_rm_2106 v0 = coe d_rm_1970 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.MapOut.t
d_t_2108 ::
  T_MapOut_1942 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_2108 v0 = coe d_t_1968 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionG.MapOut.y
d_y_2110 ::
  T_MapOut_1942 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_y_2110 v0 = coe d_y_1964 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.F
d_F_2148 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_F_2148 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17
  = du_F_2148 v6
du_F_2148 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_F_2148 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut
d_MapOut_2150 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
              a16 a17 a18 a19 a20
  = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.a₀
d_a'8320'_2154 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_2154 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_a'8320'_2154 v0 v6
du_a'8320'_2154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_2154 v0 v1 = coe du_a'8320'_1980 (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.fold
d_fold_2156 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_fold_2156 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 v14 ~v15
            ~v16 v17
  = du_fold_2156 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v17
du_fold_2156 ::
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
  T_Flat_1280 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_fold_2156 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = let v15 = coe du_nodeIn_1774 (coe v0) (coe v7) (coe v6) in
    coe
      (let v16
             = \ v16 ->
                 coe
                   du_mt'45'layer_1708 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
                   (coe (0 :: Integer))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                         (coe v0) (coe v6) (coe (0 :: Integer))))
                   (coe v16) (coe (\ v17 v18 -> v18)) in
       coe
         (coe
            du_fold_1986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v12) (coe v13)
            (coe v15) (coe (\ v17 -> coe du_σS_1520)) (coe v16) (coe v14)))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.mapL
d_mapL_2158 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOut_1942
d_mapL_2158 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 v14 ~v15
            ~v16 v17
  = du_mapL_2158 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v17
du_mapL_2158 ::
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
  T_Flat_1280 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOut_1942
du_mapL_2158 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = let v15 = coe du_nodeIn_1774 (coe v0) (coe v7) (coe v6) in
    coe
      (let v16
             = \ v16 ->
                 coe
                   du_mt'45'layer_1708 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
                   (coe (0 :: Integer))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                         (coe v0) (coe v6) (coe (0 :: Integer))))
                   (coe v16) (coe (\ v17 v18 -> v18)) in
       coe
         (coe
            du_mapL_1994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v12) (coe v13)
            (coe v15) (coe (\ v17 -> coe du_σS_1520)) (coe v16) (coe v14)))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.nio
d_nio_2164 ::
  T_MapOut_1942 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_2164 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.n′
d_n'8242'_2166 :: T_MapOut_1942 -> Integer
d_n'8242'_2166 v0 = coe d_n'8242'_1966 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.pl
d_pl_2168 :: T_MapOut_1942 -> AgdaAny
d_pl_2168 v0 = coe d_pl_1974 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.r0
d_r0_2170 ::
  T_MapOut_1942 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_2170 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.rm
d_rm_2172 ::
  T_MapOut_1942 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110
d_rm_2172 v0 = coe d_rm_1970 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.t
d_t_2174 ::
  T_MapOut_1942 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_2174 v0 = coe d_t_1968 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.Induction.MapOut.y
d_y_2176 ::
  T_MapOut_1942 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_y_2176 v0 = coe d_y_1964 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.rec-run
d_rec'45'run_2198 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_rec'45'run_2198 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9 v10 v11
  = du_rec'45'run_2198 v0 v1 v2 v3 v4 v5 v7 v8 v9 v10 v11
du_rec'45'run_2198 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_rec'45'run_2198 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      C_rinv_1838 v11 v12 v13 v14 v15
        -> case coe v12 of
             C_layered_1324 v19
               -> coe
                    du_fold_1986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                    (coe v11) (coe v6) (coe v7) (coe v8) (coe v19) (coe v14) (coe v15)
                    (coe du_nodeIn_1774 (coe v0) (coe v6) (coe v11))
                    (coe (\ v21 -> coe du_σS_1520))
                    (coe
                       (\ v21 ->
                          coe
                            du_mt'45'layer_1708 (coe v0) (coe v6) (coe v13) (coe v11) (coe v19)
                            (coe (0 :: Integer))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                  (coe v0) (coe v11) (coe (0 :: Integer))))
                            (coe v21) (coe (\ v22 v23 -> v23))))
                    (coe v10)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.nil-mt
d_nil'45'mt_2240 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_nil'45'mt_2240 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 ~v12 v13
  = du_nil'45'mt_2240 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v13
du_nil'45'mt_2240 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_nil'45'mt_2240 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v9 of
      C_rinv_1838 v12 v13 v14 v15 v16
        -> coe
             seq (coe v13)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_mt_1920
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                   v0 v1 v2 (coe du_σS_1520) v3 v4 v5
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
d_layerSymsS_2268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layerSymsS_2268 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_layerSymsS_2268 v0 v3 v4 v5 v6 v7 v8 v9
du_layerSymsS_2268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layerSymsS_2268 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      C_f'45'id_1282
        -> coe du_ansSyms_1534 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
      C_f'45'one_1284 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      C_f'45'b_1288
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
      C_f'45'pair_1294 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v12 v13
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v16 v17
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_layerSymsS_2268 (coe v0) (coe v1) (coe v2) (coe v12) (coe v10)
                              (coe v5) (coe v6) (coe v16))
                           (coe
                              du_layerSymsS_2268 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                       (coe v0) (coe v1) (coe v12) (coe v5) (coe v6))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                       (coe v0) (coe v1) (coe v12) (coe v5) (coe v6))))
                              (coe v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.mt-layerS
d_mt'45'layerS_2334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_mt'45'layerS_2334 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11
  = du_mt'45'layerS_2334 v0 v3 v4 v5 v6 v7 v8 v9 v11
du_mt'45'layerS_2334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_mt'45'layerS_2334 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v4 of
      C_f'45'id_1282
        -> coe
             du_mt'45'answer_1660 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7)
             (coe v8)
      C_f'45'one_1284
        -> coe
             seq (coe v7)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316)
      C_f'45'b_1288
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
      C_f'45'pair_1294 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v13 v14
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v17 v18
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (coe
                              du_mt'45'layerS_2334 (coe v0) (coe v1) (coe v2) (coe v13) (coe v11)
                              (coe v5) (coe v6) (coe v17)
                              (coe
                                 du_'8838''737'_1618
                                 (coe
                                    du_layerSymsS_2268 (coe v0) (coe v1) (coe v2) (coe v13)
                                    (coe v11) (coe v5) (coe v6) (coe v17))
                                 (coe v8)))
                           (coe
                              du_mt'45'layerS_2334 (coe v0) (coe v1) (coe v2) (coe v14) (coe v12)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                       (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                       (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                              (coe v18)
                              (coe
                                 du_'8838''691'_1638
                                 (coe
                                    du_layerSymsS_2268 (coe v0) (coe v1) (coe v2) (coe v13)
                                    (coe v11) (coe v5) (coe v6) (coe v17))
                                 (coe
                                    du_layerSymsS_2268 (coe v0) (coe v1) (coe v2) (coe v14)
                                    (coe v12)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                             (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                             (coe v0) (coe v1) (coe v13) (coe v5) (coe v6))))
                                    (coe v18))
                                 (coe v8)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.F
d_F_2434 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Flat_1280 ->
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_F_2434 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15
  = du_F_2434 v2
du_F_2434 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_F_2434 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.MapOutB
d_MapOutB_2442 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15 a16 a17 a18 a19 a20 a21 a22
  = ()
data T_MapOutB_2442
  = C_moutB_2478 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                 Integer [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
                 MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMapB_2130 AgdaAny
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.MapOutB.y
d_y_2464 ::
  T_MapOutB_2442 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_y_2464 v0
  = case coe v0 of
      C_moutB_2478 v1 v2 v3 v4 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.MapOutB.n′
d_n'8242'_2466 :: T_MapOutB_2442 -> Integer
d_n'8242'_2466 v0
  = case coe v0 of
      C_moutB_2478 v1 v2 v3 v4 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.MapOutB.t
d_t_2468 ::
  T_MapOutB_2442 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_2468 v0
  = case coe v0 of
      C_moutB_2478 v1 v2 v3 v4 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.MapOutB.rm
d_rm_2470 ::
  T_MapOutB_2442 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMapB_2130
d_rm_2470 v0
  = case coe v0 of
      C_moutB_2478 v1 v2 v3 v4 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.MapOutB.nio
d_nio_2472 ::
  T_MapOutB_2442 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_2472 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.MapOutB.pl
d_pl_2474 :: T_MapOutB_2442 -> AgdaAny
d_pl_2474 v0
  = case coe v0 of
      C_moutB_2478 v1 v2 v3 v4 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.MapOutB.r0
d_r0_2476 ::
  T_MapOutB_2442 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_2476 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.a₀
d_a'8320'_2480 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_2480 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19
  = du_a'8320'_2480 v0 v6
du_a'8320'_2480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_2480 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
         (coe v0) (coe v1) (coe (0 :: Integer)))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.foldB
d_foldB_2486 ::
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
  T_Flat_1280 ->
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
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_foldB_2486 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13 ~v14
             v15 v16 v17 ~v18 v19 v20 v21
  = du_foldB_2486
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v15 v16 v17 v19 v20 v21
du_foldB_2486 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_foldB_2486 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
              v16 v17 v18
  = case coe v17 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v20 v21
        -> case coe v21 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v24
               -> coe
                    seq (coe v24)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.C_rout_1608
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1520) v3 v4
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
                             v11
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v16)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             v18 erased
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
                                   v16))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1520) v3 v4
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
                             v11
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v16)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                             v18 erased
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
                                   v16))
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
                                v0 v1 v2 (coe du_σS_1520) v3 v4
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
                                v11
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v16)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v18 erased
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
                                      v16))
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
                             (coe v18))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1520) v3 v4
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
                                v11
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v16)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v18 erased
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
                                      v16))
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
                                   v0 v1 v2 (coe du_σS_1520) v3 v4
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
                                   v11
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                      v16)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v18 erased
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
                                         v16))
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
                                v0 v1 v2 (coe du_σS_1520) v3 v4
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
                                v11
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                   v16)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990))
                                v18 erased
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
                                      v16))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316))))))
             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.C_rout_1608
                    (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_w_1912
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                          v0 v1 v2 (coe du_σS_1520) v3 v4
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
                             (coe v13))
                          v12
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_2464
                                (coe
                                   du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18))))
                          (d_n'8242'_2466
                             (coe
                                du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                                (coe v24) (coe v18)))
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
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                             (coe
                                v15
                                (d_y_2464
                                   (coe
                                      du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))))))
                    (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_n'8242'_1914
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                          v0 v1 v2 (coe du_σS_1520) v3 v4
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
                             (coe v13))
                          v12
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_2464
                                (coe
                                   du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18))))
                          (d_n'8242'_2466
                             (coe
                                du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                                (coe v24) (coe v18)))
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
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                             (coe
                                v15
                                (d_y_2464
                                   (coe
                                      du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))))))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          d_t_2468
                          (coe
                             du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                             (coe v24) (coe v18)))
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1520) v3 v4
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
                                (coe v13))
                             v12
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_2464
                                   (coe
                                      du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18))))
                             (d_n'8242'_2466
                                (coe
                                   du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))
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
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   v15
                                   (d_y_2464
                                      (coe
                                         du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))))))
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'bcata_2396
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                             (d_y_2464
                                (coe
                                   du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18))))
                          (coe
                             d_n'8242'_2466
                             (coe
                                du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                                (coe v24) (coe v18))))
                       (d_t_2468
                          (coe
                             du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                             (coe v24) (coe v18)))
                       (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_t_1916
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1520) v3 v4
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
                                (coe v13))
                             v12
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_2464
                                   (coe
                                      du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18))))
                             (d_n'8242'_2466
                                (coe
                                   du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))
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
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   v15
                                   (d_y_2464
                                      (coe
                                         du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18)))))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inr_2718
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                             (d_y_2464
                                (coe
                                   du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))
                             (d_rm_2470
                                (coe
                                   du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                          (MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_run_1918
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                                v0 v1 v2 (coe du_σS_1520) v3 v4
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
                                   (coe v13))
                                v12
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                   (d_y_2464
                                      (coe
                                         du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))
                                (d_n'8242'_2466
                                   (coe
                                      du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18)))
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
                                      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24)
                                      v16))
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                   (coe
                                      v15
                                      (d_y_2464
                                         (coe
                                            du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                            (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
                                            (coe v15) (coe v16) (coe v6) (coe v10) (coe v24)
                                            (coe v18)))))))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          d_pl_2474
                          (coe
                             du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                             (coe v13) (coe v14) (coe v15) (coe v16) (coe v6) (coe v10)
                             (coe v24) (coe v18)))
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_pl_1924
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                             v0 v1 v2 (coe du_σS_1520) v3 v4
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
                                (coe v13))
                             v12
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                (d_y_2464
                                   (coe
                                      du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                      (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                      (coe v6) (coe v10) (coe v24) (coe v18))))
                             (d_n'8242'_2466
                                (coe
                                   du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                   (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                   (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v6)
                                   (coe v10) (coe v24) (coe v18)))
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
                                   (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v24) v16))
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
                                (coe
                                   v15
                                   (d_y_2464
                                      (coe
                                         du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                         (coe v6) (coe v10) (coe v24) (coe v18))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionBG.mapLB
d_mapLB_2494 ::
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
  T_Flat_1280 ->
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOutB_2442
d_mapLB_2494 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13 ~v14
             v15 v16 v17 ~v18 v19 v20 v21 v22 v23
  = du_mapLB_2494
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v15 v16 v17 v19 v20 v21
      v22 v23
du_mapLB_2494 ::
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
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]) ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOutB_2442
du_mapLB_2494 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
              v16 v17 v18 v19 v20
  = case coe v18 of
      C_f'45'id_1282
        -> coe
             C_moutB_2478
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_w_1594
                (coe
                   du_foldB_2486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20)))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_n'8242'_1596
                (coe
                   du_foldB_2486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20)))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_t_1598
                (coe
                   du_foldB_2486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20)))
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'id_2668 v8
                (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_run_1600
                   (coe
                      du_foldB_2486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                      (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20))))
             (MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.d_pl_1604
                (coe
                   du_foldB_2486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                   (coe v13) (coe v14) (coe v15) (coe v16) (coe v19) (coe v20)))
      C_f'45'one_1284
        -> coe
             C_moutB_2478 (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
             v20 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'one_2674)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_f'45'b_1288
        -> coe
             C_moutB_2478 v19 v20
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'b_2682)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_f'45'pair_1294 v23 v24
        -> case coe v17 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v25 v26
               -> case coe v19 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v29 v30
                      -> coe
                           C_moutB_2478
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                              (d_y_2464
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (d_y_2464
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v26)
                                    (coe v24) (coe v30)
                                    (coe
                                       d_n'8242'_2466
                                       (coe
                                          du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v25) (coe v23) (coe v29) (coe v20))))))
                           (d_n'8242'_2466
                              (coe
                                 du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v13) (coe v14) (coe v15) (coe v16) (coe v26) (coe v24)
                                 (coe v30)
                                 (coe
                                    d_n'8242'_2466
                                    (coe
                                       du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                       (coe v25) (coe v23) (coe v29) (coe v20)))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 d_t_2468
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (coe
                                 d_t_2468
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v26)
                                    (coe v24) (coe v30)
                                    (coe
                                       d_n'8242'_2466
                                       (coe
                                          du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v25) (coe v23) (coe v29) (coe v20))))))
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'pair_2742
                              (coe
                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                 (coe
                                    d_y_2464
                                    (coe
                                       du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                       (coe v25) (coe v23) (coe v29) (coe v20)))
                                 (coe
                                    d_n'8242'_2466
                                    (coe
                                       du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                       (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                       (coe v25) (coe v23) (coe v29) (coe v20))))
                              (d_t_2468
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (d_t_2468
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v26)
                                    (coe v24) (coe v30)
                                    (coe
                                       d_n'8242'_2466
                                       (coe
                                          du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v25) (coe v23) (coe v29) (coe v20)))))
                              (d_rm_2470
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350
                                    (d_y_2464
                                       (coe
                                          du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v26) (coe v24) (coe v30)
                                          (coe
                                             d_n'8242'_2466
                                             (coe
                                                du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                                                (coe v14) (coe v15) (coe v16) (coe v25) (coe v23)
                                                (coe v29) (coe v20)))))
                                    (d_rm_2470
                                       (coe
                                          du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v26) (coe v24) (coe v30)
                                          (coe
                                             d_n'8242'_2466
                                             (coe
                                                du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                                (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                                                (coe v14) (coe v15) (coe v16) (coe v25) (coe v23)
                                                (coe v29) (coe v20))))))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 d_pl_2474
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v25)
                                    (coe v23) (coe v29) (coe v20)))
                              (coe
                                 d_pl_2474
                                 (coe
                                    du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                    (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v26)
                                    (coe v24) (coe v30)
                                    (coe
                                       d_n'8242'_2466
                                       (coe
                                          du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                          (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
                                          (coe v16) (coe v25) (coe v23) (coe v29) (coe v20))))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.F
d_F_2578 ::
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
  T_Flat_1280 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_F_2578 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17
  = du_F_2578 v6
du_F_2578 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_F_2578 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB
d_MapOutB_2580 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15 a16 a17 a18 a19 a20
  = ()
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.a₀
d_a'8320'_2584 ::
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
  T_Flat_1280 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer
d_a'8320'_2584 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_a'8320'_2584 v0 v6
du_a'8320'_2584 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_a'8320'_2584 v0 v1 = coe du_a'8320'_2480 (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.foldB
d_foldB_2586 ::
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
  T_Flat_1280 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_foldB_2586 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13 v14
             ~v15 ~v16 v17
  = du_foldB_2586 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v17
du_foldB_2586 ::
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
  T_Flat_1280 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_foldB_2586 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      du_foldB_2486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v12) (coe v13)
      (coe du_nodeIn_1774 (coe v0) (coe v7) (coe v6))
      (coe
         du_layerSymsS_2268 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
         (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
               (coe v0) (coe v6) (coe (0 :: Integer)))))
      (coe
         (\ v15 ->
            coe
              du_mt'45'layerS_2334 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
              (coe (0 :: Integer))
              (coe
                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                    (coe v0) (coe v6) (coe (0 :: Integer))))
              (coe v15) (coe (\ v16 v17 -> v17))))
      (coe v14)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.mapLB
d_mapLB_2588 ::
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
  T_Flat_1280 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOutB_2442
d_mapLB_2588 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13 v14
             ~v15 ~v16 v17
  = du_mapLB_2588 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v17
du_mapLB_2588 ::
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
  T_Flat_1280 ->
  T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> T_MapOutB_2442
du_mapLB_2588 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      du_mapLB_2494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v12) (coe v13)
      (coe du_nodeIn_1774 (coe v0) (coe v7) (coe v6))
      (coe
         du_layerSymsS_2268 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
         (coe (0 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
               (coe v0) (coe v6) (coe (0 :: Integer)))))
      (coe
         (\ v15 ->
            coe
              du_mt'45'layerS_2334 (coe v0) (coe v7) (coe v11) (coe v6) (coe v10)
              (coe (0 :: Integer))
              (coe
                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                    (coe v0) (coe v6) (coe (0 :: Integer))))
              (coe v15) (coe (\ v16 v17 -> v17))))
      (coe v14)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.nio
d_nio_2594 ::
  T_MapOutB_2442 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_2594 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.n′
d_n'8242'_2596 :: T_MapOutB_2442 -> Integer
d_n'8242'_2596 v0 = coe d_n'8242'_2466 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.pl
d_pl_2598 :: T_MapOutB_2442 -> AgdaAny
d_pl_2598 v0 = coe d_pl_2474 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.r0
d_r0_2600 ::
  T_MapOutB_2442 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_2600 = erased
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.rm
d_rm_2602 ::
  T_MapOutB_2442 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMapB_2130
d_rm_2602 v0 = coe d_rm_2470 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.t
d_t_2604 ::
  T_MapOutB_2442 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_2604 v0 = coe d_t_2468 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.InductionB.MapOutB.y
d_y_2606 ::
  T_MapOutB_2442 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_y_2606 v0 = coe d_y_2464 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.rec-runB
d_rec'45'runB_2630 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_rec'45'runB_2630 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 ~v9 v10 v11 v12
  = du_rec'45'runB_2630 v0 v1 v2 v3 v4 v5 v7 v8 v10 v11 v12
du_rec'45'runB_2630 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_rec'45'runB_2630 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      C_rinv_1838 v11 v12 v13 v14 v15
        -> case coe v12 of
             C_layered_1324 v19
               -> coe
                    du_foldB_2486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                    (coe v11) (coe v6) (coe v7) (coe v8) (coe v19) (coe v14) (coe v15)
                    (coe du_nodeIn_1774 (coe v0) (coe v6) (coe v11))
                    (coe
                       du_layerSymsS_2268 (coe v0) (coe v6) (coe v13) (coe v11) (coe v19)
                       (coe (0 :: Integer))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                             (coe v0) (coe v11) (coe (0 :: Integer)))))
                    (coe
                       (\ v21 ->
                          coe
                            du_mt'45'layerS_2334 (coe v0) (coe v6) (coe v13) (coe v11)
                            (coe v19) (coe (0 :: Integer))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                  (coe v0) (coe v11) (coe (0 :: Integer))))
                            (coe v21) (coe (\ v22 v23 -> v23))))
                    (coe v10)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.atB
d_atB_2680 ::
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
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_atB_2680 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 v13
           v14
  = du_atB_2680 v11 v12 v13 v14
du_atB_2680 ::
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_atB_2680 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v6 v7
        -> coe seq (coe v2) (coe v0 v7 v6 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.runB-at
d_runB'45'at_2712 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
d_runB'45'at_2712 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 ~v9 v10 v11
  = du_runB'45'at_2712 v0 v1 v2 v3 v4 v5 v7 v8 v10 v11
du_runB'45'at_2712 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step.T_RecOutW_1552
du_runB'45'at_2712 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_atB_2680
      (coe
         du_rec'45'runB_2630 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9))
-- Once.LinCore.VCode.Arm.Recursion.CoreRun.nil-mtB
d_nil'45'mtB_2748 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_nil'45'mtB_2748 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11 v12 ~v13
                  v14
  = du_nil'45'mtB_2748 v0 v1 v2 v3 v4 v5 v6 v7 v10 v11 v12 v14
du_nil'45'mtB_2748 ::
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
  T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_nil'45'mtB_2748 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v9 of
      C_rinv_1838 v12 v13 v14 v15 v16
        -> coe
             seq (coe v13)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_mt_1920
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.du_normal'45'sound_4980
                   v0 v1 v2 (coe du_σS_1520) v3 v4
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
