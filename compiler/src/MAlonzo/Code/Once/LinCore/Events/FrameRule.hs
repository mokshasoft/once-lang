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

module MAlonzo.Code.Once.LinCore.Events.FrameRule where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Meaning
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.Events.FreeMonoid
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.Events.FrameRule._.Defs
d_Defs_48 a0 a1 a2 a3 = ()
-- Once.LinCore.Events.FrameRule._.LF∙
d_LF'8729'_76 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_76 ~v0 ~v1 ~v2 = du_LF'8729'_76
du_LF'8729'_76 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_76
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.Events.FrameRule._.LTm
d_LTm_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_78 = erased
-- Once.LinCore.Events.FrameRule._.LTy
d_LTy_80 a0 a1 a2 = ()
-- Once.LinCore.Events.FrameRule._.Tm
d_Tm_110 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Events.FrameRule._.shapeF
d_shapeF_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_416 ~v0 ~v1 ~v2 = du_shapeF_416
du_shapeF_416 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_416
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.Events.FrameRule._.Ev
d_Ev_846 a0 a1 a2 = ()
-- Once.LinCore.Events.FrameRule._.Id
d_Id_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Id_848 = erased
-- Once.LinCore.Events.FrameRule._.Lam
d_Lam_850 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.Events.FrameRule._.MV
d_MV_852 a0 a1 a2 a3 = ()
-- Once.LinCore.Events.FrameRule._.Trace
d_Trace_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Trace_870 = erased
-- Once.LinCore.Events.FrameRule._.Call
d_Call_1026 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
            a16 a17 a18
  = ()
-- Once.LinCore.Events.FrameRule._.Heap
d_Heap_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Heap_1030 = erased
-- Once.LinCore.Events.FrameRule._.Leaf
d_Leaf_1034 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.Events.FrameRule._.Lent
d_Lent_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) -> ()
d_Lent_1036 = erased
-- Once.LinCore.Events.FrameRule._.OK
d_OK_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) -> ()
d_OK_1044 = erased
-- Once.LinCore.Events.FrameRule._.Outcome
d_Outcome_1058 a0 a1 a2 a3 = ()
-- Once.LinCore.Events.FrameRule._.Post
d_Post_1060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 -> ()
d_Post_1060 = erased
-- Once.LinCore.Events.FrameRule._.Pre
d_Pre_1062 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.Events.FrameRule._.Run
d_Run_1072 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.Events.FrameRule._.RunMap
d_RunMap_1074 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  = ()
-- Once.LinCore.Events.FrameRule._.RunMapB
d_RunMapB_1076 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15
  = ()
-- Once.LinCore.Events.FrameRule._.View
d_View_1086 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  = ()
-- Once.LinCore.Events.FrameRule._.cnt
d_cnt_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_cnt_1160 ~v0 ~v1 ~v2 = du_cnt_1160
du_cnt_1160 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_cnt_1160
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
-- Once.LinCore.Events.FrameRule._.play
d_play_1376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_play_1376 ~v0 ~v1 ~v2 = du_play_1376
du_play_1376 ::
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_play_1376
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
-- Once.LinCore.Events.FrameRule._.step
d_step_1466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_step_1466 ~v0 ~v1 ~v2 = du_step_1466
du_step_1466 ::
  MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_step_1466
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
-- Once.LinCore.Events.FrameRule._.δ
d_δ_1508 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_δ_1508 ~v0 ~v1 ~v2 = du_δ_1508
du_δ_1508 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_δ_1508
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
-- Once.LinCore.Events.FrameRule._.Pre.above
d_above_1630 ::
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_above_1630 = erased
-- Once.LinCore.Events.FrameRule._.Pre.le1
d_le1_1632 ::
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_le1_1632 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180 (coe v0)
-- Once.LinCore.Events.FrameRule._.Pre.sub
d_sub_1634 ::
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_sub_1634 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 (coe v0)
-- Once.LinCore.Events.FrameRule.+0
d_'43'0_1758 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'43'0_1758 = erased
-- Once.LinCore.Events.FrameRule.assoc
d_assoc_1766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_assoc_1766 = erased
-- Once.LinCore.Events.FrameRule.≤0
d_'8804'0_1776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8804'0_1776 = erased
-- Once.LinCore.Events.FrameRule.chain
d_chain_1790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain_1790 = erased
-- Once.LinCore.Events.FrameRule._.r1
d_r1_1818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r1_1818 = erased
-- Once.LinCore.Events.FrameRule._.r2
d_r2_1826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r2_1826 = erased
-- Once.LinCore.Events.FrameRule._.r3
d_r3_1834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r3_1834 = erased
-- Once.LinCore.Events.FrameRule._.begin′
d_begin'8242'_1836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_begin'8242'_1836 = erased
-- Once.LinCore.Events.FrameRule.chain⊗
d_chain'8855'_1856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'8855'_1856 = erased
-- Once.LinCore.Events.FrameRule._.r1
d_r1_1886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r1_1886 = erased
-- Once.LinCore.Events.FrameRule._.r2
d_r2_1894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r2_1894 = erased
-- Once.LinCore.Events.FrameRule._.r3
d_r3_1902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r3_1902 = erased
-- Once.LinCore.Events.FrameRule.exchange-map
d_exchange'45'map_1932 ::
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
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exchange'45'map_1932 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                       v13 v14 v15 v16 v17 v18 v19
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'id_2566 v24 v25
        -> coe
             d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7))
             (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v5 v24
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782) v8)
             (coe v9) (coe v11) (coe v13) (coe v12) (coe v14) (coe v25)
             (coe v16) (coe v17) (coe v18) (coe v19)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'one_2572
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'b_2580
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'μ_2588
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inl_2602 v26
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v27 v28
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v31
                      -> case coe v26 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v32 v35
                             -> case coe v13 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v36 v37
                                    -> coe
                                         d_exchange'45'map_1932 (coe v0) (coe v1) (coe v2) (coe v3)
                                         (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                         (coe v27) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  d_exchange'45'map_1932 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v27)
                                  (coe v31) (coe v12) (coe v13) (coe v14) (coe v34) (coe v16)
                                  (coe v17) (coe v18) (coe v19)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inr_2616 v26
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v27 v28
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v31
                      -> case coe v26 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v32 v35
                             -> case coe v13 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v36 v37
                                    -> coe
                                         d_exchange'45'map_1932 (coe v0) (coe v1) (coe v2) (coe v3)
                                         (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                         (coe v28) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  d_exchange'45'map_1932 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v28)
                                  (coe v31) (coe v12) (coe v13) (coe v14) (coe v34) (coe v16)
                                  (coe v17) (coe v18) (coe v19)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'pair_2640 v24 v27 v28 v29 v30
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v31 v32
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v35 v36
                      -> case coe v30 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v41
                             -> case coe v24 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v42 v43
                                    -> case coe v41 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v44 v47
                                           -> case coe v13 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v48 v49
                                                  -> coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                          v27 v28 v16
                                                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                             (coe
                                                                d_exchange'45'map_1932 (coe v0)
                                                                (coe v1) (coe v2) (coe v3) (coe v4)
                                                                (coe v5) (coe v6) (coe v7) (coe v8)
                                                                (coe v9) (coe v31) (coe v35)
                                                                (coe v12) (coe v24) (coe v27)
                                                                (coe v29) (coe v16)
                                                                (coe
                                                                   (\ v50 ->
                                                                      addInt
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                              (coe v32)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                 (coe v7)))
                                                                           (coe v36) (coe v50))
                                                                        (coe v17 v50)))
                                                                (coe du_pre'45'l_2072 (coe v18))
                                                                (coe
                                                                   du_lent'45'w_2186 (coe v17)
                                                                   (coe v19))))
                                                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                             (coe
                                                                d_exchange'45'map_1932 (coe v0)
                                                                (coe v1) (coe v2) (coe v3) (coe v4)
                                                                (coe v5) (coe v6) (coe v7) (coe v8)
                                                                (coe v9) (coe v32) (coe v36)
                                                                (coe v43)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                   (coe v44) (coe v49))
                                                                (coe v28) (coe v47)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                   (coe v27) (coe v16))
                                                                (coe
                                                                   (\ v50 ->
                                                                      addInt
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                              (coe v31) (coe v6))
                                                                           (coe v42) (coe v50))
                                                                        (coe v17 v50)))
                                                                (coe
                                                                   du_pre'45'r_2106
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                         (coe v31)
                                                                         (coe
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                            (coe v7)))
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                         (coe v31) (coe v6))
                                                                      (coe v35) (coe v42) (coe v27)
                                                                      (coe v16)
                                                                      (coe
                                                                         du_pre'45'l_2072 (coe v18))
                                                                      (coe
                                                                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                         (coe
                                                                            d_exchange'45'map_1932
                                                                            (coe v0) (coe v1)
                                                                            (coe v2) (coe v3)
                                                                            (coe v4) (coe v5)
                                                                            (coe v6) (coe v7)
                                                                            (coe v8) (coe v9)
                                                                            (coe v31) (coe v35)
                                                                            (coe v12) (coe v24)
                                                                            (coe v27) (coe v29)
                                                                            (coe v16)
                                                                            (coe
                                                                               (\ v50 ->
                                                                                  addInt
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                          (coe v32)
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                             (coe
                                                                                                v7)))
                                                                                       (coe v36)
                                                                                       (coe v50))
                                                                                    (coe v17 v50)))
                                                                            (coe
                                                                               du_pre'45'l_2072
                                                                               (coe v18))
                                                                            (coe
                                                                               du_lent'45'w_2186
                                                                               (coe v17)
                                                                               (coe v19))))))
                                                                (coe
                                                                   du_lent'45'w_2186 (coe v17)
                                                                   (coe v19)))))
                                                       erased
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v46
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                   v27 v28 v16
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         d_exchange'45'map_1932 (coe v0) (coe v1)
                                                         (coe v2) (coe v3) (coe v4) (coe v5)
                                                         (coe v6) (coe v7) (coe v8) (coe v9)
                                                         (coe v31) (coe v35) (coe v12) (coe v24)
                                                         (coe v27) (coe v29) (coe v16)
                                                         (coe
                                                            (\ v47 ->
                                                               addInt
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                       (coe v32)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                          (coe v7)))
                                                                    (coe v36) (coe v47))
                                                                 (coe v17 v47)))
                                                         (coe du_pre'45'l_2072 (coe v18))
                                                         (coe
                                                            du_lent'45'w_2186 (coe v17) (coe v19))))
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         d_exchange'45'map_1932 (coe v0) (coe v1)
                                                         (coe v2) (coe v3) (coe v4) (coe v5)
                                                         (coe v6) (coe v7) (coe v8) (coe v9)
                                                         (coe v32) (coe v36) (coe v43) (coe v13)
                                                         (coe v28) (coe v46)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                            (coe v27) (coe v16))
                                                         (coe
                                                            (\ v47 ->
                                                               addInt
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                       (coe v31) (coe v6))
                                                                    (coe v42) (coe v47))
                                                                 (coe v17 v47)))
                                                         (coe
                                                            du_pre'45'r_2106
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                  (coe v31)
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                     (coe v7)))
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                  (coe v31) (coe v6))
                                                               (coe v35) (coe v42) (coe v27)
                                                               (coe v16)
                                                               (coe du_pre'45'l_2072 (coe v18))
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe
                                                                     d_exchange'45'map_1932 (coe v0)
                                                                     (coe v1) (coe v2) (coe v3)
                                                                     (coe v4) (coe v5) (coe v6)
                                                                     (coe v7) (coe v8) (coe v9)
                                                                     (coe v31) (coe v35) (coe v12)
                                                                     (coe v24) (coe v27) (coe v29)
                                                                     (coe v16)
                                                                     (coe
                                                                        (\ v47 ->
                                                                           addInt
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                   (coe v32)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                      (coe v7)))
                                                                                (coe v36) (coe v47))
                                                                             (coe v17 v47)))
                                                                     (coe
                                                                        du_pre'45'l_2072 (coe v18))
                                                                     (coe
                                                                        du_lent'45'w_2186 (coe v17)
                                                                        (coe v19))))))
                                                         (coe
                                                            du_lent'45'w_2186 (coe v17)
                                                            (coe v19)))))
                                                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                     v27 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) v16
                                     (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                        (coe
                                           d_exchange'45'map_1932 (coe v0) (coe v1) (coe v2)
                                           (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                           (coe v9) (coe v31) (coe v35) (coe v12) (coe v24)
                                           (coe v27) (coe v29) (coe v16)
                                           (coe
                                              (\ v38 ->
                                                 addInt
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                         (coe v32)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                            (coe v7)))
                                                      (coe v36) (coe v38))
                                                   (coe v17 v38)))
                                           (coe du_pre'45'l_2072 (coe v18))
                                           (coe du_lent'45'w_2186 (coe v17) (coe v19))))
                                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                  (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FrameRule.exchange-mapB
d_exchange'45'mapB_1960 ::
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
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exchange'45'mapB_1960 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12
                        v13 v14 v15 v16 v17 v18 v19 v20
  = du_exchange'45'mapB_1960
      v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
      v20
du_exchange'45'mapB_1960 ::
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
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMapB_2130 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exchange'45'mapB_1960 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                         v13 v14 v15 v16 v17 v18 v19
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'id_2668 v24 v25
        -> coe
             d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7))
                (coe v5))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v5 v24
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v8)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v11 v9)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990) (coe v13)
             (coe v12) (coe v14) (coe v25) (coe v16) (coe v17) (coe v18)
             (coe v19)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'one_2674
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'b_2682
        -> coe
             seq (coe v11)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'μ_2690
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inl_2704 v26
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v27 v28
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v31
                      -> case coe v26 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v32 v35
                             -> case coe v13 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v36 v37
                                    -> coe
                                         du_exchange'45'mapB_1960 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v27) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_exchange'45'mapB_1960 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v27)
                                  (coe v31) (coe v12) (coe v13) (coe v14) (coe v34) (coe v16)
                                  (coe v17) (coe v18) (coe v19)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inr_2718 v26
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v27 v28
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v31
                      -> case coe v26 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v32 v35
                             -> case coe v13 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v36 v37
                                    -> coe
                                         du_exchange'45'mapB_1960 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v28) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_exchange'45'mapB_1960 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v28)
                                  (coe v31) (coe v12) (coe v13) (coe v14) (coe v34) (coe v16)
                                  (coe v17) (coe v18) (coe v19)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'pair_2742 v24 v27 v28 v29 v30
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v31 v32
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v35 v36
                      -> case coe v30 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v41
                             -> case coe v24 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v42 v43
                                    -> case coe v41 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v44 v47
                                           -> case coe v13 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v48 v49
                                                  -> coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                          v27 v28 v16
                                                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                             (coe
                                                                du_exchange'45'mapB_1960 (coe v0)
                                                                (coe v1) (coe v2) (coe v3) (coe v4)
                                                                (coe v5) (coe v6) (coe v7) (coe v8)
                                                                (coe v9) (coe v31) (coe v35)
                                                                (coe v12) (coe v24) (coe v27)
                                                                (coe v29) (coe v16) (coe v17)
                                                                (coe v18)
                                                                (coe
                                                                   du_lent'45'sub_1974 (coe v19)
                                                                   (coe
                                                                      (\ v50 ->
                                                                         coe
                                                                           MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                              (coe v5) (coe v9)
                                                                              (coe v50))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                 (coe v31)
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                    (coe v7)))
                                                                              (coe v35) (coe v50))
                                                                           (addInt
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                    (coe v31)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                       (coe v7)))
                                                                                 (coe v35)
                                                                                 (coe v50))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                    (coe v32)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                       (coe v7)))
                                                                                 (coe v36)
                                                                                 (coe v50)))
                                                                           (coe
                                                                              MAlonzo.Code.Data.Nat.Properties.du_m'8804'm'43'n_3624
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                    (coe v31)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                       (coe v7)))
                                                                                 (coe v35)
                                                                                 (coe v50))))))))
                                                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                             (coe
                                                                du_exchange'45'mapB_1960 (coe v0)
                                                                (coe v1) (coe v2) (coe v3) (coe v4)
                                                                (coe v5) (coe v6) (coe v7) (coe v8)
                                                                (coe v9) (coe v32) (coe v36)
                                                                (coe v43)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                   (coe v44) (coe v49))
                                                                (coe v28) (coe v47)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                   (coe v27) (coe v16))
                                                                (coe
                                                                   (\ v50 ->
                                                                      addInt
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                                 (coe v31))
                                                                              (coe v6))
                                                                           (coe v42) (coe v50))
                                                                        (coe v17 v50)))
                                                                (coe
                                                                   du_pre'45'l_2072
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                         (coe
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                            (coe v31))
                                                                         (coe v6))
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
                                                                      (coe v42) (coe v27) (coe v16)
                                                                      (coe v18)
                                                                      (coe
                                                                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                         (coe
                                                                            du_exchange'45'mapB_1960
                                                                            (coe v0) (coe v1)
                                                                            (coe v2) (coe v3)
                                                                            (coe v4) (coe v5)
                                                                            (coe v6) (coe v7)
                                                                            (coe v8) (coe v9)
                                                                            (coe v31) (coe v35)
                                                                            (coe v12) (coe v24)
                                                                            (coe v27) (coe v29)
                                                                            (coe v16) (coe v17)
                                                                            (coe v18)
                                                                            (coe
                                                                               du_lent'45'sub_1974
                                                                               (coe v19)
                                                                               (coe
                                                                                  (\ v50 ->
                                                                                     coe
                                                                                       MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                          (coe v5)
                                                                                          (coe v9)
                                                                                          (coe v50))
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                             (coe
                                                                                                v31)
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                (coe
                                                                                                   v7)))
                                                                                          (coe v35)
                                                                                          (coe v50))
                                                                                       (addInt
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                (coe
                                                                                                   v31)
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                   (coe
                                                                                                      v7)))
                                                                                             (coe
                                                                                                v35)
                                                                                             (coe
                                                                                                v50))
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                (coe
                                                                                                   v32)
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                   (coe
                                                                                                      v7)))
                                                                                             (coe
                                                                                                v36)
                                                                                             (coe
                                                                                                v50)))
                                                                                       (coe
                                                                                          MAlonzo.Code.Data.Nat.Properties.du_m'8804'm'43'n_3624
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                (coe
                                                                                                   v31)
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                   (coe
                                                                                                      v7)))
                                                                                             (coe
                                                                                                v35)
                                                                                             (coe
                                                                                                v50))))))))))
                                                                (coe
                                                                   du_lent'45'w_2186 (coe v17)
                                                                   (coe
                                                                      du_lent'45'sub_1974 (coe v19)
                                                                      (coe
                                                                         (\ v50 ->
                                                                            coe
                                                                              MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                 (coe v5) (coe v9)
                                                                                 (coe v50))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                    (coe v32)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                       (coe v7)))
                                                                                 (coe v36)
                                                                                 (coe v50))
                                                                              (addInt
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                       (coe v31)
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                          (coe v7)))
                                                                                    (coe v35)
                                                                                    (coe v50))
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                       (coe v32)
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                          (coe v7)))
                                                                                    (coe v36)
                                                                                    (coe v50)))
                                                                              (coe
                                                                                 MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                       (coe v32)
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                          (coe v7)))
                                                                                    (coe v36)
                                                                                    (coe
                                                                                       v50))))))))))
                                                       erased
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v46
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                   v27 v28 v16
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         du_exchange'45'mapB_1960 (coe v0) (coe v1)
                                                         (coe v2) (coe v3) (coe v4) (coe v5)
                                                         (coe v6) (coe v7) (coe v8) (coe v9)
                                                         (coe v31) (coe v35) (coe v12) (coe v24)
                                                         (coe v27) (coe v29) (coe v16) (coe v17)
                                                         (coe v18)
                                                         (coe
                                                            du_lent'45'sub_1974 (coe v19)
                                                            (coe
                                                               (\ v47 ->
                                                                  coe
                                                                    MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                       (coe v5) (coe v9) (coe v47))
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                          (coe v31)
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                             (coe v7)))
                                                                       (coe v35) (coe v47))
                                                                    (addInt
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v31)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v7)))
                                                                          (coe v35) (coe v47))
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v32)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v7)))
                                                                          (coe v36) (coe v47)))
                                                                    (coe
                                                                       MAlonzo.Code.Data.Nat.Properties.du_m'8804'm'43'n_3624
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v31)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v7)))
                                                                          (coe v35) (coe v47))))))))
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         du_exchange'45'mapB_1960 (coe v0) (coe v1)
                                                         (coe v2) (coe v3) (coe v4) (coe v5)
                                                         (coe v6) (coe v7) (coe v8) (coe v9)
                                                         (coe v32) (coe v36) (coe v43) (coe v13)
                                                         (coe v28) (coe v46)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                            (coe v27) (coe v16))
                                                         (coe
                                                            (\ v47 ->
                                                               addInt
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                          (coe v31))
                                                                       (coe v6))
                                                                    (coe v42) (coe v47))
                                                                 (coe v17 v47)))
                                                         (coe
                                                            du_pre'45'l_2072
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                     (coe v31))
                                                                  (coe v6))
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
                                                               (coe v42) (coe v27) (coe v16)
                                                               (coe v18)
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe
                                                                     du_exchange'45'mapB_1960
                                                                     (coe v0) (coe v1) (coe v2)
                                                                     (coe v3) (coe v4) (coe v5)
                                                                     (coe v6) (coe v7) (coe v8)
                                                                     (coe v9) (coe v31) (coe v35)
                                                                     (coe v12) (coe v24) (coe v27)
                                                                     (coe v29) (coe v16) (coe v17)
                                                                     (coe v18)
                                                                     (coe
                                                                        du_lent'45'sub_1974
                                                                        (coe v19)
                                                                        (coe
                                                                           (\ v47 ->
                                                                              coe
                                                                                MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                   (coe v5) (coe v9)
                                                                                   (coe v47))
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                      (coe v31)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                         (coe v7)))
                                                                                   (coe v35)
                                                                                   (coe v47))
                                                                                (addInt
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                         (coe v31)
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                            (coe
                                                                                               v7)))
                                                                                      (coe v35)
                                                                                      (coe v47))
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                         (coe v32)
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                            (coe
                                                                                               v7)))
                                                                                      (coe v36)
                                                                                      (coe v47)))
                                                                                (coe
                                                                                   MAlonzo.Code.Data.Nat.Properties.du_m'8804'm'43'n_3624
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                         (coe v31)
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                            (coe
                                                                                               v7)))
                                                                                      (coe v35)
                                                                                      (coe
                                                                                         v47))))))))))
                                                         (coe
                                                            du_lent'45'w_2186 (coe v17)
                                                            (coe
                                                               du_lent'45'sub_1974 (coe v19)
                                                               (coe
                                                                  (\ v47 ->
                                                                     coe
                                                                       MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe v5) (coe v9)
                                                                          (coe v47))
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v32)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v7)))
                                                                          (coe v36) (coe v47))
                                                                       (addInt
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                (coe v31)
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                   (coe v7)))
                                                                             (coe v35) (coe v47))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                (coe v32)
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                   (coe v7)))
                                                                             (coe v36) (coe v47)))
                                                                       (coe
                                                                          MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                (coe v32)
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                   (coe v7)))
                                                                             (coe v36)
                                                                             (coe v47))))))))))
                                                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                     v27 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) v16
                                     (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                        (coe
                                           du_exchange'45'mapB_1960 (coe v0) (coe v1) (coe v2)
                                           (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                           (coe v9) (coe v31) (coe v35) (coe v12) (coe v24)
                                           (coe v27) (coe v29) (coe v16) (coe v17) (coe v18)
                                           (coe
                                              du_lent'45'sub_1974 (coe v19)
                                              (coe
                                                 (\ v38 ->
                                                    coe
                                                      MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                         (coe v5) (coe v9) (coe v38))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                            (coe v31)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                               (coe v7)))
                                                         (coe v35) (coe v38))
                                                      (addInt
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                               (coe v31)
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                  (coe v7)))
                                                            (coe v35) (coe v38))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                               (coe v32)
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                  (coe v7)))
                                                            (coe v36) (coe v38)))
                                                      (coe
                                                         MAlonzo.Code.Data.Nat.Properties.du_m'8804'm'43'n_3624
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                               (coe v31)
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                  (coe v7)))
                                                            (coe v35) (coe v38))))))))
                                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                  (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FrameRule.lent-sub
d_lent'45'sub_1974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lent'45'sub_1974 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
  = du_lent'45'sub_1974 v8 v9 v10 v11
du_lent'45'sub_1974 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lent'45'sub_1974 v0 v1 v2 v3
  = coe
      v0 v2
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v3)
         (coe v1 v2))
-- Once.LinCore.Events.FrameRule.alloc1
d_alloc1_2000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_alloc1_2000 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_alloc1_2000
du_alloc1_2000 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_alloc1_2000
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      erased
-- Once.LinCore.Events.FrameRule.pre-free
d_pre'45'free_2038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154
d_pre'45'free_2038 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                   ~v11 v12 v13
  = du_pre'45'free_2038 v12 v13
du_pre'45'free_2038 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154
du_pre'45'free_2038 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_constructor_7190 v0 v1
-- Once.LinCore.Events.FrameRule.pre-l
d_pre'45'l_2072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154
d_pre'45'l_2072 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_pre'45'l_2072 v10
du_pre'45'l_2072 ::
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154
du_pre'45'l_2072 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_constructor_7190
      (MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180 (coe v0))
      (\ v1 ->
         coe MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 v0 v1)
-- Once.LinCore.Events.FrameRule.pre-r
d_pre'45'r_2106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154
d_pre'45'r_2106 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_pre'45'r_2106 v10
du_pre'45'r_2106 ::
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154
du_pre'45'r_2106 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_constructor_7190
      (MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180 (coe v0))
      (\ v1 ->
         coe MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 v0 v1)
-- Once.LinCore.Events.FrameRule._.sw
d_sw_2128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sw_2128 = erased
-- Once.LinCore.Events.FrameRule.pre-reuse
d_pre'45'reuse_2148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154
d_pre'45'reuse_2148 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_pre'45'reuse_2148 v9
du_pre'45'reuse_2148 ::
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154
du_pre'45'reuse_2148 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_constructor_7190
      (MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180 (coe v0))
      (\ v1 ->
         coe MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 v0 v1)
-- Once.LinCore.Events.FrameRule._.sw
d_sw_2170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sw_2170 = erased
-- Once.LinCore.Events.FrameRule.lent-w
d_lent'45'w_2186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lent'45'w_2186 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7 v8
  = du_lent'45'w_2186 v4 v6 v7 v8
du_lent'45'w_2186 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lent'45'w_2186 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe v1 v2 v3)
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636 (coe v0 v2))
-- Once.LinCore.Events.FrameRule.Ex
d_Ex_2214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] -> ()
d_Ex_2214 = erased
-- Once.LinCore.Events.FrameRule.exchange-leaf
d_exchange'45'leaf_2250 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Leaf_1542 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exchange'45'leaf_2250 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9 v10
                        ~v11 v12 ~v13 ~v14 v15 v16 ~v17 v18 ~v19
  = du_exchange'45'leaf_2250 v5 v6 v9 v10 v12 v15 v16 v18
du_exchange'45'leaf_2250 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Leaf_1542 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exchange'45'leaf_2250 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'dup_1558
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_copy'45'ok_7656
                   (coe v1) (coe v3) (coe v4) (coe v6)))
             erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'drop_1570
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'ok_7972
                   (coe v1) (coe v3) (coe v6)
                   (coe
                      MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180 (coe v7))
                   (coe
                      MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 (coe v7))))
             erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'In_1582
        -> coe du_alloc1_2000
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'Outμ_1596
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v15 v16
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                             (coe v15) (coe v6)
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180 (coe v7))
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 (coe v7))))
                       (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                    erased
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'copy_1604
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_copy'45'ok_7656
                   (coe v0) (coe v2) (coe v4) (coe v6)))
             erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'lam_1626
        -> coe du_alloc1_2000
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'lamω_1648
        -> coe du_alloc1_2000
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'lamω'7580'_1670
        -> coe du_alloc1_2000
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_lf'45'unf_1684
        -> coe du_alloc1_2000
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FrameRule._.r4
d_r4_2272 ::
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
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r4_2272 = erased
-- Once.LinCore.Events.FrameRule._.r5
d_r5_2328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r5_2328 = erased
-- Once.LinCore.Events.FrameRule.exchange-view
d_exchange'45'view_2418 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_View_1698 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
   (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
    MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
    MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exchange'45'view_2418 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10
                        ~v11 ~v12 v13 ~v14 ~v15 ~v16 v17 ~v18 v19 v20 v21 v22 v23 v24
  = du_exchange'45'view_2418 v4 v7 v13 v17 v19 v20 v21 v22 v23 v24
du_exchange'45'view_2418 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_View_1698 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
   (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
    MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
    MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exchange'45'view_2418 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_vw'45'case'8321'_1718
        -> coe v5 v6 v7 v8 v9
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_vw'45'case'8322'_1736
        -> coe v5 v6 v7 v8 v9
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_vw'45'lift_1750
        -> coe
             v5 v6 v7 v8
             (\ v16 v17 ->
                coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'8320'_9072)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_vw'45'fst_1768
        -> coe
             v5 v6 v7 v8
             (\ v18 v19 ->
                coe
                  v9 v18
                  (coe
                     MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v19)
                     (coe
                        MAlonzo.Code.Data.Nat.Properties.du_m'8804'm'43'n_3624
                        (coe
                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v1)
                           (coe v2) (coe v18)))))
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_vw'45'snd_1786
        -> coe
             v5 v6 v7 v8
             (\ v18 v19 ->
                coe
                  v9 v18
                  (coe
                     MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v19)
                     (coe
                        MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                        (coe
                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v1)
                           (coe v2) (coe v18)))))
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_vw'45'caseE'8321'_1804
        -> coe v5 v6 v7 v8 v9
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_vw'45'caseE'8322'_1822
        -> coe v5 v6 v7 v8 v9
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_vw'45'out_1838
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v17
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             v5 v6 v7 v8
                             (\ v18 v19 ->
                                coe
                                  v9 v18
                                  (coe
                                     MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                                     (coe v19)
                                     (coe
                                        MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                              (coe v17) (coe v0))
                                           (coe v2) (coe v18))))))))
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_peekP_9322 (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe
                             v5 v6 v7 v8
                             (\ v18 v19 ->
                                coe
                                  v9 v18
                                  (coe
                                     MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                                     (coe v19)
                                     (coe
                                        MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                              (coe v17) (coe v0))
                                           (coe v2) (coe v18))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FrameRule.exchange-call
d_exchange'45'call_2540 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Call_1856 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
   (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
    MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
    MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exchange'45'call_2540 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10
                        ~v11 ~v12 ~v13 ~v14 v15 v16 ~v17 ~v18 ~v19 v20 ~v21 v22 v23 v24 v25
                        v26 v27
  = du_exchange'45'call_2540 v9 v15 v16 v20 v22 v23 v24 v25 v26 v27
du_exchange'45'call_2540 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Call_1856 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
   (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
    MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
    MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exchange'45'call_2540 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_cl'45'app_1890 v20 v24
        -> coe
             v5 v6 v7 v8
             (\ v25 v26 ->
                coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'8320'_9072)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_cl'45'bapp_1916 v19 v22
        -> coe v5 v6 v7 v8 v9
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_cl'45'ev_1944
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v25 v26
               -> case coe v25 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mfn_1034 v29 v32 v33 v34
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                    (coe v32) (coe v6)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                       (coe v8))
                                    (coe
                                       (\ v35 ->
                                          coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 v8
                                            v35))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    v5
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                          (coe v32))
                                       (coe v6))
                                    v7
                                    (coe
                                       du_pre'45'free_2038
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                (coe v32) (coe v6)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                   (coe v8))
                                                (coe
                                                   (\ v35 ->
                                                      coe
                                                        MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                        v8 v35)))))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                   (coe v32) (coe v6)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                      (coe v8))
                                                   (coe
                                                      (\ v35 ->
                                                         coe
                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                           v8 v35)))))))
                                    (\ v35 v36 ->
                                       coe
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'8320'_9072))))
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_postV_9362 (coe v3))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_cl'45'bev_1968
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      v5 v6 v7 v8
                      (\ v21 v22 ->
                         coe
                           v9 v21
                           (coe
                              MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v22)
                              (coe
                                 MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v0)
                                    (coe v2) (coe v21))))))))
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.du_peekP_9322 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      v5 v6 v7 v8
                      (\ v21 v22 ->
                         coe
                           v9 v21
                           (coe
                              MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v22)
                              (coe
                                 MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v0)
                                    (coe v2) (coe v21))))))))
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_cl'45'bev'7580'_1992
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      v5 v6 v7 v8
                      (\ v21 v22 ->
                         coe
                           v9 v21
                           (coe
                              MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v22)
                              (coe
                                 MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v0)
                                    (coe v2) (coe v21))))))))
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.du_peekP_9322 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      v5 v6 v7 v8
                      (\ v21 v22 ->
                         coe
                           v9 v21
                           (coe
                              MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v22)
                              (coe
                                 MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v0)
                                    (coe v2) (coe v21))))))))
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_cl'45'evω'7580'_2020
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v25 v26
               -> case coe v25 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mfn_1034 v29 v32 v33 v34
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                    (coe v32) (coe v6)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                       (coe v8))
                                    (coe
                                       (\ v35 ->
                                          coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 v8
                                            v35))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    v5
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                          (coe v32))
                                       (coe v6))
                                    v7
                                    (coe
                                       du_pre'45'free_2038
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                (coe v32) (coe v6)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                   (coe v8))
                                                (coe
                                                   (\ v35 ->
                                                      coe
                                                        MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                        v8 v35)))))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                   (coe v32) (coe v6)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                      (coe v8))
                                                   (coe
                                                      (\ v35 ->
                                                         coe
                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                           v8 v35)))))))
                                    (\ v35 v36 ->
                                       coe
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'8320'_9072))))
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_postV_9362 (coe v3))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_cl'45'evω_2048
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v25 v26
               -> case coe v25 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mfn_1034 v29 v32 v33 v34
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                    (coe v32) (coe v6)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                       (coe v8))
                                    (coe
                                       (\ v35 ->
                                          coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 v8
                                            v35))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    v5
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                          (coe v32))
                                       (coe v6))
                                    v7
                                    (coe
                                       du_pre'45'free_2038
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                (coe v32) (coe v6)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                   (coe v8))
                                                (coe
                                                   (\ v35 ->
                                                      coe
                                                        MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                        v8 v35)))))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                   (coe v32) (coe v6)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                      (coe v8))
                                                   (coe
                                                      (\ v35 ->
                                                         coe
                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                           v8 v35)))))))
                                    (\ v35 v36 ->
                                       coe
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'8320'_9072))))
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_postV_9362 (coe v3))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_cl'45'nout_2062
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mnu_1040 v17 v18 v19
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                             (coe v18) (coe v6)
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180 (coe v8))
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188 (coe v8))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             v5
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082 (coe v18))
                                (coe v6))
                             v7
                             (coe
                                du_pre'45'free_2038
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                         (coe v18) (coe v6)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                            (coe v8))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                            (coe v8)))))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                            (coe v18) (coe v6)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                               (coe v8))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                               (coe v8)))))))
                             (\ v20 v21 ->
                                coe
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'8320'_9072))))
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_freeP_9254 (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FrameRule.exchange
d_exchange_2800 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exchange_2800 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                v15 v16 v17 v18
  = case coe v14 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'move_2152 v27
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8728'_2180 v27 v30 v31 v32 v33
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v35 v38 v39
               -> case coe v33 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v44
                      -> case coe v27 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v45 v46
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                     v30 v31 v15
                                     (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                        (coe
                                           d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3)
                                           (coe v4) (coe v5) (coe v6) (coe v35) (coe v39) (coe v9)
                                           (coe v10) (coe v27) (coe v12) (coe v30) (coe v32)
                                           (coe v15) (coe v16) (coe v17) (coe v18)))
                                     (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                        (coe
                                           d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3)
                                           (coe v4) (coe v5) (coe v35) (coe v7) (coe v38) (coe v9)
                                           (coe v45) (coe v11) (coe v46) (coe v31) (coe v44)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                              (coe v30) (coe v15))
                                           (coe v16)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_post_9054
                                              v6 v35 v10 v45 v30 v15 v17
                                              (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                 (coe
                                                    d_exchange_2800 (coe v0) (coe v1) (coe v2)
                                                    (coe v3) (coe v4) (coe v5) (coe v6) (coe v35)
                                                    (coe v39) (coe v9) (coe v10) (coe v27) (coe v12)
                                                    (coe v30) (coe v32) (coe v15) (coe v16)
                                                    (coe v17) (coe v18)))
                                              erased)
                                           (coe v18))))
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Events.Semantics.du_seqP_9200
                                     (coe v11))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                              v30 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) v15
                              (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6) (coe v35) (coe v39) (coe v9) (coe v10)
                                    (coe v27) (coe v12) (coe v30) (coe v32) (coe v15) (coe v16)
                                    (coe v17) (coe v18)))
                              (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8855'_2216 v29 v32 v33 v34 v35
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v36 v37
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v38 v39
                      -> case coe v8 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v45 v46
                             -> case coe v10 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v49 v50
                                    -> case coe v35 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v55
                                           -> case coe v29 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v56 v57
                                                  -> case coe v55 of
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v58 v61
                                                         -> case coe v11 of
                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v62 v63
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                                        v32 v33 v15
                                                                        (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                           (coe
                                                                              d_exchange_2800
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe v4) (coe v5)
                                                                              (coe v36) (coe v38)
                                                                              (coe v45) (coe v9)
                                                                              (coe v49) (coe v29)
                                                                              (coe v12) (coe v32)
                                                                              (coe v34) (coe v15)
                                                                              (coe
                                                                                 (\ v64 ->
                                                                                    addInt
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                         (coe v37)
                                                                                         (coe v50)
                                                                                         (coe v64))
                                                                                      (coe
                                                                                         v16 v64)))
                                                                              (coe
                                                                                 du_pre'45'l_2072
                                                                                 (coe v17))
                                                                              (coe
                                                                                 du_lent'45'w_2186
                                                                                 (coe v16)
                                                                                 (coe v18))))
                                                                        (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                           (coe
                                                                              d_exchange_2800
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)
                                                                              (coe v4) (coe v5)
                                                                              (coe v37) (coe v39)
                                                                              (coe v46) (coe v9)
                                                                              (coe v50)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                 (coe v58)
                                                                                 (coe v63))
                                                                              (coe v57) (coe v33)
                                                                              (coe v61)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                                 (coe v32)
                                                                                 (coe v15))
                                                                              (coe
                                                                                 (\ v64 ->
                                                                                    addInt
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                         (coe v38)
                                                                                         (coe v56)
                                                                                         (coe v64))
                                                                                      (coe
                                                                                         v16 v64)))
                                                                              (coe
                                                                                 du_pre'45'r_2106
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_post_9054
                                                                                    v36 v38 v49 v56
                                                                                    v32 v15
                                                                                    (coe
                                                                                       du_pre'45'l_2072
                                                                                       (coe v17))
                                                                                    (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                       (coe
                                                                                          d_exchange_2800
                                                                                          (coe v0)
                                                                                          (coe v1)
                                                                                          (coe v2)
                                                                                          (coe v3)
                                                                                          (coe v4)
                                                                                          (coe v5)
                                                                                          (coe v36)
                                                                                          (coe v38)
                                                                                          (coe v45)
                                                                                          (coe v9)
                                                                                          (coe v49)
                                                                                          (coe v29)
                                                                                          (coe v12)
                                                                                          (coe v32)
                                                                                          (coe v34)
                                                                                          (coe v15)
                                                                                          (coe
                                                                                             (\ v64 ->
                                                                                                addInt
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                                     (coe
                                                                                                        v37)
                                                                                                     (coe
                                                                                                        v50)
                                                                                                     (coe
                                                                                                        v64))
                                                                                                  (coe
                                                                                                     v16
                                                                                                     v64)))
                                                                                          (coe
                                                                                             du_pre'45'l_2072
                                                                                             (coe
                                                                                                v17))
                                                                                          (coe
                                                                                             du_lent'45'w_2186
                                                                                             (coe
                                                                                                v16)
                                                                                             (coe
                                                                                                v18))))
                                                                                    erased))
                                                                              (coe
                                                                                 du_lent'45'w_2186
                                                                                 (coe v16)
                                                                                 (coe v18)))))
                                                                     erased
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v60
                                                         -> coe
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                                 v32 v33 v15
                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                    (coe
                                                                       d_exchange_2800 (coe v0)
                                                                       (coe v1) (coe v2) (coe v3)
                                                                       (coe v4) (coe v5) (coe v36)
                                                                       (coe v38) (coe v45) (coe v9)
                                                                       (coe v49) (coe v29) (coe v12)
                                                                       (coe v32) (coe v34) (coe v15)
                                                                       (coe
                                                                          (\ v61 ->
                                                                             addInt
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                  (coe v37)
                                                                                  (coe v50)
                                                                                  (coe v61))
                                                                               (coe v16 v61)))
                                                                       (coe
                                                                          du_pre'45'l_2072
                                                                          (coe v17))
                                                                       (coe
                                                                          du_lent'45'w_2186
                                                                          (coe v16) (coe v18))))
                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                    (coe
                                                                       d_exchange_2800 (coe v0)
                                                                       (coe v1) (coe v2) (coe v3)
                                                                       (coe v4) (coe v5) (coe v37)
                                                                       (coe v39) (coe v46) (coe v9)
                                                                       (coe v50) (coe v11) (coe v57)
                                                                       (coe v33) (coe v60)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                          (coe v32) (coe v15))
                                                                       (coe
                                                                          (\ v61 ->
                                                                             addInt
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                  (coe v38)
                                                                                  (coe v56)
                                                                                  (coe v61))
                                                                               (coe v16 v61)))
                                                                       (coe
                                                                          du_pre'45'r_2106
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_post_9054
                                                                             v36 v38 v49 v56 v32 v15
                                                                             (coe
                                                                                du_pre'45'l_2072
                                                                                (coe v17))
                                                                             (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                (coe
                                                                                   d_exchange_2800
                                                                                   (coe v0) (coe v1)
                                                                                   (coe v2) (coe v3)
                                                                                   (coe v4) (coe v5)
                                                                                   (coe v36)
                                                                                   (coe v38)
                                                                                   (coe v45)
                                                                                   (coe v9)
                                                                                   (coe v49)
                                                                                   (coe v29)
                                                                                   (coe v12)
                                                                                   (coe v32)
                                                                                   (coe v34)
                                                                                   (coe v15)
                                                                                   (coe
                                                                                      (\ v61 ->
                                                                                         addInt
                                                                                           (coe
                                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                              (coe
                                                                                                 v37)
                                                                                              (coe
                                                                                                 v50)
                                                                                              (coe
                                                                                                 v61))
                                                                                           (coe
                                                                                              v16
                                                                                              v61)))
                                                                                   (coe
                                                                                      du_pre'45'l_2072
                                                                                      (coe v17))
                                                                                   (coe
                                                                                      du_lent'45'w_2186
                                                                                      (coe v16)
                                                                                      (coe v18))))
                                                                             erased))
                                                                       (coe
                                                                          du_lent'45'w_2186
                                                                          (coe v16) (coe v18)))))
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                   v32
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                   v15
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         d_exchange_2800 (coe v0) (coe v1) (coe v2)
                                                         (coe v3) (coe v4) (coe v5) (coe v36)
                                                         (coe v38) (coe v45) (coe v9) (coe v49)
                                                         (coe v29) (coe v12) (coe v32) (coe v34)
                                                         (coe v15)
                                                         (coe
                                                            (\ v52 ->
                                                               addInt
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                    (coe v37) (coe v50) (coe v52))
                                                                 (coe v16 v52)))
                                                         (coe du_pre'45'l_2072 (coe v17))
                                                         (coe
                                                            du_lent'45'w_2186 (coe v16) (coe v18))))
                                                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'leaf_2238 v29
        -> coe
             du_exchange'45'leaf_2250 (coe v5) (coe v6) (coe v9) (coe v10)
             (coe v12) (coe v29) (coe v15) (coe v17)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'view_2270 v22 v23 v25 v28 v29 v32 v33 v34 v35
        -> coe
             du_exchange'45'view_2418 (coe v5) (coe v22) (coe v28) (coe v11)
             (coe v34)
             (coe
                d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v22) (coe v23) (coe v7) (coe v25) (coe v28) (coe v29)
                (coe v11) (coe v12) (coe v32) (coe v35))
             (coe v15) (coe v16) (coe v17) (coe v18)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'call_2306 v22 v23 v24 v26 v27 v30 v31 v34 v35 v36 v37
        -> coe
             du_exchange'45'call_2540 (coe v23) (coe v10) (coe v30) (coe v11)
             (coe v36)
             (coe
                d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v22) (coe v26)
                (coe v23) (coe v24) (coe v7) (coe v27) (coe v30) (coe v31)
                (coe v11) (coe v12) (coe v34) (coe v37))
             (coe v15) (coe v16) (coe v17) (coe v18)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata_2336 v26 v29 v30 v32 v33 v34
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v35 v37 v40 v41 v42
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v44 v45
                      -> case coe v32 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_now_1302
                             -> case coe v34 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v50
                                    -> case coe v26 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v51 v52
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                         (coe v44) (coe v15)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                            (coe v17))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                            (coe v17))))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                      v29 v30
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                                            (coe v44))
                                                         (coe v15))
                                                      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                         (coe
                                                            d_exchange'45'map_1932 (coe v0) (coe v1)
                                                            (coe v2) (coe v3) (coe v4) (coe v5)
                                                            (coe v7) (coe v35) (coe v42) (coe v9)
                                                            (coe v35) (coe v45) (coe v12) (coe v26)
                                                            (coe v29) (coe v33)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                                                  (coe v44))
                                                               (coe v15))
                                                            (coe v16)
                                                            (coe
                                                               du_pre'45'free_2038
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                        (coe v44) (coe v15)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                           (coe v17))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                           (coe v17)))))
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                     (coe
                                                                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                           (coe v44) (coe v15)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                              (coe v17))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                              (coe v17)))))))
                                                            (coe v18)))
                                                      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                         (coe
                                                            d_exchange_2800 (coe v0) (coe v1)
                                                            (coe v2) (coe v3) (coe v4) (coe v5)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                               (coe v35) (coe v7))
                                                            (coe v7) (coe v42) (coe v9) (coe v51)
                                                            (coe v11) (coe v52) (coe v30) (coe v50)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                               (coe v29)
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                                                     (coe v44))
                                                                  (coe v15)))
                                                            (coe v16)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                  (coe v35)
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                     (coe v35)))
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                  (coe v35) (coe v7))
                                                               (coe v45) (coe v51) (coe v29)
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                                                     (coe v44))
                                                                  (coe v15))
                                                               (coe
                                                                  du_pre'45'free_2038
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                     (coe
                                                                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                           (coe v44) (coe v15)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                              (coe v17))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                              (coe v17)))))
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                     (coe
                                                                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                        (coe
                                                                           MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                              (coe v44) (coe v15)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                                 (coe v17))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                                 (coe v17)))))))
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe
                                                                     d_exchange'45'map_1932 (coe v0)
                                                                     (coe v1) (coe v2) (coe v3)
                                                                     (coe v4) (coe v5) (coe v7)
                                                                     (coe v35) (coe v42) (coe v9)
                                                                     (coe v35) (coe v45) (coe v12)
                                                                     (coe v26) (coe v29) (coe v33)
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                                                           (coe v44))
                                                                        (coe v15))
                                                                     (coe v16)
                                                                     (coe
                                                                        du_pre'45'free_2038
                                                                        (coe
                                                                           MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                                 (coe v44) (coe v15)
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                                    (coe v17))
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                                    (coe v17)))))
                                                                        (coe
                                                                           MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                              (coe
                                                                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                                    (coe v44)
                                                                                    (coe v15)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                                       (coe v17))
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                                       (coe
                                                                                          v17)))))))
                                                                     (coe v18))))
                                                            (coe v18)))))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_freeP_9254
                                                   (coe v11))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                    -> coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                  (coe v44) (coe v15)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                     (coe v17))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                     (coe v17))))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                               v29
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                                     (coe v44))
                                                  (coe v15))
                                               (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                  (coe
                                                     d_exchange'45'map_1932 (coe v0) (coe v1)
                                                     (coe v2) (coe v3) (coe v4) (coe v5) (coe v7)
                                                     (coe v35) (coe v42) (coe v9) (coe v35)
                                                     (coe v45) (coe v12) (coe v26) (coe v29)
                                                     (coe v33)
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Events.Semantics.du_step_6668
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                                           (coe v44))
                                                        (coe v15))
                                                     (coe v16)
                                                     (coe
                                                        du_pre'45'free_2038
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                           (coe
                                                              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                 (coe v44) (coe v15)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                    (coe v17))
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                    (coe v17)))))
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                           (coe
                                                              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                    (coe v44) (coe v15)
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                       (coe v17))
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                       (coe v17)))))))
                                                     (coe v18)))
                                               (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_late_1304
                             -> case coe v34 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v50
                                    -> case coe v26 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v51 v52
                                           -> case coe v11 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v53 v54
                                                  -> coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                          (coe
                                                             MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                                             (coe v29) (coe v30))
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082
                                                                (coe v44))
                                                             (coe
                                                                MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                                          v15
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                             v29 v30 v15
                                                             (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                (coe
                                                                   d_exchange'45'map_1932 (coe v0)
                                                                   (coe v1) (coe v2) (coe v3)
                                                                   (coe v4) (coe v5) (coe v7)
                                                                   (coe v35) (coe v42) (coe v9)
                                                                   (coe v35) (coe v45) (coe v12)
                                                                   (coe v26) (coe v29) (coe v33)
                                                                   (coe v15)
                                                                   (coe
                                                                      (\ v55 ->
                                                                         addInt
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                              (coe v44) (coe v55))
                                                                           (coe v16 v55)))
                                                                   (coe
                                                                      du_pre'45'reuse_2148
                                                                      (coe v17))
                                                                   (coe
                                                                      du_lent'45'w_2186 (coe v16)
                                                                      (coe v18))))
                                                             (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                (coe
                                                                   d_exchange_2800 (coe v0) (coe v1)
                                                                   (coe v2) (coe v3) (coe v4)
                                                                   (coe v5)
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                      (coe v35) (coe v7))
                                                                   (coe v7) (coe v42) (coe v9)
                                                                   (coe v51) (coe v11) (coe v52)
                                                                   (coe v30) (coe v50)
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                      (coe v29) (coe v15))
                                                                   (coe
                                                                      (\ v55 ->
                                                                         addInt
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                              (coe v44) (coe v55))
                                                                           (coe v16 v55)))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                         (coe v35)
                                                                         (coe
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                            (coe v35)))
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                         (coe v35) (coe v7))
                                                                      (coe v45) (coe v51) (coe v29)
                                                                      (coe v15)
                                                                      (coe
                                                                         du_pre'45'reuse_2148
                                                                         (coe v17))
                                                                      (coe
                                                                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                         (coe
                                                                            d_exchange'45'map_1932
                                                                            (coe v0) (coe v1)
                                                                            (coe v2) (coe v3)
                                                                            (coe v4) (coe v5)
                                                                            (coe v7) (coe v35)
                                                                            (coe v42) (coe v9)
                                                                            (coe v35) (coe v45)
                                                                            (coe v12) (coe v26)
                                                                            (coe v29) (coe v33)
                                                                            (coe v15)
                                                                            (coe
                                                                               (\ v55 ->
                                                                                  addInt
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                       (coe v44)
                                                                                       (coe v55))
                                                                                    (coe v16 v55)))
                                                                            (coe
                                                                               du_pre'45'reuse_2148
                                                                               (coe v17))
                                                                            (coe
                                                                               du_lent'45'w_2186
                                                                               (coe v16)
                                                                               (coe v18)))))
                                                                   (coe
                                                                      du_lent'45'w_2186 (coe v16)
                                                                      (coe v18)))))
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe
                                                                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_free'45'step_7856
                                                                   (coe v44)
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                      (coe v30)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                         (coe v29) (coe v15)))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45'le1_6860
                                                                      (coe v30)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                         (coe v29) (coe v15))
                                                                      (coe
                                                                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                         (coe
                                                                            d_exchange_2800 (coe v0)
                                                                            (coe v1) (coe v2)
                                                                            (coe v3) (coe v4)
                                                                            (coe v5)
                                                                            (coe
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                               (coe v35) (coe v7))
                                                                            (coe v7) (coe v42)
                                                                            (coe v9) (coe v51)
                                                                            (coe v11) (coe v52)
                                                                            (coe v30) (coe v50)
                                                                            (coe
                                                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                               (coe v29) (coe v15))
                                                                            (coe
                                                                               (\ v55 ->
                                                                                  addInt
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                       (coe v44)
                                                                                       (coe v55))
                                                                                    (coe v16 v55)))
                                                                            (coe
                                                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                  (coe v35)
                                                                                  (coe
                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                     (coe v35)))
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                  (coe v35)
                                                                                  (coe v7))
                                                                               (coe v45) (coe v51)
                                                                               (coe v29) (coe v15)
                                                                               (coe
                                                                                  du_pre'45'reuse_2148
                                                                                  (coe v17))
                                                                               (coe
                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                  (coe
                                                                                     d_exchange'45'map_1932
                                                                                     (coe v0)
                                                                                     (coe v1)
                                                                                     (coe v2)
                                                                                     (coe v3)
                                                                                     (coe v4)
                                                                                     (coe v5)
                                                                                     (coe v7)
                                                                                     (coe v35)
                                                                                     (coe v42)
                                                                                     (coe v9)
                                                                                     (coe v35)
                                                                                     (coe v45)
                                                                                     (coe v12)
                                                                                     (coe v26)
                                                                                     (coe v29)
                                                                                     (coe v33)
                                                                                     (coe v15)
                                                                                     (coe
                                                                                        (\ v55 ->
                                                                                           addInt
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                                (coe
                                                                                                   v44)
                                                                                                (coe
                                                                                                   v55))
                                                                                             (coe
                                                                                                v16
                                                                                                v55)))
                                                                                     (coe
                                                                                        du_pre'45'reuse_2148
                                                                                        (coe v17))
                                                                                     (coe
                                                                                        du_lent'45'w_2186
                                                                                        (coe v16)
                                                                                        (coe
                                                                                           v18)))))
                                                                            (coe
                                                                               du_lent'45'w_2186
                                                                               (coe v16)
                                                                               (coe v18))))
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45'le1_6860
                                                                         (coe v29) (coe v15)
                                                                         (coe
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                            (coe
                                                                               d_exchange'45'map_1932
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v7) (coe v35)
                                                                               (coe v42) (coe v9)
                                                                               (coe v35) (coe v45)
                                                                               (coe v12) (coe v26)
                                                                               (coe v29) (coe v33)
                                                                               (coe v15)
                                                                               (coe
                                                                                  (\ v55 ->
                                                                                     addInt
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                          (coe v44)
                                                                                          (coe v55))
                                                                                       (coe
                                                                                          v16 v55)))
                                                                               (coe
                                                                                  du_pre'45'reuse_2148
                                                                                  (coe v17))
                                                                               (coe
                                                                                  du_lent'45'w_2186
                                                                                  (coe v16)
                                                                                  (coe v18))))
                                                                         (coe
                                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                            (coe
                                                                               du_pre'45'reuse_2148
                                                                               (coe v17)))))
                                                                   (coe
                                                                      (\ v55 ->
                                                                         coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'sub_7350
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                 (coe v35) (coe v7))
                                                                              (coe v51) (coe v55))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                              (coe v7) (coe v53)
                                                                              (coe v55))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'sub_7350
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                    (coe v35)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                       (coe v35)))
                                                                                 (coe v45)
                                                                                 (coe v55))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                    (coe v35)
                                                                                    (coe v7))
                                                                                 (coe v51)
                                                                                 (coe v55))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                                 (coe
                                                                                    du_pre'45'reuse_2148
                                                                                    (coe v17))
                                                                                 v55))))))
                                                             (coe
                                                                MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                                       erased
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_stop_1220 v53
                                                  -> coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                          v29 v30 v15
                                                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                             (coe
                                                                d_exchange'45'map_1932 (coe v0)
                                                                (coe v1) (coe v2) (coe v3) (coe v4)
                                                                (coe v5) (coe v7) (coe v35)
                                                                (coe v42) (coe v9) (coe v35)
                                                                (coe v45) (coe v12) (coe v26)
                                                                (coe v29) (coe v33) (coe v15)
                                                                (coe
                                                                   (\ v54 ->
                                                                      addInt
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                           (coe v44) (coe v54))
                                                                        (coe v16 v54)))
                                                                (coe du_pre'45'reuse_2148 (coe v17))
                                                                (coe
                                                                   du_lent'45'w_2186 (coe v16)
                                                                   (coe v18))))
                                                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                             (coe
                                                                d_exchange_2800 (coe v0) (coe v1)
                                                                (coe v2) (coe v3) (coe v4) (coe v5)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                   (coe v35) (coe v7))
                                                                (coe v7) (coe v42) (coe v9)
                                                                (coe v51) (coe v11) (coe v52)
                                                                (coe v30) (coe v50)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                   (coe v29) (coe v15))
                                                                (coe
                                                                   (\ v54 ->
                                                                      addInt
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                           (coe v44) (coe v54))
                                                                        (coe v16 v54)))
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                      (coe v35)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                         (coe v35)))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                      (coe v35) (coe v7))
                                                                   (coe v45) (coe v51) (coe v29)
                                                                   (coe v15)
                                                                   (coe
                                                                      du_pre'45'reuse_2148
                                                                      (coe v17))
                                                                   (coe
                                                                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                      (coe
                                                                         d_exchange'45'map_1932
                                                                         (coe v0) (coe v1) (coe v2)
                                                                         (coe v3) (coe v4) (coe v5)
                                                                         (coe v7) (coe v35)
                                                                         (coe v42) (coe v9)
                                                                         (coe v35) (coe v45)
                                                                         (coe v12) (coe v26)
                                                                         (coe v29) (coe v33)
                                                                         (coe v15)
                                                                         (coe
                                                                            (\ v54 ->
                                                                               addInt
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                    (coe v44)
                                                                                    (coe v54))
                                                                                 (coe v16 v54)))
                                                                         (coe
                                                                            du_pre'45'reuse_2148
                                                                            (coe v17))
                                                                         (coe
                                                                            du_lent'45'w_2186
                                                                            (coe v16) (coe v18)))))
                                                                (coe
                                                                   du_lent'45'w_2186 (coe v16)
                                                                   (coe v18)))))
                                                       (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                    -> coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                            (coe
                                               d_exchange'45'map_1932 (coe v0) (coe v1) (coe v2)
                                               (coe v3) (coe v4) (coe v5) (coe v7) (coe v35)
                                               (coe v42) (coe v9) (coe v35) (coe v45) (coe v12)
                                               (coe v26) (coe v29) (coe v33) (coe v15)
                                               (coe
                                                  (\ v47 ->
                                                     addInt
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                          (coe v44) (coe v47))
                                                       (coe v16 v47)))
                                               (coe du_pre'45'reuse_2148 (coe v17))
                                               (coe du_lent'45'w_2186 (coe v16) (coe v18))))
                                         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata'45'reuse_2366 v25 v28 v29 v31 v32
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v33 v35 v38 v39 v40
               -> case coe v40 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v42 v45 v46
                      -> case coe v10 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v48 v49
                             -> case coe v32 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v54
                                    -> case coe v25 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v55 v56
                                           -> case coe v54 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v57 v60
                                                  -> case coe v11 of
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v61 v62
                                                         -> coe
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                                 v28 v29 v15
                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                    (coe
                                                                       d_exchange'45'map_1932
                                                                       (coe v0) (coe v1) (coe v2)
                                                                       (coe v3) (coe v4) (coe v5)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                          (coe v33))
                                                                       (coe v33)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v33)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v33)))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980)
                                                                          v46)
                                                                       (coe v9) (coe v33) (coe v49)
                                                                       (coe v12) (coe v25) (coe v28)
                                                                       (coe v31) (coe v15)
                                                                       (coe
                                                                          (\ v63 ->
                                                                             addInt
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                  (coe v48)
                                                                                  (coe v63))
                                                                               (coe v16 v63)))
                                                                       (coe
                                                                          du_pre'45'reuse_2148
                                                                          (coe v17))
                                                                       (coe
                                                                          du_lent'45'w_2186
                                                                          (coe v16) (coe v18))))
                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                    (coe
                                                                       d_exchange_2800 (coe v0)
                                                                       (coe v1) (coe v2) (coe v3)
                                                                       (coe v4) (coe v5)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                          (coe v33)
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                             (coe v33)))
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                          (coe v33)
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                             (coe v33)))
                                                                       (coe v46) (coe v9) (coe v55)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                          (coe v57) (coe v62))
                                                                       (coe v56) (coe v29) (coe v60)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                          (coe v28) (coe v15))
                                                                       (coe
                                                                          (\ v63 ->
                                                                             addInt
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                  (coe v48)
                                                                                  (coe v63))
                                                                               (coe v16 v63)))
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v33)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v33)))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v33)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v33)))
                                                                          (coe v49) (coe v55)
                                                                          (coe v28) (coe v15)
                                                                          (coe
                                                                             du_pre'45'reuse_2148
                                                                             (coe v17))
                                                                          (coe
                                                                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                             (coe
                                                                                d_exchange'45'map_1932
                                                                                (coe v0) (coe v1)
                                                                                (coe v2) (coe v3)
                                                                                (coe v4) (coe v5)
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                   (coe v33))
                                                                                (coe v33)
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                      (coe v33)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                         (coe v33)))
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980)
                                                                                   v46)
                                                                                (coe v9) (coe v33)
                                                                                (coe v49) (coe v12)
                                                                                (coe v25) (coe v28)
                                                                                (coe v31) (coe v15)
                                                                                (coe
                                                                                   (\ v63 ->
                                                                                      addInt
                                                                                        (coe
                                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                           (coe v48)
                                                                                           (coe
                                                                                              v63))
                                                                                        (coe
                                                                                           v16
                                                                                           v63)))
                                                                                (coe
                                                                                   du_pre'45'reuse_2148
                                                                                   (coe v17))
                                                                                (coe
                                                                                   du_lent'45'w_2186
                                                                                   (coe v16)
                                                                                   (coe v18)))))
                                                                       (coe
                                                                          du_lent'45'w_2186
                                                                          (coe v16) (coe v18)))))
                                                              erased
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v59
                                                  -> coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                          v28 v29 v15
                                                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                             (coe
                                                                d_exchange'45'map_1932 (coe v0)
                                                                (coe v1) (coe v2) (coe v3) (coe v4)
                                                                (coe v5)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                   (coe v33))
                                                                (coe v33)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                      (coe v33)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                         (coe v33)))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980)
                                                                   v46)
                                                                (coe v9) (coe v33) (coe v49)
                                                                (coe v12) (coe v25) (coe v28)
                                                                (coe v31) (coe v15)
                                                                (coe
                                                                   (\ v60 ->
                                                                      addInt
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                           (coe v48) (coe v60))
                                                                        (coe v16 v60)))
                                                                (coe du_pre'45'reuse_2148 (coe v17))
                                                                (coe
                                                                   du_lent'45'w_2186 (coe v16)
                                                                   (coe v18))))
                                                          (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                             (coe
                                                                d_exchange_2800 (coe v0) (coe v1)
                                                                (coe v2) (coe v3) (coe v4) (coe v5)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                   (coe v33)
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                      (coe v33)))
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                   (coe v33)
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                      (coe v33)))
                                                                (coe v46) (coe v9) (coe v55)
                                                                (coe v11) (coe v56) (coe v29)
                                                                (coe v59)
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                                   (coe v28) (coe v15))
                                                                (coe
                                                                   (\ v60 ->
                                                                      addInt
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                           (coe v48) (coe v60))
                                                                        (coe v16 v60)))
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                      (coe v33)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                         (coe v33)))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                      (coe v33)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                         (coe v33)))
                                                                   (coe v49) (coe v55) (coe v28)
                                                                   (coe v15)
                                                                   (coe
                                                                      du_pre'45'reuse_2148
                                                                      (coe v17))
                                                                   (coe
                                                                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                      (coe
                                                                         d_exchange'45'map_1932
                                                                         (coe v0) (coe v1) (coe v2)
                                                                         (coe v3) (coe v4) (coe v5)
                                                                         (coe
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                            (coe v33))
                                                                         (coe v33)
                                                                         (coe
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                            (coe
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                               (coe v33)
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                  (coe v33)))
                                                                            (coe
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980)
                                                                            v46)
                                                                         (coe v9) (coe v33)
                                                                         (coe v49) (coe v12)
                                                                         (coe v25) (coe v28)
                                                                         (coe v31) (coe v15)
                                                                         (coe
                                                                            (\ v60 ->
                                                                               addInt
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                    (coe v48)
                                                                                    (coe v60))
                                                                                 (coe v16 v60)))
                                                                         (coe
                                                                            du_pre'45'reuse_2148
                                                                            (coe v17))
                                                                         (coe
                                                                            du_lent'45'w_2186
                                                                            (coe v16) (coe v18)))))
                                                                (coe
                                                                   du_lent'45'w_2186 (coe v16)
                                                                   (coe v18)))))
                                                       (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                    -> coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                            v28 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                            v15
                                            (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                               (coe
                                                  d_exchange'45'map_1932 (coe v0) (coe v1) (coe v2)
                                                  (coe v3) (coe v4) (coe v5)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                     (coe v33))
                                                  (coe v33)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                        (coe v33)
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                           (coe v33)))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980)
                                                     v46)
                                                  (coe v9) (coe v33) (coe v49) (coe v12) (coe v25)
                                                  (coe v28) (coe v31) (coe v15)
                                                  (coe
                                                     (\ v51 ->
                                                        addInt
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                             (coe v48) (coe v51))
                                                          (coe v16 v51)))
                                                  (coe du_pre'45'reuse_2148 (coe v17))
                                                  (coe du_lent'45'w_2186 (coe v16) (coe v18))))
                                            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'bcata_2396 v27 v30 v31 v33 v34
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v35 v37 v40 v41 v42
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v45 v46
                      -> case coe v45 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v48 v49
                             -> case coe v34 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v54
                                    -> case coe v27 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v55 v56
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                   v30 v31 v15
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         du_exchange'45'mapB_1960 (coe v0) (coe v1)
                                                         (coe v2) (coe v3) (coe v4) (coe v37)
                                                         (coe v7) (coe v35) (coe v42) (coe v46)
                                                         (coe v35) (coe v49) (coe v12) (coe v27)
                                                         (coe v30) (coe v33) (coe v15) (coe v16)
                                                         (coe v17)
                                                         (coe
                                                            du_lent'45'sub_1974 (coe v18)
                                                            (coe
                                                               (\ v57 ->
                                                                  coe
                                                                    MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                       (coe v37) (coe v46)
                                                                       (coe v57))
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                          (coe v35)
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                             (coe v35)))
                                                                       (coe v49) (coe v57))
                                                                    (addInt
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v35)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v35)))
                                                                          (coe v49) (coe v57))
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                          (coe v48) (coe v57)))
                                                                    (coe
                                                                       MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v35)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v35)))
                                                                          (coe v49) (coe v57))))))))
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         d_exchange_2800 (coe v0) (coe v1) (coe v2)
                                                         (coe v3) (coe v4)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                               (coe v35)
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                  (coe v35)))
                                                            (coe v37))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                               (coe v35))
                                                            (coe v7))
                                                         (coe v7) (coe v42)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                            v49 v46)
                                                         (coe v55) (coe v11) (coe v56) (coe v31)
                                                         (coe v54)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                            (coe v30) (coe v15))
                                                         (coe v16)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                  (coe v35))
                                                               (coe v7))
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
                                                            (coe v55) (coe v30) (coe v15) (coe v17)
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                               (coe
                                                                  du_exchange'45'mapB_1960 (coe v0)
                                                                  (coe v1) (coe v2) (coe v3)
                                                                  (coe v4) (coe v37) (coe v7)
                                                                  (coe v35) (coe v42) (coe v46)
                                                                  (coe v35) (coe v49) (coe v12)
                                                                  (coe v27) (coe v30) (coe v33)
                                                                  (coe v15) (coe v16) (coe v17)
                                                                  (coe
                                                                     du_lent'45'sub_1974 (coe v18)
                                                                     (coe
                                                                        (\ v57 ->
                                                                           coe
                                                                             MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                (coe v37) (coe v46)
                                                                                (coe v57))
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                   (coe v35)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                      (coe v35)))
                                                                                (coe v49) (coe v57))
                                                                             (addInt
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                      (coe v35)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                         (coe v35)))
                                                                                   (coe v49)
                                                                                   (coe v57))
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                                   (coe v48)
                                                                                   (coe v57)))
                                                                             (coe
                                                                                MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                      (coe v35)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                         (coe v35)))
                                                                                   (coe v49)
                                                                                   (coe v57)))))))))
                                                         (coe
                                                            du_lent'45'sub_1974 (coe v18)
                                                            (coe
                                                               (\ v57 ->
                                                                  coe
                                                                    MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                       (coe v37) (coe v46)
                                                                       (coe v57))
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                          (coe v35)
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                             (coe v35)))
                                                                       (coe v49) (coe v57))
                                                                    (addInt
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v35)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v35)))
                                                                          (coe v49) (coe v57))
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                          (coe v48) (coe v57)))
                                                                    (coe
                                                                       MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                             (coe v35)
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                (coe v35)))
                                                                          (coe v49)
                                                                          (coe v57)))))))))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_seqP_9200
                                                   (coe v11))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                    -> coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                            v30 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                            v15
                                            (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                               (coe
                                                  du_exchange'45'mapB_1960 (coe v0) (coe v1)
                                                  (coe v2) (coe v3) (coe v4) (coe v37) (coe v7)
                                                  (coe v35) (coe v42) (coe v46) (coe v35) (coe v49)
                                                  (coe v12) (coe v27) (coe v30) (coe v33) (coe v15)
                                                  (coe v16) (coe v17)
                                                  (coe
                                                     du_lent'45'sub_1974 (coe v18)
                                                     (coe
                                                        (\ v51 ->
                                                           coe
                                                             MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                (coe v37) (coe v46) (coe v51))
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                   (coe v35)
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                      (coe v35)))
                                                                (coe v49) (coe v51))
                                                             (addInt
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                      (coe v35)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                         (coe v35)))
                                                                   (coe v49) (coe v51))
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_δ_6514
                                                                   (coe v48) (coe v51)))
                                                             (coe
                                                                MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                                                (coe
                                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                      (coe v35)
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                         (coe v35)))
                                                                   (coe v49) (coe v51))))))))
                                            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'lend_2420 v30
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v31 v32
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v33 v34
                      -> case coe v8 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v39
                             -> case coe v10 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v42 v43
                                    -> case coe v30 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v44 v47
                                           -> case coe v11 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v48 v49
                                                  -> coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe
                                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                          (coe
                                                             d_exchange_2800 (coe v0) (coe v1)
                                                             (coe v2) (coe v3) (coe v4)
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                (coe v5) (coe v31))
                                                             (coe v32) (coe v34) (coe v39)
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                                v9 v42)
                                                             (coe v43)
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                (coe v44) (coe v49))
                                                             (coe v12) (coe v13) (coe v47) (coe v15)
                                                             (coe
                                                                (\ v50 ->
                                                                   addInt
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                        (coe v31) (coe v42)
                                                                        (coe v50))
                                                                     (coe v16 v50)))
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_constructor_7190
                                                                (MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                                   (coe v17))
                                                                (\ v50 ->
                                                                   coe
                                                                     MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                                     v17 v50))
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'45'pair_9088
                                                                (coe v5) (coe v31) (coe v9)
                                                                (coe v42) (coe v16) (coe v18))))
                                                       erased
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v46
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                   (coe
                                                      d_exchange_2800 (coe v0) (coe v1) (coe v2)
                                                      (coe v3) (coe v4)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                         (coe v5) (coe v31))
                                                      (coe v32) (coe v34) (coe v39)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                         v9 v42)
                                                      (coe v43) (coe v11) (coe v12) (coe v13)
                                                      (coe v46) (coe v15)
                                                      (coe
                                                         (\ v47 ->
                                                            addInt
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                                                 (coe v31) (coe v42) (coe v47))
                                                              (coe v16 v47)))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_constructor_7190
                                                         (MAlonzo.Code.Once.LinCore.Events.Semantics.d_le1_7180
                                                            (coe v17))
                                                         (\ v47 ->
                                                            coe
                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.d_sub_7188
                                                              v17 v47))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'45'pair_9088
                                                         (coe v5) (coe v31) (coe v9) (coe v42)
                                                         (coe v16) (coe v18))))
                                                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'op_2436 v23 v26
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v27
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_op'45'OK_6774
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Meaning.d_opF_798 (coe v0) (coe v1)
                          (coe v27)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_toF_548
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v27))
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172 (coe v0)
                                (coe v1)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v27)))
                                (coe v10))))
                       (coe v13) (coe v26))
                    erased
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'opend_2452 v26
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v27
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_op'45'OK_6774
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Meaning.d_opF_798 (coe v0) (coe v1)
                          (coe v27)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_toF_548
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v27))
                             (coe
                                MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172 (coe v0)
                                (coe v1)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v27)))
                                (coe v10))))
                       (coe v13) (coe v26))
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'iter_2478 v26 v29 v30 v31 v32
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v36 v37
               -> case coe v32 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v42
                      -> case coe v26 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v43 v44
                             -> case coe v42 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_done_2758
                                    -> case coe v43 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v49
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                   v29
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                   v15
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         d_exchange_2800 (coe v0) (coe v1) (coe v2)
                                                         (coe v3) (coe v4) (coe v5) (coe v6)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                            (coe v7) (coe v6))
                                                         (coe v36) (coe v9) (coe v10)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                                               v49)
                                                            (coe v44))
                                                         (coe v12) (coe v29) (coe v31) (coe v15)
                                                         (coe v16) (coe v17) (coe v18)))
                                                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                                erased
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_again_2768 v49
                                    -> case coe v43 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v52
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                                                   v29 v30 v15
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         d_exchange_2800 (coe v0) (coe v1) (coe v2)
                                                         (coe v3) (coe v4) (coe v5) (coe v6)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                            (coe v7) (coe v6))
                                                         (coe v36) (coe v9) (coe v10)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                                               v52)
                                                            (coe v44))
                                                         (coe v12) (coe v29) (coe v31) (coe v15)
                                                         (coe v16) (coe v17) (coe v18)))
                                                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                      (coe
                                                         d_exchange_2800 (coe v0) (coe v1) (coe v2)
                                                         (coe v3) (coe v4) (coe v5) (coe v6)
                                                         (coe v7)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                            v36 v37)
                                                         (coe v9) (coe v52) (coe v11) (coe v44)
                                                         (coe v30) (coe v49)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_play_6700
                                                            (coe v29) (coe v15))
                                                         (coe v16)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'gen_8988
                                                            (coe v6) (coe v6) (coe v10) (coe v52)
                                                            (coe v29) (coe v15) (coe v17)
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                               (coe
                                                                  d_exchange_2800 (coe v0) (coe v1)
                                                                  (coe v2) (coe v3) (coe v4)
                                                                  (coe v5) (coe v6)
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                     (coe v7) (coe v6))
                                                                  (coe v36) (coe v9) (coe v10)
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                                                        v52)
                                                                     (coe v44))
                                                                  (coe v12) (coe v29) (coe v31)
                                                                  (coe v15) (coe v16) (coe v17)
                                                                  (coe v18))))
                                                         (coe v18))))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.du_seqP_9200
                                                   (coe v11))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''43''43'_6814
                              v29 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) v15
                              (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                    (coe v5) (coe v6)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                       (coe v7) (coe v6))
                                    (coe v36) (coe v9) (coe v10) (coe v26) (coe v12) (coe v29)
                                    (coe v31) (coe v15) (coe v16) (coe v17) (coe v18)))
                              (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'exh_2494
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cut_2516 v25 v27 v29 v30
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45''8828'_6744 v13
                v27 v30
                (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v25)
                      (coe v12) (coe v27) (coe v29) (coe v15) (coe v16) (coe v17)
                      (coe v18))))
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'tmp_2540 v27 v28 v30 v31 v32
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.du_OK'45'weave_6842 v27
                v28 v13 v31 v15
                (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                      (coe v12) (coe v27) (coe v30) (coe v15) (coe v16) (coe v17)
                      (coe v18))))
             (coe
                MAlonzo.Code.Once.LinCore.Events.Semantics.du_post'45'weave_9402
                (coe v11)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                      (coe v12) (coe v27) (coe v30) (coe v15) (coe v16) (coe v17)
                      (coe v18))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FrameRule._.sw
d_sw_3046 ::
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
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sw_3046 = erased
-- Once.LinCore.Events.FrameRule._.ra3
d_ra3_3054 ::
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
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ra3_3054 = erased
-- Once.LinCore.Events.FrameRule._.r12
d_r12_3186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r12_3186 = erased
-- Once.LinCore.Events.FrameRule._.r13
d_r13_3194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r13_3194 = erased
-- Once.LinCore.Events.FrameRule._.sw
d_sw_3342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sw_3342 = erased
-- Once.LinCore.Events.FrameRule._.r10
d_r10_3350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r10_3350 = erased
-- Once.LinCore.Events.FrameRule._.r11
d_r11_3358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r11_3358 = erased
-- Once.LinCore.Events.FrameRule._.sw
d_sw_3400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Why_1206 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Pre_7154 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sw_3400 = erased
-- Once.LinCore.Events.FrameRule.noleak
d_noleak_3824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_noleak_3824 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            d_exchange_2800 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5)
            (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
            (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
            (coe
               MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
               (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990) (coe v7))
            (coe v6) (coe v8) (coe v9) (coe (\ v10 -> 0 :: Integer))
            (coe (\ v10 -> 0 :: Integer))
            (coe
               MAlonzo.Code.Once.LinCore.Events.Semantics.C_constructor_7190
               (\ v10 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
               (\ v10 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
            (\ v10 v11 ->
               coe
                 MAlonzo.Code.Once.LinCore.Events.Semantics.du_lent'8320'_9072)))
      erased
-- Once.LinCore.Events.FrameRule.Kind
d_Kind_3846 a0 a1 a2 = ()
data T_Kind_3846 = C_born_3848 | C_read_3850 | C_died_3852
-- Once.LinCore.Events.FrameRule.kd
d_kd_3856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Kind_3846 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  [T_Kind_3846]
d_kd_3856 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_kd_3856 v3 v5
du_kd_3856 ::
  T_Kind_3846 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  [T_Kind_3846]
du_kd_3856 v0 v1
  = case coe v1 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3)
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             else coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FrameRule.kind
d_kind_3862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078 -> [T_Kind_3846]
d_kind_3862 ~v0 ~v1 ~v2 v3 v4 = du_kind_3862 v3 v4
du_kind_3862 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078 -> [T_Kind_3846]
du_kind_3862 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_alloc_1080 v2
        -> coe
             du_kd_3856 (coe C_born_3848)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Values.du__'8799''7522'__912
                (coe v2) (coe v0))
      MAlonzo.Code.Once.LinCore.Core.Values.C_free_1082 v2
        -> coe
             du_kd_3856 (coe C_died_3852)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Values.du__'8799''7522'__912
                (coe v2) (coe v0))
      MAlonzo.Code.Once.LinCore.Core.Values.C_peek_1084 v2
        -> coe
             du_kd_3856 (coe C_read_3850)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Values.du__'8799''7522'__912
                (coe v2) (coe v0))
      MAlonzo.Code.Once.LinCore.Core.Values.C_io_1088 v2 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.Core.Values.C_stp_1092 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.Core.Values.C_tmp_1094 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FrameRule.on
d_on_3882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] -> [T_Kind_3846]
d_on_3882 ~v0 ~v1 ~v2 v3 = du_on_3882 v3
du_on_3882 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] -> [T_Kind_3846]
du_on_3882 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe du_kind_3862 (coe v0))
-- Once.LinCore.Events.FrameRule.St
d_St_3886 a0 a1 a2 = ()
data T_St_3886 = C_dead_3888 | C_live_3890
-- Once.LinCore.Events.FrameRule.Life
d_Life_3892 a0 a1 a2 a3 a4 a5 = ()
data T_Life_3892
  = C_done_3896 | C_birth_3902 T_Life_3892 | C_use_3908 T_Life_3892 |
    C_death_3914 T_Life_3892
-- Once.LinCore.Events.FrameRule.st
d_st_3916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> T_St_3886
d_st_3916 ~v0 ~v1 ~v2 v3 = du_st_3916 v3
du_st_3916 :: Integer -> T_St_3886
du_st_3916 v0
  = case coe v0 of
      0 -> coe C_dead_3888
      _ -> coe C_live_3890
