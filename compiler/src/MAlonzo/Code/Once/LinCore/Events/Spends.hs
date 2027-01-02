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

module MAlonzo.Code.Once.LinCore.Events.Spends where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Agda.Primitive
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Function.Base
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Meaning
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.LinCore.Events.FreeMonoid
import qualified MAlonzo.Code.Once.LinCore.Events.RunEliminator
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Events.Spends._.LF
d_LF_11 a0 a1 a2 = ()
-- Once.LinCore.Events.Spends._.LTy
d_LTy_13 a0 a1 a2 = ()
-- Once.LinCore.Events.Spends._.Blk
d_Blk_24 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.Events.Spends._.Defs
d_Defs_26 a0 a1 a2 a3 = ()
-- Once.LinCore.Events.Spends._.LF∙
d_LF'8729'_34 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_34 ~v0 ~v1 ~v2 = du_LF'8729'_34
du_LF'8729'_34 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_34
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.Events.Spends._.Sig
d_Sig_36 a0 a1 a2 = ()
-- Once.LinCore.Events.Spends._.Tm
d_Tm_40 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Events.Spends._.sdom
d_sdom_44 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_sdom_44 ~v0 ~v1 ~v2 = du_sdom_44
du_sdom_44 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_sdom_44 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
-- Once.LinCore.Events.Spends._.shapeF
d_shapeF_46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_46 ~v0 ~v1 ~v2 = du_shapeF_46
du_shapeF_46 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_46
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.Events.Spends._.toF
d_toF_48 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
d_toF_48 ~v0 ~v1 ~v2 = du_toF_48
du_toF_48 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
du_toF_48 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_toF_548
-- Once.LinCore.Events.Spends._.⌜_⌝
d_'8988'_'8989'_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_52 ~v0 ~v1 ~v2 = du_'8988'_'8989'_52
du_'8988'_'8989'_52 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_52
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.Events.Spends._.Sig.info
d_info_152 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_152 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Events.Spends._.Sig.sA
d_sA_154 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_154 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Events.Spends._.Sig.sB
d_sB_156 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_156 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Events.Spends._.opF
d_opF_244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_opF_244 v0 v1 ~v2 = du_opF_244 v0 v1
du_opF_244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_opF_244 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Core.Meaning.d_opF_798 (coe v0) (coe v1)
-- Once.LinCore.Events.Spends._.WalkV
d_WalkV_248 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
-- Once.LinCore.Events.Spends._.OpPath
d_OpPath_268 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Events.Spends._.Outcome
d_Outcome_270 a0 a1 a2 a3 = ()
-- Once.LinCore.Events.Spends._.Run
d_Run_272 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.Events.Spends._.RunMap
d_RunMap_274 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.Events.Spends._.RunMapB
d_RunMapB_276 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  = ()
-- Once.LinCore.Events.Spends._.Why
d_Why_278 a0 a1 a2 = ()
-- Once.LinCore.Events.Spends._.er
d_er_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
d_er_300 v0 v1 ~v2 = du_er_300 v0 v1
du_er_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
du_er_300 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172 (coe v0)
      (coe v1)
-- Once.LinCore.Events.Spends._.MV
d_MV_456 a0 a1 a2 a3 = ()
-- Once.LinCore.Events.Spends._.Plain
d_Plain_492 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> ()
d_Plain_492 = erased
-- Once.LinCore.Events.Spends._.PlainM
d_PlainM_494 ::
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
d_PlainM_494 = erased
-- Once.LinCore.Events.Spends._.PlainMB
d_PlainMB_496 ::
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
d_PlainMB_496 = erased
-- Once.LinCore.Events.Spends._.RunAlg
d_RunAlg_500 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Events.Spends._.RunAlg._⊕_
d__'8853'__512 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny -> AgdaAny -> AgdaAny
d__'8853'__512 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d__'8853'__356
      (coe v0)
-- Once.LinCore.Events.Spends._.RunAlg.cataC
d_cataC_514 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_When_1300 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  AgdaAny -> AgdaAny
d_cataC_514 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_cataC_358 (coe v0)
-- Once.LinCore.Events.Spends._.RunAlg.cutC
d_cutC_516 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny -> AgdaAny
d_cutC_516 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_cutC_364 (coe v0)
-- Once.LinCore.Events.Spends._.RunAlg.iterC
d_iterC_518 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny -> AgdaAny
d_iterC_518 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_iterC_362 (coe v0)
-- Once.LinCore.Events.Spends._.RunAlg.opendC
d_opendC_520 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> AgdaAny
d_opendC_520 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_opendC_366
      (coe v0)
-- Once.LinCore.Events.Spends._.RunAlg.reuseC
d_reuseC_522 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny
d_reuseC_522 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_reuseC_360
      (coe v0)
-- Once.LinCore.Events.Spends._.RunAlg.unit
d_unit_524 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny
d_unit_524 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_unit_354 (coe v0)
-- Once.LinCore.Events.Spends.uncutAlg
d_uncutAlg_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334
d_uncutAlg_526 ~v0 ~v1 ~v2 = du_uncutAlg_526
du_uncutAlg_526 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334
du_uncutAlg_526
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.C_constructor_368
      erased erased (coe (\ v0 v1 v2 -> v2)) erased (coe (\ v0 -> v0))
      (coe (\ v0 -> v0)) erased
-- Once.LinCore.Events.Spends.UnCut
d_UnCut_562 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> ()
d_UnCut_562 = erased
-- Once.LinCore.Events.Spends.UnCutM
d_UnCutM_588 ::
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
d_UnCutM_588 = erased
-- Once.LinCore.Events.Spends.UnCutMB
d_UnCutMB_616 ::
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
d_UnCutMB_616 = erased
-- Once.LinCore.Events.Spends.roundsAlg
d_roundsAlg_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334
d_roundsAlg_618 ~v0 ~v1 ~v2 = du_roundsAlg_618
du_roundsAlg_618 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334
du_roundsAlg_618
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.C_constructor_368
      (coe (0 :: Integer)) (coe addInt) (coe (\ v0 v1 v2 -> v2))
      (coe (0 :: Integer))
      (coe (\ v0 -> addInt (coe (1 :: Integer)) (coe v0)))
      (coe (\ v0 -> v0)) (coe (\ v0 -> 0 :: Integer))
-- Once.LinCore.Events.Spends.rounds
d_rounds_652 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> Integer
d_rounds_652 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 ~v13
  = du_rounds_652 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
du_rounds_652 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> Integer
du_rounds_652 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
      (coe v0) (coe v1) (coe v2) (coe ()) (coe du_roundsAlg_618) (coe v3)
      (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
      (coe v11) (coe v12)
-- Once.LinCore.Events.Spends.roundsM
d_roundsM_678 ::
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
d_roundsM_678 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMap_444
      (coe v0) (coe v1) (coe v2) (coe ()) (coe du_roundsAlg_618) (coe v3)
      (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
      (coe v11) (coe v12) (coe v13) (coe v14)
-- Once.LinCore.Events.Spends.roundsMB
d_roundsMB_706 ::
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
d_roundsMB_706 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12 v13 v14
               v15
  = du_roundsMB_706
      v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15
du_roundsMB_706 ::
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
  Integer
du_roundsMB_706 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMapB_472
      (coe v0) (coe v1) (coe v2) (coe ()) (coe du_roundsAlg_618) (coe v3)
      (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
      (coe v11) (coe v12) (coe v13) (coe v14)
-- Once.LinCore.Events.Spends._.cutsAlg
d_cutsAlg_714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334
d_cutsAlg_714 ~v0 ~v1 ~v2 v3 = du_cutsAlg_714 v3
du_cutsAlg_714 ::
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334
du_cutsAlg_714 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.C_constructor_368
      erased erased (coe (\ v1 v2 v3 -> v3)) erased (coe (\ v1 -> v1))
      (coe (\ v1 -> v1)) (coe v0)
-- Once.LinCore.Events.Spends._.CutsIn
d_CutsIn_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> ()
d_CutsIn_748 = erased
-- Once.LinCore.Events.Spends._.CutsInM
d_CutsInM_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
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
d_CutsInM_774 = erased
-- Once.LinCore.Events.Spends._.CutsInMB
d_CutsInMB_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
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
d_CutsInMB_802 = erased
-- Once.LinCore.Events.Spends.TailL
d_TailL_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> ()
d_TailL_808 = erased
-- Once.LinCore.Events.Spends.TailN
d_TailN_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> ()
d_TailN_822 = erased
-- Once.LinCore.Events.Spends.Budget.Spends
d_Spends_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> ()
d_Spends_864 = erased
-- Once.LinCore.Events.Spends.Budget.Again
d_Again_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> ()
d_Again_890 = erased
-- Once.LinCore.Events.Spends.Budget.AgainV
d_AgainV_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> ()
d_AgainV_918 = erased
-- Once.LinCore.Events.Spends.Budget.SpendsM
d_SpendsM_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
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
  Integer -> Integer -> ()
d_SpendsM_944 = erased
-- Once.LinCore.Events.Spends.Budget.SpendsMB
d_SpendsMB_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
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
  Integer -> Integer -> ()
d_SpendsMB_972 = erased
-- Once.LinCore.Events.Spends.Budget.spends-plain
d_spends'45'plain_1346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_spends'45'plain_1346 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                       v13 ~v14 v15 v16 v17 v18 v19
  = du_spends'45'plain_1346
      v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15 v16 v17 v18 v19
du_spends'45'plain_1346 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_spends'45'plain_1346 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                        v13 v14 v15 v16 v17
  = case coe v13 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'move_2152 v26
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8728'_2180 v26 v29 v30 v31 v32
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v34 v37 v38
               -> case coe v32 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v43
                      -> case coe v26 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v44 v45
                             -> case coe v16 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v46 v47
                                    -> case coe v47 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v48 v49
                                           -> case coe v17 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v50 v51
                                                  -> coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe
                                                          du_spends'45'plain_1346 (coe v0) (coe v1)
                                                          (coe v2) (coe v3) (coe v4) (coe v5)
                                                          (coe v6) (coe v34) (coe v38) (coe v9)
                                                          (coe v10) (coe v11) (coe v26) (coe v31)
                                                          (coe v14) (coe v46) (coe v48) (coe v50))
                                                       (coe
                                                          du_spends'45'plain_1346 (coe v0) (coe v1)
                                                          (coe v2) (coe v3) (coe v4) (coe v5)
                                                          (coe v34) (coe v7) (coe v37) (coe v9)
                                                          (coe v44) (coe v45) (coe v12) (coe v43)
                                                          (coe v46) (coe v15) (coe v49) (coe v51))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2) (coe v3)
                           (coe v4) (coe v5) (coe v6) (coe v34) (coe v38) (coe v9) (coe v10)
                           (coe v11) (coe v26) (coe v31) (coe v14) (coe v15) (coe v16)
                           (coe v17)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8855'_2216 v28 v31 v32 v33 v34
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v35 v36
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v37 v38
                      -> case coe v8 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v44 v45
                             -> case coe v10 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v48 v49
                                    -> case coe v34 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v54
                                           -> case coe v28 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v55 v56
                                                  -> case coe v54 of
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v57 v60
                                                         -> case coe v12 of
                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v61 v62
                                                                -> case coe v16 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v63 v64
                                                                       -> case coe v64 of
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v65 v66
                                                                              -> case coe v17 of
                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v67 v68
                                                                                     -> coe
                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                          (coe
                                                                                             du_spends'45'plain_1346
                                                                                             (coe
                                                                                                v0)
                                                                                             (coe
                                                                                                v1)
                                                                                             (coe
                                                                                                v2)
                                                                                             (coe
                                                                                                v3)
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                v5)
                                                                                             (coe
                                                                                                v35)
                                                                                             (coe
                                                                                                v37)
                                                                                             (coe
                                                                                                v44)
                                                                                             (coe
                                                                                                v9)
                                                                                             (coe
                                                                                                v48)
                                                                                             (coe
                                                                                                v11)
                                                                                             (coe
                                                                                                v28)
                                                                                             (coe
                                                                                                v33)
                                                                                             (coe
                                                                                                v14)
                                                                                             (coe
                                                                                                v63)
                                                                                             (coe
                                                                                                v65)
                                                                                             (coe
                                                                                                v67))
                                                                                          (coe
                                                                                             du_spends'45'plain_1346
                                                                                             (coe
                                                                                                v0)
                                                                                             (coe
                                                                                                v1)
                                                                                             (coe
                                                                                                v2)
                                                                                             (coe
                                                                                                v3)
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                v5)
                                                                                             (coe
                                                                                                v36)
                                                                                             (coe
                                                                                                v38)
                                                                                             (coe
                                                                                                v45)
                                                                                             (coe
                                                                                                v9)
                                                                                             (coe
                                                                                                v49)
                                                                                             (coe
                                                                                                v56)
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                                (coe
                                                                                                   v57)
                                                                                                (coe
                                                                                                   v62))
                                                                                             (coe
                                                                                                v60)
                                                                                             (coe
                                                                                                v63)
                                                                                             (coe
                                                                                                v15)
                                                                                             (coe
                                                                                                v66)
                                                                                             (coe
                                                                                                v68))
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v59
                                                         -> case coe v16 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v60 v61
                                                                -> case coe v61 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v62 v63
                                                                       -> case coe v17 of
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v64 v65
                                                                              -> coe
                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                   (coe
                                                                                      du_spends'45'plain_1346
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe v3)
                                                                                      (coe v4)
                                                                                      (coe v5)
                                                                                      (coe v35)
                                                                                      (coe v37)
                                                                                      (coe v44)
                                                                                      (coe v9)
                                                                                      (coe v48)
                                                                                      (coe v11)
                                                                                      (coe v28)
                                                                                      (coe v33)
                                                                                      (coe v14)
                                                                                      (coe v60)
                                                                                      (coe v62)
                                                                                      (coe v64))
                                                                                   (coe
                                                                                      du_spends'45'plain_1346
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
                                                                                      (coe v56)
                                                                                      (coe v12)
                                                                                      (coe v59)
                                                                                      (coe v60)
                                                                                      (coe v15)
                                                                                      (coe v63)
                                                                                      (coe v65))
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                           -> coe
                                                du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2)
                                                (coe v3) (coe v4) (coe v5) (coe v35) (coe v37)
                                                (coe v44) (coe v9) (coe v48) (coe v11) (coe v28)
                                                (coe v33) (coe v14) (coe v15) (coe v16) (coe v17)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'leaf_2238 v28
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'view_2270 v21 v22 v24 v27 v28 v31 v32 v33 v34
        -> coe
             du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v21) (coe v22) (coe v7) (coe v24) (coe v27) (coe v28)
             (coe v11) (coe v12) (coe v34) (coe v14) (coe v15) (coe v16)
             (coe v17)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'call_2306 v21 v22 v23 v25 v26 v29 v30 v33 v34 v35 v36
        -> coe
             du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2) (coe v21)
             (coe v25) (coe v22) (coe v23) (coe v7) (coe v26) (coe v29)
             (coe v30) (coe v11) (coe v12) (coe v36) (coe v14) (coe v15)
             (coe v16) (coe v17)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata_2336 v25 v28 v29 v31 v32 v33
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v34 v36 v39 v40 v41
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v43 v44
                      -> case coe v33 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v49
                             -> case coe v25 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v50 v51
                                    -> case coe v16 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v52 v53
                                           -> case coe v53 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v54 v55
                                                  -> case coe v55 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v56 v57
                                                         -> case coe v17 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v58 v59
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe v52)
                                                                     (coe
                                                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                        (coe
                                                                           du_spends'45'plainM_1414
                                                                           (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)
                                                                           (coe v4) (coe v5)
                                                                           (coe v7) (coe v34)
                                                                           (coe v41) (coe v9)
                                                                           (coe v34) (coe v44)
                                                                           (coe v11) (coe v25)
                                                                           (coe v28) (coe v32)
                                                                           (coe v14) (coe v54)
                                                                           (coe v56) (coe v58))
                                                                        (coe
                                                                           du_spends'45'plain_1346
                                                                           (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)
                                                                           (coe v4) (coe v5)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                              (coe v34) (coe v7))
                                                                           (coe v7) (coe v41)
                                                                           (coe v9) (coe v50)
                                                                           (coe v51) (coe v12)
                                                                           (coe v49) (coe v54)
                                                                           (coe v15) (coe v57)
                                                                           (coe v59)))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> case coe v16 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v46 v47
                                    -> coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v46)
                                         (coe
                                            du_spends'45'plainM_1414 (coe v0) (coe v1) (coe v2)
                                            (coe v3) (coe v4) (coe v5) (coe v7) (coe v34) (coe v41)
                                            (coe v9) (coe v34) (coe v44) (coe v11) (coe v25)
                                            (coe v28) (coe v32) (coe v14) (coe v15) (coe v47)
                                            (coe v17))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'bcata_2396 v26 v29 v30 v32 v33
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v34 v36 v39 v40 v41
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v44 v45
                      -> case coe v44 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v47 v48
                             -> case coe v33 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v53
                                    -> case coe v26 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v54 v55
                                           -> case coe v16 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v56 v57
                                                  -> case coe v57 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v58 v59
                                                         -> case coe v17 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v60 v61
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'plainMB_1448
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v36)
                                                                        (coe v7) (coe v34) (coe v41)
                                                                        (coe v45) (coe v34)
                                                                        (coe v48) (coe v11)
                                                                        (coe v26) (coe v29)
                                                                        (coe v32) (coe v14)
                                                                        (coe v56) (coe v58)
                                                                        (coe v60))
                                                                     (coe
                                                                        du_spends'45'plain_1346
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                              (coe v34)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                 (coe v34)))
                                                                           (coe v36))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                              (coe v34))
                                                                           (coe v7))
                                                                        (coe v7) (coe v41)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                                           v48 v45)
                                                                        (coe v54) (coe v55)
                                                                        (coe v12) (coe v53)
                                                                        (coe v56) (coe v15)
                                                                        (coe v59) (coe v61))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                    -> coe
                                         du_spends'45'plainMB_1448 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v36) (coe v7) (coe v34) (coe v41)
                                         (coe v45) (coe v34) (coe v48) (coe v11) (coe v26) (coe v29)
                                         (coe v32) (coe v14) (coe v15) (coe v16) (coe v17)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'lend_2420 v29
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v30 v31
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v32 v33
                      -> case coe v8 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v38
                             -> case coe v10 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v41 v42
                                    -> case coe v29 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v43 v46
                                           -> case coe v12 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v47 v48
                                                  -> coe
                                                       du_spends'45'plain_1346 (coe v0) (coe v1)
                                                       (coe v2) (coe v3) (coe v4)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                          (coe v5) (coe v30))
                                                       (coe v31) (coe v33) (coe v38)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                          v9 v41)
                                                       (coe v42) (coe v11)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                          (coe v43) (coe v48))
                                                       (coe v46) (coe v14) (coe v15) (coe v16)
                                                       (coe v17)
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v45
                                           -> coe
                                                du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2)
                                                (coe v3) (coe v4)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                   (coe v5) (coe v30))
                                                (coe v31) (coe v33) (coe v38)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                   v9 v41)
                                                (coe v42) (coe v11) (coe v12) (coe v45) (coe v14)
                                                (coe v15) (coe v16) (coe v17)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'op_2436 v22 v25
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'opend_2452 v25
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Events.Semantics.C_stop_1220 v26
               -> coe seq (coe v26) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'iter_2478 v25 v28 v29 v30 v31
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v35 v36
               -> case coe v31 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v41
                      -> case coe v25 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v42 v43
                             -> case coe v41 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_done_2758
                                    -> case coe v42 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v48
                                           -> coe
                                                du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2)
                                                (coe v3) (coe v4) (coe v5) (coe v6)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                   (coe v7) (coe v6))
                                                (coe v35) (coe v9) (coe v10) (coe v11)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                                      v48)
                                                   (coe v43))
                                                (coe v30) (coe v14) (coe v15) (coe v16) (coe v17)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_again_2768 v48
                                    -> case coe v42 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v51
                                           -> case coe v16 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v52 v53
                                                  -> case coe v53 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v54 v55
                                                         -> case coe v17 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v56 v57
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'plain_1346
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                           (coe v7) (coe v6))
                                                                        (coe v35) (coe v9) (coe v10)
                                                                        (coe v11)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                                                              v51)
                                                                           (coe v43))
                                                                        (coe v30) (coe v14)
                                                                        (coe v52) (coe v54)
                                                                        (coe v56))
                                                                     (coe
                                                                        du_plainA_1382 (coe v0)
                                                                        (coe v1) (coe v2) (coe v3)
                                                                        (coe v4) (coe v5) (coe v6)
                                                                        (coe v7) (coe v35) (coe v36)
                                                                        (coe v9) (coe v43) (coe v12)
                                                                        (coe v29)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_walkV_874
                                                                           (coe v6)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                              (coe v7) (coe v6))
                                                                           (coe v35) (coe v36))
                                                                        (coe v51) (coe v48)
                                                                        (coe v52) (coe v15)
                                                                        (coe v55) (coe v57))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2) (coe v3)
                           (coe v4) (coe v5) (coe v6)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v7)
                              (coe v6))
                           (coe v35) (coe v9) (coe v10) (coe v11) (coe v25) (coe v30)
                           (coe v14) (coe v15) (coe v16) (coe v17)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'tmp_2540 v26 v27 v29 v30 v31
        -> coe
             du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
             (coe v11) (coe v12) (coe v29) (coe v14) (coe v15) (coe v16)
             (coe v17)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget.plainA
d_plainA_1382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_plainA_1382 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
              v15 ~v16 v17 v18 v19 v20 v21 v22
  = du_plainA_1382
      v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17 v18 v19 v20
      v21 v22
du_plainA_1382 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_plainA_1382 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17 v18 v19 v20
  = case coe v14 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'L_836
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v29 v32 v33
               -> case coe v29 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v34 v35
                      -> case coe v34 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v36 v37
                             -> case coe v35 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v38 v39
                                    -> case coe v39 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v40 v41
                                           -> case coe v40 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v42
                                                  -> case coe v32 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v47 v48
                                                         -> case coe v47 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v50 v53 v54
                                                                -> case coe v54 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v56 v59 v60
                                                                       -> case coe v48 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v62 v65 v66
                                                                              -> case coe v66 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v68 v71 v72
                                                                                     -> case coe
                                                                                               v71 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v78 v79
                                                                                            -> case coe
                                                                                                      v79 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v81 v84 v85
                                                                                                   -> case coe
                                                                                                             v9 of
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v92 v93
                                                                                                          -> case coe
                                                                                                                    v19 of
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v94 v95
                                                                                                                 -> coe
                                                                                                                      du_spends'45'plain_1346
                                                                                                                      (coe
                                                                                                                         v0)
                                                                                                                      (coe
                                                                                                                         v1)
                                                                                                                      (coe
                                                                                                                         v2)
                                                                                                                      (coe
                                                                                                                         v3)
                                                                                                                      (coe
                                                                                                                         v4)
                                                                                                                      (coe
                                                                                                                         v5)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                     (coe
                                                                                                                                        v42))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                         (coe
                                                                                                                            v36))
                                                                                                                      (coe
                                                                                                                         v7)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     v36)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     v36)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        v40)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                    (coe
                                                                                                                                                       v42))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                  v7
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                        (coe
                                                                                                                                           v36))
                                                                                                                                     v59
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                    (coe
                                                                                                                                                       v42))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                                     (coe
                                                                                                                                        v36))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                       (coe
                                                                                                                                                          v42))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              v36)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v40)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    v40)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                              (coe
                                                                                                                                                 v36))
                                                                                                                                           v84
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v36)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    v40)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                          (coe
                                                                                                                                                             v42))
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v36)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       v40)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                (coe
                                                                                                                                                                   v42))
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       v40)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                      (coe
                                                                                                                                                                         v42))
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     v36)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           v40)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                       (coe
                                                                                                                                                          v42))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              v40)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                          (coe
                                                                                                                                                             v42))
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                     (coe
                                                                                                                                        v36))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622
                                                                                                                            v92
                                                                                                                            v93))
                                                                                                                      (coe
                                                                                                                         v10)
                                                                                                                      (coe
                                                                                                                         v15)
                                                                                                                      (coe
                                                                                                                         v11)
                                                                                                                      (coe
                                                                                                                         v12)
                                                                                                                      (coe
                                                                                                                         v16)
                                                                                                                      (coe
                                                                                                                         v17)
                                                                                                                      (coe
                                                                                                                         v18)
                                                                                                                      (coe
                                                                                                                         v95)
                                                                                                                      (coe
                                                                                                                         v20)
                                                                                                               _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                        _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'N_850
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v28 v31 v32
               -> case coe v28 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v33 v34
                      -> case coe v33 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v35 v36
                             -> case coe v31 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v41 v42
                                    -> case coe v41 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v44 v47 v48
                                           -> case coe v48 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v50 v53 v54
                                                  -> case coe v42 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v56 v59 v60
                                                         -> case coe v60 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v62 v65 v66
                                                                -> case coe v65 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v72 v73
                                                                       -> case coe v73 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v75 v78 v79
                                                                              -> case coe v9 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v85 v86
                                                                                     -> case coe
                                                                                               v19 of
                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v87 v88
                                                                                            -> coe
                                                                                                 du_spends'45'plain_1346
                                                                                                 (coe
                                                                                                    v0)
                                                                                                 (coe
                                                                                                    v1)
                                                                                                 (coe
                                                                                                    v2)
                                                                                                 (coe
                                                                                                    v3)
                                                                                                 (coe
                                                                                                    v4)
                                                                                                 (coe
                                                                                                    v5)
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                    (coe
                                                                                                       v35))
                                                                                                 (coe
                                                                                                    v7)
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                v35)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                v35)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             v7
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                   (coe
                                                                                                                      v35))
                                                                                                                v53
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                (coe
                                                                                                                   v35))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         v35)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                         (coe
                                                                                                                            v35))
                                                                                                                      v78
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            v35)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            v35)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                v35)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                (coe
                                                                                                                   v35))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634
                                                                                                       v85
                                                                                                       v86))
                                                                                                 (coe
                                                                                                    v10)
                                                                                                 (coe
                                                                                                    v15)
                                                                                                 (coe
                                                                                                    v11)
                                                                                                 (coe
                                                                                                    v12)
                                                                                                 (coe
                                                                                                    v16)
                                                                                                 (coe
                                                                                                    v17)
                                                                                                 (coe
                                                                                                    v18)
                                                                                                 (coe
                                                                                                    v88)
                                                                                                 (coe
                                                                                                    v20)
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'no_860
        -> case coe v17 of
             0 -> coe seq (coe v16) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             _ -> let v25 = subInt (coe v17) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2) (coe v3)
                       (coe v4) (coe v5) (coe v6) (coe v7)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v8 v9)
                       (coe v10) (coe v15) (coe v11) (coe v12) (coe v16) (coe v25)
                       (coe v18) (coe v19) (coe v20))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget.spends-plainM
d_spends'45'plainM_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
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
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_spends'45'plainM_1414 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                        v13 v14 v15 v16 v17 v18 v19 v20
  = du_spends'45'plainM_1414
      v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
      v20
du_spends'45'plainM_1414 ::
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
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_spends'45'plainM_1414 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                         v13 v14 v15 v16 v17 v18 v19
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'id_2566 v24 v25
        -> coe
             du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7))
             (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v5 v24
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782) v8)
             (coe v9) (coe v11) (coe v12) (coe v13) (coe v25) (coe v16)
             (coe v17) (coe v18) (coe v19)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'one_2572
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'b_2580
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'μ_2588
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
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
                                         du_spends'45'plainM_1414 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v27) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_spends'45'plainM_1414 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                         du_spends'45'plainM_1414 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v28) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_spends'45'plainM_1414 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                                  -> case coe v18 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v50 v51
                                                         -> case coe v51 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v52 v53
                                                                -> case coe v19 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v54 v55
                                                                       -> coe
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                            (coe
                                                                               du_spends'45'plainM_1414
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v6) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v31) (coe v35)
                                                                               (coe v12) (coe v24)
                                                                               (coe v27) (coe v29)
                                                                               (coe v16) (coe v50)
                                                                               (coe v52) (coe v54))
                                                                            (coe
                                                                               du_spends'45'plainM_1414
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v6) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v32) (coe v36)
                                                                               (coe v43)
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                  (coe v44)
                                                                                  (coe v49))
                                                                               (coe v28) (coe v47)
                                                                               (coe v50) (coe v17)
                                                                               (coe v53) (coe v55))
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v46
                                           -> case coe v18 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v47 v48
                                                  -> case coe v48 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v49 v50
                                                         -> case coe v19 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v51 v52
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'plainM_1414
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v31) (coe v35)
                                                                        (coe v12) (coe v24)
                                                                        (coe v27) (coe v29)
                                                                        (coe v16) (coe v47)
                                                                        (coe v49) (coe v51))
                                                                     (coe
                                                                        du_spends'45'plainM_1414
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v32) (coe v36)
                                                                        (coe v43) (coe v13)
                                                                        (coe v28) (coe v46)
                                                                        (coe v47) (coe v17)
                                                                        (coe v50) (coe v52))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  du_spends'45'plainM_1414 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v31)
                                  (coe v35) (coe v12) (coe v24) (coe v27) (coe v29) (coe v16)
                                  (coe v17) (coe v18) (coe v19)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget.spends-plainMB
d_spends'45'plainMB_1448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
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
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_spends'45'plainMB_1448 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 ~v9 v10 v11
                         v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
  = du_spends'45'plainMB_1448
      v0 v1 v2 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
      v21
du_spends'45'plainMB_1448 ::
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
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_spends'45'plainMB_1448 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                          v13 v14 v15 v16 v17 v18 v19
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'id_2668 v24 v25
        -> coe
             du_spends'45'plain_1346 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7))
                (coe v5))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v5 v24
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v8)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v11 v9)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990) (coe v12)
             (coe v13) (coe v25) (coe v16) (coe v17) (coe v18) (coe v19)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'one_2674
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'b_2682
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'μ_2690
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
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
                                         du_spends'45'plainMB_1448 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v27) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_spends'45'plainMB_1448 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                         du_spends'45'plainMB_1448 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v28) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_spends'45'plainMB_1448 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                                  -> case coe v18 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v50 v51
                                                         -> case coe v51 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v52 v53
                                                                -> case coe v19 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v54 v55
                                                                       -> coe
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                            (coe
                                                                               du_spends'45'plainMB_1448
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v6) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v31) (coe v35)
                                                                               (coe v12) (coe v24)
                                                                               (coe v27) (coe v29)
                                                                               (coe v16) (coe v50)
                                                                               (coe v52) (coe v54))
                                                                            (coe
                                                                               du_spends'45'plainMB_1448
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v6) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v32) (coe v36)
                                                                               (coe v43)
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                  (coe v44)
                                                                                  (coe v49))
                                                                               (coe v28) (coe v47)
                                                                               (coe v50) (coe v17)
                                                                               (coe v53) (coe v55))
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v46
                                           -> case coe v18 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v47 v48
                                                  -> case coe v48 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v49 v50
                                                         -> case coe v19 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v51 v52
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'plainMB_1448
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v31) (coe v35)
                                                                        (coe v12) (coe v24)
                                                                        (coe v27) (coe v29)
                                                                        (coe v16) (coe v47)
                                                                        (coe v49) (coe v51))
                                                                     (coe
                                                                        du_spends'45'plainMB_1448
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v32) (coe v36)
                                                                        (coe v43) (coe v13)
                                                                        (coe v28) (coe v46)
                                                                        (coe v47) (coe v17)
                                                                        (coe v50) (coe v52))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  du_spends'45'plainMB_1448 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v31)
                                  (coe v35) (coe v12) (coe v24) (coe v27) (coe v29) (coe v16)
                                  (coe v17) (coe v18) (coe v19)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget._.spends-uncut
d_spends'45'uncut_1882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_spends'45'uncut_1882 v0 v1 v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12
                       v13 v14 v15 v16 v17 v18 v19 v20 v21
  = du_spends'45'uncut_1882
      v0 v1 v2 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
      v21
du_spends'45'uncut_1882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_spends'45'uncut_1882 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                        v13 v14 v15 v16 v17 v18 v19
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'move_2152 v28
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8728'_2180 v28 v31 v32 v33 v34
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v36 v39 v40
               -> case coe v34 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v45
                      -> case coe v28 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v46 v47
                             -> case coe v18 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v48 v49
                                    -> case coe v49 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v50 v51
                                           -> case coe v19 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v52 v53
                                                  -> coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe
                                                          du_spends'45'uncut_1882 (coe v0) (coe v1)
                                                          (coe v2) erased (coe v4) (coe v5) (coe v6)
                                                          (coe v7) (coe v36) (coe v40) (coe v10)
                                                          (coe v11) (coe v12) (coe v28) (coe v31)
                                                          (coe v33) (coe v16) (coe v48) (coe v50)
                                                          (coe v52))
                                                       (coe
                                                          du_spends'45'uncut_1882 (coe v0) (coe v1)
                                                          (coe v2) erased (coe v4) (coe v5) (coe v6)
                                                          (coe v36) (coe v8) (coe v39) (coe v10)
                                                          (coe v46) (coe v47) (coe v13) (coe v32)
                                                          (coe v45) (coe v48) (coe v17) (coe v51)
                                                          (coe v53))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2) erased (coe v4)
                           (coe v5) (coe v6) (coe v7) (coe v36) (coe v40) (coe v10) (coe v11)
                           (coe v12) (coe v28) (coe v31) (coe v33) (coe v16) (coe v17)
                           (coe v18) (coe v19)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8855'_2216 v30 v33 v34 v35 v36
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v37 v38
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v39 v40
                      -> case coe v9 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v46 v47
                             -> case coe v11 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v50 v51
                                    -> case coe v36 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v56
                                           -> case coe v30 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v57 v58
                                                  -> case coe v56 of
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v59 v62
                                                         -> case coe v13 of
                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v63 v64
                                                                -> case coe v18 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v65 v66
                                                                       -> case coe v66 of
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v67 v68
                                                                              -> case coe v19 of
                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v69 v70
                                                                                     -> coe
                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                          (coe
                                                                                             du_spends'45'uncut_1882
                                                                                             (coe
                                                                                                v0)
                                                                                             (coe
                                                                                                v1)
                                                                                             (coe
                                                                                                v2)
                                                                                             erased
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                v5)
                                                                                             (coe
                                                                                                v6)
                                                                                             (coe
                                                                                                v37)
                                                                                             (coe
                                                                                                v39)
                                                                                             (coe
                                                                                                v46)
                                                                                             (coe
                                                                                                v10)
                                                                                             (coe
                                                                                                v50)
                                                                                             (coe
                                                                                                v12)
                                                                                             (coe
                                                                                                v30)
                                                                                             (coe
                                                                                                v33)
                                                                                             (coe
                                                                                                v35)
                                                                                             (coe
                                                                                                v16)
                                                                                             (coe
                                                                                                v65)
                                                                                             (coe
                                                                                                v67)
                                                                                             (coe
                                                                                                v69))
                                                                                          (coe
                                                                                             du_spends'45'uncut_1882
                                                                                             (coe
                                                                                                v0)
                                                                                             (coe
                                                                                                v1)
                                                                                             (coe
                                                                                                v2)
                                                                                             erased
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                v5)
                                                                                             (coe
                                                                                                v6)
                                                                                             (coe
                                                                                                v38)
                                                                                             (coe
                                                                                                v40)
                                                                                             (coe
                                                                                                v47)
                                                                                             (coe
                                                                                                v10)
                                                                                             (coe
                                                                                                v51)
                                                                                             (coe
                                                                                                v58)
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                                (coe
                                                                                                   v59)
                                                                                                (coe
                                                                                                   v64))
                                                                                             (coe
                                                                                                v34)
                                                                                             (coe
                                                                                                v62)
                                                                                             (coe
                                                                                                v65)
                                                                                             (coe
                                                                                                v17)
                                                                                             (coe
                                                                                                v68)
                                                                                             (coe
                                                                                                v70))
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v61
                                                         -> case coe v18 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v62 v63
                                                                -> case coe v63 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v64 v65
                                                                       -> case coe v19 of
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v66 v67
                                                                              -> coe
                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                   (coe
                                                                                      du_spends'45'uncut_1882
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      erased
                                                                                      (coe v4)
                                                                                      (coe v5)
                                                                                      (coe v6)
                                                                                      (coe v37)
                                                                                      (coe v39)
                                                                                      (coe v46)
                                                                                      (coe v10)
                                                                                      (coe v50)
                                                                                      (coe v12)
                                                                                      (coe v30)
                                                                                      (coe v33)
                                                                                      (coe v35)
                                                                                      (coe v16)
                                                                                      (coe v62)
                                                                                      (coe v64)
                                                                                      (coe v66))
                                                                                   (coe
                                                                                      du_spends'45'uncut_1882
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      erased
                                                                                      (coe v4)
                                                                                      (coe v5)
                                                                                      (coe v6)
                                                                                      (coe v38)
                                                                                      (coe v40)
                                                                                      (coe v47)
                                                                                      (coe v10)
                                                                                      (coe v51)
                                                                                      (coe v58)
                                                                                      (coe v13)
                                                                                      (coe v34)
                                                                                      (coe v61)
                                                                                      (coe v62)
                                                                                      (coe v17)
                                                                                      (coe v65)
                                                                                      (coe v67))
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                           -> coe
                                                du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2)
                                                erased (coe v4) (coe v5) (coe v6) (coe v37)
                                                (coe v39) (coe v46) (coe v10) (coe v50) (coe v12)
                                                (coe v30) (coe v33) (coe v35) (coe v16) (coe v17)
                                                (coe v18) (coe v19)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'leaf_2238 v30
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'view_2270 v23 v24 v26 v29 v30 v33 v34 v35 v36
        -> coe
             du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2) erased (coe v4)
             (coe v5) (coe v23) (coe v24) (coe v8) (coe v26) (coe v29) (coe v30)
             (coe v12) (coe v13) (coe v33) (coe v36) (coe v16) (coe v17)
             (coe v18) (coe v19)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'call_2306 v23 v24 v25 v27 v28 v31 v32 v35 v36 v37 v38
        -> coe
             du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2) erased (coe v23)
             (coe v27) (coe v24) (coe v25) (coe v8) (coe v28) (coe v31)
             (coe v32) (coe v12) (coe v13) (coe v35) (coe v38) (coe v16)
             (coe v17) (coe v18) (coe v19)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata_2336 v27 v30 v31 v33 v34 v35
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v36 v38 v41 v42 v43
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v45 v46
                      -> case coe v35 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v51
                             -> case coe v27 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v52 v53
                                    -> case coe v18 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v54 v55
                                           -> case coe v55 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v56 v57
                                                  -> case coe v57 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v58 v59
                                                         -> case coe v19 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v60 v61
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'uncutM_1950
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v4) (coe v5) (coe v6)
                                                                        (coe v8) (coe v36) (coe v43)
                                                                        (coe v10) (coe v36)
                                                                        (coe v46) (coe v12)
                                                                        (coe v27) (coe v30)
                                                                        (coe v34) (coe v16)
                                                                        (coe v56) (coe v58)
                                                                        (coe v60))
                                                                     (coe
                                                                        du_spends'45'uncut_1882
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        erased (coe v4) (coe v5)
                                                                        (coe v6)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                           (coe v36) (coe v8))
                                                                        (coe v8) (coe v43) (coe v10)
                                                                        (coe v52) (coe v53)
                                                                        (coe v13) (coe v31)
                                                                        (coe v51) (coe v56)
                                                                        (coe v17) (coe v59)
                                                                        (coe v61))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> case coe v18 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v48 v49
                                    -> coe
                                         du_spends'45'uncutM_1950 (coe v0) (coe v1) (coe v2)
                                         (coe v4) (coe v5) (coe v6) (coe v8) (coe v36) (coe v43)
                                         (coe v10) (coe v36) (coe v46) (coe v12) (coe v27) (coe v30)
                                         (coe v34) (coe v16) (coe v17) (coe v49) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'bcata_2396 v28 v31 v32 v34 v35
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v36 v38 v41 v42 v43
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v46 v47
                      -> case coe v46 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v49 v50
                             -> case coe v35 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v55
                                    -> case coe v28 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v56 v57
                                           -> case coe v18 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v58 v59
                                                  -> case coe v59 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v60 v61
                                                         -> case coe v19 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v62 v63
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'uncutMB_1984
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v4) (coe v5) (coe v38)
                                                                        (coe v8) (coe v36) (coe v43)
                                                                        (coe v47) (coe v36)
                                                                        (coe v50) (coe v12)
                                                                        (coe v28) (coe v31)
                                                                        (coe v34) (coe v16)
                                                                        (coe v58) (coe v60)
                                                                        (coe v62))
                                                                     (coe
                                                                        du_spends'45'uncut_1882
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        erased (coe v4) (coe v5)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                              (coe v36)
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                 (coe v36)))
                                                                           (coe v38))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                              (coe v36))
                                                                           (coe v8))
                                                                        (coe v8) (coe v43)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                                           v50 v47)
                                                                        (coe v56) (coe v57)
                                                                        (coe v13) (coe v32)
                                                                        (coe v55) (coe v58)
                                                                        (coe v17) (coe v61)
                                                                        (coe v63))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                    -> coe
                                         du_spends'45'uncutMB_1984 (coe v0) (coe v1) (coe v2)
                                         (coe v4) (coe v5) (coe v38) (coe v8) (coe v36) (coe v43)
                                         (coe v47) (coe v36) (coe v50) (coe v12) (coe v28) (coe v31)
                                         (coe v34) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'lend_2420 v31
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v32 v33
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v34 v35
                      -> case coe v9 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v40
                             -> case coe v11 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v43 v44
                                    -> case coe v31 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v45 v48
                                           -> case coe v13 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v49 v50
                                                  -> coe
                                                       du_spends'45'uncut_1882 (coe v0) (coe v1)
                                                       (coe v2) erased (coe v4) (coe v5)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                          (coe v6) (coe v32))
                                                       (coe v33) (coe v35) (coe v40)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                          v10 v43)
                                                       (coe v44) (coe v12)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                          (coe v45) (coe v50))
                                                       (coe v14) (coe v48) (coe v16) (coe v17)
                                                       (coe v18) (coe v19)
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v47
                                           -> coe
                                                du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2)
                                                erased (coe v4) (coe v5)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                   (coe v6) (coe v32))
                                                (coe v33) (coe v35) (coe v40)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                   v10 v43)
                                                (coe v44) (coe v12) (coe v13) (coe v14) (coe v47)
                                                (coe v16) (coe v17) (coe v18) (coe v19)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'op_2436 v24 v27
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'opend_2452 v27
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v28
               -> case coe v13 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stop_1220 v30
                      -> case coe v30 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_halted_1208
                             -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_exhausted_1210
                             -> case coe v18 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v31 v32
                                    -> coe v3 v28 v11 v14 v27 v31 v19
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'iter_2478 v27 v30 v31 v32 v33
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v37 v38
               -> case coe v33 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v43
                      -> case coe v27 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v44 v45
                             -> case coe v43 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_done_2758
                                    -> case coe v44 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v50
                                           -> coe
                                                du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2)
                                                erased (coe v4) (coe v5) (coe v6) (coe v7)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                   (coe v8) (coe v7))
                                                (coe v37) (coe v10) (coe v11) (coe v12)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                                      v50)
                                                   (coe v45))
                                                (coe v30) (coe v32) (coe v16) (coe v17) (coe v18)
                                                (coe v19)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_again_2768 v50
                                    -> case coe v44 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v53
                                           -> case coe v18 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v54 v55
                                                  -> case coe v55 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v56 v57
                                                         -> case coe v19 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v58 v59
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'uncut_1882
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        erased (coe v4) (coe v5)
                                                                        (coe v6) (coe v7)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                           (coe v8) (coe v7))
                                                                        (coe v37) (coe v10)
                                                                        (coe v11) (coe v12)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                                                              v53)
                                                                           (coe v45))
                                                                        (coe v30) (coe v32)
                                                                        (coe v16) (coe v54)
                                                                        (coe v56) (coe v58))
                                                                     (coe
                                                                        du_uncutA_1918 (coe v0)
                                                                        (coe v1) (coe v2) (coe v4)
                                                                        (coe v5) (coe v6) (coe v7)
                                                                        (coe v8) (coe v37) (coe v38)
                                                                        (coe v10) (coe v45)
                                                                        (coe v13) (coe v31)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_walkV_874
                                                                           (coe v7)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                              (coe v8) (coe v7))
                                                                           (coe v37) (coe v38))
                                                                        (coe v53) (coe v50)
                                                                        (coe v54) (coe v17)
                                                                        (coe v57) (coe v59))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2) erased (coe v4)
                           (coe v5) (coe v6) (coe v7)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v8)
                              (coe v7))
                           (coe v37) (coe v10) (coe v11) (coe v12) (coe v27) (coe v30)
                           (coe v32) (coe v16) (coe v17) (coe v18) (coe v19)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'tmp_2540 v28 v29 v31 v32 v33
        -> coe
             du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2) erased (coe v4)
             (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
             (coe v12) (coe v13) (coe v28) (coe v31) (coe v16) (coe v17)
             (coe v18) (coe v19)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget._.uncutA
d_uncutA_1918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_uncutA_1918 v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
              v15 v16 v17 ~v18 v19 v20 v21 v22 v23 v24
  = du_uncutA_1918
      v0 v1 v2 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v19 v20 v21
      v22 v23 v24
du_uncutA_1918 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_uncutA_1918 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17 v18 v19 v20
  = case coe v14 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'L_836
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v29 v32 v33
               -> case coe v29 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v34 v35
                      -> case coe v34 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v36 v37
                             -> case coe v35 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v38 v39
                                    -> case coe v39 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v40 v41
                                           -> case coe v40 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v42
                                                  -> case coe v32 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v47 v48
                                                         -> case coe v47 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v50 v53 v54
                                                                -> case coe v54 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v56 v59 v60
                                                                       -> case coe v48 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v62 v65 v66
                                                                              -> case coe v66 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v68 v71 v72
                                                                                     -> case coe
                                                                                               v71 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v78 v79
                                                                                            -> case coe
                                                                                                      v79 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v81 v84 v85
                                                                                                   -> case coe
                                                                                                             v9 of
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v92 v93
                                                                                                          -> case coe
                                                                                                                    v19 of
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v94 v95
                                                                                                                 -> coe
                                                                                                                      du_spends'45'uncut_1882
                                                                                                                      (coe
                                                                                                                         v0)
                                                                                                                      (coe
                                                                                                                         v1)
                                                                                                                      (coe
                                                                                                                         v2)
                                                                                                                      erased
                                                                                                                      (coe
                                                                                                                         v3)
                                                                                                                      (coe
                                                                                                                         v4)
                                                                                                                      (coe
                                                                                                                         v5)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                     (coe
                                                                                                                                        v42))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                         (coe
                                                                                                                            v36))
                                                                                                                      (coe
                                                                                                                         v7)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     v36)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     v36)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        v40)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                    (coe
                                                                                                                                                       v42))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                  v7
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                        (coe
                                                                                                                                           v36))
                                                                                                                                     v59
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                    (coe
                                                                                                                                                       v42))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                                     (coe
                                                                                                                                        v36))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                       (coe
                                                                                                                                                          v42))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              v36)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v40)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    v40)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                              (coe
                                                                                                                                                 v36))
                                                                                                                                           v84
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v36)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    v40)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                          (coe
                                                                                                                                                             v42))
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v36)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       v40)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                (coe
                                                                                                                                                                   v42))
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       v40)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                      (coe
                                                                                                                                                                         v42))
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     v36)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           v40)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                       (coe
                                                                                                                                                          v42))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              v40)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                          (coe
                                                                                                                                                             v42))
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                     (coe
                                                                                                                                        v36))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622
                                                                                                                            v92
                                                                                                                            v93))
                                                                                                                      (coe
                                                                                                                         v10)
                                                                                                                      (coe
                                                                                                                         v15)
                                                                                                                      (coe
                                                                                                                         v11)
                                                                                                                      (coe
                                                                                                                         v12)
                                                                                                                      (coe
                                                                                                                         v13)
                                                                                                                      (coe
                                                                                                                         v16)
                                                                                                                      (coe
                                                                                                                         v17)
                                                                                                                      (coe
                                                                                                                         v18)
                                                                                                                      (coe
                                                                                                                         v95)
                                                                                                                      (coe
                                                                                                                         v20)
                                                                                                               _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                        _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'N_850
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v28 v31 v32
               -> case coe v28 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v33 v34
                      -> case coe v33 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v35 v36
                             -> case coe v31 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v41 v42
                                    -> case coe v41 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v44 v47 v48
                                           -> case coe v48 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v50 v53 v54
                                                  -> case coe v42 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v56 v59 v60
                                                         -> case coe v60 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v62 v65 v66
                                                                -> case coe v65 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v72 v73
                                                                       -> case coe v73 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v75 v78 v79
                                                                              -> case coe v9 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v85 v86
                                                                                     -> case coe
                                                                                               v19 of
                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v87 v88
                                                                                            -> coe
                                                                                                 du_spends'45'uncut_1882
                                                                                                 (coe
                                                                                                    v0)
                                                                                                 (coe
                                                                                                    v1)
                                                                                                 (coe
                                                                                                    v2)
                                                                                                 erased
                                                                                                 (coe
                                                                                                    v3)
                                                                                                 (coe
                                                                                                    v4)
                                                                                                 (coe
                                                                                                    v5)
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                    (coe
                                                                                                       v35))
                                                                                                 (coe
                                                                                                    v7)
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                v35)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                v35)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             v7
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                   (coe
                                                                                                                      v35))
                                                                                                                v53
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                (coe
                                                                                                                   v35))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         v35)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                         (coe
                                                                                                                            v35))
                                                                                                                      v78
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            v35)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            v35)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                v35)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                (coe
                                                                                                                   v35))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634
                                                                                                       v85
                                                                                                       v86))
                                                                                                 (coe
                                                                                                    v10)
                                                                                                 (coe
                                                                                                    v15)
                                                                                                 (coe
                                                                                                    v11)
                                                                                                 (coe
                                                                                                    v12)
                                                                                                 (coe
                                                                                                    v13)
                                                                                                 (coe
                                                                                                    v16)
                                                                                                 (coe
                                                                                                    v17)
                                                                                                 (coe
                                                                                                    v18)
                                                                                                 (coe
                                                                                                    v88)
                                                                                                 (coe
                                                                                                    v20)
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'no_860
        -> case coe v17 of
             0 -> coe seq (coe v16) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             _ -> let v25 = subInt (coe v17) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2) erased (coe v3)
                       (coe v4) (coe v5) (coe v6) (coe v7)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v8 v9)
                       (coe v10) (coe v15) (coe v11) (coe v12) (coe v13) (coe v16)
                       (coe v25) (coe v18) (coe v19) (coe v20))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget._.spends-uncutM
d_spends'45'uncutM_1950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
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
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_spends'45'uncutM_1950 v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11
                        v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
  = du_spends'45'uncutM_1950
      v0 v1 v2 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
      v21 v22
du_spends'45'uncutM_1950 ::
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
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_spends'45'uncutM_1950 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                         v13 v14 v15 v16 v17 v18 v19
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'id_2566 v24 v25
        -> coe
             du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2) erased (coe v3)
             (coe v4) (coe v5)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7))
             (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v5 v24
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782) v8)
             (coe v9) (coe v11) (coe v12) (coe v13) (coe v14) (coe v25)
             (coe v16) (coe v17) (coe v18) (coe v19)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'one_2572
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'b_2580
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'μ_2588
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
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
                                         du_spends'45'uncutM_1950 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v27) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_spends'45'uncutM_1950 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                         du_spends'45'uncutM_1950 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v28) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_spends'45'uncutM_1950 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                                  -> case coe v18 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v50 v51
                                                         -> case coe v51 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v52 v53
                                                                -> case coe v19 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v54 v55
                                                                       -> coe
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                            (coe
                                                                               du_spends'45'uncutM_1950
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v6) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v31) (coe v35)
                                                                               (coe v12) (coe v24)
                                                                               (coe v27) (coe v29)
                                                                               (coe v16) (coe v50)
                                                                               (coe v52) (coe v54))
                                                                            (coe
                                                                               du_spends'45'uncutM_1950
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v6) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v32) (coe v36)
                                                                               (coe v43)
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                  (coe v44)
                                                                                  (coe v49))
                                                                               (coe v28) (coe v47)
                                                                               (coe v50) (coe v17)
                                                                               (coe v53) (coe v55))
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v46
                                           -> case coe v18 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v47 v48
                                                  -> case coe v48 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v49 v50
                                                         -> case coe v19 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v51 v52
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'uncutM_1950
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v31) (coe v35)
                                                                        (coe v12) (coe v24)
                                                                        (coe v27) (coe v29)
                                                                        (coe v16) (coe v47)
                                                                        (coe v49) (coe v51))
                                                                     (coe
                                                                        du_spends'45'uncutM_1950
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v32) (coe v36)
                                                                        (coe v43) (coe v13)
                                                                        (coe v28) (coe v46)
                                                                        (coe v47) (coe v17)
                                                                        (coe v50) (coe v52))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  du_spends'45'uncutM_1950 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v31)
                                  (coe v35) (coe v12) (coe v24) (coe v27) (coe v29) (coe v16)
                                  (coe v17) (coe v18) (coe v19)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget._.spends-uncutMB
d_spends'45'uncutMB_1984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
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
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_spends'45'uncutMB_1984 v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 ~v11
                         v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
  = du_spends'45'uncutMB_1984
      v0 v1 v2 v6 v7 v8 v9 v10 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
      v22 v23
du_spends'45'uncutMB_1984 ::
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
  Integer -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_spends'45'uncutMB_1984 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                          v13 v14 v15 v16 v17 v18 v19
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'id_2668 v24 v25
        -> coe
             du_spends'45'uncut_1882 (coe v0) (coe v1) (coe v2) erased (coe v3)
             (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7))
                (coe v5))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v5 v24
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v8)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v11 v9)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990) (coe v12)
             (coe v13) (coe v14) (coe v25) (coe v16) (coe v17) (coe v18)
             (coe v19)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'one_2674
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'b_2682
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'μ_2690
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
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
                                         du_spends'45'uncutMB_1984 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v27) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_spends'45'uncutMB_1984 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                         du_spends'45'uncutMB_1984 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v28) (coe v31) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v32) (coe v37))
                                         (coe v14) (coe v35) (coe v16) (coe v17) (coe v18) (coe v19)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v34
                             -> coe
                                  du_spends'45'uncutMB_1984 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                                  -> case coe v18 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v50 v51
                                                         -> case coe v51 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v52 v53
                                                                -> case coe v19 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v54 v55
                                                                       -> coe
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                            (coe
                                                                               du_spends'45'uncutMB_1984
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v6) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v31) (coe v35)
                                                                               (coe v12) (coe v24)
                                                                               (coe v27) (coe v29)
                                                                               (coe v16) (coe v50)
                                                                               (coe v52) (coe v54))
                                                                            (coe
                                                                               du_spends'45'uncutMB_1984
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v6) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v32) (coe v36)
                                                                               (coe v43)
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                  (coe v44)
                                                                                  (coe v49))
                                                                               (coe v28) (coe v47)
                                                                               (coe v50) (coe v17)
                                                                               (coe v53) (coe v55))
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v46
                                           -> case coe v18 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v47 v48
                                                  -> case coe v48 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v49 v50
                                                         -> case coe v19 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v51 v52
                                                                -> coe
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                     (coe
                                                                        du_spends'45'uncutMB_1984
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v31) (coe v35)
                                                                        (coe v12) (coe v24)
                                                                        (coe v27) (coe v29)
                                                                        (coe v16) (coe v47)
                                                                        (coe v49) (coe v51))
                                                                     (coe
                                                                        du_spends'45'uncutMB_1984
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v32) (coe v36)
                                                                        (coe v43) (coe v13)
                                                                        (coe v28) (coe v46)
                                                                        (coe v47) (coe v17)
                                                                        (coe v50) (coe v52))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  du_spends'45'uncutMB_1984 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v31)
                                  (coe v35) (coe v12) (coe v24) (coe v27) (coe v29) (coe v16)
                                  (coe v17) (coe v18) (coe v19)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget.seq
d_seq_2386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_seq_2386 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_seq_2386 v5 v6 v7 v8 v9 v10
du_seq_2386 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_seq_2386 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v4)
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'691''45''8804'_3684
            v2 v0 (addInt (coe v1) (coe v3)) v5)
         (coe
            MAlonzo.Code.Data.Nat.Properties.du_'8804''45'reflexive_2896
            (coe
               MAlonzo.Code.Function.Base.du_'8739'_'10217''45'__298
               (\ v6 v7 -> v7) (addInt (coe v2)) v0 (addInt (coe v1) (coe v3)))))
-- Once.LinCore.Events.Spends.Budget.same
d_same_2400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_same_2400 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 = du_same_2400 v4
du_same_2400 :: Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_same_2400 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v0)
-- Once.LinCore.Events.Spends.Budget.up1
d_up1_2408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_up1_2408 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_up1_2408 v5 v6 v7
du_up1_2408 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_up1_2408 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v2)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d_n'8804'1'43'n_2988
         (coe addInt (coe v0) (coe v1)))
-- Once.LinCore.Events.Spends.Budget.spent-rounds
d_spent'45'rounds_2440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_spent'45'rounds_2440 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                       v13 ~v14 v15 v16 v17 v18
  = du_spent'45'rounds_2440
      v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15 v16 v17 v18
du_spent'45'rounds_2440 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_spent'45'rounds_2440 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                        v13 v14 v15 v16
  = case coe v13 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'move_2152 v25
        -> coe du_same_2400 (coe v14)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8728'_2180 v25 v28 v29 v30 v31
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v33 v36 v37
               -> case coe v31 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v42
                      -> case coe v25 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v43 v44
                             -> case coe v16 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v45 v46
                                    -> case coe v46 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v47 v48
                                           -> coe
                                                du_seq_2386 (coe v45) (coe v15)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
                                                   (coe v0) (coe v1) (coe v2) (coe ())
                                                   (coe du_roundsAlg_618) (coe v3) (coe v4) (coe v5)
                                                   (coe v6) (coe v33) (coe v37) (coe v9) (coe v10)
                                                   (coe v11) (coe v25) (coe v30))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
                                                   (coe v0) (coe v1) (coe v2) (coe ())
                                                   (coe du_roundsAlg_618) (coe v3) (coe v4) (coe v5)
                                                   (coe v33) (coe v7) (coe v36) (coe v9) (coe v43)
                                                   (coe v44) (coe v12) (coe v42))
                                                (coe
                                                   du_spent'45'rounds_2440 (coe v0) (coe v1)
                                                   (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                                                   (coe v33) (coe v37) (coe v9) (coe v10) (coe v11)
                                                   (coe v25) (coe v30) (coe v14) (coe v45)
                                                   (coe v47))
                                                (coe
                                                   du_spent'45'rounds_2440 (coe v0) (coe v1)
                                                   (coe v2) (coe v3) (coe v4) (coe v5) (coe v33)
                                                   (coe v7) (coe v36) (coe v9) (coe v43) (coe v44)
                                                   (coe v12) (coe v42) (coe v45) (coe v15)
                                                   (coe v48))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2) (coe v3)
                           (coe v4) (coe v5) (coe v6) (coe v33) (coe v37) (coe v9) (coe v10)
                           (coe v11) (coe v25) (coe v30) (coe v14) (coe v15) (coe v16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8855'_2216 v27 v30 v31 v32 v33
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v34 v35
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v36 v37
                      -> case coe v8 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v43 v44
                             -> case coe v10 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v47 v48
                                    -> case coe v33 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v53
                                           -> case coe v27 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v54 v55
                                                  -> case coe v53 of
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v56 v59
                                                         -> case coe v12 of
                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v60 v61
                                                                -> case coe v16 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v62 v63
                                                                       -> case coe v63 of
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v64 v65
                                                                              -> coe
                                                                                   du_seq_2386
                                                                                   (coe v62)
                                                                                   (coe v15)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe ())
                                                                                      (coe
                                                                                         du_roundsAlg_618)
                                                                                      (coe v3)
                                                                                      (coe v4)
                                                                                      (coe v5)
                                                                                      (coe v34)
                                                                                      (coe v36)
                                                                                      (coe v43)
                                                                                      (coe v9)
                                                                                      (coe v47)
                                                                                      (coe v11)
                                                                                      (coe v27)
                                                                                      (coe v32))
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe ())
                                                                                      (coe
                                                                                         du_roundsAlg_618)
                                                                                      (coe v3)
                                                                                      (coe v4)
                                                                                      (coe v5)
                                                                                      (coe v35)
                                                                                      (coe v37)
                                                                                      (coe v44)
                                                                                      (coe v9)
                                                                                      (coe v48)
                                                                                      (coe v55)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                         (coe v56)
                                                                                         (coe v61))
                                                                                      (coe v59))
                                                                                   (coe
                                                                                      du_spent'45'rounds_2440
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe v3)
                                                                                      (coe v4)
                                                                                      (coe v5)
                                                                                      (coe v34)
                                                                                      (coe v36)
                                                                                      (coe v43)
                                                                                      (coe v9)
                                                                                      (coe v47)
                                                                                      (coe v11)
                                                                                      (coe v27)
                                                                                      (coe v32)
                                                                                      (coe v14)
                                                                                      (coe v62)
                                                                                      (coe v64))
                                                                                   (coe
                                                                                      du_spent'45'rounds_2440
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe v3)
                                                                                      (coe v4)
                                                                                      (coe v5)
                                                                                      (coe v35)
                                                                                      (coe v37)
                                                                                      (coe v44)
                                                                                      (coe v9)
                                                                                      (coe v48)
                                                                                      (coe v55)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                         (coe v56)
                                                                                         (coe v61))
                                                                                      (coe v59)
                                                                                      (coe v62)
                                                                                      (coe v15)
                                                                                      (coe v65))
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v58
                                                         -> case coe v16 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v59 v60
                                                                -> case coe v60 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v61 v62
                                                                       -> coe
                                                                            du_seq_2386 (coe v59)
                                                                            (coe v15)
                                                                            (coe
                                                                               MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe ())
                                                                               (coe
                                                                                  du_roundsAlg_618)
                                                                               (coe v3) (coe v4)
                                                                               (coe v5) (coe v34)
                                                                               (coe v36) (coe v43)
                                                                               (coe v9) (coe v47)
                                                                               (coe v11) (coe v27)
                                                                               (coe v32))
                                                                            (coe
                                                                               MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe ())
                                                                               (coe
                                                                                  du_roundsAlg_618)
                                                                               (coe v3) (coe v4)
                                                                               (coe v5) (coe v35)
                                                                               (coe v37) (coe v44)
                                                                               (coe v9) (coe v48)
                                                                               (coe v55) (coe v12)
                                                                               (coe v58))
                                                                            (coe
                                                                               du_spent'45'rounds_2440
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v34) (coe v36)
                                                                               (coe v43) (coe v9)
                                                                               (coe v47) (coe v11)
                                                                               (coe v27) (coe v32)
                                                                               (coe v14) (coe v59)
                                                                               (coe v61))
                                                                            (coe
                                                                               du_spent'45'rounds_2440
                                                                               (coe v0) (coe v1)
                                                                               (coe v2) (coe v3)
                                                                               (coe v4) (coe v5)
                                                                               (coe v35) (coe v37)
                                                                               (coe v44) (coe v9)
                                                                               (coe v48) (coe v55)
                                                                               (coe v12) (coe v58)
                                                                               (coe v59) (coe v15)
                                                                               (coe v62))
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                           -> coe
                                                du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2)
                                                (coe v3) (coe v4) (coe v5) (coe v34) (coe v36)
                                                (coe v43) (coe v9) (coe v47) (coe v11) (coe v27)
                                                (coe v32) (coe v14) (coe v15) (coe v16)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'leaf_2238 v27
        -> coe du_same_2400 (coe v14)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'view_2270 v20 v21 v23 v26 v27 v30 v31 v32 v33
        -> coe
             du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v20) (coe v21) (coe v7) (coe v23) (coe v26) (coe v27)
             (coe v11) (coe v12) (coe v33) (coe v14) (coe v15) (coe v16)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'call_2306 v20 v21 v22 v24 v25 v28 v29 v32 v33 v34 v35
        -> coe
             du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2) (coe v20)
             (coe v24) (coe v21) (coe v22) (coe v7) (coe v25) (coe v28)
             (coe v29) (coe v11) (coe v12) (coe v35) (coe v14) (coe v15)
             (coe v16)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata_2336 v24 v27 v28 v30 v31 v32
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v33 v35 v38 v39 v40
               -> case coe v10 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v42 v43
                      -> case coe v32 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v48
                             -> case coe v24 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v49 v50
                                    -> case coe v16 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v51 v52
                                           -> case coe v52 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v53 v54
                                                  -> case coe v54 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v55 v56
                                                         -> coe
                                                              du_seq_2386 (coe v53) (coe v15)
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMap_444
                                                                 (coe v0) (coe v1) (coe v2) (coe ())
                                                                 (coe du_roundsAlg_618) (coe v3)
                                                                 (coe v4) (coe v5) (coe v7)
                                                                 (coe v33) (coe v40) (coe v9)
                                                                 (coe v33) (coe v43) (coe v11)
                                                                 (coe v24) (coe v27) (coe v31))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
                                                                 (coe v0) (coe v1) (coe v2) (coe ())
                                                                 (coe du_roundsAlg_618) (coe v3)
                                                                 (coe v4) (coe v5)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                    (coe v33) (coe v7))
                                                                 (coe v7) (coe v40) (coe v9)
                                                                 (coe v49) (coe v50) (coe v12)
                                                                 (coe v48))
                                                              (coe
                                                                 du_spent'45'roundsM_2508 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe v5) (coe v7) (coe v33)
                                                                 (coe v40) (coe v9) (coe v33)
                                                                 (coe v43) (coe v11) (coe v24)
                                                                 (coe v27) (coe v31) (coe v14)
                                                                 (coe v53) (coe v55))
                                                              (coe
                                                                 du_spent'45'rounds_2440 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe v5)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                    (coe v33) (coe v7))
                                                                 (coe v7) (coe v40) (coe v9)
                                                                 (coe v49) (coe v50) (coe v12)
                                                                 (coe v48) (coe v53) (coe v15)
                                                                 (coe v56))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> case coe v16 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v45 v46
                                    -> coe
                                         du_spent'45'roundsM_2508 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v7) (coe v33) (coe v40)
                                         (coe v9) (coe v33) (coe v43) (coe v11) (coe v24) (coe v27)
                                         (coe v31) (coe v14) (coe v15) (coe v46)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'bcata_2396 v25 v28 v29 v31 v32
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v33 v35 v38 v39 v40
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v43 v44
                      -> case coe v43 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v46 v47
                             -> case coe v32 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v52
                                    -> case coe v25 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v53 v54
                                           -> case coe v16 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v55 v56
                                                  -> case coe v56 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v57 v58
                                                         -> coe
                                                              du_seq_2386 (coe v55) (coe v15)
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMapB_472
                                                                 (coe v0) (coe v1) (coe v2) (coe ())
                                                                 (coe du_roundsAlg_618) (coe v3)
                                                                 (coe v4) (coe v35) (coe v7)
                                                                 (coe v33) (coe v40) (coe v44)
                                                                 (coe v33) (coe v47) (coe v11)
                                                                 (coe v25) (coe v28) (coe v31))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldRun_418
                                                                 (coe v0) (coe v1) (coe v2) (coe ())
                                                                 (coe du_roundsAlg_618) (coe v3)
                                                                 (coe v4)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                       (coe v33)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                          (coe v33)))
                                                                    (coe v35))
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                       (coe v33))
                                                                    (coe v7))
                                                                 (coe v7) (coe v40)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                                    v47 v44)
                                                                 (coe v53) (coe v54) (coe v12)
                                                                 (coe v52))
                                                              (coe
                                                                 du_spent'45'roundsMB_2542 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe v35) (coe v7) (coe v33)
                                                                 (coe v40) (coe v44) (coe v33)
                                                                 (coe v47) (coe v11) (coe v25)
                                                                 (coe v28) (coe v31) (coe v14)
                                                                 (coe v55) (coe v57))
                                                              (coe
                                                                 du_spent'45'rounds_2440 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                       (coe v33)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                          (coe v33)))
                                                                    (coe v35))
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                       (coe v33))
                                                                    (coe v7))
                                                                 (coe v7) (coe v40)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                                    v47 v44)
                                                                 (coe v53) (coe v54) (coe v12)
                                                                 (coe v52) (coe v55) (coe v15)
                                                                 (coe v58))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                    -> coe
                                         du_spent'45'roundsMB_2542 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v35) (coe v7) (coe v33) (coe v40)
                                         (coe v44) (coe v33) (coe v47) (coe v11) (coe v25) (coe v28)
                                         (coe v31) (coe v14) (coe v15) (coe v16)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'lend_2420 v28
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v29 v30
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v31 v32
                      -> case coe v8 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v37
                             -> case coe v10 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v40 v41
                                    -> case coe v28 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v42 v45
                                           -> case coe v12 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v46 v47
                                                  -> coe
                                                       du_spent'45'rounds_2440 (coe v0) (coe v1)
                                                       (coe v2) (coe v3) (coe v4)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                          (coe v5) (coe v29))
                                                       (coe v30) (coe v32) (coe v37)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                          v9 v40)
                                                       (coe v41) (coe v11)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                          (coe v42) (coe v47))
                                                       (coe v45) (coe v14) (coe v15) (coe v16)
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v44
                                           -> coe
                                                du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2)
                                                (coe v3) (coe v4)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                   (coe v5) (coe v29))
                                                (coe v30) (coe v32) (coe v37)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                   v9 v40)
                                                (coe v41) (coe v11) (coe v12) (coe v44) (coe v14)
                                                (coe v15) (coe v16)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'op_2436 v21 v24
        -> coe du_same_2400 (coe v14)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'opend_2452 v24
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Events.Semantics.C_stop_1220 v25
               -> case coe v25 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_halted_1208
                      -> coe du_same_2400 (coe v14)
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_exhausted_1210
                      -> coe seq (coe v16) (coe du_same_2400 (coe v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'iter_2478 v24 v27 v28 v29 v30
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v34 v35
               -> case coe v30 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v40
                      -> case coe v24 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v41 v42
                             -> case coe v40 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_done_2758
                                    -> case coe v41 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v47
                                           -> coe
                                                du_up1_2408 (coe v15)
                                                (coe
                                                   du_rounds_652 v0 v1 v2 v3 v4 v5 v6
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                      (coe v7) (coe v6))
                                                   v34 v9 v10 v11
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                                         v47)
                                                      (coe v42))
                                                   v29)
                                                (coe
                                                   du_spent'45'rounds_2440 (coe v0) (coe v1)
                                                   (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                      (coe v7) (coe v6))
                                                   (coe v34) (coe v9) (coe v10) (coe v11)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                                         v47)
                                                      (coe v42))
                                                   (coe v29) (coe v14) (coe v15) (coe v16))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_again_2768 v47
                                    -> case coe v41 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v50
                                           -> case coe v16 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v51 v52
                                                  -> case coe v52 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v53 v54
                                                         -> coe
                                                              MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                                                              (coe
                                                                 du_spent'45'rounds_2440 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe v5) (coe v6)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                    (coe v7) (coe v6))
                                                                 (coe v34) (coe v9) (coe v10)
                                                                 (coe v11)
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                                                       v50)
                                                                    (coe v42))
                                                                 (coe v29) (coe v14) (coe v51)
                                                                 (coe v53))
                                                              (coe
                                                                 MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                                                                 (coe
                                                                    MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'691''45''8804'_3684
                                                                    (coe
                                                                       du_rounds_652 v0 v1 v2 v3 v4
                                                                       v5 v6
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                          (coe v7) (coe v6))
                                                                       v34 v9 v10 v11
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                                                             v50)
                                                                          (coe v42))
                                                                       v29)
                                                                    v51
                                                                    (addInt
                                                                       (coe
                                                                          addInt
                                                                          (coe (1 :: Integer))
                                                                          (coe
                                                                             du_rounds_652 v0 v1 v2
                                                                             v3 v4 v5 v6 v7
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                v34 v35)
                                                                             v9 v50 v42 v12 v47))
                                                                       (coe v15))
                                                                    (coe
                                                                       du_roundsA_2476 (coe v0)
                                                                       (coe v1) (coe v2) (coe v3)
                                                                       (coe v4) (coe v5) (coe v6)
                                                                       (coe v7) (coe v34) (coe v35)
                                                                       (coe v9) (coe v42) (coe v12)
                                                                       (coe v28)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_walkV_874
                                                                          (coe v6)
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                             (coe v7) (coe v6))
                                                                          (coe v34) (coe v35))
                                                                       (coe v50) (coe v47) (coe v51)
                                                                       (coe v15) (coe v54)))
                                                                 (coe
                                                                    MAlonzo.Code.Data.Nat.Properties.du_'8804''45'reflexive_2896
                                                                    (coe
                                                                       MAlonzo.Code.Function.Base.du_'8739'_'10217''45'__298
                                                                       (\ v55 v56 -> v56)
                                                                       (addInt
                                                                          (coe
                                                                             du_rounds_652 v0 v1 v2
                                                                             v3 v4 v5 v6
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                (coe v7) (coe v6))
                                                                             v34 v9 v10 v11
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                                                                   v50)
                                                                                (coe v42))
                                                                             v29))
                                                                       v51
                                                                       (addInt
                                                                          (coe
                                                                             addInt
                                                                             (coe (1 :: Integer))
                                                                             (coe
                                                                                du_rounds_652 v0 v1
                                                                                v2 v3 v4 v5 v6 v7
                                                                                (coe
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                   v34 v35)
                                                                                v9 v50 v42 v12 v47))
                                                                          (coe v15)))))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           du_up1_2408 (coe v15)
                           (coe
                              du_rounds_652 v0 v1 v2 v3 v4 v5 v6
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v7)
                                 (coe v6))
                              v34 v9 v10 v11 v24 v29)
                           (coe
                              du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2) (coe v3)
                              (coe v4) (coe v5) (coe v6)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v7)
                                 (coe v6))
                              (coe v34) (coe v9) (coe v10) (coe v11) (coe v24) (coe v29)
                              (coe v14) (coe v15) (coe v16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'tmp_2540 v25 v26 v28 v29 v30
        -> coe
             du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
             (coe v11) (coe v12) (coe v28) (coe v14) (coe v15) (coe v16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget.roundsA
d_roundsA_2476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_roundsA_2476 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 ~v16 v17 v18 v19 v20 v21
  = du_roundsA_2476
      v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17 v18 v19 v20
      v21
du_roundsA_2476 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_roundsA_2476 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                v15 v16 v17 v18 v19
  = case coe v14 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'L_836
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v28 v31 v32
               -> case coe v28 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v33 v34
                      -> case coe v33 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v35 v36
                             -> case coe v34 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v37 v38
                                    -> case coe v38 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v39 v40
                                           -> case coe v39 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v41
                                                  -> case coe v31 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v46 v47
                                                         -> case coe v46 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v49 v52 v53
                                                                -> case coe v53 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v55 v58 v59
                                                                       -> case coe v47 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v61 v64 v65
                                                                              -> case coe v65 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v67 v70 v71
                                                                                     -> case coe
                                                                                               v70 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v77 v78
                                                                                            -> case coe
                                                                                                      v78 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v80 v83 v84
                                                                                                   -> case coe
                                                                                                             v9 of
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v91 v92
                                                                                                          -> case coe
                                                                                                                    v19 of
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v93 v94
                                                                                                                 -> coe
                                                                                                                      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                                                                                                                      (coe
                                                                                                                         du_spent'45'rounds_2440
                                                                                                                         (coe
                                                                                                                            v0)
                                                                                                                         (coe
                                                                                                                            v1)
                                                                                                                         (coe
                                                                                                                            v2)
                                                                                                                         (coe
                                                                                                                            v3)
                                                                                                                         (coe
                                                                                                                            v4)
                                                                                                                         (coe
                                                                                                                            v5)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                        (coe
                                                                                                                                           v41))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                            (coe
                                                                                                                               v35))
                                                                                                                         (coe
                                                                                                                            v7)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        v35)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        v35)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           v39)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                       (coe
                                                                                                                                                          v41))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                     v7
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                           (coe
                                                                                                                                              v35))
                                                                                                                                        v58
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                       (coe
                                                                                                                                                          v41))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                                        (coe
                                                                                                                                           v35))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                          (coe
                                                                                                                                                             v41))
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v35)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    v39)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       v39)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                                 (coe
                                                                                                                                                    v35))
                                                                                                                                              v83
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    v35)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       v39)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                             (coe
                                                                                                                                                                v41))
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    v35)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                       (coe
                                                                                                                                                          v39)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                   (coe
                                                                                                                                                                      v41))
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                       (coe
                                                                                                                                                          v39)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                                      (coe
                                                                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                         (coe
                                                                                                                                                                            v41))
                                                                                                                                                                      (coe
                                                                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        v35)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              v39)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                          (coe
                                                                                                                                                             v41))
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v39)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                             (coe
                                                                                                                                                                v41))
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                        (coe
                                                                                                                                           v35))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622
                                                                                                                               v91
                                                                                                                               v92))
                                                                                                                         (coe
                                                                                                                            v10)
                                                                                                                         (coe
                                                                                                                            v15)
                                                                                                                         (coe
                                                                                                                            v11)
                                                                                                                         (coe
                                                                                                                            v12)
                                                                                                                         (coe
                                                                                                                            v16)
                                                                                                                         (coe
                                                                                                                            v17)
                                                                                                                         (coe
                                                                                                                            v18)
                                                                                                                         (coe
                                                                                                                            v94))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Data.Nat.Properties.d_n'8804'1'43'n_2988
                                                                                                                         (coe
                                                                                                                            addInt
                                                                                                                            (coe
                                                                                                                               du_rounds_652
                                                                                                                               v0
                                                                                                                               v1
                                                                                                                               v2
                                                                                                                               v3
                                                                                                                               v4
                                                                                                                               v5
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                              (coe
                                                                                                                                                 v41))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                                  (coe
                                                                                                                                     v35))
                                                                                                                               v7
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              v35)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              v35)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 v39)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                             (coe
                                                                                                                                                                v41))
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                           v7
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                                 (coe
                                                                                                                                                    v35))
                                                                                                                                              v58
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                             (coe
                                                                                                                                                                v41))
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                                              (coe
                                                                                                                                                 v35))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                (coe
                                                                                                                                                                   v41))
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       v35)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                       (coe
                                                                                                                                                          v39)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))))
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                          (coe
                                                                                                                                                             v39)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                                       (coe
                                                                                                                                                          v35))
                                                                                                                                                    v83
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                       (coe
                                                                                                                                                          v35)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                          (coe
                                                                                                                                                             v39)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                   (coe
                                                                                                                                                                      v41))
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                       (coe
                                                                                                                                                          v35)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                             (coe
                                                                                                                                                                v39)
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                                      (coe
                                                                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                         (coe
                                                                                                                                                                            v41))
                                                                                                                                                                      (coe
                                                                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                             (coe
                                                                                                                                                                v39)
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                                   (coe
                                                                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                                      (coe
                                                                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                                         (coe
                                                                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                                         (coe
                                                                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                                            (coe
                                                                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                               (coe
                                                                                                                                                                                  v41))
                                                                                                                                                                            (coe
                                                                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))))
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                           (coe
                                                                                                                                              v35)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                 (coe
                                                                                                                                                    v39)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                (coe
                                                                                                                                                                   v41))
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                                 (coe
                                                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                                    (coe
                                                                                                                                                       v39)
                                                                                                                                                    (coe
                                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                                       (coe
                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                                          (coe
                                                                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                                             (coe
                                                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                                                                                                                   (coe
                                                                                                                                                                      v41))
                                                                                                                                                                (coe
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                                                                                                                              (coe
                                                                                                                                                 v35))
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622
                                                                                                                                     v91
                                                                                                                                     v92))
                                                                                                                               v10
                                                                                                                               v15
                                                                                                                               v11
                                                                                                                               v12
                                                                                                                               v16)
                                                                                                                            (coe
                                                                                                                               v18)))
                                                                                                               _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                        _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'N_850
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v27 v30 v31
               -> case coe v27 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v32 v33
                      -> case coe v32 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v34 v35
                             -> case coe v30 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v40 v41
                                    -> case coe v40 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v43 v46 v47
                                           -> case coe v47 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v49 v52 v53
                                                  -> case coe v41 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v55 v58 v59
                                                         -> case coe v59 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v61 v64 v65
                                                                -> case coe v64 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v71 v72
                                                                       -> case coe v72 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v74 v77 v78
                                                                              -> case coe v9 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v84 v85
                                                                                     -> case coe
                                                                                               v19 of
                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v86 v87
                                                                                            -> coe
                                                                                                 MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                                                                                                 (coe
                                                                                                    du_spent'45'rounds_2440
                                                                                                    (coe
                                                                                                       v0)
                                                                                                    (coe
                                                                                                       v1)
                                                                                                    (coe
                                                                                                       v2)
                                                                                                    (coe
                                                                                                       v3)
                                                                                                    (coe
                                                                                                       v4)
                                                                                                    (coe
                                                                                                       v5)
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                       (coe
                                                                                                          v34))
                                                                                                    (coe
                                                                                                       v7)
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   v34)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   v34)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                v7
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                      (coe
                                                                                                                         v34))
                                                                                                                   v52
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                   (coe
                                                                                                                      v34))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            v34)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                            (coe
                                                                                                                               v34))
                                                                                                                         v77
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               v34)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               v34)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                (coe
                                                                                                                   v34)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                   (coe
                                                                                                                      v34))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634
                                                                                                          v84
                                                                                                          v85))
                                                                                                    (coe
                                                                                                       v10)
                                                                                                    (coe
                                                                                                       v15)
                                                                                                    (coe
                                                                                                       v11)
                                                                                                    (coe
                                                                                                       v12)
                                                                                                    (coe
                                                                                                       v16)
                                                                                                    (coe
                                                                                                       v17)
                                                                                                    (coe
                                                                                                       v18)
                                                                                                    (coe
                                                                                                       v87))
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Data.Nat.Properties.d_n'8804'1'43'n_2988
                                                                                                    (coe
                                                                                                       addInt
                                                                                                       (coe
                                                                                                          du_rounds_652
                                                                                                          v0
                                                                                                          v1
                                                                                                          v2
                                                                                                          v3
                                                                                                          v4
                                                                                                          v5
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                             (coe
                                                                                                                v34))
                                                                                                          v7
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         v34)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         v34)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                      v7
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                            (coe
                                                                                                                               v34))
                                                                                                                         v52
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                         (coe
                                                                                                                            v34))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                               (coe
                                                                                                                                  v34)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                  (coe
                                                                                                                                     v34))
                                                                                                                               v77
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     v34)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                  (coe
                                                                                                                                     v34)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                                        (coe
                                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                           (coe
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                              (coe
                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))
                                                                                                                (coe
                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                      (coe
                                                                                                                         v34)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                                                                                                                   (coe
                                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                                                                  (coe
                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                                                                     (coe
                                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                                                                                                         (coe
                                                                                                                            v34))
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                                                                                                      (coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                                                                                                             (coe
                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634
                                                                                                                v84
                                                                                                                v85))
                                                                                                          v10
                                                                                                          v15
                                                                                                          v11
                                                                                                          v12
                                                                                                          v16)
                                                                                                       (coe
                                                                                                          v18)))
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'no_860
        -> case coe v17 of
             0 -> coe
                    seq (coe v16) (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
             _ -> let v24 = subInt (coe v17) (coe (1 :: Integer)) in
                  coe
                    (coe
                       MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                       (coe
                          du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2) (coe v3)
                          (coe v4) (coe v5) (coe v6) (coe v7)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v8 v9)
                          (coe v10) (coe v15) (coe v11) (coe v12) (coe v16) (coe v24)
                          (coe v18) (coe v19)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget.spent-roundsM
d_spent'45'roundsM_2508 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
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
  Integer ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_spent'45'roundsM_2508 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                        v13 v14 v15 v16 v17 v18 v19
  = du_spent'45'roundsM_2508
      v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
du_spent'45'roundsM_2508 ::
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
  Integer ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_spent'45'roundsM_2508 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                         v13 v14 v15 v16 v17 v18
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'id_2566 v23 v24
        -> coe
             du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7))
             (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v5 v23
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782) v8)
             (coe v9) (coe v11) (coe v12) (coe v13) (coe v24) (coe v16)
             (coe v17) (coe v18)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'one_2572
        -> coe du_same_2400 (coe v16)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'b_2580
        -> coe du_same_2400 (coe v16)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'μ_2588
        -> coe du_same_2400 (coe v16)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inl_2602 v25
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v26 v27
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v30
                      -> case coe v25 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v31 v34
                             -> case coe v13 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v35 v36
                                    -> coe
                                         du_spent'45'roundsM_2508 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v26) (coe v30) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v31) (coe v36))
                                         (coe v14) (coe v34) (coe v16) (coe v17) (coe v18)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v33
                             -> coe
                                  du_spent'45'roundsM_2508 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v26)
                                  (coe v30) (coe v12) (coe v13) (coe v14) (coe v33) (coe v16)
                                  (coe v17) (coe v18)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inr_2616 v25
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v26 v27
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v30
                      -> case coe v25 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v31 v34
                             -> case coe v13 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v35 v36
                                    -> coe
                                         du_spent'45'roundsM_2508 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v27) (coe v30) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v31) (coe v36))
                                         (coe v14) (coe v34) (coe v16) (coe v17) (coe v18)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v33
                             -> coe
                                  du_spent'45'roundsM_2508 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v27)
                                  (coe v30) (coe v12) (coe v13) (coe v14) (coe v33) (coe v16)
                                  (coe v17) (coe v18)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'pair_2640 v23 v26 v27 v28 v29
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v30 v31
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v34 v35
                      -> case coe v29 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v40
                             -> case coe v23 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v41 v42
                                    -> case coe v40 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v43 v46
                                           -> case coe v13 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v47 v48
                                                  -> case coe v18 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v49 v50
                                                         -> case coe v50 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v51 v52
                                                                -> coe
                                                                     du_seq_2386 (coe v49) (coe v17)
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMap_444
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe ())
                                                                        (coe du_roundsAlg_618)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v30) (coe v34)
                                                                        (coe v12) (coe v23)
                                                                        (coe v26) (coe v28))
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMap_444
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe ())
                                                                        (coe du_roundsAlg_618)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v31) (coe v35)
                                                                        (coe v42)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                           (coe v43) (coe v48))
                                                                        (coe v27) (coe v46))
                                                                     (coe
                                                                        du_spent'45'roundsM_2508
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v30) (coe v34)
                                                                        (coe v12) (coe v23)
                                                                        (coe v26) (coe v28)
                                                                        (coe v16) (coe v49)
                                                                        (coe v51))
                                                                     (coe
                                                                        du_spent'45'roundsM_2508
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v31) (coe v35)
                                                                        (coe v42)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                           (coe v43) (coe v48))
                                                                        (coe v27) (coe v46)
                                                                        (coe v49) (coe v17)
                                                                        (coe v52))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v45
                                           -> case coe v18 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v46 v47
                                                  -> case coe v47 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v48 v49
                                                         -> coe
                                                              du_seq_2386 (coe v46) (coe v17)
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMap_444
                                                                 (coe v0) (coe v1) (coe v2) (coe ())
                                                                 (coe du_roundsAlg_618) (coe v3)
                                                                 (coe v4) (coe v5) (coe v6) (coe v7)
                                                                 (coe v8) (coe v9) (coe v30)
                                                                 (coe v34) (coe v12) (coe v23)
                                                                 (coe v26) (coe v28))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMap_444
                                                                 (coe v0) (coe v1) (coe v2) (coe ())
                                                                 (coe du_roundsAlg_618) (coe v3)
                                                                 (coe v4) (coe v5) (coe v6) (coe v7)
                                                                 (coe v8) (coe v9) (coe v31)
                                                                 (coe v35) (coe v42) (coe v13)
                                                                 (coe v27) (coe v45))
                                                              (coe
                                                                 du_spent'45'roundsM_2508 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe v5) (coe v6) (coe v7) (coe v8)
                                                                 (coe v9) (coe v30) (coe v34)
                                                                 (coe v12) (coe v23) (coe v26)
                                                                 (coe v28) (coe v16) (coe v46)
                                                                 (coe v48))
                                                              (coe
                                                                 du_spent'45'roundsM_2508 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe v5) (coe v6) (coe v7) (coe v8)
                                                                 (coe v9) (coe v31) (coe v35)
                                                                 (coe v42) (coe v13) (coe v27)
                                                                 (coe v45) (coe v46) (coe v17)
                                                                 (coe v49))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  du_spent'45'roundsM_2508 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v30)
                                  (coe v34) (coe v12) (coe v23) (coe v26) (coe v28) (coe v16)
                                  (coe v17) (coe v18)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget.spent-roundsMB
d_spent'45'roundsMB_2542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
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
  Integer ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_spent'45'roundsMB_2542 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 ~v9 v10 v11
                         v12 v13 v14 v15 v16 v17 v18 v19 v20
  = du_spent'45'roundsMB_2542
      v0 v1 v2 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
du_spent'45'roundsMB_2542 ::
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
  Integer ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_spent'45'roundsMB_2542 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                          v13 v14 v15 v16 v17 v18
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'id_2668 v23 v24
        -> coe
             du_spent'45'rounds_2440 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7))
                (coe v5))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v5 v23
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v8)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v11 v9)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990) (coe v12)
             (coe v13) (coe v24) (coe v16) (coe v17) (coe v18)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'one_2674
        -> coe du_same_2400 (coe v16)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'b_2682
        -> coe du_same_2400 (coe v16)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'μ_2690
        -> coe du_same_2400 (coe v16)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inl_2704 v25
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v26 v27
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v30
                      -> case coe v25 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v31 v34
                             -> case coe v13 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v35 v36
                                    -> coe
                                         du_spent'45'roundsMB_2542 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v26) (coe v30) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v31) (coe v36))
                                         (coe v14) (coe v34) (coe v16) (coe v17) (coe v18)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v33
                             -> coe
                                  du_spent'45'roundsMB_2542 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v26)
                                  (coe v30) (coe v12) (coe v13) (coe v14) (coe v33) (coe v16)
                                  (coe v17) (coe v18)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inr_2718 v25
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v26 v27
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v30
                      -> case coe v25 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v31 v34
                             -> case coe v13 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v35 v36
                                    -> coe
                                         du_spent'45'roundsMB_2542 (coe v0) (coe v1) (coe v2)
                                         (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                                         (coe v9) (coe v27) (coe v30) (coe v12)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v31) (coe v36))
                                         (coe v14) (coe v34) (coe v16) (coe v17) (coe v18)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v33
                             -> coe
                                  du_spent'45'roundsMB_2542 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v27)
                                  (coe v30) (coe v12) (coe v13) (coe v14) (coe v33) (coe v16)
                                  (coe v17) (coe v18)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'pair_2742 v23 v26 v27 v28 v29
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v30 v31
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v34 v35
                      -> case coe v29 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v40
                             -> case coe v23 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v41 v42
                                    -> case coe v40 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v43 v46
                                           -> case coe v13 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v47 v48
                                                  -> case coe v18 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v49 v50
                                                         -> case coe v50 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v51 v52
                                                                -> coe
                                                                     du_seq_2386 (coe v49) (coe v17)
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMapB_472
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe ())
                                                                        (coe du_roundsAlg_618)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v30) (coe v34)
                                                                        (coe v12) (coe v23)
                                                                        (coe v26) (coe v28))
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMapB_472
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe ())
                                                                        (coe du_roundsAlg_618)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v31) (coe v35)
                                                                        (coe v42)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                           (coe v43) (coe v48))
                                                                        (coe v27) (coe v46))
                                                                     (coe
                                                                        du_spent'45'roundsMB_2542
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v30) (coe v34)
                                                                        (coe v12) (coe v23)
                                                                        (coe v26) (coe v28)
                                                                        (coe v16) (coe v49)
                                                                        (coe v51))
                                                                     (coe
                                                                        du_spent'45'roundsMB_2542
                                                                        (coe v0) (coe v1) (coe v2)
                                                                        (coe v3) (coe v4) (coe v5)
                                                                        (coe v6) (coe v7) (coe v8)
                                                                        (coe v9) (coe v31) (coe v35)
                                                                        (coe v42)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                           (coe v43) (coe v48))
                                                                        (coe v27) (coe v46)
                                                                        (coe v49) (coe v17)
                                                                        (coe v52))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v45
                                           -> case coe v18 of
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v46 v47
                                                  -> case coe v47 of
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v48 v49
                                                         -> coe
                                                              du_seq_2386 (coe v46) (coe v17)
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMapB_472
                                                                 (coe v0) (coe v1) (coe v2) (coe ())
                                                                 (coe du_roundsAlg_618) (coe v3)
                                                                 (coe v4) (coe v5) (coe v6) (coe v7)
                                                                 (coe v8) (coe v9) (coe v30)
                                                                 (coe v34) (coe v12) (coe v23)
                                                                 (coe v26) (coe v28))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Events.RunEliminator.du_foldMapB_472
                                                                 (coe v0) (coe v1) (coe v2) (coe ())
                                                                 (coe du_roundsAlg_618) (coe v3)
                                                                 (coe v4) (coe v5) (coe v6) (coe v7)
                                                                 (coe v8) (coe v9) (coe v31)
                                                                 (coe v35) (coe v42) (coe v13)
                                                                 (coe v27) (coe v45))
                                                              (coe
                                                                 du_spent'45'roundsMB_2542 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe v5) (coe v6) (coe v7) (coe v8)
                                                                 (coe v9) (coe v30) (coe v34)
                                                                 (coe v12) (coe v23) (coe v26)
                                                                 (coe v28) (coe v16) (coe v46)
                                                                 (coe v48))
                                                              (coe
                                                                 du_spent'45'roundsMB_2542 (coe v0)
                                                                 (coe v1) (coe v2) (coe v3) (coe v4)
                                                                 (coe v5) (coe v6) (coe v7) (coe v8)
                                                                 (coe v9) (coe v31) (coe v35)
                                                                 (coe v42) (coe v13) (coe v27)
                                                                 (coe v45) (coe v46) (coe v17)
                                                                 (coe v49))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  du_spent'45'roundsMB_2542 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v30)
                                  (coe v34) (coe v12) (coe v23) (coe v26) (coe v28) (coe v16)
                                  (coe v17) (coe v18)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.Spends.Budget.ExhW
d_ExhW_2804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Why_1206 -> ()
d_ExhW_2804 = erased
-- Once.LinCore.Events.Spends.Budget.Exh
d_Exh_2808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 -> ()
d_Exh_2808 = erased
-- Once.LinCore.Events.Spends.Budget.cut-zero
d_cut'45'zero_2840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer ->
  Integer ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cut'45'zero_2840 = erased
-- Once.LinCore.Events.Spends.Budget.cutA
d_cutA_2876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 ->
  Integer ->
  Integer ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cutA_2876 = erased
-- Once.LinCore.Events.Spends.Budget.cut-zeroM
d_cut'45'zeroM_2908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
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
  Integer ->
  Integer ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cut'45'zeroM_2908 = erased
-- Once.LinCore.Events.Spends.Budget.cut-zeroMB
d_cut'45'zeroMB_2942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
   MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 -> ()) ->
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
  Integer ->
  Integer ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cut'45'zeroMB_2942 = erased
