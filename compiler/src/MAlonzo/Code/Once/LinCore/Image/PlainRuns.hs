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

module MAlonzo.Code.Once.LinCore.Image.PlainRuns where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Primitive
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.Events.FreeMonoid
import qualified MAlonzo.Code.Once.LinCore.Events.RunEliminator
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Image.PlainRuns._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.Image.PlainRuns._.Defs
d_Defs_18 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.PlainRuns._.LF
d_LF_20 a0 a1 a2 = ()
-- Once.LinCore.Image.PlainRuns._.LF∙
d_LF'8729'_22 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_22 ~v0 ~v1 ~v2 = du_LF'8729'_22
du_LF'8729'_22 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_22
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.Image.PlainRuns._.LoopL
d_LoopL_24 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.PlainRuns._.Tm
d_Tm_26 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Image.PlainRuns._.shapeF
d_shapeF_30 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_30 ~v0 ~v1 ~v2 = du_shapeF_30
du_shapeF_30 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_30
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.Image.PlainRuns._.Run
d_Run_148 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.Image.PlainRuns._.RunMap
d_RunMap_150 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.Image.PlainRuns._.RunMapB
d_RunMapB_152 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  = ()
-- Once.LinCore.Image.PlainRuns._.When
d_When_154 a0 a1 a2 = ()
-- Once.LinCore.Image.PlainRuns._.RunAlg
d_RunAlg_234 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Image.PlainRuns._.RunAlg._⊕_
d__'8853'__246 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny -> AgdaAny -> AgdaAny
d__'8853'__246 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d__'8853'__356
      (coe v0)
-- Once.LinCore.Image.PlainRuns._.RunAlg.cataC
d_cataC_248 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_When_1300 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  AgdaAny -> AgdaAny
d_cataC_248 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_cataC_358 (coe v0)
-- Once.LinCore.Image.PlainRuns._.RunAlg.cutC
d_cutC_250 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny -> AgdaAny
d_cutC_250 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_cutC_364 (coe v0)
-- Once.LinCore.Image.PlainRuns._.RunAlg.iterC
d_iterC_252 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny -> AgdaAny
d_iterC_252 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_iterC_362 (coe v0)
-- Once.LinCore.Image.PlainRuns._.RunAlg.opendC
d_opendC_254 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> AgdaAny
d_opendC_254 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_opendC_366
      (coe v0)
-- Once.LinCore.Image.PlainRuns._.RunAlg.reuseC
d_reuseC_256 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny
d_reuseC_256 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_reuseC_360
      (coe v0)
-- Once.LinCore.Image.PlainRuns._.RunAlg.unit
d_unit_258 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334 ->
  AgdaAny
d_unit_258 v0
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.d_unit_354 (coe v0)
-- Once.LinCore.Image.PlainRuns._.MV
d_MV_262 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.PlainRuns.CataOK
d_CataOK_284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> ()
d_CataOK_284 = erased
-- Once.LinCore.Image.PlainRuns.LateOK
d_LateOK_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> ()
d_LateOK_288 = erased
-- Once.LinCore.Image.PlainRuns.FoldOK
d_FoldOK_294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_When_1300 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> ()
d_FoldOK_294 = erased
-- Once.LinCore.Image.PlainRuns.plainAlg
d_plainAlg_296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334
d_plainAlg_296 ~v0 ~v1 ~v2 = du_plainAlg_296
du_plainAlg_296 ::
  MAlonzo.Code.Once.LinCore.Events.RunEliminator.T_RunAlg_334
du_plainAlg_296
  = coe
      MAlonzo.Code.Once.LinCore.Events.RunEliminator.C_constructor_368
      erased erased erased erased (coe (\ v0 -> v0)) erased erased
-- Once.LinCore.Image.PlainRuns.Plain
d_Plain_332 ::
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
d_Plain_332 = erased
-- Once.LinCore.Image.PlainRuns.PlainM
d_PlainM_358 ::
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
d_PlainM_358 = erased
-- Once.LinCore.Image.PlainRuns.PlainMB
d_PlainMB_386 ::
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
d_PlainMB_386 = erased
