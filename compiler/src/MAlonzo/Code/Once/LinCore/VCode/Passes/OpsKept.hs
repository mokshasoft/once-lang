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

module MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Properties
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Compile.Loader
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverB
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.OpsB
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.CoverFacts
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Image.ProgramOps
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.SinkFn
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.LinCore.VCode.Passes.OpsKept._.V
d_V_22 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_V_22 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
      (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
-- Once.LinCore.VCode.Passes.OpsKept._.W.ncty
d_ncty_48 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_48 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
      (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Passes.OpsKept._.PO.AccOps
d_AccOps_64 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_AccOps_64 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.PO.ArmOps
d_ArmOps_66 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_ArmOps_66 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.I.BAIn
d_BAIn_160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_BAIn_160 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT
d_CovT_318 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.c
d_c_332 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_332 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_c_2664
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.es
d_es_334 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_es_334 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_es_2672
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.fG
d_fG_336 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_336 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_fG_2658
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.fr′
d_fr'8242'_338 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  Integer
d_fr'8242'_338 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_fr'8242'_2688
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.kE
d_kE_340 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_340 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.kidV
d_kidV_342 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_342 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.kids
d_kids_344 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_344 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.nilS
d_nilS_346 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_346 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.nodeT
d_nodeT_348 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_348 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.p
d_p_350 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  Integer
d_p_350 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_p_2676
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.qs
d_qs_352 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  [Integer]
d_qs_352 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_qs_2678
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.s
d_s_354 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_s_354 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_s_2670
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.sumE
d_sumE_356 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sumE_356 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.tO
d_tO_358 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_358 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.tc
d_tc_360 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_tc_360 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_tc_2686
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.tcE
d_tcE_362 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tcE_362 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.wE
d_wE_364 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_364 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CSm.CovT.z
d_z_366 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_366 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_z_2662
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN
d_CovN_370 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.c
d_c_380 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_380 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_c_2600
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.cE
d_cE_382 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_382 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.fG
d_fG_384 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_384 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fG_2594
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.fr
d_fr_386 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  Integer
d_fr_386 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fr_2642
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.fs
d_fs_388 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_388 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fs_2608
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.fsE
d_fsE_390 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_390 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.is
d_is_392 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_392 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_is_2640
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.isE
d_isE_394 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isE_394 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.isP
d_isP_396 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_396 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.kE
d_kE_398 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_398 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.kidV
d_kidV_400 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_400 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.kids
d_kids_402 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_402 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.nilS
d_nilS_404 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_404 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.nodeE
d_nodeE_406 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_406 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.nodeT
d_nodeT_408 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_408 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.nz
d_nz_410 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_410 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.ok
d_ok_412 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_412 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.p
d_p_414 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  Integer
d_p_414 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_p_2624
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.qs
d_qs_416 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  [Integer]
d_qs_416 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_qs_2626
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.sl
d_sl_418 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_418 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.tO
d_tO_420 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_420 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.wE
d_wE_422 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_422 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.y
d_y_424 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_424 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_y_2618
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNm.CovN.z
d_z_426 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_426 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_z_2598
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB
d_CovNB_556 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.c
d_c_570 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_570 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_c_2704
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.cE
d_cE_572 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_572 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.cpE
d_cpE_574 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cpE_574 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.fG
d_fG_576 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_576 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fG_2698
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.fr
d_fr_578 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  Integer
d_fr_578 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fr_2746
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.fs
d_fs_580 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_580 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2712
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.fsE
d_fsE_582 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_582 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.is
d_is_584 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_584 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_is_2744
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.isP
d_isP_586 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_586 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.kE
d_kE_588 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_588 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.kidV
d_kidV_590 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_590 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.kids
d_kids_592 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_592 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.nilS
d_nilS_594 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_594 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.nodeE
d_nodeE_596 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_596 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.nodeT
d_nodeT_598 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_598 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.nz
d_nz_600 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_600 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.ok
d_ok_602 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_602 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.p
d_p_604 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  Integer
d_p_604 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2728
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.qs
d_qs_606 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  [Integer]
d_qs_606 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2730
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.sl
d_sl_608 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_608 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.tO
d_tO_610 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_610 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.wE
d_wE_612 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_612 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.y
d_y_614 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_614 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_y_2722
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.CNBm.CovNB.z
d_z_616 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_616 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_z_2702
      (coe v0)
-- Once.LinCore.VCode.Passes.OpsKept._.one
d_one_622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_574 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_one_622 v0 v1 v2 v3 v4 v5 v6 v7 ~v8
  = du_one_622 v0 v1 v2 v3 v4 v5 v6 v7
du_one_622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_one_622 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v8
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v8
        -> case coe v8 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
               -> coe
                    (\ v10 v11 ->
                       coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Ops.du_rec'45'arm_7598
                         (coe
                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
                         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
                         (coe
                            MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                            (coe
                               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                            (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
                         (\ v12 ->
                            coe
                              MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                              (coe
                                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                              (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                              (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
                         (coe v4) (coe v5)
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v7))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Image.ProgramOps.du_low'45'ops_2662
                            (coe
                               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                            (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
                            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
                            (coe v1) (coe v2) (coe v3)
                            (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4) (coe v5))
                         (coe v10) (coe v11))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
               -> coe
                    seq (coe v9)
                    (coe
                       (\ v10 v11 ->
                          coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                               (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                               (coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                  (coe
                                     MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                     (coe
                                        MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                        (coe
                                           MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)))))
                            (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.go
d_go_662 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_go_662 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      []
        -> coe
             seq (coe v5)
             (coe
                seq (coe v6)
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
      (:) v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> case coe v5 of
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v13 v14
                      -> case coe v6 of
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v17 v18
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                  (\ v19 ->
                                     coe
                                       du_one_622 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9)
                                       (coe v10) (coe v13) (coe v17))
                                  (d_go_662
                                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v14)
                                     (coe v18))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.arm-ops
d_arm'45'ops_678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_arm'45'ops_678 v0 v1 v2 v3 v4
  = coe
      d_go_662 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_algs'45'all_6960
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
         (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Passes.OpsKept._.CovK
d_CovK_684 a0 a1 a2 a3 a4 a5 = ()
data T_CovK_684
  = C_covk_700 MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2612 |
    C_covkB_718 MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverB.T_CovMB_2368
-- Once.LinCore.VCode.Passes.OpsKept._.covK?
d_covK'63'_724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe T_CovK_684
d_covK'63'_724 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v7 v8 v9 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v14 v15 v16
                  -> case coe v14 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v17
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v18
                                -> case coe v18 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v19 v20
                                       -> case coe v19 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                              -> case coe v20 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v21 v22
                                                     -> case coe v21 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v23
                                                            -> case coe v22 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                   -> case coe v16 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v24
                                                                          -> case coe v24 of
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v25 v26
                                                                                 -> case coe v25 of
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                                                        -> case coe
                                                                                                  v26 of
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v27 v28
                                                                                               -> case coe
                                                                                                         v27 of
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v29
                                                                                                      -> case coe
                                                                                                                v28 of
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                                                             -> coe
                                                                                                                  MAlonzo.Code.Data.Maybe.Base.du_map_64
                                                                                                                  (coe
                                                                                                                     C_covk_700)
                                                                                                                  (MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_covM'63'_2696
                                                                                                                     (coe
                                                                                                                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                        (coe
                                                                                                                           v0))
                                                                                                                     (coe
                                                                                                                        MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                     (coe
                                                                                                                        d_V_22
                                                                                                                        (coe
                                                                                                                           v0)
                                                                                                                        (coe
                                                                                                                           v1)
                                                                                                                        (coe
                                                                                                                           v2)
                                                                                                                        (coe
                                                                                                                           v3))
                                                                                                                     (coe
                                                                                                                        MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                                                                        (coe
                                                                                                                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                           (coe
                                                                                                                              v0))
                                                                                                                        (coe
                                                                                                                           MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                        (coe
                                                                                                                           v1)
                                                                                                                        (coe
                                                                                                                           v2)
                                                                                                                        (coe
                                                                                                                           v3)
                                                                                                                        (coe
                                                                                                                           d_V_22
                                                                                                                           (coe
                                                                                                                              v0)
                                                                                                                           (coe
                                                                                                                              v1)
                                                                                                                           (coe
                                                                                                                              v2)
                                                                                                                           (coe
                                                                                                                              v3)))
                                                                                                                     (coe
                                                                                                                        v7)
                                                                                                                     (coe
                                                                                                                        v9)
                                                                                                                     (coe
                                                                                                                        v17)
                                                                                                                     (coe
                                                                                                                        v23)
                                                                                                                     (coe
                                                                                                                        v29)
                                                                                                                     (coe
                                                                                                                        v13))
                                                                                                           _ -> coe
                                                                                                                  v6
                                                                                                    _ -> coe
                                                                                                           v6
                                                                                             _ -> coe
                                                                                                    v6
                                                                                      _ -> coe v6
                                                                               _ -> coe v6
                                                                        _ -> coe v6
                                                                 _ -> coe v6
                                                          _ -> coe v6
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v7 v8 v9 v14
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v15 v16 v17
                  -> case coe v15 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
                         -> case coe v18 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                -> case coe v19 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v21
                                       -> case coe v21 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v22 v23
                                              -> case coe v22 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                     -> case coe v23 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v24 v25
                                                            -> case coe v24 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v26
                                                                   -> case coe v25 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                          -> case coe v17 of
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v27
                                                                                 -> case coe v27 of
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v28 v29
                                                                                        -> case coe
                                                                                                  v28 of
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                                                               -> case coe
                                                                                                         v29 of
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v30 v31
                                                                                                      -> case coe
                                                                                                                v30 of
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v32
                                                                                                             -> case coe
                                                                                                                       v31 of
                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                                                                    -> coe
                                                                                                                         MAlonzo.Code.Data.Maybe.Base.du_map_64
                                                                                                                         (coe
                                                                                                                            C_covkB_718)
                                                                                                                         (MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverB.d_covMB'63'_2470
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                               (coe
                                                                                                                                  v0))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                            (coe
                                                                                                                               d_V_22
                                                                                                                               (coe
                                                                                                                                  v0)
                                                                                                                               (coe
                                                                                                                                  v1)
                                                                                                                               (coe
                                                                                                                                  v2)
                                                                                                                               (coe
                                                                                                                                  v3))
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                                  (coe
                                                                                                                                     v0))
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                               (coe
                                                                                                                                  v1)
                                                                                                                               (coe
                                                                                                                                  v2)
                                                                                                                               (coe
                                                                                                                                  v3)
                                                                                                                               (coe
                                                                                                                                  d_V_22
                                                                                                                                  (coe
                                                                                                                                     v0)
                                                                                                                                  (coe
                                                                                                                                     v1)
                                                                                                                                  (coe
                                                                                                                                     v2)
                                                                                                                                  (coe
                                                                                                                                     v3)))
                                                                                                                            (coe
                                                                                                                               v7)
                                                                                                                            (coe
                                                                                                                               v9)
                                                                                                                            (coe
                                                                                                                               v20)
                                                                                                                            (coe
                                                                                                                               v26)
                                                                                                                            (coe
                                                                                                                               v32)
                                                                                                                            (coe
                                                                                                                               v14))
                                                                                                                  _ -> coe
                                                                                                                         v6
                                                                                                           _ -> coe
                                                                                                                  v6
                                                                                                    _ -> coe
                                                                                                           v6
                                                                                             _ -> coe
                                                                                                    v6
                                                                                      _ -> coe v6
                                                                               _ -> coe v6
                                                                        _ -> coe v6
                                                                 _ -> coe v6
                                                          _ -> coe v6
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v6)
-- Once.LinCore.VCode.Passes.OpsKept._.CovW
d_CovW_748 a0 a1 a2 a3 a4 a5 = ()
data T_CovW_748
  = C_covw_762 MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 |
    C_covwB_778 MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602 |
    C_covwM_792 MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2526 |
    C_covwMB_808 MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2630
-- Once.LinCore.VCode.Passes.OpsKept._.covL?
d_covL'63'_826 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Bool ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602
d_covL'63'_826 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      d_byF_842 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
            (coe v8))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      (coe
         MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
         (coe
            ltInt (coe (1 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                  (coe
                     MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                  (coe v8) (coe (0 :: Integer)))))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
-- Once.LinCore.VCode.Passes.OpsKept._._.byF
d_byF_842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2602
d_byF_842 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v12 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v14 v15
        -> if coe v14
             then coe
                    seq (coe v15)
                    (case coe v13 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                         -> if coe v16
                              then coe
                                     seq (coe v17)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_covT'63'_2944
                                        (coe
                                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                           (coe v0))
                                        (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                        (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                           (coe
                                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                              (coe v0))
                                           (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                           (coe v1) (coe v2) (coe v3)
                                           (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
                                        (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                        (coe v10) (coe v11)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_flat'45'of_1298
                                           (coe v8)))
                              else coe
                                     seq (coe v17)
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             else coe
                    seq (coe v15) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.covW?
d_covW'63'_852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe T_CovW_748
d_covW'63'_852 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v7 v8 v9 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v14 v15 v16
                  -> case coe v14 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v17
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v18
                                -> case coe v18 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v19 v20
                                       -> case coe v19 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                              -> case coe v16 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v21
                                                     -> case coe v21 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v22 v23
                                                            -> case coe v22 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                                   -> coe
                                                                        du_mapE_936 (coe v0)
                                                                        (coe v1) (coe v2) (coe v3)
                                                                        (coe v7) (coe v8) (coe v9)
                                                                        (coe v17) (coe v20)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer.du_eqF'63'_52
                                                                           (coe v20) (coe v23))
                                                                        (coe v13)
                                                                 _ -> coe v6
                                                          _ -> coe v6
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v21
                                                     -> case coe v21 of
                                                          MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                                            -> coe
                                                                 du_byW_868 (coe v0) (coe v1)
                                                                 (coe v2) (coe v3) (coe v7) (coe v9)
                                                                 (coe v20) (coe v17) (coe v13)
                                                                 (coe
                                                                    MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2782
                                                                       (coe
                                                                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                          (coe v0))
                                                                       (coe v4)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092
                                                                          v7 v8 v9 v13))
                                                                    (coe
                                                                       MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                                                          _ -> coe v6
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v7 v8 v9 v14
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v15 v16 v17
                  -> case coe v15 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
                         -> case coe v18 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                -> case coe v19 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v21
                                       -> case coe v21 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v22 v23
                                              -> case coe v22 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                     -> case coe v17 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v24
                                                            -> case coe v24 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v25 v26
                                                                   -> case coe v25 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                                          -> coe
                                                                               du_mapEB_986 (coe v0)
                                                                               (coe v1) (coe v2)
                                                                               (coe v3) (coe v7)
                                                                               (coe v8) (coe v9)
                                                                               (coe v20) (coe v23)
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer.du_eqF'63'_52
                                                                                  (coe v23)
                                                                                  (coe v26))
                                                                               (coe v14)
                                                                        _ -> coe v6
                                                                 _ -> coe v6
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v24
                                                            -> case coe v24 of
                                                                 MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                                                   -> coe
                                                                        du_byW_888 (coe v0) (coe v1)
                                                                        (coe v2) (coe v3) (coe v7)
                                                                        (coe v9) (coe v23) (coe v20)
                                                                        (coe v14)
                                                                        (coe
                                                                           MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2782
                                                                              (coe
                                                                                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                 (coe v0))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                                                                                 (coe v15)
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                 (coe v17))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104
                                                                                 v7 v8 v9 v14))
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                                                                 _ -> coe v6
                                                          _ -> coe v6
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v6)
-- Once.LinCore.VCode.Passes.OpsKept._._.byW
d_byW_868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_CovW_748
d_byW_868 v0 v1 v2 v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_byW_868 v0 v1 v2 v3 v4 v6 v7 v8 v9 v10
du_byW_868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_CovW_748
du_byW_868 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
        -> if coe v10
             then coe
                    seq (coe v11)
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe C_covw_762)
                       (d_covL'63'_826
                          (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v7)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v6))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                          (coe v6) (coe v8)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v7))
                          (coe v10)))
             else coe
                    seq (coe v11) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._.byW
d_byW_888 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_CovW_748
d_byW_888 v0 v1 v2 v3 v4 ~v5 v6 v7 v8 ~v9 v10 v11
  = du_byW_888 v0 v1 v2 v3 v4 v6 v7 v8 v10 v11
du_byW_888 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_CovW_748
du_byW_888 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
        -> if coe v10
             then coe
                    seq (coe v11)
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe C_covwB_778)
                       (d_covL'63'_826
                          (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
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
                             (coe v7))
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
                          (coe v6) (coe v8)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v7))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
             else coe
                    seq (coe v11) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._.mapF
d_mapF_914 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_CovW_748
d_mapF_914 v0 v1 v2 v3 v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 v11 v12 v13 v14
           v15 v16
  = du_mapF_914 v0 v1 v2 v3 v4 v6 v11 v12 v13 v14 v15 v16
du_mapF_914 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_CovW_748
du_mapF_914 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v9 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v12 v13
        -> let v14 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
           coe
             (case coe v12 of
                MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                  -> case coe v13 of
                       MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v15
                         -> case coe v10 of
                              MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                                -> case coe v16 of
                                     MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                       -> case coe v17 of
                                            MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v18
                                              -> case coe v11 of
                                                   MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v19 v20
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                            -> case coe v20 of
                                                                 MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v21
                                                                   -> coe
                                                                        MAlonzo.Code.Data.Maybe.Base.du_map_64
                                                                        (coe C_covwM_792)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.du_covN'63'_2804
                                                                           (coe
                                                                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                              (coe v0))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                           (coe
                                                                              d_V_22 (coe v0)
                                                                              (coe v1) (coe v2)
                                                                              (coe v3))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                              (coe
                                                                                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                 (coe v0))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                              (coe v1) (coe v2)
                                                                              (coe v3)
                                                                              (coe
                                                                                 d_V_22 (coe v0)
                                                                                 (coe v1) (coe v2)
                                                                                 (coe v3)))
                                                                           (coe v4) (coe v5)
                                                                           (coe v6)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                 (coe v7))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                    (coe v7))))
                                                                           (coe v7) (coe v8)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                                              (coe v6))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_flat'45'of_1298
                                                                              (coe v7)))
                                                                 _ -> coe v14
                                                          _ -> coe v14
                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                            _ -> coe v14
                                     _ -> coe v14
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v14
                _ -> coe v14)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._.mapE
d_mapE_936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_CovW_748
d_mapE_936 v0 v1 v2 v3 v4 v5 v6 ~v7 v8 ~v9 ~v10 v11 ~v12 v13 v14
  = du_mapE_936 v0 v1 v2 v3 v4 v5 v6 v8 v11 v13 v14
du_mapE_936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_CovW_748
du_mapE_936 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
        -> coe
             du_mapF_914 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe v7) (coe v8) (coe v10)
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2782
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                   (coe
                      MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7))
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8)))
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8))))
                   (coe
                      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v4 v5 v6 v10))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
                   (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   ltInt (coe (1 :: Integer))
                   (coe
                      MAlonzo.Code.Data.List.Base.du_length_268
                      (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                         (coe
                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                         (coe v8) (coe (0 :: Integer)))))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._.mapFB
d_mapFB_966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_CovW_748
d_mapFB_966 v0 v1 v2 v3 v4 ~v5 v6 ~v7 v8 ~v9 ~v10 ~v11 v12 v13 v14
            v15 v16
  = du_mapFB_966 v0 v1 v2 v3 v4 v6 v8 v12 v13 v14 v15 v16
du_mapFB_966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_CovW_748
du_mapFB_966 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v9 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v12 v13
        -> let v14 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
           coe
             (case coe v12 of
                MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                  -> case coe v13 of
                       MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v15
                         -> case coe v10 of
                              MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                                -> case coe v16 of
                                     MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                       -> case coe v17 of
                                            MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v18
                                              -> case coe v11 of
                                                   MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v19 v20
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                            -> case coe v20 of
                                                                 MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v21
                                                                   -> coe
                                                                        MAlonzo.Code.Data.Maybe.Base.du_map_64
                                                                        (coe C_covwMB_808)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.du_covNB'63'_2914
                                                                           (coe
                                                                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                              (coe v0))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                           (coe
                                                                              d_V_22 (coe v0)
                                                                              (coe v1) (coe v2)
                                                                              (coe v3))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                              (coe
                                                                                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                 (coe v0))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                              (coe v1) (coe v2)
                                                                              (coe v3)
                                                                              (coe
                                                                                 d_V_22 (coe v0)
                                                                                 (coe v1) (coe v2)
                                                                                 (coe v3)))
                                                                           (coe v4) (coe v5)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                    (coe v7))
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                       (coe v7))))
                                                                              (coe v6))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                    (coe v7)))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                                    (coe v7))))
                                                                           (coe v7) (coe v8)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                                              (coe v6))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_flat'45'of_1298
                                                                              (coe v7)))
                                                                 _ -> coe v14
                                                          _ -> coe v14
                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                            _ -> coe v14
                                     _ -> coe v14
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v14
                _ -> coe v14)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._.mapEB
d_mapEB_986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_CovW_748
d_mapEB_986 v0 v1 v2 v3 v4 v5 v6 ~v7 v8 ~v9 ~v10 ~v11 v12 ~v13 v14
            v15
  = du_mapEB_986 v0 v1 v2 v3 v4 v5 v6 v8 v12 v14 v15
du_mapEB_986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_CovW_748
du_mapEB_986 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
        -> coe
             du_mapFB_966 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe v7) (coe v8) (coe v10)
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2782
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                   (coe
                      MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8)))
                            (coe v7)))
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8))))
                   (coe
                      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v4 v5 v6
                      v10))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
                   (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   ltInt (coe (1 :: Integer))
                   (coe
                      MAlonzo.Code.Data.List.Base.du_length_268
                      (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                         (coe
                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                         (coe v8) (coe (0 :: Integer)))))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.MapArm
d_MapArm_998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_MapArm_998 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.MapArms
d_MapArms_1002 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_MapArms_1002 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.mapArm?
d_mapArm'63'_1010 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_mapArm'63'_1010 v0 v1 v2 v3 v4 v5
  = coe
      d_byA_1026 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.du_arm'63'_896
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe v4) (coe v5))
-- Once.LinCore.VCode.Passes.OpsKept._._.byC
d_byC_1018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_byC_1018 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du_map_64
                           (\ v10 ->
                              coe
                                MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                (coe
                                   MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                      (coe v10))))
                           (d_covK'63'_724
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v8)
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du_map_64
                       (\ v9 ->
                          coe
                            MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                            (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v9)))
                       (d_covW'63'_852
                          (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._.byA
d_byA_1026 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_byA_1026 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
        -> coe
             du_byR_1036 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2702
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                   (coe v4) (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v7)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._._.byR
d_byR_1036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_574 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_byR_1036 v0 v1 v2 v3 v4 v5 ~v6 v7
  = du_byR_1036 v0 v1 v2 v3 v4 v5 v7
du_byR_1036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_byR_1036 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe
                                 MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                 (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v9))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v8)
                    (coe
                       du_byF_1044 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.du_lfree'63'_1298
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe v4) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._._._._.byF
d_byF_1044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_574 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_byF_1044 v0 v1 v2 v3 v4 v5 ~v6 ~v7 v8
  = du_byF_1044 v0 v1 v2 v3 v4 v5 v8
du_byF_1044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_byF_1044 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe
                                 MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                 (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v9))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v8)
                    (coe
                       d_byC_1018 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe
                          MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2742
                             (coe
                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                             (coe v4) (coe v5))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.allM
d_allM_1056 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  () ->
  (AgdaAny -> ()) ->
  (AgdaAny -> Maybe AgdaAny) ->
  [AgdaAny] ->
  Maybe MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_allM_1056 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_allM_1056 v6 v7
du_allM_1056 ::
  (AgdaAny -> Maybe AgdaAny) ->
  [AgdaAny] ->
  Maybe MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_allM_1056 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v0 v2)
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_map_64
                     (coe MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v4)
                     (coe du_allM_1056 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.mapArms?
d_mapArms'63'_1070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_mapArms'63'_1070 v0 v1 v2 v3
  = coe
      du_allM_1056
      (coe
         (\ v4 ->
            d_mapArm'63'_1010
              (coe v0) (coe v1) (coe v2) (coe v3)
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Passes.OpsKept._.oneM
d_oneM_1084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_574 ->
  Integer -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_oneM_1084 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v8
        -> coe
             (\ v9 ->
                coe
                  du_one_622 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v8) (coe v7))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v8
        -> case coe v8 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> case coe v11 of
                           C_covk_700 v19
                             -> case coe v4 of
                                  MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v20 v21 v22
                                    -> case coe v20 of
                                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v23
                                           -> case coe v21 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v24
                                                  -> case coe v24 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v25 v26
                                                         -> case coe v26 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v27 v28
                                                                -> case coe v27 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v29
                                                                       -> case coe v22 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v30
                                                                              -> case coe v30 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v31 v32
                                                                                     -> case coe
                                                                                               v32 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v33 v34
                                                                                            -> case coe
                                                                                                      v33 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v35
                                                                                                   -> case coe
                                                                                                             v5 of
                                                                                                        MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v36 v37 v38 v42
                                                                                                          -> coe
                                                                                                               (\ v43
                                                                                                                  v44
                                                                                                                  v45 ->
                                                                                                                  coe
                                                                                                                    MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Ops.du_map'45'arm_2416
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                       (coe
                                                                                                                          v0))
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                    (coe
                                                                                                                       v0)
                                                                                                                    (coe
                                                                                                                       d_V_22
                                                                                                                       (coe
                                                                                                                          v0)
                                                                                                                       (coe
                                                                                                                          v1)
                                                                                                                       (coe
                                                                                                                          v2)
                                                                                                                       (coe
                                                                                                                          v3))
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                                                                       (coe
                                                                                                                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                          (coe
                                                                                                                             v0))
                                                                                                                       (coe
                                                                                                                          MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                       (coe
                                                                                                                          v1)
                                                                                                                       (coe
                                                                                                                          v2)
                                                                                                                       (coe
                                                                                                                          v3)
                                                                                                                       (coe
                                                                                                                          d_V_22
                                                                                                                          (coe
                                                                                                                             v0)
                                                                                                                          (coe
                                                                                                                             v1)
                                                                                                                          (coe
                                                                                                                             v2)
                                                                                                                          (coe
                                                                                                                             v3)))
                                                                                                                    (\ v46 ->
                                                                                                                       coe
                                                                                                                         MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                            (coe
                                                                                                                               v0))
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                         (coe
                                                                                                                            v1)
                                                                                                                         (coe
                                                                                                                            v2)
                                                                                                                         (coe
                                                                                                                            v3)
                                                                                                                         (coe
                                                                                                                            d_V_22
                                                                                                                            (coe
                                                                                                                               v0)
                                                                                                                            (coe
                                                                                                                               v1)
                                                                                                                            (coe
                                                                                                                               v2)
                                                                                                                            (coe
                                                                                                                               v3)))
                                                                                                                    (coe
                                                                                                                       v36)
                                                                                                                    (coe
                                                                                                                       v38)
                                                                                                                    (coe
                                                                                                                       v23)
                                                                                                                    (coe
                                                                                                                       v29)
                                                                                                                    (coe
                                                                                                                       v35)
                                                                                                                    (coe
                                                                                                                       v42)
                                                                                                                    (coe
                                                                                                                       v19)
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                                       (coe
                                                                                                                          v7)))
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
                           C_covkB_718 v20
                             -> case coe v4 of
                                  MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v21 v22 v23
                                    -> case coe v21 of
                                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v24
                                           -> case coe v24 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v25 v26
                                                  -> case coe v25 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v27
                                                         -> case coe v27 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v28 v29
                                                                -> case coe v29 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v30 v31
                                                                       -> case coe v30 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v32
                                                                              -> case coe v23 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v33
                                                                                     -> case coe
                                                                                               v33 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v34 v35
                                                                                            -> case coe
                                                                                                      v35 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v36 v37
                                                                                                   -> case coe
                                                                                                             v36 of
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v38
                                                                                                          -> case coe
                                                                                                                    v5 of
                                                                                                               MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v39 v40 v41 v46
                                                                                                                 -> coe
                                                                                                                      (\ v47
                                                                                                                         v48
                                                                                                                         v49 ->
                                                                                                                         coe
                                                                                                                           MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Ops.du_map'45'armB_2490
                                                                                                                           (coe
                                                                                                                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                              (coe
                                                                                                                                 v0))
                                                                                                                           (coe
                                                                                                                              MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                           (coe
                                                                                                                              v0)
                                                                                                                           (coe
                                                                                                                              d_V_22
                                                                                                                              (coe
                                                                                                                                 v0)
                                                                                                                              (coe
                                                                                                                                 v1)
                                                                                                                              (coe
                                                                                                                                 v2)
                                                                                                                              (coe
                                                                                                                                 v3))
                                                                                                                           (coe
                                                                                                                              MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                                                                              (coe
                                                                                                                                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                                 (coe
                                                                                                                                    v0))
                                                                                                                              (coe
                                                                                                                                 MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                              (coe
                                                                                                                                 v1)
                                                                                                                              (coe
                                                                                                                                 v2)
                                                                                                                              (coe
                                                                                                                                 v3)
                                                                                                                              (coe
                                                                                                                                 d_V_22
                                                                                                                                 (coe
                                                                                                                                    v0)
                                                                                                                                 (coe
                                                                                                                                    v1)
                                                                                                                                 (coe
                                                                                                                                    v2)
                                                                                                                                 (coe
                                                                                                                                    v3)))
                                                                                                                           (\ v50 ->
                                                                                                                              coe
                                                                                                                                MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                                                                                                                                (coe
                                                                                                                                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                                                                   (coe
                                                                                                                                      v0))
                                                                                                                                (coe
                                                                                                                                   MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                                                                                (coe
                                                                                                                                   v1)
                                                                                                                                (coe
                                                                                                                                   v2)
                                                                                                                                (coe
                                                                                                                                   v3)
                                                                                                                                (coe
                                                                                                                                   d_V_22
                                                                                                                                   (coe
                                                                                                                                      v0)
                                                                                                                                   (coe
                                                                                                                                      v1)
                                                                                                                                   (coe
                                                                                                                                      v2)
                                                                                                                                   (coe
                                                                                                                                      v3)))
                                                                                                                           (coe
                                                                                                                              v39)
                                                                                                                           (coe
                                                                                                                              v41)
                                                                                                                           (coe
                                                                                                                              v26)
                                                                                                                           (coe
                                                                                                                              v32)
                                                                                                                           (coe
                                                                                                                              v38)
                                                                                                                           (coe
                                                                                                                              v46)
                                                                                                                           (coe
                                                                                                                              v20)
                                                                                                                           (coe
                                                                                                                              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                                              (coe
                                                                                                                                 v7)))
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
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
               -> case coe v9 of
                    C_covw_762 v17
                      -> case coe v4 of
                           MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v18 v19 v20
                             -> case coe v18 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v21
                                    -> case coe v19 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v22
                                           -> case coe v22 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v23 v24
                                                  -> case coe v5 of
                                                       MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v25 v26 v27 v31
                                                         -> coe
                                                              (\ v32 v33 v34 ->
                                                                 coe
                                                                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.Ops.du_walk'45'arm_3108
                                                                   (coe
                                                                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                      (coe v0))
                                                                   (coe
                                                                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230
                                                                      (coe v0))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                   (coe v0)
                                                                   (coe
                                                                      d_V_22 (coe v0) (coe v1)
                                                                      (coe v2) (coe v3))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                      (coe
                                                                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                         (coe v0))
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                      (coe v1) (coe v2) (coe v3)
                                                                      (coe
                                                                         d_V_22 (coe v0) (coe v1)
                                                                         (coe v2) (coe v3)))
                                                                   (\ v35 ->
                                                                      coe
                                                                        MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                                                                        (coe
                                                                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                           (coe v0))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                        (coe v1) (coe v2) (coe v3)
                                                                        (coe
                                                                           d_V_22 (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                                                                   (coe v25) (coe v27) (coe v21)
                                                                   (coe v24) (coe v31) (coe v17)
                                                                   (coe
                                                                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                      (coe v7)))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    C_covwB_778 v18
                      -> case coe v4 of
                           MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v19 v20 v21
                             -> case coe v19 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v22
                                    -> case coe v22 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v23 v24
                                           -> case coe v23 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v25
                                                  -> case coe v25 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v26 v27
                                                         -> case coe v5 of
                                                              MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v28 v29 v30 v35
                                                                -> coe
                                                                     (\ v36 v37 v38 ->
                                                                        coe
                                                                          MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.Ops.du_walk'45'armB_3178
                                                                          (coe
                                                                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                             (coe v0))
                                                                          (coe
                                                                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230
                                                                             (coe v0))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                          (coe v0)
                                                                          (coe
                                                                             d_V_22 (coe v0)
                                                                             (coe v1) (coe v2)
                                                                             (coe v3))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                             (coe
                                                                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                (coe v0))
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                             (coe v1) (coe v2)
                                                                             (coe v3)
                                                                             (coe
                                                                                d_V_22 (coe v0)
                                                                                (coe v1) (coe v2)
                                                                                (coe v3)))
                                                                          (\ v39 ->
                                                                             coe
                                                                               MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                                                                               (coe
                                                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                  (coe v0))
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                               (coe v1) (coe v2)
                                                                               (coe v3)
                                                                               (coe
                                                                                  d_V_22 (coe v0)
                                                                                  (coe v1) (coe v2)
                                                                                  (coe v3)))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                                                                          (coe v28) (coe v30)
                                                                          (coe v24) (coe v27)
                                                                          (coe v35) (coe v18)
                                                                          (coe
                                                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                             (coe v7)))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    C_covwM_792 v17
                      -> case coe v4 of
                           MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v18 v19 v20
                             -> case coe v18 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v21
                                    -> case coe v19 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v22
                                           -> case coe v22 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v23 v24
                                                  -> case coe v5 of
                                                       MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v25 v26 v27 v31
                                                         -> coe
                                                              (\ v32 v33 v34 ->
                                                                 coe
                                                                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Ops.du_map'45'arm_3348
                                                                   (coe
                                                                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                      (coe v0))
                                                                   (coe
                                                                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230
                                                                      (coe v0))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                   (coe v0)
                                                                   (coe
                                                                      d_V_22 (coe v0) (coe v1)
                                                                      (coe v2) (coe v3))
                                                                   (coe
                                                                      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                      (coe
                                                                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                         (coe v0))
                                                                      (coe
                                                                         MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                      (coe v1) (coe v2) (coe v3)
                                                                      (coe
                                                                         d_V_22 (coe v0) (coe v1)
                                                                         (coe v2) (coe v3)))
                                                                   (\ v35 ->
                                                                      coe
                                                                        MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                                                                        (coe
                                                                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                           (coe v0))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                        (coe v1) (coe v2) (coe v3)
                                                                        (coe
                                                                           d_V_22 (coe v0) (coe v1)
                                                                           (coe v2) (coe v3)))
                                                                   (coe v25) (coe v27) (coe v21)
                                                                   (coe v24) (coe v31) (coe v17)
                                                                   (coe
                                                                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                      (coe v7)))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    C_covwMB_808 v18
                      -> case coe v4 of
                           MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v19 v20 v21
                             -> case coe v19 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v22
                                    -> case coe v22 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v23 v24
                                           -> case coe v23 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v25
                                                  -> case coe v25 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v26 v27
                                                         -> case coe v5 of
                                                              MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v28 v29 v30 v35
                                                                -> coe
                                                                     (\ v36 v37 v38 ->
                                                                        coe
                                                                          MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.OpsB.du_map'45'armB_3240
                                                                          (coe
                                                                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                             (coe v0))
                                                                          (coe
                                                                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230
                                                                             (coe v0))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                          (coe v0)
                                                                          (coe
                                                                             d_V_22 (coe v0)
                                                                             (coe v1) (coe v2)
                                                                             (coe v3))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                                             (coe
                                                                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                (coe v0))
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                             (coe v1) (coe v2)
                                                                             (coe v3)
                                                                             (coe
                                                                                d_V_22 (coe v0)
                                                                                (coe v1) (coe v2)
                                                                                (coe v3)))
                                                                          (\ v39 ->
                                                                             coe
                                                                               MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                                                                               (coe
                                                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                  (coe v0))
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                                               (coe v1) (coe v2)
                                                                               (coe v3)
                                                                               (coe
                                                                                  d_V_22 (coe v0)
                                                                                  (coe v1) (coe v2)
                                                                                  (coe v3)))
                                                                          (coe v28) (coe v30)
                                                                          (coe v24) (coe v27)
                                                                          (coe v35) (coe v18)
                                                                          (coe
                                                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                             (coe v7)))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.goM
d_goM_1250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_goM_1250 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      []
        -> coe
             seq (coe v5)
             (coe
                seq (coe v6)
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
      (:) v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> case coe v5 of
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v13 v14
                      -> case coe v6 of
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v17 v18
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                  (d_oneM_1084
                                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v9) (coe v10)
                                     (coe v13) (coe v17))
                                  (d_goM_1250
                                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v14)
                                     (coe v18))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.OpsKept._.map-ops
d_map'45'ops_1266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_map'45'ops_1266 v0 v1 v2 v3 v4
  = coe
      d_goM_1250 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_algs'45'all_6960
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
         (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Passes.OpsKept._.AccC
d_AccC_1270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_AccC_1270 = erased
-- Once.LinCore.VCode.Passes.OpsKept._.accC?
d_accC'63'_1272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_accC'63'_1272 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.CoverFacts.du_allM_3274
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.CoverFacts.du_cov'63'_3250
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe v3)
            (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Passes.OpsKept._.acc-ops
d_acc'45'ops_1274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_acc'45'ops_1274 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
      (\ v5 v6 v7 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.Ops.du_acc'45'ops_3132
           (coe
              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
           (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
           (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3))
           (coe
              MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
              (coe
                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
              (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
              (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
           (\ v8 ->
              coe
                MAlonzo.Code.Once.LinCore.Image.Universe.du_blocks'45'in_6996
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                (coe v2) (coe v3) (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
           (coe v5) (coe v6)
           (coe
              MAlonzo.Code.Data.List.Relation.Unary.All.du_lookup_436
              (coe
                 MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
                 (coe d_V_22 (coe v0) (coe v1) (coe v2) (coe v3)))
              v4 v6))
-- Once.LinCore.VCode.Passes.OpsKept.ops-narrow
d_ops'45'narrow_1292 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ops'45'narrow_1292 v0 v1 v2 v3 ~v4 ~v5 ~v6 v7 v8
  = du_ops'45'narrow_1292 v0 v1 v2 v3 v7 v8
du_ops'45'narrow_1292 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ops'45'narrow_1292 v0 v1 v2 v3 v4 v5
  = coe
      du_sunk_1316 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_15188
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
         (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_15194
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
         (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Image.ProgramOps.du_ops'45'at_2792
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
         (coe
            d_map'45'ops_1266 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe
            d_acc'45'ops_1274 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)))
-- Once.LinCore.VCode.Passes.OpsKept._.sunk
d_sunk_1316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sunk_1316 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_sunk_1316 v0 v9 v10 v11
du_sunk_1316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sunk_1316 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Passes.SinkFn.du_all'45'sink_564
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v1) (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Passes.SinkFn.du_all'45'sinks_574
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v2) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
