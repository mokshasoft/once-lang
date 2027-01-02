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

module MAlonzo.Code.Once.LinCore.Events.RunEliminator where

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
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Events.RunEliminator._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.Events.RunEliminator._.Defs
d_Defs_18 a0 a1 a2 a3 = ()
-- Once.LinCore.Events.RunEliminator._.LF
d_LF_20 a0 a1 a2 = ()
-- Once.LinCore.Events.RunEliminator._.LF∙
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
-- Once.LinCore.Events.RunEliminator._.Sig
d_Sig_24 a0 a1 a2 = ()
-- Once.LinCore.Events.RunEliminator._.Tm
d_Tm_28 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Events.RunEliminator._.shapeF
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
-- Once.LinCore.Events.RunEliminator._.Sig.info
d_info_58 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_58 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Events.RunEliminator._.Sig.sA
d_sA_60 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_60 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Events.RunEliminator._.Sig.sB
d_sB_62 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_62 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Events.RunEliminator._.MV
d_MV_150 a0 a1 a2 a3 = ()
-- Once.LinCore.Events.RunEliminator._.Run
d_Run_174 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.Events.RunEliminator._.RunMap
d_RunMap_176 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.Events.RunEliminator._.RunMapB
d_RunMapB_178 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  = ()
-- Once.LinCore.Events.RunEliminator._.When
d_When_180 a0 a1 a2 = ()
-- Once.LinCore.Events.RunEliminator.RunAlg
d_RunAlg_334 a0 a1 a2 a3 a4 = ()
data T_RunAlg_334
  = C_constructor_368 AgdaAny (AgdaAny -> AgdaAny -> AgdaAny)
                      (MAlonzo.Code.Once.LinCore.Events.Semantics.T_When_1300 ->
                       MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
                       AgdaAny -> AgdaAny)
                      AgdaAny (AgdaAny -> AgdaAny) (AgdaAny -> AgdaAny)
                      (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> AgdaAny)
-- Once.LinCore.Events.RunEliminator.RunAlg.unit
d_unit_354 :: T_RunAlg_334 -> AgdaAny
d_unit_354 v0
  = case coe v0 of
      C_constructor_368 v1 v2 v3 v4 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator.RunAlg._⊕_
d__'8853'__356 :: T_RunAlg_334 -> AgdaAny -> AgdaAny -> AgdaAny
d__'8853'__356 v0
  = case coe v0 of
      C_constructor_368 v1 v2 v3 v4 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator.RunAlg.cataC
d_cataC_358 ::
  T_RunAlg_334 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_When_1300 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  AgdaAny -> AgdaAny
d_cataC_358 v0
  = case coe v0 of
      C_constructor_368 v1 v2 v3 v4 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator.RunAlg.reuseC
d_reuseC_360 :: T_RunAlg_334 -> AgdaAny
d_reuseC_360 v0
  = case coe v0 of
      C_constructor_368 v1 v2 v3 v4 v5 v6 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator.RunAlg.iterC
d_iterC_362 :: T_RunAlg_334 -> AgdaAny -> AgdaAny
d_iterC_362 v0
  = case coe v0 of
      C_constructor_368 v1 v2 v3 v4 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator.RunAlg.cutC
d_cutC_364 :: T_RunAlg_334 -> AgdaAny -> AgdaAny
d_cutC_364 v0
  = case coe v0 of
      C_constructor_368 v1 v2 v3 v4 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator.RunAlg.opendC
d_opendC_366 ::
  T_RunAlg_334 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> AgdaAny
d_opendC_366 v0
  = case coe v0 of
      C_constructor_368 v1 v2 v3 v4 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator._._._⊕_
d__'8853'__382 :: T_RunAlg_334 -> AgdaAny -> AgdaAny -> AgdaAny
d__'8853'__382 v0 = coe d__'8853'__356 (coe v0)
-- Once.LinCore.Events.RunEliminator._._.cataC
d_cataC_384 ::
  T_RunAlg_334 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_When_1300 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  AgdaAny -> AgdaAny
d_cataC_384 v0 = coe d_cataC_358 (coe v0)
-- Once.LinCore.Events.RunEliminator._._.cutC
d_cutC_386 :: T_RunAlg_334 -> AgdaAny -> AgdaAny
d_cutC_386 v0 = coe d_cutC_364 (coe v0)
-- Once.LinCore.Events.RunEliminator._._.iterC
d_iterC_388 :: T_RunAlg_334 -> AgdaAny -> AgdaAny
d_iterC_388 v0 = coe d_iterC_362 (coe v0)
-- Once.LinCore.Events.RunEliminator._._.opendC
d_opendC_390 ::
  T_RunAlg_334 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> AgdaAny
d_opendC_390 v0 = coe d_opendC_366 (coe v0)
-- Once.LinCore.Events.RunEliminator._._.reuseC
d_reuseC_392 :: T_RunAlg_334 -> AgdaAny
d_reuseC_392 v0 = coe d_reuseC_360 (coe v0)
-- Once.LinCore.Events.RunEliminator._._.unit
d_unit_394 :: T_RunAlg_334 -> AgdaAny
d_unit_394 v0 = coe d_unit_354 (coe v0)
-- Once.LinCore.Events.RunEliminator._.foldRun
d_foldRun_418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  () ->
  T_RunAlg_334 ->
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
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> AgdaAny
d_foldRun_418 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
              v15 ~v16 v17
  = du_foldRun_418
      v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17
du_foldRun_418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  T_RunAlg_334 ->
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
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> AgdaAny
du_foldRun_418 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15
  = case coe v15 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'move_2152 v24
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8728'_2180 v24 v27 v28 v29 v30
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v32 v35 v36
               -> case coe v30 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v41
                      -> case coe v24 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v42 v43
                             -> coe
                                  d__'8853'__356 v4
                                  (coe
                                     du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe v5) (coe v6) (coe v7) (coe v8) (coe v32) (coe v36)
                                     (coe v11) (coe v12) (coe v13) (coe v24) (coe v29))
                                  (coe
                                     du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe v5) (coe v6) (coe v7) (coe v32) (coe v9) (coe v35)
                                     (coe v11) (coe v42) (coe v43) (coe v14) (coe v41))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                           (coe v5) (coe v6) (coe v7) (coe v8) (coe v32) (coe v36) (coe v11)
                           (coe v12) (coe v13) (coe v24) (coe v29)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45''8855'_2216 v26 v29 v30 v31 v32
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v33 v34
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v35 v36
                      -> case coe v10 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v42 v43
                             -> case coe v12 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v46 v47
                                    -> case coe v32 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v52
                                           -> case coe v26 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v53 v54
                                                  -> case coe v52 of
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v55 v58
                                                         -> case coe v14 of
                                                              MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v59 v60
                                                                -> coe
                                                                     d__'8853'__356 v4
                                                                     (coe
                                                                        du_foldRun_418 (coe v0)
                                                                        (coe v1) (coe v2) (coe v3)
                                                                        (coe v4) (coe v5) (coe v6)
                                                                        (coe v7) (coe v33) (coe v35)
                                                                        (coe v42) (coe v11)
                                                                        (coe v46) (coe v13)
                                                                        (coe v26) (coe v31))
                                                                     (coe
                                                                        du_foldRun_418 (coe v0)
                                                                        (coe v1) (coe v2) (coe v3)
                                                                        (coe v4) (coe v5) (coe v6)
                                                                        (coe v7) (coe v34) (coe v36)
                                                                        (coe v43) (coe v11)
                                                                        (coe v47) (coe v54)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                                           (coe v55) (coe v60))
                                                                        (coe v58))
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v57
                                                         -> coe
                                                              d__'8853'__356 v4
                                                              (coe
                                                                 du_foldRun_418 (coe v0) (coe v1)
                                                                 (coe v2) (coe v3) (coe v4) (coe v5)
                                                                 (coe v6) (coe v7) (coe v33)
                                                                 (coe v35) (coe v42) (coe v11)
                                                                 (coe v46) (coe v13) (coe v26)
                                                                 (coe v31))
                                                              (coe
                                                                 du_foldRun_418 (coe v0) (coe v1)
                                                                 (coe v2) (coe v3) (coe v4) (coe v5)
                                                                 (coe v6) (coe v7) (coe v34)
                                                                 (coe v36) (coe v43) (coe v11)
                                                                 (coe v47) (coe v54) (coe v14)
                                                                 (coe v57))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                           -> coe
                                                du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6) (coe v7) (coe v33)
                                                (coe v35) (coe v42) (coe v11) (coe v46) (coe v13)
                                                (coe v26) (coe v31)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'leaf_2238 v26
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'view_2270 v19 v20 v22 v25 v26 v29 v30 v31 v32
        -> coe
             du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v19) (coe v20) (coe v9) (coe v22) (coe v25)
             (coe v26) (coe v13) (coe v14) (coe v32)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'call_2306 v19 v20 v21 v23 v24 v27 v28 v31 v32 v33 v34
        -> coe
             du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v19) (coe v23) (coe v20) (coe v21) (coe v9) (coe v24)
             (coe v27) (coe v28) (coe v13) (coe v14) (coe v34)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata_2336 v23 v26 v27 v29 v30 v31
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v32 v34 v37 v38 v39
               -> case coe v12 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v41 v42
                      -> case coe v31 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v47
                             -> case coe v23 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v48 v49
                                    -> coe
                                         d_cataC_358 v4 v29 v32
                                         (coe
                                            d__'8853'__356 v4
                                            (coe
                                               du_foldMap_444 (coe v0) (coe v1) (coe v2) (coe v3)
                                               (coe v4) (coe v5) (coe v6) (coe v7) (coe v9)
                                               (coe v32) (coe v39) (coe v11) (coe v32) (coe v42)
                                               (coe v13) (coe v23) (coe v26) (coe v30))
                                            (coe
                                               du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3)
                                               (coe v4) (coe v5) (coe v6) (coe v7)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe v32) (coe v9))
                                               (coe v9) (coe v39) (coe v11) (coe v48) (coe v49)
                                               (coe v14) (coe v47)))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  d_cataC_358 v4 v29 v32
                                  (coe
                                     du_foldMap_444 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe v5) (coe v6) (coe v7) (coe v9) (coe v32) (coe v39)
                                     (coe v11) (coe v32) (coe v42) (coe v13) (coe v23) (coe v26)
                                     (coe v30))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cata'45'reuse_2366 v22 v25 v26 v28 v29
        -> coe d_reuseC_360 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'bcata_2396 v24 v27 v28 v30 v31
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v32 v34 v37 v38 v39
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v42 v43
                      -> case coe v42 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v45 v46
                             -> case coe v31 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v51
                                    -> case coe v24 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v52 v53
                                           -> coe
                                                d__'8853'__356 v4
                                                (coe
                                                   du_foldMapB_472 (coe v0) (coe v1) (coe v2)
                                                   (coe v3) (coe v4) (coe v5) (coe v6) (coe v34)
                                                   (coe v9) (coe v32) (coe v39) (coe v43) (coe v32)
                                                   (coe v46) (coe v13) (coe v24) (coe v27)
                                                   (coe v30))
                                                (coe
                                                   du_foldRun_418 (coe v0) (coe v1) (coe v2)
                                                   (coe v3) (coe v4) (coe v5) (coe v6)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                         (coe v32)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                            (coe v32)))
                                                      (coe v34))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                         (coe v32))
                                                      (coe v9))
                                                   (coe v9) (coe v39)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                      v46 v43)
                                                   (coe v52) (coe v53) (coe v14) (coe v51))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                                    -> coe
                                         du_foldMapB_472 (coe v0) (coe v1) (coe v2) (coe v3)
                                         (coe v4) (coe v5) (coe v6) (coe v34) (coe v9) (coe v32)
                                         (coe v39) (coe v43) (coe v32) (coe v46) (coe v13) (coe v24)
                                         (coe v27) (coe v30)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'lend_2420 v27
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v28 v29
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v30 v31
                      -> case coe v10 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v36
                             -> case coe v12 of
                                  MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v39 v40
                                    -> case coe v27 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v41 v44
                                           -> case coe v14 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v45 v46
                                                  -> coe
                                                       du_foldRun_418 (coe v0) (coe v1) (coe v2)
                                                       (coe v3) (coe v4) (coe v5) (coe v6)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                          (coe v7) (coe v28))
                                                       (coe v29) (coe v31) (coe v36)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                          v11 v39)
                                                       (coe v40) (coe v13)
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                          (coe v41) (coe v46))
                                                       (coe v44)
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v43
                                           -> coe
                                                du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3)
                                                (coe v4) (coe v5) (coe v6)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                   (coe v7) (coe v28))
                                                (coe v29) (coe v31) (coe v36)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                   v11 v39)
                                                (coe v40) (coe v13) (coe v14) (coe v43)
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'op_2436 v20 v23
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'opend_2452 v23
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v24
               -> case coe v14 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stop_1220 v26
                      -> case coe v26 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_halted_1208
                             -> coe d_unit_354 (coe v4)
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_exhausted_1210
                             -> coe d_opendC_366 v4 v24
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'iter_2478 v23 v26 v27 v28 v29
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v33 v34
               -> case coe v29 of
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v39
                      -> case coe v23 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v40 v41
                             -> case coe v39 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_done_2758
                                    -> case coe v40 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v46
                                           -> coe
                                                d_iterC_362 v4
                                                (coe
                                                   du_foldRun_418 (coe v0) (coe v1) (coe v2)
                                                   (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                                                   (coe v8)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                      (coe v9) (coe v8))
                                                   (coe v33) (coe v11) (coe v12) (coe v13)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002
                                                         v46)
                                                      (coe v41))
                                                   (coe v28))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_again_2768 v46
                                    -> case coe v40 of
                                         MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v49
                                           -> coe
                                                d_iterC_362 v4
                                                (coe
                                                   d__'8853'__356 v4
                                                   (coe
                                                      du_foldRun_418 (coe v0) (coe v1) (coe v2)
                                                      (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                                                      (coe v8)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                         (coe v9) (coe v8))
                                                      (coe v33) (coe v11) (coe v12) (coe v13)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008
                                                            v49)
                                                         (coe v41))
                                                      (coe v28))
                                                   (coe
                                                      du_foldRun_418 (coe v0) (coe v1) (coe v2)
                                                      (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                                                      (coe v8) (coe v9)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                                                         v33 v34)
                                                      (coe v11) (coe v49) (coe v41) (coe v14)
                                                      (coe v46)))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                      -> coe
                           d_iterC_362 v4
                           (coe
                              du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v9)
                                 (coe v8))
                              (coe v33) (coe v11) (coe v12) (coe v13) (coe v23) (coe v28))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'exh_2494
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'cut_2516 v22 v24 v26 v27
        -> coe
             d_cutC_364 v4
             (coe
                du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                (coe v12) (coe v13) (coe v22) (coe v26))
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_r'45'tmp_2540 v24 v25 v27 v28 v29
        -> coe
             du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
             (coe v12) (coe v13) (coe v14) (coe v27)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator._.foldMap
d_foldMap_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  () ->
  T_RunAlg_334 ->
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
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 -> AgdaAny
d_foldMap_444 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
              v15 v16 v17 v18
  = du_foldMap_444
      v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
du_foldMap_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  T_RunAlg_334 ->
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
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_RunMap_2110 -> AgdaAny
du_foldMap_444 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17
  = case coe v17 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'id_2566 v22 v23
        -> coe
             du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v9))
             (coe v8)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v9 v7 v22
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782) v10)
             (coe v11) (coe v13) (coe v14) (coe v15) (coe v23)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'one_2572
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'b_2580
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'μ_2588
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inl_2602 v24
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v25 v26
               -> case coe v13 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v29
                      -> case coe v24 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v30 v33
                             -> case coe v15 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v34 v35
                                    -> coe
                                         du_foldMap_444 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v25) (coe v29) (coe v14)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v30) (coe v35))
                                         (coe v16) (coe v33)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v32
                             -> coe
                                  du_foldMap_444 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                  (coe v25) (coe v29) (coe v14) (coe v15) (coe v16) (coe v32)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'inr_2616 v24
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v25 v26
               -> case coe v13 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v29
                      -> case coe v24 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v30 v33
                             -> case coe v15 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v34 v35
                                    -> coe
                                         du_foldMap_444 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                         (coe v11) (coe v26) (coe v29) (coe v14)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v30) (coe v35))
                                         (coe v16) (coe v33)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v32
                             -> coe
                                  du_foldMap_444 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                  (coe v26) (coe v29) (coe v14) (coe v15) (coe v16) (coe v32)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_m'45'pair_2640 v22 v25 v26 v27 v28
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v29 v30
               -> case coe v13 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v33 v34
                      -> case coe v28 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v39
                             -> case coe v22 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v40 v41
                                    -> case coe v39 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v42 v45
                                           -> case coe v15 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v46 v47
                                                  -> coe
                                                       d__'8853'__356 v4
                                                       (coe
                                                          du_foldMap_444 (coe v0) (coe v1) (coe v2)
                                                          (coe v3) (coe v4) (coe v5) (coe v6)
                                                          (coe v7) (coe v8) (coe v9) (coe v10)
                                                          (coe v11) (coe v29) (coe v33) (coe v14)
                                                          (coe v22) (coe v25) (coe v27))
                                                       (coe
                                                          du_foldMap_444 (coe v0) (coe v1) (coe v2)
                                                          (coe v3) (coe v4) (coe v5) (coe v6)
                                                          (coe v7) (coe v8) (coe v9) (coe v10)
                                                          (coe v11) (coe v30) (coe v34) (coe v41)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                             (coe v42) (coe v47))
                                                          (coe v26) (coe v45))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v44
                                           -> coe
                                                d__'8853'__356 v4
                                                (coe
                                                   du_foldMap_444 (coe v0) (coe v1) (coe v2)
                                                   (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                                                   (coe v8) (coe v9) (coe v10) (coe v11) (coe v29)
                                                   (coe v33) (coe v14) (coe v22) (coe v25)
                                                   (coe v27))
                                                (coe
                                                   du_foldMap_444 (coe v0) (coe v1) (coe v2)
                                                   (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                                                   (coe v8) (coe v9) (coe v10) (coe v11) (coe v30)
                                                   (coe v34) (coe v41) (coe v15) (coe v26)
                                                   (coe v44))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  du_foldMap_444 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                  (coe v29) (coe v33) (coe v14) (coe v22) (coe v25) (coe v27)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.RunEliminator._.foldMapB
d_foldMapB_472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  () ->
  T_RunAlg_334 ->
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
  AgdaAny
d_foldMapB_472 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13 v14
               v15 v16 v17 v18 v19
  = du_foldMapB_472
      v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15 v16 v17 v18 v19
du_foldMapB_472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  T_RunAlg_334 ->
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
  AgdaAny
du_foldMapB_472 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                v15 v16 v17
  = case coe v17 of
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'id_2668 v22 v23
        -> coe
             du_foldRun_418 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v9))
                (coe v7))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v8)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v9 v7 v22
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v10)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v13 v11)
             (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990) (coe v14)
             (coe v15) (coe v23)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'one_2674
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'b_2682
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'μ_2690
        -> coe d_unit_354 (coe v4)
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inl_2704 v24
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v25 v26
               -> case coe v13 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v29
                      -> case coe v24 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v30 v33
                             -> case coe v15 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v34 v35
                                    -> coe
                                         du_foldMapB_472 (coe v0) (coe v1) (coe v2) (coe v3)
                                         (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                         (coe v10) (coe v11) (coe v25) (coe v29) (coe v14)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v30) (coe v35))
                                         (coe v16) (coe v33)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v32
                             -> coe
                                  du_foldMapB_472 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                  (coe v25) (coe v29) (coe v14) (coe v15) (coe v16) (coe v32)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'inr_2718 v24
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v25 v26
               -> case coe v13 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v29
                      -> case coe v24 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v30 v33
                             -> case coe v15 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v34 v35
                                    -> coe
                                         du_foldMapB_472 (coe v0) (coe v1) (coe v2) (coe v3)
                                         (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                         (coe v10) (coe v11) (coe v26) (coe v29) (coe v14)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                            (coe v30) (coe v35))
                                         (coe v16) (coe v33)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v32
                             -> coe
                                  du_foldMapB_472 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                  (coe v26) (coe v29) (coe v14) (coe v15) (coe v16) (coe v32)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Events.Semantics.C_b'45'pair_2742 v22 v25 v26 v27 v28
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v29 v30
               -> case coe v13 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v33 v34
                      -> case coe v28 of
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_go'45'on_1286 v39
                             -> case coe v22 of
                                  MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v40 v41
                                    -> case coe v39 of
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'gives_1350 v42 v45
                                           -> case coe v15 of
                                                MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218 v46 v47
                                                  -> coe
                                                       d__'8853'__356 v4
                                                       (coe
                                                          du_foldMapB_472 (coe v0) (coe v1) (coe v2)
                                                          (coe v3) (coe v4) (coe v5) (coe v6)
                                                          (coe v7) (coe v8) (coe v9) (coe v10)
                                                          (coe v11) (coe v29) (coe v33) (coe v14)
                                                          (coe v22) (coe v25) (coe v27))
                                                       (coe
                                                          du_foldMapB_472 (coe v0) (coe v1) (coe v2)
                                                          (coe v3) (coe v4) (coe v5) (coe v6)
                                                          (coe v7) (coe v8) (coe v9) (coe v10)
                                                          (coe v11) (coe v30) (coe v34) (coe v41)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
                                                             (coe v42) (coe v47))
                                                          (coe v26) (coe v45))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         MAlonzo.Code.Once.LinCore.Events.Semantics.C_fm'45'stop_1356 v44
                                           -> coe
                                                d__'8853'__356 v4
                                                (coe
                                                   du_foldMapB_472 (coe v0) (coe v1) (coe v2)
                                                   (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                                                   (coe v8) (coe v9) (coe v10) (coe v11) (coe v29)
                                                   (coe v33) (coe v14) (coe v22) (coe v25)
                                                   (coe v27))
                                                (coe
                                                   du_foldMapB_472 (coe v0) (coe v1) (coe v2)
                                                   (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                                                   (coe v8) (coe v9) (coe v10) (coe v11) (coe v30)
                                                   (coe v34) (coe v41) (coe v15) (coe v26)
                                                   (coe v44))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Once.LinCore.Events.Semantics.C_stopped_1290
                             -> coe
                                  du_foldMapB_472 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                                  (coe v29) (coe v33) (coe v14) (coe v22) (coe v25) (coe v27)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
