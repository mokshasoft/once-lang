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

module MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverDec where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Expr
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Defs
d_Defs_24 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.LF
d_LF_32 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.LF∙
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
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.LTy
d_LTy_36 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Tm
d_Tm_38 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ
d_Univ_170 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.cty
d_cty_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_176 ~v0 ~v1 ~v2 = du_cty_176
du_cty_176 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_176
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.cts
d_cts_180 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_180 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.cts⊆
d_cts'8838'_182 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_182 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.keys
d_keys_184 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_184 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.lct
d_lct_186 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_186 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.nus
d_nus_188 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_188 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.obs
d_obs_190 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_190 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.ops
d_ops_192 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_192 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.tys
d_tys_194 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_194 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Univ.tys-cl
d_tys'45'cl_196 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_196 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec._.Key
d_Key_200 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.ListView
d_ListView_250 a0 a1 a2 a3 a4 = ()
data T_ListView_250 = C_isMap_256 | C_other_262
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.listView
d_listView_268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_ListView_250
d_listView_268 ~v0 ~v1 ~v2 v3 v4 = du_listView_268 v3 v4
du_listView_268 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_ListView_250
du_listView_268 v0 v1
  = let v2 = coe C_other_262 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v5 v6
                         -> case coe v5 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v7
                                -> case coe v6 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                       -> case coe v1 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v8
                                              -> case coe v8 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v9 v10
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                            -> case coe v10 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v11 v12
                                                                   -> case coe v11 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v13
                                                                          -> case coe v12 of
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                                                 -> coe C_isMap_256
                                                                               _ -> coe v2
                                                                        _ -> coe v2
                                                                 _ -> coe v2
                                                          _ -> coe v2
                                                   _ -> coe v2
                                            _ -> coe v2
                                     _ -> coe v2
                              _ -> coe v2
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD._.CovM
d_CovM_296 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = ()
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD._.CovM.R
d_R_304 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_MapRead_1824
d_R_304 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_R_2208 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD._.CovM.fr′
d_fr'8242'_306 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  Integer
d_fr'8242'_306 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_fr'8242'_2218
      (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD._.CovM.hC
d_hC_308 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hC_308 = erased
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD._.CovM.hF
d_hF_310 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hF_310 = erased
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD._.CovM.hR
d_hR_312 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hR_312 = erased
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD._.CovM.is
d_is_314 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_314 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_is_2214
      (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD._.CovM.v
d_v_316 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  Integer
d_v_316 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_v_2216 (coe v0)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD.covOf
d_covOf_334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  Bool
d_covOf_334 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            v13
  = du_covOf_334 v13
du_covOf_334 ::
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.T_CovM_2180 ->
  Bool
du_covOf_334 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Expr.du_plainE_2084
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_h_1852
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_R_2208
                   (coe v1)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD.covV
d_covV_348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_ListView_250 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_covV_348 v0 ~v1 v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_covV_348 v0 v2 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_covV_348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_ListView_250 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_covV_348 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      C_isMap_256
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v13 v14
               -> case coe v14 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v15 v16
                      -> case coe v15 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v17
                             -> case coe v7 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v18
                                    -> case coe v18 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v19 v20
                                           -> case coe v20 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v21 v22
                                                  -> case coe v21 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v23
                                                         -> coe
                                                              du_covOf_334
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.Cover.d_covM'63'_2264
                                                                 (coe v0) (coe v1) (coe v2) (coe v3)
                                                                 (coe v4) (coe v5) (coe v8)
                                                                 (coe v17) (coe v23) (coe v10))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_other_262 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD.listCov
d_listCov_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_listCov_374 v0 ~v1 v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12
  = du_listCov_374 v0 v2 v5 v6 v7 v8 v9 v10 v11 v12
du_listCov_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_listCov_374 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_covV_348 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe du_listView_268 (coe v6) (coe v7))
      (coe v9)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD.keyCov
d_keyCov_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_keyCov_386 v0 ~v1 v2 ~v3 ~v4 v5 v6 v7 v8
  = du_keyCov_386 v0 v2 v5 v6 v7 v8
du_keyCov_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_keyCov_386 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v7 v8 v9 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v14 v15 v16
                  -> case coe v14 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v17
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v18
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2658
                                        (coe v0) (coe v4)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v7
                                           v8 v9 v13))
                                     (coe
                                        du_listCov_374 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
                                        (coe v9) (coe v18) (coe v16) (coe v17) (coe v13))
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v6)
-- Once.LinCore.VCode.Arm.ListMap.CoverDec.CD.allCov
d_allCov_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_allCov_400 v0 ~v1 v2 ~v3 ~v4 v5 v6 v7
  = du_allCov_400 v0 v2 v5 v6 v7
du_allCov_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_allCov_400 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v5 v6
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe
                       du_keyCov_386 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
                       (coe v8))
                    (coe du_allCov_400 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
