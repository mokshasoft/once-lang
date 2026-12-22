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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Accumulate where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Accumulate._.Defs
d_Defs_48 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.LF
d_LF_74 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.LTm
d_LTm_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_78 = erased
-- Once.LinCore.VCode.Compile.Accumulate._.LTy
d_LTy_80 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.Key
d_Key_784 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.AKey
d_AKey_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_AKey_818 = erased
-- Once.LinCore.VCode.Compile.Accumulate._.Univ
d_Univ_820 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.cty
d_cty_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_826 ~v0 ~v1 = du_cty_826
du_cty_826 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_826
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Compile.Accumulate._.univ
d_univ_828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_univ_828 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Compile.Accumulate._.ProgramW.ncty
d_ncty_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_854 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
      (coe v1) v2 v3 v4 v5 v7 v8 v9
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.cts
d_cts_870 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_870 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.cts⊆
d_cts'8838'_872 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_872 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.keys
d_keys_874 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_874 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.lct
d_lct_876 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_876 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.nus
d_nus_878 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_878 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.obs
d_obs_880 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_880 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.ops
d_ops_882 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_882 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.tys
d_tys_884 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_884 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Univ.tys-cl
d_tys'45'cl_886 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_886 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.VBlock
d_VBlock_896 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.VCode
d_VCode_900 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.VFun
d_VFun_902 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.VIns
d_VIns_906 a0 a1 a2 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.VBlock.body
d_body_1136 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_1136 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.VBlock.params
d_params_1138 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_1138 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.VFun.blocks
d_blocks_1154 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1154 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.VFun.entry
d_entry_1156 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_1156 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.VFun.frame
d_frame_1158 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_1158 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.VFun.name
d_name_1160 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_1160 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.VFun.params
d_params_1162 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_1162 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.VFun.retw
d_retw_1164 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_1164 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.ProgramV.mainV
d_mainV_2300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_mainV_2300 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_11276
      (coe v0) (coe v1) v2 v3 v4 v5
-- Once.LinCore.VCode.Compile.Accumulate._.ProgramV.vloops
d_vloops_2302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]]
d_vloops_2302 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vloops_11274
      (coe v0) (coe v1) v2 v3 v4 v5
-- Once.LinCore.VCode.Compile.Accumulate._.ProgramV.vprog
d_vprog_2304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_vprog_2304 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_11282
      (coe v0) (coe v1) v2 v3 v4 v5
-- Once.LinCore.VCode.Compile.Accumulate._.SV
d_SV_2308 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.Accum
d_Accum_2350 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.Step
d_Step_2354 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Accumulate._.Accum.between
d_between_2366 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_852
d_between_2366 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_between_872
      (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Accum.first
d_first_2368 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_first_2368 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_first_868
      (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate._.Accum.second
d_second_2370 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_second_2370 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_second_870
      (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate.Entries
d_Entries_2378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Entries_2378 = erased
-- Once.LinCore.VCode.Compile.Accumulate.entryAt
d_entryAt_2380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_entryAt_2380 ~v0 ~v1 v2 v3 = du_entryAt_2380 v2 v3
du_entryAt_2380 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_entryAt_2380 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_236
                       (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v4))
                       (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_entryAt_2380 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.siteK
d_siteK_2392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_siteK_2392 ~v0 ~v1 v2 v3 = du_siteK_2392 v2 v3
du_siteK_2392 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_siteK_2392 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                     (coe du_siteK_2392 (coe v0) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
                         -> case coe v8 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v10 v11 v12
                                -> case coe v9 of
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v13 v14
                                       -> case coe v13 of
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v15 v16 v17 v18
                                              -> coe
                                                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                   (coe
                                                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                      (coe eqInt (coe v16) (coe (4 :: Integer)))
                                                      (coe
                                                         MAlonzo.Code.Data.Bool.Base.d_not_22
                                                         (coe
                                                            du_inN_2472 (coe v11)
                                                            (coe
                                                               MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                                               (coe v6) (coe v7)))))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                      (coe v8)
                                                      (coe
                                                         du_joinC_2394 (coe v5) (coe v6) (coe v7)
                                                         (coe v15) (coe v17) (coe v18)
                                                         (coe du_siteK_2392 (coe v0) (coe v14))
                                                         (coe du_entryAt_2380 (coe v0) (coe v5))))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                      (coe v2)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                         (coe v8)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                            (coe v13)
                                                            (coe
                                                               du_siteK_2392 (coe v0) (coe v14)))))
                                            _ -> coe v4
                                     _ -> coe v4
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v10 v11 v12 v13
                                -> case coe v11 of
                                     4 -> coe
                                            du_joinC_2394 (coe v5) (coe v6) (coe v7) (coe v10)
                                            (coe v12) (coe v13)
                                            (coe du_siteK_2392 (coe v0) (coe v9))
                                            (coe du_entryAt_2380 (coe v0) (coe v5))
                                     _ | coe geqInt (coe v11) (coe (4 :: Integer)) -> coe v4
                                     3 -> coe v4
                                     2 -> coe v4
                                     1 -> coe v4
                                     _ -> coe v4
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.joinC
d_joinC_2394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_joinC_2394 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9
  = du_joinC_2394 v2 v3 v4 v5 v6 v7 v8 v9
du_joinC_2394 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_joinC_2394 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                 (coe v1) (coe v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 (coe v3)
                    (coe (4 :: Integer)) (coe v4) (coe v5))
                 (coe v6)) in
    coe
      (case coe v2 of
         (:) v9 v10
           -> case coe v10 of
                []
                  -> case coe v4 of
                       (:) v11 v12
                         -> case coe v7 of
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe eqInt (coe v9) (coe v3))
                                        (coe eqInt (coe v9) (coe v11)))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112
                                           (coe v13)
                                           (coe
                                              MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1)
                                              (coe v12))
                                           (coe v5))
                                        (coe v6))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112
                                           (coe v0) (coe v1) (coe v2))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                           (coe
                                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122
                                              (coe v3) (coe (4 :: Integer)) (coe v4) (coe v5))
                                           (coe v6)))
                              _ -> coe v8
                       _ -> coe v8
                _ -> coe v8
         _ -> coe v8)
-- Once.LinCore.VCode.Compile.Accumulate._.inN
d_inN_2472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  AgdaAny ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> [Integer] -> Bool
d_inN_2472 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 v14 v15
  = du_inN_2472 v14 v15
du_inN_2472 :: Integer -> [Integer] -> Bool
du_inN_2472 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe du_inN_2472 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.siteF
d_siteF_2512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_siteF_2512 ~v0 ~v1 v2 v3 = du_siteF_2512 v2 v3
du_siteF_2512 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_siteF_2512 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_256
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v1))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v1))
             (coe
                du_siteK_2392 (coe v0)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v4))
                        (coe
                           du_siteK_2392 (coe v0)
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.twoCalls
d_twoCalls_2548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_twoCalls_2548 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_twoCalls_2548 v4 v5 v6 v7
du_twoCalls_2548 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_twoCalls_2548 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mkFun_4744
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v1)
               (coe v2)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe addInt (coe (1 :: Integer)) (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122
                  (coe addInt (coe (1 :: Integer)) (coe v3)) (coe (4 :: Integer))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe addInt (coe (1 :: Integer)) (coe v3))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe addInt (coe (2 :: Integer)) (coe v3))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe addInt (coe (2 :: Integer)) (coe v3))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_st_2220
            (coe addInt (coe (3 :: Integer)) (coe v3))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.t
d_t_2576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_t_2576 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 = du_t_2576 v5
du_t_2576 :: Integer -> Integer
du_t_2576 v0 = coe addInt (coe (1 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.m
d_m_2578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_m_2578 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 = du_m_2578 v5
du_m_2578 :: Integer -> Integer
du_m_2578 v0 = coe addInt (coe (2 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.flds
d_flds_2580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_flds_2580 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9
  = du_flds_2580 v5
du_flds_2580 :: Integer -> Integer
du_flds_2580 v0 = coe addInt (coe (3 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.acc
d_acc_2582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_acc_2582 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 v7 ~v8 ~v9
  = du_acc_2582 v5 v7
du_acc_2582 :: Integer -> Integer -> Integer
du_acc_2582 v0 v1 = coe addInt (coe du_flds_2580 (coe v0)) (coe v1)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.startL
d_startL_2584 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_startL_2584 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_startL_2584
du_startL_2584 :: Integer
du_startL_2584 = coe (0 :: Integer)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.nodeL
d_nodeL_2586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_nodeL_2586 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_nodeL_2586
du_nodeL_2586 :: Integer
du_nodeL_2586 = coe (1 :: Integer)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.popL
d_popL_2588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_popL_2588 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 = du_popL_2588
du_popL_2588 :: Integer
du_popL_2588 = coe (2 :: Integer)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.takeL
d_takeL_2590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_takeL_2590 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_takeL_2590
du_takeL_2590 :: Integer
du_takeL_2590 = coe (3 :: Integer)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.endL
d_endL_2592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_endL_2592 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 = du_endL_2592
du_endL_2592 :: Integer
du_endL_2592 = coe (4 :: Integer)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.wA
d_wA_2594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer
d_wA_2594 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 = du_wA_2594 v8
du_wA_2594 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wA_2594 v0 = coe du_at_2600 (coe v0)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk._.at
d_at_2600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_at_2600 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_at_2600 v10
du_at_2600 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_at_2600 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2458
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2452
                   (coe v2))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v2)
                      (coe v0)))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.has
d_has_2606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  [Integer] -> Integer -> Bool
d_has_2606 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_has_2606 v10 v11
du_has_2606 :: [Integer] -> Integer -> Bool
du_has_2606 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v2) (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe du_has_2606 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.loads
d_loads_2616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_loads_2616 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 ~v8 ~v9 v10 v11
  = du_loads_2616 v5 v6 v7 v10 v11
du_loads_2616 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_2616 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_has_2606
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))
                (coe v5))
             (coe du_loads_2616 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                   (coe addInt (coe du_flds_2580 (coe v0)) (coe v5)) (coe v0)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_5824
                      (coe v1) (coe v5)))
                (coe du_loads_2616 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.readsN
d_readsN_2626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_readsN_2626 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_readsN_2626 v10 v11
du_readsN_2626 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_readsN_2626 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v3 v4
           -> coe eqInt (coe v4) (coe v0)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v3 v4 v5
           -> coe eqInt (coe v4) (coe v0)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe eqInt (coe v3) (coe v0)) (coe eqInt (coe v5) (coe v0))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v3 v4 v5
           -> coe du_has_2606 (coe v4) (coe v0)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.placeLd
d_placeLd_2650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_placeLd_2650 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_placeLd_2650 v10 v11
du_placeLd_2650 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_placeLd_2650 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v3 v4 v5
           -> case coe v1 of
                []
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)
                (:) v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe du_readsN_2626 (coe v3) (coe v6))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v6)
                          (coe du_placeLd_2650 (coe v0) (coe v7)))
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.placeAll
d_placeAll_2676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_placeAll_2676 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
  = du_placeAll_2676 v10 v11
du_placeAll_2676 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_placeAll_2676 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_placeLd_2650 (coe v2) (coe du_placeAll_2676 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.Code
d_Code_2686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  ()
d_Code_2686 = erased
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.fields
d_fields_2688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fields_2688 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v12 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                      (coe du_acc_2582 (coe v5) (coe v7)) (coe du_m_2578 (coe v5)))
                   (coe v12))
                (coe v13))
      (:) v14 v15
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_svCE_5034 (coe v0)
                (coe v1) (coe v2) (coe v3) (coe v14)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envF_5862
                   (coe du_flds_2580 (coe v5)))
                (coe v13))
             (coe
                du_put_2710 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v14)
                (coe v15))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk._.put
d_put_2710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_put_2710 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ~v14 v15
  = du_put_2710 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15
du_put_2710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_put_2710 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = case coe v14 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
        -> case coe v16 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
               -> let v19 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
                  coe
                    (case coe v17 of
                       (:) v20 v21
                         -> case coe v21 of
                              []
                                -> coe
                                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                     (coe
                                        d_fields_2688 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)
                                        (coe
                                           MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_5868
                                              (coe v12) (coe v21)))
                                        (coe addInt (coe (1 :: Integer)) (coe v11)) (coe v13)
                                        (coe v18))
                                     (coe
                                        (\ v22 ->
                                           coe
                                             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                                   (coe
                                                      du_loads_2616 (coe v5) (coe v6) (coe v7)
                                                      (coe v10)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_5868
                                                         (coe v12) (coe v21)))
                                                   (coe
                                                      MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                                      (coe v15)
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                                                            (coe du_m_2578 (coe v5))
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_5824
                                                               (coe du_wA_2594 (coe v8)) (coe v11))
                                                            (coe v20))
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v22)))))
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                   (coe v22)))))
                              _ -> coe v19
                       _ -> coe v19)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.step
d_step_2722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_852 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_2722 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v10 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_word_854 v12
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_svCE_5034 (coe v0)
                (coe v1) (coe v2) (coe v3) (coe v12)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envF_5862
                   (coe du_flds_2580 (coe v5)))
                (coe v11))
             (coe du_take_2732 (coe v5) (coe v6) (coe v7) (coe v12))
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_858 v12
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe
                d_fields_2688 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe (0 :: Integer)) (coe v12) (coe v11))
             (coe
                (\ v13 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64
                              (coe du_m_2578 (coe v5)) (coe du_wA_2594 (coe v8)))
                           (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v13)))
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v13)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk._.take
d_take_2732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_take_2732 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 ~v8 ~v9 v10 ~v11 v12
  = du_take_2732 v5 v6 v7 v10 v12
du_take_2732 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_take_2732 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> let v9 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
                  coe
                    (case coe v7 of
                       (:) v10 v11
                         -> case coe v11 of
                              []
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe
                                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                           (coe
                                              du_placeAll_2676
                                              (coe
                                                 du_loads_2616 (coe v0) (coe v1) (coe v2) (coe v11)
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_5868
                                                    (coe v3) (coe v11)))
                                              (coe v5))
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                                 (coe du_acc_2582 (coe v0) (coe v2)) (coe v10))
                                              (coe v11)))
                                        (coe v8))
                              _ -> coe v9
                       _ -> coe v9)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.stepM
d_stepM_2748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_852 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepM_2748 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v12
        -> coe
             d_step_2722 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v12) (coe v11)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v11))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.freeN
d_freeN_2756 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_freeN_2756 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 v10
  = du_freeN_2756 v4 v5 v6 v10
du_freeN_2756 ::
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_freeN_2756 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v1)
            (coe v2))
         (coe v3))
      (coe v3)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk.fn
d_fn_2760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_fn_2760 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      d_by_2770 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_first_868
         (coe v9))
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk._.by
d_by_2770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_by_2770 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
        -> case coe v13 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe
                       d_stepM_2748 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe v6) (coe v7) (coe v8) (coe v9) (coe v15)
                       (coe
                          addInt (coe (1 :: Integer)) (coe du_acc_2582 (coe v5) (coe v7))))
                    (coe
                       (\ v16 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe
                               d_step_2722 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                               (coe v6) (coe v7) (coe v8) (coe v9)
                               (coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_between_872
                                  (coe v9))
                               (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v16)))
                            (coe
                               (\ v17 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mkFun_4744
                                       (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10))
                                       (coe
                                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v11)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe du_acc_2582 (coe v5) (coe v7))
                                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                                             (coe v5) (coe du_endL_2592)
                                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                             (coe du_startL_2584)
                                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_st_2220
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v17))
                                             (coe
                                                MAlonzo.Code.Data.List.Base.du_map_22
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82
                                                         (coe du_t_2576 (coe v5))
                                                         (coe (0 :: Integer)))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134
                                                            (coe du_t_2576 (coe v5)))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                                                            (coe du_nodeL_2586)
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_seqI_3226
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v16))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134
                                                               (coe v5))
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                                                  (coe v5) (coe v5)
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_5824
                                                                     (coe v6) (coe v14)))
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                                                                  (coe v5) (coe du_popL_2588)
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                                  (coe du_nodeL_2586)
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138
                                                               (coe v5))
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                                                               (coe v5) (coe du_endL_2592)
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                               (coe du_takeL_2590)
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_seqI_3226
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe v17))
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                                                     (coe du_t_2576 (coe v5))
                                                                     (coe v5)
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_5824
                                                                        (coe v6)
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_second_870
                                                                           (coe v9))))
                                                                  (coe
                                                                     du_freeN_2756 (coe v4) (coe v5)
                                                                     (coe v6)
                                                                     (coe
                                                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                                                           (coe v5)
                                                                           (coe du_t_2576 (coe v5)))
                                                                        (coe
                                                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                                                                           (coe v5)
                                                                           (coe du_popL_2588)
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                                           (coe du_nodeL_2586)
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                     (coe
                                                                        du_acc_2582 (coe v5)
                                                                        (coe v7))
                                                                     (coe
                                                                        MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe
                d_step_2722 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_between_872
                   (coe v9))
                (coe
                   addInt (coe (1 :: Integer)) (coe du_acc_2582 (coe v5) (coe v7))))
             (coe
                (\ v13 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v4)
                        (coe
                           du_listOwn_2776 (coe v5) (coe v6) (coe v7) (coe v9) (coe v10)
                           (coe v11) (coe v13))
                        (coe
                           du_listLent_2778 (coe v4) (coe v5) (coe v6) (coe v7) (coe v9)
                           (coe v10) (coe v11) (coe v13)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk._._.listOwn
d_listOwn_2776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listOwn_2776 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 ~v8 v9 v10 v11 v12
  = du_listOwn_2776 v5 v6 v7 v9 v10 v11 v12
du_listOwn_2776 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listOwn_2776 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mkFun_4744
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v4))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v5)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe du_acc_2582 (coe v0) (coe v2))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0)
            (coe (3 :: Integer))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe (0 :: Integer))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_st_2220
            (coe
               addInt (coe (2 :: Integer))
               (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6)))
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6)) (coe v0))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                        (coe (1 :: Integer))
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_seqI_3226
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v6))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                              (coe
                                 addInt (coe (1 :: Integer))
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6)))
                              (coe v0))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_5824
                                    (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_second_870
                                       (coe v3))))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0)
                                 (coe (2 :: Integer))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                 (coe (1 :: Integer))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6))
                              (coe
                                 addInt (coe (1 :: Integer))
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6)))
                              (coe v1))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                              (coe (3 :: Integer))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe du_acc_2582 (coe v0) (coe v2))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))
-- Once.LinCore.VCode.Compile.Accumulate.Entry.AccWalk._._.listLent
d_listLent_2778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listLent_2778 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12
  = du_listLent_2778 v4 v5 v6 v7 v9 v10 v11 v12
du_listLent_2778 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listLent_2778 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mkFun_4744
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v5))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe du_acc_2582 (coe v1) (coe v3))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v1)
            (coe (1 :: Integer))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (coe (0 :: Integer))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_st_2220
            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v7))
            (coe
               MAlonzo.Code.Data.List.Base.du_map_22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_seqI_3226
                     (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v7))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                           (coe du_t_2576 (coe v1)) (coe v1)
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_5824
                              (coe v2)
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_second_870
                                 (coe v4))))
                        (coe
                           du_freeN_2756 (coe v0) (coe v1) (coe v2)
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v1)
                                 (coe du_t_2576 (coe v1)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v1)
                                 (coe (1 :: Integer))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                 (coe (0 :: Integer))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe du_acc_2582 (coe v1) (coe v3))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
-- Once.LinCore.VCode.Compile.Accumulate.Entry.fieldsN
d_fieldsN_2798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
d_fieldsN_2798 v0 ~v1 ~v2 ~v3 v4 = du_fieldsN_2798 v0 v4
du_fieldsN_2798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_fieldsN_2798 v0 v1
  = let v2 = 0 :: Integer in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
                          (coe v0) (coe v4) (coe (0 :: Integer)))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.One′
d_One'8242'_2804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  ()
d_One'8242'_2804 = erased
-- Once.LinCore.VCode.Compile.Accumulate.Entry.accArg
d_accArg_2806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_accArg_2806 ~v0 ~v1 ~v2 ~v3 v4 = du_accArg_2806 v4
du_accArg_2806 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_accArg_2806 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v1 v2 v3 v4
        -> coe v3
      _ -> coe v0
-- Once.LinCore.VCode.Compile.Accumulate.Entry.entryOf
d_entryOf_2822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Bool ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entryOf_2822 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12
  = du_entryOf_2822 v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12
du_entryOf_2822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Bool ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_860 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_entryOf_2822 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_fieldsN_2798 (coe v0) (coe v9))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2458
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2452
                      (coe v9))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v9))))))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe
                         du_twoCalls_2548 (coe v5) (coe v4) (coe v8)
                         (coe
                            addInt
                            (coe
                               addInt (coe (3 :: Integer))
                               (coe du_fieldsN_2798 (coe v0) (coe v9)))
                            (coe v7)))
                      (coe
                         d_fn_2760 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6) (coe v7)
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2458
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2452
                               (coe v9))
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v9)))))
                         (coe du_fieldsN_2798 (coe v0) (coe v9))
                         (coe du_accArg_2806 (coe v10)) (coe v12) (coe v5) (coe v8)))))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry.entryK
d_entryK_2864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entryK_2864 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v9 v10 v11 v15
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v16 v17 v18
                  -> case coe v16 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v19
                         -> case coe v17 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v20
                                -> coe
                                     du_entryOf_2822 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_812 v5)
                                     (coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_812 v6)
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v19))
                                     (coe
                                        MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                        (coe
                                           MAlonzo.Code.Data.List.Base.d_upTo_402
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                              (coe v19)))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                              (coe v19))
                                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                     (coe v20) (coe v18)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_accum'63'_1142
                                        (coe v0) (coe v9) (coe v19)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                           (coe v20) (coe v18))
                                        (coe v18) (coe v11) (coe v20) (coe v15))
                              _ -> coe v8
                       _ -> coe v8
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v9 v10 v11 v16
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v17 v18 v19
                  -> case coe v17 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v20
                         -> case coe v20 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                                -> case coe v21 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v23
                                       -> coe
                                            du_entryOf_2822 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_812 v5)
                                            (coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_812 v6)
                                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                               (coe v22))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                  (coe v22))
                                               (coe
                                                  MAlonzo.Code.Data.List.Base.d_upTo_402
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                     (coe v22))))
                                            (coe v23) (coe v19)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_accum'63'_1142
                                               (coe v0) (coe v9)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                     (coe v23) (coe v21))
                                                  (coe v22))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                     (coe v23))
                                                  (coe v19))
                                               (coe v19) (coe v11) (coe v23) (coe v16))
                                     _ -> coe v8
                              _ -> coe v8
                       _ -> coe v8
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v8)
-- Once.LinCore.VCode.Compile.Accumulate.Entry.entriesOf
d_entriesOf_2902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_entriesOf_2902 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      [] -> coe v4
      (:) v7 v8
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_add_2922 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                    (coe v6)
                    (coe
                       d_entryK_2864 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9) (coe v5)
                       (coe v6) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.Entry._.add
d_add_2922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_add_2922 v0 v1 v2 v3 ~v4 ~v5 v6 v7 v8 v9
  = du_add_2922 v0 v1 v2 v3 v6 v7 v8 v9
du_add_2922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_add_2922 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
             (coe
                d_entriesOf_2902 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5))
                (coe addInt (coe (1 :: Integer)) (coe v6)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             d_entriesOf_2902 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA._.ncty
d_ncty_2940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_2940 v0 v1 v2 v3 v4 v5 ~v6 = du_ncty_2940 v0 v1 v2 v3 v4 v5
du_ncty_2940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ncty_2940 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA._.mainV
d_mainV_2944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_mainV_2944 v0 v1 v2 v3 v4 v5 ~v6
  = du_mainV_2944 v0 v1 v2 v3 v4 v5
du_mainV_2944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_mainV_2944 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_11276
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA._.vloops
d_vloops_2946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]]
d_vloops_2946 v0 v1 v2 v3 v4 v5 ~v6
  = du_vloops_2946 v0 v1 v2 v3 v4 v5
du_vloops_2946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]]
du_vloops_2946 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vloops_11274
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA._.vprog
d_vprog_2948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_vprog_2948 v0 v1 v2 v3 v4 v5 ~v6
  = du_vprog_2948 v0 v1 v2 v3 v4 v5
du_vprog_2948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_vprog_2948 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_11282
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA.entries
d_entries_2950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_entries_2950 v0 v1 v2 v3 v4 v5 ~v6
  = du_entries_2950 v0 v1 v2 v3 v4 v5
du_entries_2950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_entries_2950 v0 v1 v2 v3 v4 v5
  = coe
      d_entriesOf_2902 (coe v0) (coe v1) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432 (coe v5))
      (coe (0 :: Integer))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (coe
               MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432 (coe v5))))
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA.names
d_names_2952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_names_2952 v0 v1 v2 v3 v4 v5 ~v6
  = du_names_2952 v0 v1 v2 v3 v4 v5
du_names_2952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_names_2952 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe (\ v6 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v6)))
      (coe
         du_entries_2950 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5))
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA.mainA
d_mainA_2954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_mainA_2954 v0 v1 v2 v3 v4 v5 ~v6
  = du_mainA_2954 v0 v1 v2 v3 v4 v5
du_mainA_2954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_mainA_2954 v0 v1 v2 v3 v4 v5
  = coe
      du_siteF_2512
      (coe
         du_names_2952 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV_11276
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA.aprog
d_aprog_2956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_aprog_2956 v0 v1 v2 v3 v4 v5 ~v6
  = du_aprog_2956 v0 v1 v2 v3 v4 v5
du_aprog_2956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_aprog_2956 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            du_siteF_2512
            (coe
               du_names_2952 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
               (coe v5)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog_11282
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v6 ->
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6))))
         (coe
            du_entries_2950 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5)))
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA.aloops
d_aloops_2960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]]
d_aloops_2960 v0 v1 v2 v3 v4 v5 ~v6
  = du_aloops_2960 v0 v1 v2 v3 v4 v5
du_aloops_2960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]]
du_aloops_2960 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vloops_11274
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v6 ->
               coe
                 MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                 (\ v7 ->
                    coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6)))))
         (coe
            du_entries_2950 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5)))
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA.aprog-eq
d_aprog'45'eq_2968 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_aprog'45'eq_2968 = erased
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA.aloops-eq
d_aloops'45'eq_2974 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_aloops'45'eq_2974 = erased
-- Once.LinCore.VCode.Compile.Accumulate.ProgramA.mainA-eq
d_mainA'45'eq_2976 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mainA'45'eq_2976 = erased
-- Once.LinCore.VCode.Compile.Accumulate._.St
d_St_4379 a0 a1 = ()
