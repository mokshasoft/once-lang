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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.CoverRev where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Kd
d_Kd_5 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.LTy
d_LTy_7 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Defs
d_Defs_20 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.LF∙
d_LF'8729'_24 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_24 ~v0 ~v1 = du_LF'8729'_24
du_LF'8729'_24 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_24
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Tm
d_Tm_26 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.lentOn
d_lentOn_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool
d_lentOn_28 ~v0 ~v1 = du_lentOn_28
du_lentOn_28 :: Bool
du_lentOn_28
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.shapeF
d_shapeF_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_32 ~v0 ~v1 = du_shapeF_32
du_shapeF_32 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_32
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.LIST
d_LIST_128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_128 ~v0 ~v1 = du_LIST_128
du_LIST_128 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_128
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Accum
d_Accum_132 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.accum?
d_accum'63'_138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
d_accum'63'_138 v0 ~v1 = du_accum'63'_138 v0
du_accum'63'_138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
du_accum'63'_138 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_accum'63'_1194
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.callL
d_callL_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_callL_142 v0 ~v1 = du_callL_142 v0
du_callL_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_callL_142 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.callSV
d_callSV_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_callSV_144 v0 ~v1 = du_callSV_144 v0
du_callSV_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_callSV_144 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Accum.between
d_between_150 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856
d_between_150 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_between_876
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Accum.first
d_first_152 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_first_152 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_first_872
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Accum.second
d_second_154 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_second_154 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_second_874
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.SV
d_SV_162 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.envOf
d_envOf_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_envOf_164 ~v0 ~v1 = du_envOf_164
du_envOf_164 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_envOf_164
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.normal
d_normal_166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
d_normal_166 v0 ~v1 = du_normal_166 v0
du_normal_166 ::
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
du_normal_166 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ
d_Univ_222 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.cty
d_cty_226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_226 ~v0 ~v1 = du_cty_226
du_cty_226 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_226
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.cts
d_cts_230 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_230 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.cts⊆
d_cts'8838'_232 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_232 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.keys
d_keys_234 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_234 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.lct
d_lct_236 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_236 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.nus
d_nus_238 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_238 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.obs
d_obs_240 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_240 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.ops
d_ops_242 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_242 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.tys
d_tys_244 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_244 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Univ.tys-cl
d_tys'45'cl_246 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_246 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.wsz
d_wsz_250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_250 ~v0 ~v1 = du_wsz_250
du_wsz_250 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_250 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun
d_VFun_254 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VIns
d_VIns_258 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.blocks
d_blocks_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.entry
d_entry_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.frame
d_frame_272 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_272 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.name
d_name_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.params
d_params_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.retw
d_retw_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Step
d_Step_299 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.accFn₀
d_accFn'8320'_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_accFn'8320'_368 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_accFn'8320'_4520
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Key
d_Key_459 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.Step′
d_Step'8242'_740 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  ()
d_Step'8242'_740 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.acc
d_acc_742 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_acc_742 ~v0 ~v1 = du_acc_742
du_acc_742 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_acc_742 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_10096 v3 v5
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.endL
d_endL_744 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_endL_744 ~v0 ~v1 = du_endL_744
du_endL_744 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_endL_744 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_10106
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.envW
d_envW_746 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> Maybe Integer
d_envW_746 ~v0 ~v1 = du_envW_746
du_envW_746 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> Maybe Integer
du_envW_746 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envW_10108 v3 v5
      v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.fields
d_fields_748 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fields_748 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fields_10148
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.fieldsR
d_fieldsR_750 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fieldsR_750 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fieldsR_10246
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.flds
d_flds_752 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_flds_752 ~v0 ~v1 = du_flds_752
du_flds_752 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_flds_752 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_10094 v3
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.fn
d_fn_754 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_fn_754 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fn_10306 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.freeN
d_freeN_756 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_freeN_756 ~v0 ~v1 = du_freeN_756
du_freeN_756 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_freeN_756 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeN_10216 v2 v3
      v4 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.has
d_has_758 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] -> Integer -> Bool
d_has_758 ~v0 ~v1 = du_has_758
du_has_758 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] -> Integer -> Bool
du_has_758 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_has_10124 v8 v9
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.ldA
d_ldA_760 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_ldA_760 ~v0 ~v1 = du_ldA_760
du_ldA_760 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_ldA_760 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldA_10134 v3 v4 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.listLent
d_listLent_762 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listLent_762 ~v0 ~v1 = du_listLent_762
du_listLent_762 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listLent_762 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listLent_10222 v2
      v3 v4 v5 v7 v8 v9 v10
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.listOwn
d_listOwn_764 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listOwn_764 ~v0 ~v1 = du_listOwn_764
du_listOwn_764 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listOwn_764 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOwn_10220 v3
      v4 v5 v7 v8 v9 v10
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.listReuse
d_listReuse_766 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listReuse_766 ~v0 ~v1 = du_listReuse_766
du_listReuse_766 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listReuse_766 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listReuse_10298 v3
      v4 v5 v7 v8 v9 v10
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.loads
d_loads_768 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_loads_768 ~v0 ~v1 = du_loads_768
du_loads_768 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_768 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_10138 v3 v4
      v5 v8 v9
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.m
d_m_770 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_m_770 ~v0 ~v1 = du_m_770
du_m_770 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_m_770 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_10092 v3
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.nodeL
d_nodeL_772 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_nodeL_772 ~v0 ~v1 = du_nodeL_772
du_nodeL_772 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_nodeL_772 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_10100
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.popL
d_popL_774 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_popL_774 ~v0 ~v1 = du_popL_774
du_popL_774 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_popL_774 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_10102
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.readsR
d_readsR_776 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer]
d_readsR_776 ~v0 ~v1 = du_readsR_776
du_readsR_776 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer]
du_readsR_776 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsR_10276 v8 v9
      v10
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.reuse?
d_reuse'63'_778 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_reuse'63'_778 ~v0 ~v1 = du_reuse'63'_778
du_reuse'63'_778 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_reuse'63'_778 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_reuse'63'_10240 v2
      v4 v6 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.startL
d_startL_780 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_startL_780 ~v0 ~v1 = du_startL_780
du_startL_780 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_startL_780 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_startL_10098
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.step
d_step_782 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_782 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_step_10182 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.stepM
d_stepM_784 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepM_784 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepM_10208
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.stepR
d_stepR_786 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepR_786 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepR_10290
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.t
d_t_788 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_t_788 ~v0 ~v1 = du_t_788
du_t_788 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_t_788 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_10090 v3
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.takeL
d_takeL_790 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_takeL_790 ~v0 ~v1 = du_takeL_790
du_takeL_790 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_takeL_790 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_10104
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.wA
d_wA_792 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_wA_792 ~v0 ~v1 = du_wA_792
du_wA_792 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_wA_792 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_10112 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.pushF
d_pushF_1680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_pushF_1680 ~v0 ~v1 = du_pushF_1680
du_pushF_1680 ::
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_pushF_1680
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
         (coe (0 :: Integer)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
            (coe (2 :: Integer)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead
d_PushRead_1696 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_PushRead_1696
  = C_constructor_1752 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.fz
d_fz_1732 ::
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fz_1732 v0
  = case coe v0 of
      C_constructor_1752 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.zl
d_zl_1734 ::
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zl_1734 v0
  = case coe v0 of
      C_constructor_1752 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.fc
d_fc_1736 ::
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fc_1736 v0
  = case coe v0 of
      C_constructor_1752 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.cl
d_cl_1738 ::
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cl_1738 v0
  = case coe v0 of
      C_constructor_1752 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.nilA
d_nilA_1740 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilA_1740 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.nilL
d_nilL_1742 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilL_1742 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.nilO
d_nilO_1744 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilO_1744 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.consA
d_consA_1746 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consA_1746 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.consL
d_consL_1748 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consL_1748 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead.consO
d_consO_1750 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consO_1750 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.got
d_got_1760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () -> Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_got_1760 ~v0 ~v1 ~v2 v3 = du_got_1760 v3
du_got_1760 ::
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_got_1760 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.isV2
d_isV2_1766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isV2_1766 ~v0 ~v1 v2 = du_isV2_1766 v2
du_isV2_1766 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isV2_1766 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
                  -> case coe v3 of
                       2 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
                       _ | coe geqInt (coe v3) (coe (2 :: Integer)) -> coe v1
                       1 -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.isPush
d_isPush_1772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isPush_1772 ~v0 ~v1 v2 = du_isPush_1772 v2
du_isPush_1772 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isPush_1772 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'app_830 v3 v4
                  -> case coe v3 of
                       1 -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v5
                                -> case coe v5 of
                                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v6
                                       -> case coe v6 of
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v7 v8
                                              -> case coe v7 of
                                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v9
                                                     -> case coe v9 of
                                                          0 -> case coe v8 of
                                                                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v10
                                                                   -> case coe v10 of
                                                                        2 -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                               erased
                                                                        _ | coe
                                                                              geqInt (coe v10)
                                                                              (coe
                                                                                 (2 :: Integer)) ->
                                                                            coe v1
                                                                        1 -> coe v1
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ | coe geqInt (coe v3) (coe (1 :: Integer)) -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.pushRead?
d_pushRead'63'_1790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_PushRead_1696
d_pushRead'63'_1790 v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_pushRead'63'_1790 v0 v2 v3 v4 v5 v6 v7 v8
du_pushRead'63'_1790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_PushRead_1696
du_pushRead'63'_1790 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_got_1760
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
            (coe v1) (coe v2) (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v4)
               (coe v5) (coe v5))
            (coe v6) (coe v7)
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 du_got_1760
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
                    (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v8))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                       (coe (2 :: Integer)))))
              (coe
                 (\ v9 ->
                    coe
                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                      (coe
                         du_isV2_1766
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
                            (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v8))
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                               (coe (2 :: Integer)))))
                      (coe
                         (\ v10 ->
                            coe
                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                              (coe
                                 du_got_1760
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628
                                    (coe v0) (coe v1) (coe v2) (coe v3)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                       (coe v4) (coe v5) (coe v5))
                                    (coe v6) (coe v7)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                       (coe v2))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                       (coe
                                          MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                             (coe (0 :: Integer)))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                             (coe (1 :: Integer)))))))
                              (coe
                                 (\ v11 ->
                                    coe
                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                      (coe
                                         du_got_1760
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
                                            (coe v0)
                                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v11))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                               (coe (2 :: Integer)))))
                                      (coe
                                         (\ v12 ->
                                            coe
                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                              (coe
                                                 du_isPush_1772
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
                                                    (coe v0)
                                                    (coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                       (coe v11))
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                                       (coe (2 :: Integer)))))
                                              (coe
                                                 (\ v13 ->
                                                    coe
                                                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                      (coe
                                                         C_constructor_1752
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v8))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v9))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v11))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v12)))))))))))))))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.accum-push
d_accum'45'push_1826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_accum'45'push_1826 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.cl
d_cl_1842 ::
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cl_1842 v0 = coe d_cl_1738 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.consA
d_consA_1844 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consA_1844 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.consL
d_consL_1846 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consL_1846 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.consO
d_consO_1848 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consO_1848 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.fc
d_fc_1850 ::
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fc_1850 v0 = coe d_fc_1736 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.fz
d_fz_1852 ::
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fz_1852 v0 = coe d_fz_1732 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.nilA
d_nilA_1854 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilA_1854 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.nilL
d_nilL_1856 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilL_1856 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.nilO
d_nilO_1858 ::
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilO_1858 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.zl
d_zl_1860 ::
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zl_1860 v0 = coe d_zl_1734 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.RN
d_RN_1862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushRead_1696 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
d_RN_1862 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 = du_RN_1862 v6
du_RN_1862 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
du_RN_1862 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.du_readNode_1058
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe (1 :: Integer))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v0)))
      (coe (2 :: Integer))
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.APC
d_APC_1864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushRead_1696 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_APC_1864 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 ~v9
  = du_APC_1864 v0 v2 v3 v4 v5 v6 v7 v8
du_APC_1864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_APC_1864 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v4)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                  (coe v5)))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                  (coe v5))))
         (coe v6) (coe v7)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                  (coe (0 :: Integer)))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                  (coe (1 :: Integer))))))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
                 (coe v0) (coe v8)
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                    (coe (2 :: Integer))))
              (coe
                 (\ v9 ->
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
                      (coe v0) (coe v8)
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                         (coe (2 :: Integer)))))))
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.APn
d_APn_1874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_APn_1874 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.APc
d_APc_1886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushRead_1696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_APc_1886 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.accFn₀
d_accFn'8320'_1920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_accFn'8320'_1920 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_accFn'8320'_4520
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.Step′
d_Step'8242'_1928 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  ()
d_Step'8242'_1928 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.acc
d_acc_1930 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_acc_1930 ~v0 ~v1 ~v2 ~v3 = du_acc_1930
du_acc_1930 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_acc_1930 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_10096 v1 v3
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.endL
d_endL_1932 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_endL_1932 ~v0 ~v1 ~v2 ~v3 = du_endL_1932
du_endL_1932 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_endL_1932 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_10106
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.envW
d_envW_1934 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> Maybe Integer
d_envW_1934 ~v0 ~v1 ~v2 ~v3 = du_envW_1934
du_envW_1934 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> Maybe Integer
du_envW_1934 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envW_10108 v1 v3
      v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.fields
d_fields_1936 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fields_1936 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fields_10148
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.fieldsR
d_fieldsR_1938 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fieldsR_1938 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fieldsR_10246
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.flds
d_flds_1940 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_flds_1940 ~v0 ~v1 ~v2 ~v3 = du_flds_1940
du_flds_1940 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_flds_1940 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_10094 v1
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.fn
d_fn_1942 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_fn_1942 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fn_10306 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.freeN
d_freeN_1944 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_freeN_1944 ~v0 ~v1 ~v2 ~v3 = du_freeN_1944
du_freeN_1944 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_freeN_1944 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeN_10216 v0 v1
      v2 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.has
d_has_1946 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] -> Integer -> Bool
d_has_1946 ~v0 ~v1 ~v2 ~v3 = du_has_1946
du_has_1946 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] -> Integer -> Bool
du_has_1946 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_has_10124 v6 v7
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.ldA
d_ldA_1948 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_ldA_1948 ~v0 ~v1 ~v2 ~v3 = du_ldA_1948
du_ldA_1948 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_ldA_1948 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldA_10134 v1 v2 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.listLent
d_listLent_1950 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listLent_1950 ~v0 ~v1 ~v2 ~v3 = du_listLent_1950
du_listLent_1950 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listLent_1950 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listLent_10222 v0
      v1 v2 v3 v5 v6 v7 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.listOwn
d_listOwn_1952 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listOwn_1952 ~v0 ~v1 ~v2 ~v3 = du_listOwn_1952
du_listOwn_1952 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listOwn_1952 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOwn_10220 v1
      v2 v3 v5 v6 v7 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.listReuse
d_listReuse_1954 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listReuse_1954 ~v0 ~v1 ~v2 ~v3 = du_listReuse_1954
du_listReuse_1954 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listReuse_1954 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listReuse_10298 v1
      v2 v3 v5 v6 v7 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.loads
d_loads_1956 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_loads_1956 ~v0 ~v1 ~v2 ~v3 = du_loads_1956
du_loads_1956 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_1956 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_10138 v1 v2
      v3 v6 v7
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.m
d_m_1958 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_m_1958 ~v0 ~v1 ~v2 ~v3 = du_m_1958
du_m_1958 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_m_1958 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_10092 v1
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.nodeL
d_nodeL_1960 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_nodeL_1960 ~v0 ~v1 ~v2 ~v3 = du_nodeL_1960
du_nodeL_1960 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_nodeL_1960 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_10100
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.popL
d_popL_1962 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_popL_1962 ~v0 ~v1 ~v2 ~v3 = du_popL_1962
du_popL_1962 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_popL_1962 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_10102
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.readsR
d_readsR_1964 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer]
d_readsR_1964 ~v0 ~v1 ~v2 ~v3 = du_readsR_1964
du_readsR_1964 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer]
du_readsR_1964 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsR_10276 v6 v7
      v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.reuse?
d_reuse'63'_1966 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_reuse'63'_1966 ~v0 ~v1 ~v2 ~v3 = du_reuse'63'_1966
du_reuse'63'_1966 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_reuse'63'_1966 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_reuse'63'_10240 v0
      v2 v4 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.startL
d_startL_1968 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_startL_1968 ~v0 ~v1 ~v2 ~v3 = du_startL_1968
du_startL_1968 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_startL_1968 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_startL_10098
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.step
d_step_1970 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_1970 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_step_10182 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.stepM
d_stepM_1972 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepM_1972 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepM_10208
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.stepR
d_stepR_1974 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepR_1974 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepR_10290
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.t
d_t_1976 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_t_1976 ~v0 ~v1 ~v2 ~v3 = du_t_1976
du_t_1976 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_t_1976 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_10090 v1
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.takeL
d_takeL_1978 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_takeL_1978 ~v0 ~v1 ~v2 ~v3 = du_takeL_1978
du_takeL_1978 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_takeL_1978 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_10104
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.wA
d_wA_1980 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_wA_1980 ~v0 ~v1 ~v2 ~v3 = du_wA_1980
du_wA_1980 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_wA_1980 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_10112 v4
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.wCL
d_wCL_1982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer
d_wCL_1982 ~v0 ~v1 ~v2 ~v3 v4 = du_wCL_1982 v4
du_wCL_1982 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer
du_wCL_1982 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2498
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v0)))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
               (coe v0))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                  (coe v0)))))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.Step′
d_Step'8242'_1996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> ()
d_Step'8242'_1996 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.acc
d_acc_1998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_acc_1998 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_acc_1998 v6
du_acc_1998 :: Integer -> Integer
du_acc_1998 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_10096 (coe v0)
      (coe (2 :: Integer))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.endL
d_endL_2000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_endL_2000 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_endL_2000
du_endL_2000 :: Integer
du_endL_2000
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_10106
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.envW
d_envW_2002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer -> Maybe Integer
d_envW_2002 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_envW_2002 v6
du_envW_2002 :: Integer -> Integer -> Maybe Integer
du_envW_2002 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envW_10108
      (coe v0) (coe (2 :: Integer))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.fields
d_fields_2004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fields_2004 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fields_10148
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_1982 (coe v4)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.fieldsR
d_fieldsR_2006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fieldsR_2006 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fieldsR_10246
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_1982 (coe v4)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.flds
d_flds_2008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_flds_2008 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_flds_2008 v6
du_flds_2008 :: Integer -> Integer
du_flds_2008 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_10094
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.fn
d_fn_2010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_fn_2010 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fn_10306 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_1982 (coe v4)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.freeN
d_freeN_2012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_freeN_2012 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_freeN_2012 v4 v5 v6
du_freeN_2012 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_freeN_2012 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeN_10216
      (coe v1) (coe v2) (coe du_wCL_1982 (coe v0))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.has
d_has_2014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> [Integer] -> Integer -> Bool
d_has_2014 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_has_2014
du_has_2014 :: [Integer] -> Integer -> Bool
du_has_2014
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_has_10124
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.ldA
d_ldA_2016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_ldA_2016 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_ldA_2016 v4 v6
du_ldA_2016 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_ldA_2016 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldA_10134 (coe v1)
      (coe du_wCL_1982 (coe v0))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.listLent
d_listLent_2018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listLent_2018 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_listLent_2018 v4 v5 v6
du_listLent_2018 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listLent_2018 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listLent_10222
      (coe v1) (coe v2) (coe du_wCL_1982 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.listOwn
d_listOwn_2020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listOwn_2020 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_listOwn_2020 v4 v6
du_listOwn_2020 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listOwn_2020 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOwn_10220
      (coe v1) (coe du_wCL_1982 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.listReuse
d_listReuse_2022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listReuse_2022 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_listReuse_2022 v4 v6
du_listReuse_2022 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listReuse_2022 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listReuse_10298
      (coe v1) (coe du_wCL_1982 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.loads
d_loads_2024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_loads_2024 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_loads_2024 v4 v6
du_loads_2024 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_2024 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_10138
      (coe v1) (coe du_wCL_1982 (coe v0)) (coe (2 :: Integer))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.m
d_m_2026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_m_2026 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_m_2026 v6
du_m_2026 :: Integer -> Integer
du_m_2026 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_10092 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.nodeL
d_nodeL_2028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_nodeL_2028 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_nodeL_2028
du_nodeL_2028 :: Integer
du_nodeL_2028
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_10100
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.popL
d_popL_2030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_popL_2030 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_popL_2030
du_popL_2030 :: Integer
du_popL_2030
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_10102
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.readsR
d_readsR_2032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer]
d_readsR_2032 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_readsR_2032
du_readsR_2032 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer]
du_readsR_2032
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsR_10276
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.reuse?
d_reuse'63'_2034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_reuse'63'_2034 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6
  = du_reuse'63'_2034 v4 v5
du_reuse'63'_2034 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_reuse'63'_2034 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_reuse'63'_10240
      (coe v1) (coe du_wCL_1982 (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v0)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.startL
d_startL_2036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_startL_2036 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_startL_2036
du_startL_2036 :: Integer
du_startL_2036
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_startL_10098
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.step
d_step_2038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step_2038 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_step_10182 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_1982 (coe v4)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.stepM
d_stepM_2040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepM_2040 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepM_10208
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_1982 (coe v4)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.stepR
d_stepR_2042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepR_2042 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepR_10290
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_1982 (coe v4)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.t
d_t_2044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_t_2044 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_t_2044 v6
du_t_2044 :: Integer -> Integer
du_t_2044 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_10090 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.takeL
d_takeL_2046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_takeL_2046 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_takeL_2046
du_takeL_2046 :: Integer
du_takeL_2046
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_10104
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.wA
d_wA_2048 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_wA_2048 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 = du_wA_2048 v4
du_wA_2048 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer
du_wA_2048 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_10112
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v0)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.c
d_c_2050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_c_2050 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_c_2050 v6
du_c_2050 :: Integer -> Integer
du_c_2050 v0
  = coe
      addInt (coe (3 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_10096 (coe v0)
         (coe (2 :: Integer)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.psA
d_psA_2052 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> [Integer]
d_psA_2052 ~v0 ~v1 ~v2 ~v3 v4 = du_psA_2052 v4
du_psA_2052 :: Integer -> [Integer]
du_psA_2052 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v0)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.stepR
d_stepR_2054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_stepR_2054 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_stepR_2054 v4 v6
du_stepR_2054 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_stepR_2054 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_6704
            (coe du_wCL_1982 (coe v0)) (coe (1 :: Integer)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_10096 (coe v1)
            (coe (2 :: Integer))))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.walkR
d_walkR_2056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_walkR_2056 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_walkR_2056 v4 v6
du_walkR_2056 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_walkR_2056 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listReuse_10298
      (coe v1) (coe du_wCL_1982 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
      (coe MAlonzo.Code.Once.LinCore.Lower.du_nameA_818 (0 :: Integer))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v1)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe du_stepR_2054 (coe v0) (coe v1)) (coe du_c_2050 (coe v1)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.stepL
d_stepL_2058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_stepL_2058 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_stepL_2058 v4 v6
du_stepL_2058 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_stepL_2058 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_10092 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_10112
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                  (coe v0)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldA_10134 (coe v1)
            (coe du_wCL_1982 (coe v0)) (coe (0 :: Integer)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_10092 (coe v1))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_6704
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_10112
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                           (coe v0))))
                  (coe (0 :: Integer)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_10094
                  (coe v1)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_10092 (coe v1))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_6704
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_10112
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                              (coe v0))))
                     (coe (1 :: Integer)))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_10096 (coe v1)
                     (coe (2 :: Integer))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_10096 (coe v1)
                        (coe (2 :: Integer)))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_10092 (coe v1)))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.walkRB
d_walkRB_2060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_walkRB_2060 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_walkRB_2060 v4 v5 v6
du_walkRB_2060 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_walkRB_2060 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listLent_10222
      (coe v1) (coe v2) (coe du_wCL_1982 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_1680)))
      (coe MAlonzo.Code.Once.LinCore.Lower.du_nameA_818 (0 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
         (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v2))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe du_stepL_2058 (coe v0) (coe v2)) (coe du_c_2050 (coe v2)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CovR
d_CovR_2076 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
newtype T_CovR_2076 = C_constructor_2096 T_PushRead_1696
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CovR.R
d_R_2094 :: T_CovR_2076 -> T_PushRead_1696
d_R_2094 v0
  = case coe v0 of
      C_constructor_2096 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.accR
d_accR_2114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CovR_2076 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_accR_2114 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.accRB
d_accRB_2142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CovR_2076 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_accRB_2142 = erased
