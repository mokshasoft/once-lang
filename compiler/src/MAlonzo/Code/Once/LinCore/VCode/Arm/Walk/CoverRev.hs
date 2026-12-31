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
import qualified MAlonzo.Code.Data.Nat.Properties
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
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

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
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.arms
d_arms_268 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_268 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.blocks
d_blocks_270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_270 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.entry
d_entry_272 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_272 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.frame
d_frame_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.name
d_name_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.params
d_params_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.VFun.retw
d_retw_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Step
d_Step_299 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.accFn₀
d_accFn'8320'_376 ::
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
d_accFn'8320'_376 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_accFn'8320'_5024
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Key
d_Key_459 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.Step′
d_Step'8242'_810 ::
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
d_Step'8242'_810 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.acc
d_acc_812 ::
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
d_acc_812 ~v0 ~v1 = du_acc_812
du_acc_812 ::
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
du_acc_812 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_11582 v3 v5
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.allocA
d_allocA_814 ::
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
  Bool -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_allocA_814 ~v0 ~v1 = du_allocA_814
du_allocA_814 ::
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
  Bool -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_allocA_814 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_allocA_11668 v3 v6
      v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.builds
d_builds_816 ::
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
  Bool
d_builds_816 ~v0 ~v1 = du_builds_816
du_builds_816 ::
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
  Bool
du_builds_816 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_builds_11704 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.endL
d_endL_818 ::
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
d_endL_818 ~v0 ~v1 = du_endL_818
du_endL_818 ::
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
du_endL_818 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_11592
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.envW
d_envW_820 ::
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
d_envW_820 ~v0 ~v1 = du_envW_820
du_envW_820 ::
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
du_envW_820 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envW_11594 v3 v5
      v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.fields
d_fields_822 ::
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
d_fields_822 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fields_11634
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.fieldsR
d_fieldsR_824 ::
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
d_fieldsR_824 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fieldsR_11748
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.flds
d_flds_826 ::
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
d_flds_826 ~v0 ~v1 = du_flds_826
du_flds_826 ::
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
du_flds_826 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_11580 v3
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.fn
d_fn_828 ::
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
d_fn_828 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fn_11808 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.freeN
d_freeN_830 ::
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
d_freeN_830 ~v0 ~v1 = du_freeN_830
du_freeN_830 ::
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
du_freeN_830 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeN_11718 v2 v3
      v4 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.has
d_has_832 ::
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
d_has_832 ~v0 ~v1 = du_has_832
du_has_832 ::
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
du_has_832 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_has_11610 v8 v9
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.ldA
d_ldA_834 ::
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
d_ldA_834 ~v0 ~v1 = du_ldA_834
du_ldA_834 ::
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
du_ldA_834 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldA_11620 v3 v4 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.listLent
d_listLent_836 ::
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
d_listLent_836 ~v0 ~v1 = du_listLent_836
du_listLent_836 ::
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
du_listLent_836 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listLent_11724 v2
      v3 v4 v5 v7 v8 v9 v10
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.listOwn
d_listOwn_838 ::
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
d_listOwn_838 ~v0 ~v1 = du_listOwn_838
du_listOwn_838 ::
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
du_listOwn_838 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOwn_11722 v3
      v4 v5 v7 v8 v9 v10
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.listReuse
d_listReuse_840 ::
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
d_listReuse_840 ~v0 ~v1 = du_listReuse_840
du_listReuse_840 ::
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
du_listReuse_840 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listReuse_11800 v3
      v4 v5 v7 v8 v9 v10
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.loads
d_loads_842 ::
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
d_loads_842 ~v0 ~v1 = du_loads_842
du_loads_842 ::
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
du_loads_842 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_11624 v3 v4
      v5 v8 v9
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.m
d_m_844 ::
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
d_m_844 ~v0 ~v1 = du_m_844
du_m_844 ::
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
du_m_844 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_11578 v3
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.nodeL
d_nodeL_846 ::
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
d_nodeL_846 ~v0 ~v1 = du_nodeL_846
du_nodeL_846 ::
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
du_nodeL_846 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_11586
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.popL
d_popL_848 ::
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
d_popL_848 ~v0 ~v1 = du_popL_848
du_popL_848 ::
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
du_popL_848 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_11588
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.readsR
d_readsR_850 ::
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
d_readsR_850 ~v0 ~v1 = du_readsR_850
du_readsR_850 ::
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
du_readsR_850 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsR_11778 v8 v9
      v10
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.reuse?
d_reuse'63'_852 ::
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
d_reuse'63'_852 ~v0 ~v1 = du_reuse'63'_852
du_reuse'63'_852 ::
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
du_reuse'63'_852 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_reuse'63'_11742 v2
      v4 v6 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.startL
d_startL_854 ::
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
d_startL_854 ~v0 ~v1 = du_startL_854
du_startL_854 ::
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
du_startL_854 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_startL_11584
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.step
d_step_856 ::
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
d_step_856 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_step_11702 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.stepB
d_stepB_858 ::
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
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepB_858 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepB_11672
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.stepM
d_stepM_860 ::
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
d_stepM_860 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepM_11710
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.stepR
d_stepR_862 ::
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
d_stepR_862 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepR_11792
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.t
d_t_864 ::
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
d_t_864 ~v0 ~v1 = du_t_864
du_t_864 ::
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
du_t_864 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_11576 v3
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.takeL
d_takeL_866 ::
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
d_takeL_866 ~v0 ~v1 = du_takeL_866
du_takeL_866 ::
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
du_takeL_866 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_11590
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.Lowering.AccWalkCode.wA
d_wA_868 ::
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
d_wA_868 ~v0 ~v1 = du_wA_868
du_wA_868 ::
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
du_wA_868 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_11598 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.pushF
d_pushF_2030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_pushF_2030 ~v0 ~v1 = du_pushF_2030
du_pushF_2030 ::
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_pushF_2030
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
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt
d_PushReadAt_2052 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
data T_PushReadAt_2052
  = C_constructor_2114 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.fz
d_fz_2094 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fz_2094 v0
  = case coe v0 of
      C_constructor_2114 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.zl
d_zl_2096 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zl_2096 v0
  = case coe v0 of
      C_constructor_2114 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.fc
d_fc_2098 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fc_2098 v0
  = case coe v0 of
      C_constructor_2114 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.cl
d_cl_2100 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cl_2100 v0
  = case coe v0 of
      C_constructor_2114 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.nilA
d_nilA_2102 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilA_2102 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.nilL
d_nilL_2104 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilL_2104 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.nilO
d_nilO_2106 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilO_2106 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.consA
d_consA_2108 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consA_2108 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.consL
d_consL_2110 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consL_2110 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushReadAt.consO
d_consO_2112 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consO_2112 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.isVarM
d_isVarM_2120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isVarM_2120 ~v0 ~v1 v2 v3 = du_isVarM_2120 v2 v3
du_isVarM_2120 ::
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isVarM_2120 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v4
                  -> coe
                       du_by_2130
                       (coe
                          MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v4) (coe v0))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.by
d_by_2130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_by_2130 ~v0 ~v1 ~v2 ~v3 v4 = du_by_2130 v4
du_by_2130 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_by_2130 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe
                    seq (coe v2) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased)
             else coe
                    seq (coe v2) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.got
d_got_2146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () -> Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_got_2146 ~v0 ~v1 ~v2 v3 = du_got_2146 v3
du_got_2146 ::
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_got_2146 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.pushReadAt?
d_pushReadAt'63'_2172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  (Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe T_PushReadAt_2052
d_pushReadAt'63'_2172 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12
  = du_pushReadAt'63'_2172 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12
du_pushReadAt'63'_2172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  (Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe T_PushReadAt_2052
du_pushReadAt'63'_2172 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_got_2146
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
         (\ v11 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 du_got_2146
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
                    (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v11))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                       (coe v9))))
              (coe
                 (\ v12 ->
                    coe
                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                      (coe
                         du_isVarM_2120 (coe v9)
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
                            (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v11))
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                               (coe v9))))
                      (coe
                         (\ v13 ->
                            coe
                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                              (coe
                                 du_got_2146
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
                                       (coe v8))))
                              (coe
                                 (\ v14 ->
                                    coe
                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                      (coe
                                         du_got_2146
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
                                            (coe v0)
                                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v14))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                               (coe v9))))
                                      (coe
                                         (\ v15 ->
                                            coe
                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                              (coe
                                                 v10
                                                 (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
                                                    (coe v0)
                                                    (coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                       (coe v14))
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                                       (coe v9))))
                                              (coe
                                                 (\ v16 ->
                                                    coe
                                                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                      (coe
                                                         C_constructor_2114
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v11))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v12))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v14))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v15)))))))))))))))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.PushRead
d_PushRead_2212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_PushRead_2212 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.isPush
d_isPush_2220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isPush_2220 ~v0 ~v1 v2 = du_isPush_2220 v2
du_isPush_2220 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isPush_2220 v0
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
d_pushRead'63'_2238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_PushReadAt_2052
d_pushRead'63'_2238 v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_pushRead'63'_2238 v0 v2 v3 v4 v5 v6 v7 v8
du_pushRead'63'_2238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_PushReadAt_2052
du_pushRead'63'_2238 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_pushReadAt'63'_2172 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
            (coe (0 :: Integer)))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
            (coe (1 :: Integer))))
      (coe (2 :: Integer)) (coe du_isPush_2220)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.accum-push
d_accum'45'push_2260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_accum'45'push_2260 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.cl
d_cl_2276 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cl_2276 v0 = coe d_cl_2100 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.consA
d_consA_2278 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consA_2278 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.consL
d_consL_2280 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consL_2280 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.consO
d_consO_2282 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consO_2282 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.fc
d_fc_2284 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fc_2284 v0 = coe d_fc_2098 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.fz
d_fz_2286 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fz_2286 v0 = coe d_fz_2094 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.nilA
d_nilA_2288 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilA_2288 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.nilL
d_nilL_2290 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilL_2290 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.nilO
d_nilO_2292 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilO_2292 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._._.zl
d_zl_2294 ::
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zl_2294 v0 = coe d_zl_2096 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.RN
d_RN_2296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushReadAt_2052 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
d_RN_2296 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 = du_RN_2296 v6
du_RN_2296 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
du_RN_2296 v0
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
d_APC_2298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushReadAt_2052 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_APC_2298 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 ~v9
  = du_APC_2298 v0 v2 v3 v4 v5 v6 v7 v8
du_APC_2298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_APC_2298 v0 v1 v2 v3 v4 v5 v6 v7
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
d_APn_2308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_APn_2308 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev._.APc
d_APc_2320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_PushReadAt_2052 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_APc_2320 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.accFn₀
d_accFn'8320'_2354 ::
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
d_accFn'8320'_2354 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_accFn'8320'_5024
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.Step′
d_Step'8242'_2362 ::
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
d_Step'8242'_2362 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.acc
d_acc_2364 ::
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
d_acc_2364 ~v0 ~v1 ~v2 ~v3 = du_acc_2364
du_acc_2364 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_acc_2364 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_11582 v1 v3
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.allocA
d_allocA_2366 ::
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
  Bool -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_allocA_2366 ~v0 ~v1 ~v2 ~v3 = du_allocA_2366
du_allocA_2366 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Bool -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_allocA_2366 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_allocA_11668 v1 v4
      v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.builds
d_builds_2368 ::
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
  Bool
d_builds_2368 ~v0 ~v1 ~v2 ~v3 = du_builds_2368
du_builds_2368 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Bool
du_builds_2368 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_builds_11704 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.endL
d_endL_2370 ::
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
d_endL_2370 ~v0 ~v1 ~v2 ~v3 = du_endL_2370
du_endL_2370 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_endL_2370 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_11592
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.envW
d_envW_2372 ::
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
d_envW_2372 ~v0 ~v1 ~v2 ~v3 = du_envW_2372
du_envW_2372 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> Maybe Integer
du_envW_2372 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envW_11594 v1 v3
      v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.fields
d_fields_2374 ::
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
d_fields_2374 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fields_11634
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.fieldsR
d_fieldsR_2376 ::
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
d_fieldsR_2376 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fieldsR_11748
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.flds
d_flds_2378 ::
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
d_flds_2378 ~v0 ~v1 ~v2 ~v3 = du_flds_2378
du_flds_2378 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_flds_2378 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_11580 v1
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.fn
d_fn_2380 ::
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
d_fn_2380 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fn_11808 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.freeN
d_freeN_2382 ::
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
d_freeN_2382 ~v0 ~v1 ~v2 ~v3 = du_freeN_2382
du_freeN_2382 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_freeN_2382 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeN_11718 v0 v1
      v2 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.has
d_has_2384 ::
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
d_has_2384 ~v0 ~v1 ~v2 ~v3 = du_has_2384
du_has_2384 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] -> Integer -> Bool
du_has_2384 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_has_11610 v6 v7
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.ldA
d_ldA_2386 ::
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
d_ldA_2386 ~v0 ~v1 ~v2 ~v3 = du_ldA_2386
du_ldA_2386 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_ldA_2386 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldA_11620 v1 v2 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.listLent
d_listLent_2388 ::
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
d_listLent_2388 ~v0 ~v1 ~v2 ~v3 = du_listLent_2388
du_listLent_2388 ::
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
du_listLent_2388 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listLent_11724 v0
      v1 v2 v3 v5 v6 v7 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.listOwn
d_listOwn_2390 ::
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
d_listOwn_2390 ~v0 ~v1 ~v2 ~v3 = du_listOwn_2390
du_listOwn_2390 ::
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
du_listOwn_2390 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOwn_11722 v1
      v2 v3 v5 v6 v7 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.listReuse
d_listReuse_2392 ::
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
d_listReuse_2392 ~v0 ~v1 ~v2 ~v3 = du_listReuse_2392
du_listReuse_2392 ::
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
du_listReuse_2392 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listReuse_11800 v1
      v2 v3 v5 v6 v7 v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.loads
d_loads_2394 ::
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
d_loads_2394 ~v0 ~v1 ~v2 ~v3 = du_loads_2394
du_loads_2394 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_2394 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_11624 v1 v2
      v3 v6 v7
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.m
d_m_2396 ::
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
d_m_2396 ~v0 ~v1 ~v2 ~v3 = du_m_2396
du_m_2396 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_m_2396 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_11578 v1
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.nodeL
d_nodeL_2398 ::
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
d_nodeL_2398 ~v0 ~v1 ~v2 ~v3 = du_nodeL_2398
du_nodeL_2398 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_nodeL_2398 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_11586
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.popL
d_popL_2400 ::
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
d_popL_2400 ~v0 ~v1 ~v2 ~v3 = du_popL_2400
du_popL_2400 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_popL_2400 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_11588
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.readsR
d_readsR_2402 ::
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
d_readsR_2402 ~v0 ~v1 ~v2 ~v3 = du_readsR_2402
du_readsR_2402 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer]
du_readsR_2402 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsR_11778 v6 v7
      v8
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.reuse?
d_reuse'63'_2404 ::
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
d_reuse'63'_2404 ~v0 ~v1 ~v2 ~v3 = du_reuse'63'_2404
du_reuse'63'_2404 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_reuse'63'_2404 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_reuse'63'_11742 v0
      v2 v4 v6
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.startL
d_startL_2406 ::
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
d_startL_2406 ~v0 ~v1 ~v2 ~v3 = du_startL_2406
du_startL_2406 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_startL_2406 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_startL_11584
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.step
d_step_2408 ::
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
d_step_2408 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_step_11702 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.stepB
d_stepB_2410 ::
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
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepB_2410 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepB_11672
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.stepM
d_stepM_2412 ::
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
d_stepM_2412 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepM_11710
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.stepR
d_stepR_2414 ::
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
d_stepR_2414 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepR_11792
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.t
d_t_2416 ::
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
d_t_2416 ~v0 ~v1 ~v2 ~v3 = du_t_2416
du_t_2416 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_t_2416 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_11576 v1
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.takeL
d_takeL_2418 ::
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
d_takeL_2418 ~v0 ~v1 ~v2 ~v3 = du_takeL_2418
du_takeL_2418 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_takeL_2418 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_11590
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR._.AccWalkCode.wA
d_wA_2420 ::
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
d_wA_2420 ~v0 ~v1 ~v2 ~v3 = du_wA_2420
du_wA_2420 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
du_wA_2420 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_11598 v4
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.wCL
d_wCL_2422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer
d_wCL_2422 ~v0 ~v1 ~v2 ~v3 v4 = du_wCL_2422 v4
du_wCL_2422 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer
du_wCL_2422 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2572
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2566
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
d_Step'8242'_2436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> ()
d_Step'8242'_2436 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.acc
d_acc_2438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_acc_2438 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_acc_2438 v6
du_acc_2438 :: Integer -> Integer
du_acc_2438 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_11582 (coe v0)
      (coe (2 :: Integer))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.allocA
d_allocA_2440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer -> Bool -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_allocA_2440 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_allocA_2440 v4 v6
du_allocA_2440 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer -> Bool -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_allocA_2440 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_allocA_11668
      (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v0)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.builds
d_builds_2442 ::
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
  Bool
d_builds_2442 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_builds_2442
du_builds_2442 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Bool
du_builds_2442
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_builds_11704
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.endL
d_endL_2444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_endL_2444 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_endL_2444
du_endL_2444 :: Integer
du_endL_2444
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_11592
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.envW
d_envW_2446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer -> Maybe Integer
d_envW_2446 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_envW_2446 v6
du_envW_2446 :: Integer -> Integer -> Maybe Integer
du_envW_2446 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envW_11594
      (coe v0) (coe (2 :: Integer))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.fields
d_fields_2448 ::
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
d_fields_2448 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fields_11634
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_2422 (coe v4)) (coe (2 :: Integer))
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
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.fieldsR
d_fieldsR_2450 ::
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
d_fieldsR_2450 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fieldsR_11748
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_2422 (coe v4)) (coe (2 :: Integer))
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
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.flds
d_flds_2452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_flds_2452 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_flds_2452 v6
du_flds_2452 :: Integer -> Integer
du_flds_2452 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_11580
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.fn
d_fn_2454 ::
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
d_fn_2454 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_fn_11808 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_2422 (coe v4)) (coe (2 :: Integer))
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
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.freeN
d_freeN_2456 ::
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
d_freeN_2456 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_freeN_2456 v4 v5 v6
du_freeN_2456 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_freeN_2456 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freeN_11718
      (coe v1) (coe v2) (coe du_wCL_2422 (coe v0))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.has
d_has_2458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> [Integer] -> Integer -> Bool
d_has_2458 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_has_2458
du_has_2458 :: [Integer] -> Integer -> Bool
du_has_2458
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_has_11610
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.ldA
d_ldA_2460 ::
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
d_ldA_2460 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_ldA_2460 v4 v6
du_ldA_2460 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_ldA_2460 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldA_11620 (coe v1)
      (coe du_wCL_2422 (coe v0))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.listLent
d_listLent_2462 ::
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
d_listLent_2462 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_listLent_2462 v4 v5 v6
du_listLent_2462 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listLent_2462 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listLent_11724
      (coe v1) (coe v2) (coe du_wCL_2422 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.listOwn
d_listOwn_2464 ::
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
d_listOwn_2464 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_listOwn_2464 v4 v6
du_listOwn_2464 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listOwn_2464 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOwn_11722
      (coe v1) (coe du_wCL_2422 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.listReuse
d_listReuse_2466 ::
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
d_listReuse_2466 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_listReuse_2466 v4 v6
du_listReuse_2466 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listReuse_2466 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listReuse_11800
      (coe v1) (coe du_wCL_2422 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.loads
d_loads_2468 ::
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
d_loads_2468 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_loads_2468 v4 v6
du_loads_2468 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_2468 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_11624
      (coe v1) (coe du_wCL_2422 (coe v0)) (coe (2 :: Integer))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.m
d_m_2470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_m_2470 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_m_2470 v6
du_m_2470 :: Integer -> Integer
du_m_2470 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_11578 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.nodeL
d_nodeL_2472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_nodeL_2472 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_nodeL_2472
du_nodeL_2472 :: Integer
du_nodeL_2472
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_11586
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.popL
d_popL_2474 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_popL_2474 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_popL_2474
du_popL_2474 :: Integer
du_popL_2474
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_11588
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.readsR
d_readsR_2476 ::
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
d_readsR_2476 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_readsR_2476
du_readsR_2476 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer]
du_readsR_2476
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsR_11778
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.reuse?
d_reuse'63'_2478 ::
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
d_reuse'63'_2478 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6
  = du_reuse'63'_2478 v4 v5
du_reuse'63'_2478 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_reuse'63'_2478 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_reuse'63'_11742
      (coe v1) (coe du_wCL_2422 (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v0)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.startL
d_startL_2480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_startL_2480 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_startL_2480
du_startL_2480 :: Integer
du_startL_2480
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_startL_11584
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.step
d_step_2482 ::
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
d_step_2482 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_step_11702 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_2422 (coe v4)) (coe (2 :: Integer))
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
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.stepB
d_stepB_2484 ::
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
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepB_2484 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepB_11672
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_2422 (coe v4)) (coe (2 :: Integer))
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
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.stepM
d_stepM_2486 ::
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
d_stepM_2486 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepM_11710
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_2422 (coe v4)) (coe (2 :: Integer))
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
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.stepR
d_stepR_2488 ::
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
d_stepR_2488 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_stepR_11792
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
      (coe du_wCL_2422 (coe v4)) (coe (2 :: Integer))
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
            (coe du_pushF_2030)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.t
d_t_2490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_t_2490 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_t_2490 v6
du_t_2490 :: Integer -> Integer
du_t_2490 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_11576 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.takeL
d_takeL_2492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_takeL_2492 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_takeL_2492
du_takeL_2492 :: Integer
du_takeL_2492
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_11590
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.AW.wA
d_wA_2494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_wA_2494 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 = du_wA_2494 v4
du_wA_2494 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer
du_wA_2494 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_11598
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
            (coe v0)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.c
d_c_2496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> Integer
d_c_2496 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_c_2496 v6
du_c_2496 :: Integer -> Integer
du_c_2496 v0
  = coe
      addInt (coe (3 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_11582 (coe v0)
         (coe (2 :: Integer)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.psA
d_psA_2498 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool -> Integer -> [Integer]
d_psA_2498 ~v0 ~v1 ~v2 ~v3 v4 = du_psA_2498 v4
du_psA_2498 :: Integer -> [Integer]
du_psA_2498 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v0)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.stepR
d_stepR_2500 ::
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
d_stepR_2500 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_stepR_2500 v4 v6
du_stepR_2500 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_stepR_2500 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_7882
            (coe du_wCL_2422 (coe v0)) (coe (1 :: Integer)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_11582 (coe v1)
            (coe (2 :: Integer))))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.walkR
d_walkR_2502 ::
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
d_walkR_2502 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_walkR_2502 v4 v6
du_walkR_2502 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_walkR_2502 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listReuse_11800
      (coe v1) (coe du_wCL_2422 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_2030)))
      (coe MAlonzo.Code.Once.LinCore.Lower.du_nameA_818 (0 :: Integer))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v1)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe du_stepR_2500 (coe v0) (coe v1)) (coe du_c_2496 (coe v1)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.stepL
d_stepL_2504 ::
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
d_stepL_2504 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_stepL_2504 v4 v6
du_stepL_2504 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_stepL_2504 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_11578 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_11598
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                  (coe v0)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldA_11620 (coe v1)
            (coe du_wCL_2422 (coe v0)) (coe (0 :: Integer)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_11578 (coe v1))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_7882
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_11598
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                           (coe v0))))
                  (coe (0 :: Integer)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_11580
                  (coe v1)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_11578 (coe v1))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_7882
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wA_11598
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                              (coe v0))))
                     (coe (1 :: Integer)))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_11582 (coe v1)
                     (coe (2 :: Integer))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_11582 (coe v1)
                        (coe (2 :: Integer)))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_11578 (coe v1)))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CodeR.walkRB
d_walkRB_2506 ::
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
d_walkRB_2506 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_walkRB_2506 v4 v5 v6
du_walkRB_2506 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_walkRB_2506 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listLent_11724
      (coe v1) (coe v2) (coe du_wCL_2422 (coe v0)) (coe (2 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_accum_878
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.C_build_862
            (coe du_pushF_2030)))
      (coe MAlonzo.Code.Once.LinCore.Lower.du_nameA_818 (0 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
         (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v2))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe du_stepL_2504 (coe v0) (coe v2)) (coe du_c_2496 (coe v2)))
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CovR
d_CovR_2522 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
newtype T_CovR_2522 = C_constructor_2542 T_PushReadAt_2052
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.CovR.R
d_R_2540 :: T_CovR_2522 -> T_PushReadAt_2052
d_R_2540 v0
  = case coe v0 of
      C_constructor_2542 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.accR
d_accR_2560 ::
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
  T_CovR_2522 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_accR_2560 = erased
-- Once.LinCore.VCode.Arm.Walk.CoverRev.CR.accRB
d_accRB_2588 ::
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
  T_CovR_2522 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_accRB_2588 = erased
