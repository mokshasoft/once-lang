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

module MAlonzo.Code.Once.LinCore.VCode.Lowering.ArmCases where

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
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.ListWrite
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Lowering.ArmCases._.LTy
d_LTy_5 a0 a1 = ()
-- Once.LinCore.VCode.Lowering.ArmCases._.Defs
d_Defs_24 a0 a1 a2 = ()
-- Once.LinCore.VCode.Lowering.ArmCases._.LF∙
d_LF'8729'_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_28 ~v0 ~v1 = du_LF'8729'_28
du_LF'8729'_28 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_28
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Lowering.ArmCases._.Tm
d_Tm_34 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Lowering.ArmCases._.shapeF
d_shapeF_38 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_38 ~v0 ~v1 = du_shapeF_38
du_shapeF_38 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_38
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Lowering.ArmCases._.Key
d_Key_138 a0 a1 a2 = ()
-- Once.LinCore.VCode.Lowering.ArmCases._.blockᴵ
d_block'7477'_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_block'7477'_140 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.d_block'7477'_2920 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ
d_Univ_194 a0 a1 = ()
-- Once.LinCore.VCode.Lowering.ArmCases._.cty
d_cty_198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_198 ~v0 ~v1 = du_cty_198
du_cty_198 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_198
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Lowering.ArmCases._.In.CIn
d_CIn_220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_220 = erased
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.cts
d_cts_372 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_372 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.cts⊆
d_cts'8838'_374 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_374 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.keys
d_keys_376 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_376 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.lct
d_lct_378 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_378 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.nus
d_nus_380 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_380 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.obs
d_obs_382 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_382 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.ops
d_ops_384 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_384 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.tys
d_tys_386 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_386 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Univ.tys-cl
d_tys'45'cl_388 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_388 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.VFun
d_VFun_396 a0 a1 a2 = ()
-- Once.LinCore.VCode.Lowering.ArmCases._.VFun.blocks
d_blocks_404 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_404 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.VFun.entry
d_entry_406 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_406 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.VFun.frame
d_frame_408 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_408 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.VFun.name
d_name_410 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_410 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.VFun.params
d_params_412 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_412 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.VFun.retw
d_retw_414 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_414 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.After
d_After_438 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.armOr
d_armOr_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_armOr_478 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_armOr_6524 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.backCode
d_backCode_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_After_5956 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_backCode_500 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_backCode_6190
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.backStep
d_backStep_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_After_5956 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_backStep_504 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_backStep_6132
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.blockFun
d_blockFun_506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_blockFun_506 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_11548
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.lentArmOr
d_lentArmOr_592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentArmOr_592 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lentArmOr_6602
      (coe v0) (coe v1) v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.lentBackOr
d_lentBackOr_594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentBackOr_594 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentBackOr_6394
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.lentListArm?
d_lentListArm'63'_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentListArm'63'_602 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentListArm'63'_6474
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.lentWalkArm?
d_lentWalkArm'63'_608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentWalkArm'63'_608 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentWalkArm'63'_6506
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.listArm?
d_listArm'63'_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listArm'63'_614 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_listArm'63'_6456
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.listOr
d_listOr_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listOr_618 ~v0 ~v1 = du_listOr_618
du_listOr_618 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listOr_618 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOr_6458 v3 v4
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.lowBlock
d_lowBlock_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lowBlock_630 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lowBlock_5562
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.named
d_named_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_named_652 ~v0 ~v1 = du_named_652
du_named_652 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_named_652 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_named_6436 v2 v3
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.oneWord
d_oneWord_668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
   Integer ->
   Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_oneWord_668 ~v0 ~v1 = du_oneWord_668
du_oneWord_668 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
   Integer ->
   Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_oneWord_668 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_oneWord_6114 v2 v3
      v4
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.recWrap
d_recWrap_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_recWrap_702 ~v0 ~v1 = du_recWrap_702
du_recWrap_702 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_recWrap_702 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recWrap_6434 v2 v3
      v4
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.treeFreeOr
d_treeFreeOr_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_treeFreeOr_786 ~v0 ~v1 = du_treeFreeOr_786
du_treeFreeOr_786 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_treeFreeOr_786 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeFreeOr_11460
      v2 v3 v4 v5
-- Once.LinCore.VCode.Lowering.ArmCases._.Lowering.walkArm?
d_walkArm'63'_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_walkArm'63'_800 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_walkArm'63'_6490
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.CIn
d_CIn_1804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_1804 = erased
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.armOr
d_armOr_1808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_armOr_1808 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_armOr_6524 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.backCode
d_backCode_1810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_After_5956 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_backCode_1810 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_backCode_6190
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.backStep
d_backStep_1812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_After_5956 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_backStep_1812 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_backStep_6132
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.blockFun
d_blockFun_1814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_blockFun_1814 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_11548
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.lentArmOr
d_lentArmOr_1816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentArmOr_1816 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lentArmOr_6602
      (coe v0) (coe v1) (coe v2) (coe v3) v4 v5 v6 v7 v8 v9 v10 v12 v13
      v14
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.lentBackOr
d_lentBackOr_1818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentBackOr_1818 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentBackOr_6394
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.lentListArm?
d_lentListArm'63'_1820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentListArm'63'_1820 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentListArm'63'_6474
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.lentWalkArm?
d_lentWalkArm'63'_1822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lentWalkArm'63'_1822 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentWalkArm'63'_6506
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.listArm?
d_listArm'63'_1824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listArm'63'_1824 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_listArm'63'_6456
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.listOr
d_listOr_1828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_listOr_1828 ~v0 ~v1 ~v2 ~v3 = du_listOr_1828
du_listOr_1828 ::
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_listOr_1828 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOr_6458 v1 v2
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.lowBlock
d_lowBlock_1830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lowBlock_1830 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lowBlock_5562
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.named
d_named_1832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_named_1832 ~v0 ~v1 ~v2 ~v3 = du_named_1832
du_named_1832 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_named_1832
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_named_6436
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.oneWord
d_oneWord_1834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
   Integer ->
   Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_oneWord_1834 ~v0 ~v1 ~v2 ~v3 = du_oneWord_1834
du_oneWord_1834 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
   Integer ->
   Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_oneWord_1834
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_oneWord_6114
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.recWrap
d_recWrap_1838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_recWrap_1838 ~v0 ~v1 ~v2 ~v3 = du_recWrap_1838
du_recWrap_1838 ::
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_recWrap_1838
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recWrap_6434
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.treeFreeOr
d_treeFreeOr_1846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_treeFreeOr_1846 ~v0 ~v1 ~v2 ~v3 = du_treeFreeOr_1846
du_treeFreeOr_1846 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_treeFreeOr_1846
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeFreeOr_11460
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.walkArm?
d_walkArm'63'_1848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_walkArm'63'_1848 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_walkArm'63'_6490
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.Named
d_Named_1914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) -> ()
d_Named_1914 = erased
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.oneWord-p
d_oneWord'45'p_1940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
   Integer ->
   Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
   Integer -> Integer -> AgdaAny) ->
  AgdaAny -> AgdaAny
d_oneWord'45'p_1940 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 v9
  = du_oneWord'45'p_1940 v5 v8 v9
du_oneWord'45'p_1940 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
   Integer -> Integer -> AgdaAny) ->
  AgdaAny -> AgdaAny
du_oneWord'45'p_1940 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> case coe v6 of
                           [] -> coe v2
                           (:) v8 v9
                             -> case coe v9 of
                                  [] -> coe v1 v4 v8 v7
                                  (:) v10 v11 -> coe v2
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.backStep-p
d_backStep'45'p_1998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_After_5956 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_backStep'45'p_1998 v0 v1 v2 v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11 ~v12
                     v13 v14 v15 v16 v17
  = du_backStep'45'p_1998
      v0 v1 v2 v3 v6 v7 v8 v9 v10 v11 v13 v14 v15 v16 v17
du_backStep'45'p_1998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_After_5956 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_backStep'45'p_1998 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                      v14
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v15
        -> coe
             du_oneWord'45'p_1940
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_svCE_5842 (coe v0)
                (coe v1) (coe v2) (coe v3) (coe v8)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_env_6022 (coe v4))
                (coe v12))
             (coe
                (\ v16 v17 v18 ->
                   coe
                     du_oneWord'45'p_1940
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_svCE_5842 (coe v0)
                        (coe v1) (coe v2) (coe v3) (coe v15)
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_env_6022 (coe v4))
                        (coe v18))
                     (coe
                        (\ v19 v20 v21 ->
                           coe
                             v13 v5
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_entryC_6036
                                (coe v4))
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6082
                                (coe v4) (coe v6) (coe v10) (coe v11)
                                (coe
                                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loadsH_5962
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_c'8323'_5994
                                         (coe v4))
                                      (coe (0 :: Integer))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_heads_6026
                                         (coe v4) (coe v7)))
                                   (coe
                                      MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v19)
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_c'8323'_5994
                                               (coe v4))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_consHead_5600)
                                            (coe v20))
                                         (coe v16))))
                                (coe v17))))
                     (coe v14)))
             (coe v14)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_oneWord'45'p_1940
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_svCE_5842 (coe v0)
                (coe v1) (coe v2) (coe v3) (coe v8)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_env_6022 (coe v4))
                (coe v12))
             (coe
                (\ v15 v16 v17 ->
                   coe
                     v13 v5
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_entryC_6036
                        (coe v4))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6082
                        (coe v4) (coe v6) (coe v10) (coe v11)
                        (coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loadsH_5962
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_c'8323'_5994
                                 (coe v4))
                              (coe (0 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_heads_6026
                                 (coe v4) (coe v7)))
                           (coe v15))
                        (coe v16))))
             (coe v14)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.backCode-p
d_backCode'45'p_2086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_After_5956 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_backCode'45'p_2086 v0 v1 v2 v3 ~v4 ~v5 v6 v7 v8 v9 ~v10 v11 v12
  = du_backCode'45'p_2086 v0 v1 v2 v3 v6 v7 v8 v9 v11 v12
du_backCode'45'p_2086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_After_5956 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_backCode'45'p_2086 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v7 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.C_walk'45'back_846 v10 v11 v12 v13
        -> coe
             du_oneWord'45'p_1940
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_svCE_5842 (coe v0)
                (coe v1) (coe v2) (coe v3) (coe v11)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_env_6022 (coe v4))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fresh_6032
                   (coe v4) (coe v10)))
             (coe
                (\ v14 v15 v16 ->
                   coe
                     du_backStep'45'p_1998 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v5) (coe v6) (coe v10) (coe v12) (coe v13) (coe v14) (coe v15)
                     (coe v16) (coe v8) (coe v9)))
             (coe v9)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.recWrap-p
d_recWrap'45'p_2126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_recWrap'45'p_2126 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9
  = du_recWrap'45'p_2126 v6 v8 v9
du_recWrap'45'p_2126 ::
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_recWrap'45'p_2126 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             [] -> coe v2
             (:) v4 v5
               -> coe
                    v1 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v4))
                    (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v4))
                    (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.listOr-p
d_listOr'45'p_2166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_listOr'45'p_2166 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 ~v8 v9 v10
  = du_listOr'45'p_2166 v6 v7 v9 v10
du_listOr'45'p_2166 ::
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_listOr'45'p_2166 v0 v1 v2 v3
  = if coe v0
      then case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    v2 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v4))
                    (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v4))
                    (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v3
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.listArm-p
d_listArm'45'p_2214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_listArm'45'p_2214 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 ~v12 v13
                    v14
  = du_listArm'45'p_2214 v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v13 v14
du_listArm'45'p_2214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_listArm'45'p_2214 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_listOr'45'p_2166
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listGate_2658
         (coe v0) (coe v5) (coe v8)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
            (coe v9))
         (coe v9) (coe v6) (coe v7) (coe v10))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_listLoop_8606
         (coe v0) (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v4)
         (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               MAlonzo.Code.Data.List.Base.d_upTo_402
               (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         (coe v7) (coe v9)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.ListWrite.d_listWrite'63'_984
            (coe v0) (coe v5) (coe v8)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
               (coe v9))
            (coe v9) (coe v6) (coe v7) (coe v10)))
      (coe v11) (coe v12)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.lentListArm-p
d_lentListArm'45'p_2254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_lentListArm'45'p_2254 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 ~v12
                        v13 v14
  = du_lentListArm'45'p_2254
      v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v13 v14
du_lentListArm'45'p_2254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_lentListArm'45'p_2254 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_listOr'45'p_2166
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listGate_2658
         (coe v0) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7)))
            (coe v8))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758 (coe v7))
            (coe v9))
         (coe v9) (coe v6) (coe v7) (coe v10))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_listLoop_8606
         (coe v0) (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4)
         (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
            (coe
               MAlonzo.Code.Data.List.Base.d_upTo_402
               (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))))
         (coe v7) (coe v9)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.ListWrite.d_listWrite'63'_984
            (coe v0) (coe v5)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7)))
               (coe v8))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758 (coe v7))
               (coe v9))
            (coe v9) (coe v6) (coe v7) (coe v10)))
      (coe v11) (coe v12)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.walkArm-p
d_walkArm'45'p_2294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_walkArm'45'p_2294 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 ~v12 v13
                    v14
  = du_walkArm'45'p_2294 v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v13 v14
du_walkArm'45'p_2294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_walkArm'45'p_2294 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_listOr'45'p_2166
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkGate_2698
         (coe v0) (coe v5) (coe v8)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
            (coe v9))
         (coe v9) (coe v6) (coe v7) (coe v10))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeFoldLoop_8102
         (coe v0) (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v4)
         (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               MAlonzo.Code.Data.List.Base.d_upTo_402
               (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         (coe v7)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_treeFold'63'_1160
            (coe v0) (coe v5) (coe v8)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
               (coe v9))
            (coe v9) (coe v6) (coe v7) (coe v10)))
      (coe v11) (coe v12)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.lentWalkArm-p
d_lentWalkArm'45'p_2334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_lentWalkArm'45'p_2334 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 ~v12
                        v13 v14
  = du_lentWalkArm'45'p_2334
      v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v13 v14
du_lentWalkArm'45'p_2334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_lentWalkArm'45'p_2334 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_listOr'45'p_2166
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkGate_2698
         (coe v0) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7)))
            (coe v8))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758 (coe v7))
            (coe v9))
         (coe v9) (coe v6) (coe v7) (coe v10))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeFoldLoop_8102
         (coe v0) (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4)
         (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
            (coe
               MAlonzo.Code.Data.List.Base.d_upTo_402
               (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))))
         (coe v7)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_treeFold'63'_1160
            (coe v0) (coe v5)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7)))
               (coe v8))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758 (coe v7))
               (coe v9))
            (coe v9) (coe v6) (coe v7) (coe v10)))
      (coe v11) (coe v12)
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.armOr-p
d_armOr'45'p_2378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_armOr'45'p_2378 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13
                  v14 v15 v16
  = du_armOr'45'p_2378 v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v12 v14 v15 v16
du_armOr'45'p_2378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_armOr'45'p_2378 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
        -> case coe v14 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_forward'45'monoid_856 v15
               -> case coe v15 of
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mfold_852 v16 v17 v18 v19
                      -> coe
                           v12
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.d_upTo_402
                                 (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76
                                 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
                                 (coe
                                    addInt (coe (1 :: Integer))
                                    (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
                                 (coe (0 :: Integer)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_genEntry_5610
                                 (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                                 (coe v17)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_headL_5750)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          addInt (coe (1 :: Integer))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                             (coe v8)))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                             (coe v8))
                                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe
                                       addInt (coe (2 :: Integer))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                          (coe v8)))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          addInt (coe (3 :: Integer))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                             (coe v8)))
                                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                                    (coe
                                       addInt (coe (3 :: Integer))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                          (coe v8)))
                                    (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilL_5756)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          addInt (coe (2 :: Integer))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                             (coe v8)))
                                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_consL_5752)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          addInt (coe (2 :: Integer))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                             (coe v8)))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                          (coe
                                             addInt (coe (3 :: Integer))
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                (coe v8)))
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe
                                                addInt (coe (3 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))
                                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          addInt (coe (4 :: Integer))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                             (coe v8)))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                          (coe
                                             addInt (coe (5 :: Integer))
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                (coe v8)))
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe
                                                addInt (coe (6 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))
                                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_genRound_5608
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                                       (coe v17)
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94
                                             (coe v18)
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_args_5758
                                                (coe v19)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_genNm_5602
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                      (coe v8))
                                                   (coe v17))
                                                (coe
                                                   addInt (coe (4 :: Integer))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                      (coe v8))))
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                (coe
                                                   addInt (coe (9 :: Integer))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                      (coe v8)))
                                                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                                (coe
                                                   addInt (coe (16 :: Integer))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                      (coe v8)))
                                                (coe
                                                   addInt (coe (5 :: Integer))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                      (coe v8))))
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                                   (coe
                                                      addInt (coe (8 :: Integer))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                         (coe v8)))
                                                   (coe
                                                      addInt (coe (5 :: Integer))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                         (coe v8)))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellLink_2480))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
                                                   (coe
                                                      addInt (coe (8 :: Integer))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                         (coe v8)))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_5754)
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                      (coe
                                                         addInt (coe (9 :: Integer))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                            (coe v8)))
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                         (coe
                                                            addInt (coe (6 :: Integer))
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                               (coe v8)))
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                            (coe
                                                               addInt (coe (16 :: Integer))
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                                  (coe v8)))
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_consL_5752)
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                      (coe
                                                         addInt (coe (9 :: Integer))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                            (coe v8)))
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                         (coe
                                                            addInt (coe (8 :: Integer))
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                               (coe v8)))
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                            (coe
                                                               addInt (coe (6 :: Integer))
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                                  (coe v8)))
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                          (coe
                                             addInt (coe (10 :: Integer))
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                (coe v8)))
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe
                                                addInt (coe (11 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                (coe
                                                   addInt (coe (12 :: Integer))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                      (coe v8)))
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                                             (coe
                                                addInt (coe (11 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))
                                             (coe
                                                addInt (coe (12 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2498
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
                                                   (coe v7))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                      (coe v7)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                         (coe v7))))))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilL_5756)
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                (coe
                                                   addInt (coe (10 :: Integer))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                      (coe v8)))
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe
                                                addInt (coe (13 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))
                                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilEnd_5764
                                             (coe v18) (coe v19) (coe v16)
                                             (coe
                                                addInt (coe (13 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))
                                             (coe
                                                addInt (coe (14 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))
                                             (coe
                                                addInt (coe (15 :: Integer))
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                                   (coe v8)))))
                                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mcase_858 v16 v17
                      -> coe
                           v12
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.d_upTo_402
                                 (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                 (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_entryC_5700
                              (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_5716
                              (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2498
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
                                    (coe v7))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                       (coe v7)
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                          (coe v7)))))
                              (coe v16) (coe v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_general_858 v15
               -> coe
                    du_recWrap'45'p_2126
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d_not_22
                             (coe
                                MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                                (coe
                                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_906
                                      (coe v0) (coe v7))
                                   (coe
                                      (\ v16 ->
                                         coe
                                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_read_1176
                                           (coe v0) (coe v5) (coe v8)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                              (coe v7) (coe v9))
                                           (coe v9) (coe v6) (coe v10) (coe v16)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                              (coe v0) (coe v16) (coe (0 :: Integer))))))))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe
                                MAlonzo.Code.Data.Maybe.Base.du_is'45'nothing_22
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.ListWrite.d_listWrite'63'_984
                                   (coe v0) (coe v5) (coe v8)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
                                      (coe v9))
                                   (coe v9) (coe v6) (coe v7) (coe v10)))
                             (coe
                                MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_1160
                                   (coe v0) (coe v5) (coe v8)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
                                      (coe v9))
                                   (coe v9) (coe v6) (coe v7) (coe v10)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeRecursion_10046
                          (coe v0) (coe v1) (coe v2) (coe v3)
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v4)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                          (coe
                             MAlonzo.Code.Data.List.Base.du__'43''43'__32
                             (coe
                                MAlonzo.Code.Data.List.Base.d_upTo_402
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                          (coe v7)
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_1160
                             (coe v0) (coe v5) (coe v8)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
                                (coe v9))
                             (coe v9) (coe v6) (coe v7) (coe v10)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                    (coe v12)
                    (coe
                       du_walkArm'45'p_2294 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v12)
                       (coe
                          du_listArm'45'p_2214 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                          (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v12)
                          (coe v13)))
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_store'45'map_860 v15
               -> coe
                    du_backCode'45'p_2086 (coe v0) (coe v1) (coe v2) (coe v3)
                    (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.d_upTo_402
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ownedAfter_6210
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2498
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
                             (coe v7))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7)))))
                       (coe v15))
                    (coe v15) (coe v12) (coe v13)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.lentBackOr-p
d_lentBackOr'45'p_2488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_lentBackOr'45'p_2488 v0 v1 v2 v3 ~v4 ~v5 v6 v7 ~v8 v9 v10
  = du_lentBackOr'45'p_2488 v0 v1 v2 v3 v6 v7 v9 v10
du_lentBackOr'45'p_2488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_lentBackOr'45'p_2488 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.C_walk'45'back_846 v8 v9 v10 v11
        -> case coe v11 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v12 -> coe v7
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    du_backCode'45'p_2086 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                       (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v4))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_restored_5960
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                    (coe v5) (coe v6) (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.lentArmOr-p
d_lentArmOr'45'p_2552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_lentArmOr'45'p_2552 v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 ~v11 ~v12
                      v13 ~v14 v15 v16 v17
  = du_lentArmOr'45'p_2552
      v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v13 v15 v16 v17
du_lentArmOr'45'p_2552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_lentArmOr'45'p_2552 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
                       v13
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
        -> case coe v14 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_forward'45'monoid_856 v15
               -> case coe v15 of
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mfold_852 v16 v17 v18 v19
                      -> coe
                           v12
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                              (coe
                                 MAlonzo.Code.Data.List.Base.d_upTo_402
                                 (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_entryC_6304
                              (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                              (coe v17))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6312
                              (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                              (coe v16) (coe v17) (coe v18) (coe v19))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mcase_858 v16 v17
                      -> coe
                           v12
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                              (coe
                                 MAlonzo.Code.Data.List.Base.d_upTo_402
                                 (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_entryC_6358
                              (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6370
                              (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                              (coe v16) (coe v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_general_858 v15
               -> coe
                    du_recWrap'45'p_2126
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d_not_22
                             (coe
                                MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                                (coe
                                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_906
                                      (coe v0) (coe v7))
                                   (coe
                                      (\ v16 ->
                                         coe
                                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_read_1176
                                           (coe v0) (coe v5)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                 (coe v7)
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                    (coe v7)))
                                              (coe v8))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                 (coe v7))
                                              (coe v9))
                                           (coe v9) (coe v6) (coe v10) (coe v16)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                              (coe v0) (coe v16) (coe (0 :: Integer))))))))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe
                                MAlonzo.Code.Data.Maybe.Base.du_is'45'nothing_22
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.ListWrite.d_listWrite'63'_984
                                   (coe v0) (coe v5)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v7)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe v7)))
                                      (coe v8))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                         (coe v7))
                                      (coe v9))
                                   (coe v9) (coe v6) (coe v7) (coe v10)))
                             (coe
                                MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_1160
                                   (coe v0) (coe v5)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe v7)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe v7)))
                                      (coe v8))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                         (coe v7))
                                      (coe v9))
                                   (coe v9) (coe v6) (coe v7) (coe v10)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeRecursion_10046
                          (coe v0) (coe v1) (coe v2) (coe v3)
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                             (coe
                                MAlonzo.Code.Data.List.Base.d_upTo_402
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))))
                          (coe v7)
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_1160
                             (coe v0) (coe v5)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v7)
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v7)))
                                (coe v8))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758 (coe v7))
                                (coe v9))
                             (coe v9) (coe v6) (coe v7) (coe v10)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                    (coe v12)
                    (coe
                       du_lentWalkArm'45'p_2334 (coe v0) (coe v1) (coe v2) (coe v3)
                       (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                       (coe v12)
                       (coe
                          du_lentListArm'45'p_2254 (coe v0) (coe v1) (coe v2) (coe v3)
                          (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                          (coe v12) (coe v13)))
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_store'45'map_860 v15
               -> coe
                    du_lentBackOr'45'p_2488 (coe v0) (coe v1) (coe v2) (coe v3)
                    (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                    (coe v15) (coe v12) (coe v13)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.treeFreeOr-p
d_treeFreeOr'45'p_2666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_treeFreeOr'45'p_2666 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 ~v8 v9 v10
  = du_treeFreeOr'45'p_2666 v6 v7 v9 v10
du_treeFreeOr'45'p_2666 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_treeFreeOr'45'p_2666 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    v2
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe (0 :: Integer))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_entryC_7100
                       (coe (0 :: Integer))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2498
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
                             (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v0)))))
                       (coe v6) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                       (\ v7 v8 ->
                          coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_6978))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_7104
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe (0 :: Integer))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2498
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
                             (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v0)))))
                       (coe v5) (coe v6)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                       (\ v7 v8 ->
                          coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_6978)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                       (coe (\ v7 -> v7))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_7102
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe (0 :: Integer))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2498
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2492
                                (coe v0))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v0)))))
                          (coe v5) (coe v6)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (\ v7 v8 ->
                             coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_6978)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.kfree-p
d_kfree'45'p_2700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  AgdaAny ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_kfree'45'p_2700 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9
  = du_kfree'45'p_2700 v6 v8 v9
du_kfree'45'p_2700 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_kfree'45'p_2700 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v3 v4
        -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v3 v4
        -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v3 v4 v5 v6
        -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v3
        -> coe
             du_treeFreeOr'45'p_2666 (coe v3)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2780
                (coe v3))
             (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms.blockFun-p
d_blockFun'45'p_2812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
d_blockFun'45'p_2812 v0 v1 v2 v3 ~v4 v5 v6 v7 ~v8 v9 v10
  = du_blockFun'45'p_2812 v0 v1 v2 v3 v5 v6 v7 v9 v10
du_blockFun'45'p_2812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  ([Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
   AgdaAny) ->
  AgdaAny -> AgdaAny
du_blockFun'45'p_2812 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbody1_1066 v9 v10 v14 v15 v16
        -> coe v8
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbodyω_1080 v9 v10 v14 v15 v16
        -> coe v8
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v9 v10 v11 v15
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v16 v17 v18
               -> case coe v16 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v19
                      -> case coe v17 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v20
                             -> coe
                                  du_armOr'45'p_2378 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                                  (coe v9) (coe v11) (coe v20) (coe v19) (coe v18) (coe v15)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2590
                                     (coe v0) (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v9 v10
                                        v11 v15))
                                  (coe v7) (coe v8)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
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
                                         du_lentArmOr'45'p_2552 (coe v0) (coe v1) (coe v2) (coe v3)
                                         (coe v5) (coe v9) (coe v11) (coe v23) (coe v22) (coe v19)
                                         (coe v16)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2590
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                                               (coe v17)
                                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                               (coe v19))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104
                                               v9 v10 v11 v16))
                                         (coe v7) (coe v8)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kobs_1112 v9 v10 v11
        -> coe v8
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1116 -> coe v8
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfree_1120
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v10 v11 v12
               -> coe du_kfree'45'p_2700 (coe v11) (coe v7) (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktr1_1134 v9 v11 v14 v15 v16
        -> coe v8
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrω_1148 v9 v11 v14 v15 v16
        -> coe v8
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktro_1156 v9 v10 v12
        -> coe v8
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrc_1162 v9 -> coe v8
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ktrf_1168 v9 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Lowering.ArmCases.Arms._.After
d_After_22537 a0 a1 a2 a3 = ()
