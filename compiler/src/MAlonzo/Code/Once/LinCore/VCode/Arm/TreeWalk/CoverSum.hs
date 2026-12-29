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

module MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum where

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
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Defs
d_Defs_28 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.LF
d_LF_36 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.LF∙
d_LF'8729'_38 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_38 ~v0 ~v1 ~v2 = du_LF'8729'_38
du_LF'8729'_38 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_38
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Sig
d_Sig_40 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Tm
d_Tm_44 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.lentOn
d_lentOn_46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool
d_lentOn_46 ~v0 ~v1 ~v2 = du_lentOn_46
du_lentOn_46 :: Bool
du_lentOn_46
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.shapeF
d_shapeF_48 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_48 ~v0 ~v1 ~v2 = du_shapeF_48
du_shapeF_48 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_48
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Sig.info
d_info_76 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_76 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Sig.sA
d_sA_78 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_78 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Sig.sB
d_sB_80 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_80 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.TreeFold
d_TreeFold_168 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.flatL
d_flatL_172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_flatL_172 ~v0 ~v1 ~v2 = du_flatL_172
du_flatL_172 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_flatL_172
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.kidsOf
d_kidsOf_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_176 v0 ~v1 ~v2 = du_kidsOf_176 v0
du_kidsOf_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_176 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.layIn
d_layIn_178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_178 v0 ~v1 ~v2 = du_layIn_178 v0
du_layIn_178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layIn_178 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.sumOf
d_sumOf_182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
d_sumOf_182 ~v0 ~v1 ~v2 = du_sumOf_182
du_sumOf_182 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_sumOf_182
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sumOf_1006
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.treeFold?
d_treeFold'63'_184 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
d_treeFold'63'_184 v0 ~v1 ~v2 = du_treeFold'63'_184 v0
du_treeFold'63'_184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_treeFold'63'_184 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_treeFold'63'_1160
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.SV
d_SV_196 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.envOf
d_envOf_198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_envOf_198 ~v0 ~v1 ~v2 = du_envOf_198
du_envOf_198 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_envOf_198
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.normal
d_normal_200 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_normal_200 v0 ~v1 ~v2 = du_normal_200 v0
du_normal_200 ::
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
du_normal_200 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ
d_Univ_244 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.cty
d_cty_248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_248 ~v0 ~v1 ~v2 = du_cty_248
du_cty_248 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_248
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.In.CIn
d_CIn_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_270 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.cts
d_cts_422 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_422 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.cts⊆
d_cts'8838'_424 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_424 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.keys
d_keys_426 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_426 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.lct
d_lct_428 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_428 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.nus
d_nus_430 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_430 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.obs
d_obs_432 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_432 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.ops
d_ops_434 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_434 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.tys
d_tys_436 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_436 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Univ.tys-cl
d_tys'45'cl_438 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_438 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.wsz
d_wsz_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_442 ~v0 ~v1 ~v2 = du_wsz_442
du_wsz_442 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_442 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VCode
d_VCode_448 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VFun
d_VFun_450 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VIns
d_VIns_454 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VFun.blocks
d_blocks_472 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_472 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VFun.entry
d_entry_474 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_474 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VFun.frame
d_frame_476 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_476 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VFun.name
d_name_478 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_478 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VFun.params
d_params_480 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_480 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.VFun.retw
d_retw_482 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_482 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.genOf
d_genOf_546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool
d_genOf_546 ~v0 ~v1 ~v2 = du_genOf_546
du_genOf_546 ::
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool
du_genOf_546
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_genOf_2628
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.recGate
d_recGate_550 ::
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
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_recGate_550 v0 ~v1 ~v2 = du_recGate_550 v0
du_recGate_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_recGate_550 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recGate_2620
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.treeOf
d_treeOf_554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_treeOf_554 ~v0 ~v1 ~v2 = du_treeOf_554
du_treeOf_554 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_treeOf_554
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2784
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.verdictOf
d_verdictOf_556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854
d_verdictOf_556 v0 ~v1 ~v2 = du_verdictOf_556 v0
du_verdictOf_556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854
du_verdictOf_556 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2594
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.walkOn
d_walkOn_558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_walkOn_558 v0 ~v1 ~v2 = du_walkOn_558 v0
du_walkOn_558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_walkOn_558 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2712
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Lowering.blockFun
d_blockFun_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
d_blockFun_632 v0 ~v1 v2 = du_blockFun_632 v0 v2
du_blockFun_632 ::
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
du_blockFun_632 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_11972
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Lowering.lentArmOr
d_lentArmOr_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
d_lentArmOr_718 v0 ~v1 v2 = du_lentArmOr_718 v0 v2
du_lentArmOr_718 ::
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
du_lentArmOr_718 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lentArmOr_6628
      (coe v0) (coe v1) v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Lowering.lentWalkArm?
d_lentWalkArm'63'_734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
d_lentWalkArm'63'_734 v0 ~v1 v2 = du_lentWalkArm'63'_734 v0 v2
du_lentWalkArm'63'_734 ::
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
du_lentWalkArm'63'_734 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentWalkArm'63'_6532
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Lowering.treeFoldLoop
d_treeFoldLoop_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_treeFoldLoop_916 v0 ~v1 v2 = du_treeFoldLoop_916 v0 v2
du_treeFoldLoop_916 ::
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_treeFoldLoop_916 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeFoldLoop_8238
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Lowering.TreeNames.flds
d_flds_1342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
d_flds_1342 ~v0 ~v1 ~v2 = du_flds_1342
du_flds_1342 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
du_flds_1342 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812 v2
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Lowering.TreeSumCode.terms
d_terms_1656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_terms_1656 v0 ~v1 v2 = du_terms_1656 v0 v2
du_terms_1656 ::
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_terms_1656 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_terms_7328 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Lowering.TreeSumCode.D.nextC
d_nextC_1664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_nextC_1664 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 ~v10
  = du_nextC_1664 v5 v6 v7 v8 v9
du_nextC_1664 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_nextC_1664 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_7174
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.blockᴵ
d_block'7477'_2174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_block'7477'_2174 v0 ~v1 v2 = du_block'7477'_2174 v0 v2
du_block'7477'_2174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du_block'7477'_2174 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.d_block'7477'_2920 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Flat
d_Flat_2180 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.flat-flatL
d_flat'45'flatL_2202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_flat'45'flatL_2202 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.tf-sum
d_tf'45'sum_2230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tf'45'sum_2230 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.WALK
d_WALK_2260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
d_WALK_2260 v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13 ~v14 ~v15 ~v16 v17 v18
  = du_WALK_2260 v0 v6 v17 v18
du_WALK_2260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_WALK_2260 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sumOf_1006
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
         (coe v0) (coe v1) (coe (0 :: Integer)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
            (coe v0) (coe v1) (coe (0 :: Integer))))
      (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.READ
d_READ_2266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
d_READ_2266 v0 ~v1 ~v2 v3 v4 v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
            ~v14 ~v15 ~v16 v17
  = du_READ_2266 v0 v3 v4 v5 v7 v8 v17
du_READ_2266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_READ_2266 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
            (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
         (coe v4) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
      (coe
         (\ v7 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                 (coe v1) (coe v2) (coe v3)
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                 (coe v4) (coe v5)
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v6) (coe (0 :: Integer))))))
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sumOf_1006
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                    (coe v0) (coe v6) (coe (0 :: Integer)))
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                       (coe v0) (coe v6) (coe (0 :: Integer))))
                 (coe v7))))
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.kidIdx
d_kidIdx_2288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe [Integer]
d_kidIdx_2288 ~v0 ~v1 ~v2 v3 = du_kidIdx_2288 v3
du_kidIdx_2288 ::
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe [Integer]
du_kidIdx_2288 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0)
      (:) v1 v2
        -> let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v4
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_map_64
                       (coe MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4))
                       (coe du_kidIdx_2288 (coe v2))
                _ -> coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.kidAdds
d_kidAdds_2300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_kidAdds_2300 ~v0 ~v1 ~v2 v3 v4 = du_kidAdds_2300 v3 v4
du_kidAdds_2300 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_kidAdds_2300 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isKid_982
         (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_addends_960
         (coe v1))
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.wCT
d_wCT_2306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
d_wCT_2306 ~v0 ~v1 ~v2 v3 = du_wCT_2306 v3
du_wCT_2306 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_wCT_2306 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2502
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2496
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v0)))))
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.blockFun
d_blockFun_2324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
d_blockFun_2324 v0 ~v1 v2 v3 v4 = du_blockFun_2324 v0 v2 v3 v4
du_blockFun_2324 ::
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
du_blockFun_2324 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_11972
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.lentArmOr
d_lentArmOr_2326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
d_lentArmOr_2326 v0 ~v1 v2 v3 v4 = du_lentArmOr_2326 v0 v2 v3 v4
du_lentArmOr_2326 ::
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
du_lentArmOr_2326 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lentArmOr_6628
      (coe v0) (coe v1) (coe v2) (coe v3) v4 v5 v6 v7 v8 v9 v10 v12 v13
      v14
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.lentWalkArm?
d_lentWalkArm'63'_2330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
d_lentWalkArm'63'_2330 v0 ~v1 v2 v3 v4
  = du_lentWalkArm'63'_2330 v0 v2 v3 v4
du_lentWalkArm'63'_2330 ::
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
du_lentWalkArm'63'_2330 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentWalkArm'63'_6532
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.treeFoldLoop
d_treeFoldLoop_2344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_treeFoldLoop_2344 v0 ~v1 v2 v3 v4
  = du_treeFoldLoop_2344 v0 v2 v3 v4
du_treeFoldLoop_2344 ::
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_treeFoldLoop_2344 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeFoldLoop_8238
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.TreeNames.flds
d_flds_2352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
d_flds_2352 ~v0 ~v1 ~v2 ~v3 ~v4 = du_flds_2352
du_flds_2352 :: Integer -> Integer
du_flds_2352
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.TreeSumCode.terms
d_terms_2368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_terms_2368 v0 ~v1 v2 v3 v4 = du_terms_2368 v0 v2 v3 v4
du_terms_2368 ::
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_terms_2368 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_terms_7328 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.TreeSumCode.D.nextC
d_nextC_2376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_nextC_2376 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 ~v10
  = du_nextC_2376 v5 v6 v7 v8 v9
du_nextC_2376 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_nextC_2376 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_7174
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.CIn
d_CIn_2478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_2478 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.sumF
d_sumF_2480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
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
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_sumF_2480 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 ~v10 v11 v12 v13 v14
  = du_sumF_2480 v5 v6 v7 v8 v9 v11 v12 v13 v14
du_sumF_2480 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_sumF_2480 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mkFun_5578
      (coe
         MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
         (coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814 v5))
      v6
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_6808 (coe v1))
               (coe (0 :: Integer)))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_entryC_7172
               (coe v1) (coe v2) (coe v4)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (\ v9 v10 ->
                  coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_st_2264 (coe v8)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_7176
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (\ v9 v10 ->
                  coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_acc_6808 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
               (coe (\ v9 -> v9)) (coe v7))))
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.St
d_St_2495 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT
d_CovT_2518 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = ()
data T_CovT_2518
  = C_constructor_2612 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
                       [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] Integer
                       [Integer] MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
                       Integer
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.fG
d_fG_2574 ::
  T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2574 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.kids
d_kids_2576 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2576 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.z
d_z_2578 ::
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2578 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.c
d_c_2580 ::
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2580 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.nilS
d_nilS_2582 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2582 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.nodeT
d_nodeT_2584 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2584 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.s
d_s_2586 ::
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_s_2586 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.es
d_es_2588 ::
  T_CovT_2518 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_es_2588 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.sumE
d_sumE_2590 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sumE_2590 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.p
d_p_2592 :: T_CovT_2518 -> Integer
d_p_2592 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.qs
d_qs_2594 :: T_CovT_2518 -> [Integer]
d_qs_2594 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.tO
d_tO_2596 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2596 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.kE
d_kE_2598 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2598 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.wE
d_wE_2600 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2600 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.tc
d_tc_2602 ::
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_tc_2602 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.fr′
d_fr'8242'_2604 :: T_CovT_2518 -> Integer
d_fr'8242'_2604 v0
  = case coe v0 of
      C_constructor_2612 v1 v3 v4 v7 v8 v10 v11 v15 v16 -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.kidV
d_kidV_2606 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2606 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.CovT.tcE
d_tcE_2610 ::
  T_CovT_2518 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tcE_2610 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.loop-sum
d_loop'45'sum_2636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Bool ->
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_loop'45'sum_2636 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.c
d_c_2664 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2664 v0 ~v1 ~v2 = du_c_2664 v0
du_c_2664 ::
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_c_2664 v0 = coe d_c_2580 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.es
d_es_2666 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_es_2666 v0 ~v1 ~v2 = du_es_2666 v0
du_es_2666 ::
  T_CovT_2518 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_es_2666 v0 = coe d_es_2588 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.fG
d_fG_2668 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2668 v0 ~v1 ~v2 = du_fG_2668 v0
du_fG_2668 ::
  T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
du_fG_2668 v0 = coe d_fG_2574 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.fr′
d_fr'8242'_2670 :: T_CovT_2518 -> Integer -> [Integer] -> Integer
d_fr'8242'_2670 v0 ~v1 ~v2 = du_fr'8242'_2670 v0
du_fr'8242'_2670 :: T_CovT_2518 -> Integer
du_fr'8242'_2670 v0 = coe d_fr'8242'_2604 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.kE
d_kE_2672 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2672 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.kidV
d_kidV_2674 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2674 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.kids
d_kids_2676 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2676 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.nilS
d_nilS_2678 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2678 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.nodeT
d_nodeT_2680 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2680 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.p
d_p_2682 :: T_CovT_2518 -> Integer -> [Integer] -> Integer
d_p_2682 v0 ~v1 ~v2 = du_p_2682 v0
du_p_2682 :: T_CovT_2518 -> Integer
du_p_2682 v0 = coe d_p_2592 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.qs
d_qs_2684 :: T_CovT_2518 -> Integer -> [Integer] -> [Integer]
d_qs_2684 v0 ~v1 ~v2 = du_qs_2684 v0
du_qs_2684 :: T_CovT_2518 -> [Integer]
du_qs_2684 v0 = coe d_qs_2594 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.s
d_s_2686 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_s_2686 v0 ~v1 ~v2 = du_s_2686 v0
du_s_2686 ::
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_s_2686 v0 = coe d_s_2586 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.sumE
d_sumE_2688 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sumE_2688 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.tO
d_tO_2690 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2690 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.tc
d_tc_2692 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_tc_2692 v0 ~v1 ~v2 = du_tc_2692 v0
du_tc_2692 ::
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_tc_2692 v0 = coe d_tc_2602 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.tcE
d_tcE_2694 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tcE_2694 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.wE
d_wE_2696 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2696 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._._.z
d_z_2698 ::
  T_CovT_2518 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2698 v0 ~v1 ~v2 = du_z_2698 v0
du_z_2698 ::
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_z_2698 v0 = coe d_z_2578 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.∧-l
d_'8743''45'l_2712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_2712 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.block-walkB
d_block'45'walkB_2734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_block'45'walkB_2734 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.κ
d_κ_2760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
d_κ_2760 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 ~v8 ~v9 v10 ~v11 v12 ~v13
         ~v14 ~v15
  = du_κ_2760 v6 v7 v10 v12
du_κ_2760 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
du_κ_2760 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v0 v2 v1 v3
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.ps
d_ps_2762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> [Integer]
d_ps_2762 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15
  = du_ps_2762 v8
du_ps_2762 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> [Integer]
du_ps_2762 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.d_upTo_402
         (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v0)))
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.F′
d_F'8242'_2764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_F'8242'_2764 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 v9 ~v10 ~v11 ~v12
               ~v13 v14 ~v15
  = du_F'8242'_2764 v5 v8 v9 v14
du_F'8242'_2764 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_CovT_2518 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_F'8242'_2764 v0 v1 v2 v3
  = coe
      du_sumF_2480 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v1))
      (coe du_wCT_2306 (coe v2)) (coe d_p_2592 (coe v3))
      (coe d_qs_2594 (coe v3)) (coe v0) (coe du_ps_2762 (coe v1))
      (coe d_tc_2602 (coe v3)) (coe d_fr'8242'_2604 (coe v3))
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.TF
d_TF_2766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_TF_2766 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.shut
d_shut_2768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shut_2768 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.WA
d_WA_2772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_WA_2772 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.go
d_go_2778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_2778 = erased
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.got
d_got_2804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  () -> Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_got_2804 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_got_2804 v6
du_got_2804 ::
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_got_2804 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.sumV
d_sumV_2814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sumV_2814 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_sumV_2814 v5
du_sumV_2814 ::
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sumV_2814 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.C_tsum_846 v3 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) erased))
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.isT
d_isT_2824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isT_2824 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_isT_2824 v5
du_isT_2824 ::
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isT_2824 v0
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.eqL
d_eqL_2830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [Integer] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqL_2830 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_eqL_2830 v5 v6
du_eqL_2830 ::
  [Integer] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_eqL_2830 v0 v1
  = coe
      du_dec_2840
      (coe
         MAlonzo.Code.Data.List.Properties.du_'8801''45'dec_60
         (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796) (coe v0)
         (coe v1))
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS._.dec
d_dec_2840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dec_2840 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_dec_2840 v7
du_dec_2840 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_dec_2840 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then case coe v2 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v3
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v2) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS.covT?
d_covT'63'_2860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe T_CovT_2518
d_covT'63'_2860 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ~v14
  = du_covT'63'_2860 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_covT'63'_2860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Maybe T_CovT_2518
du_covT'63'_2860 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_got_2804
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
            (coe v4) (coe v6) (coe v7)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
            (coe v5) (coe v9)
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v6))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))))
      (coe
         (\ v13 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 du_got_2804
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                    (coe v4) (coe v6) (coe v7)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v5) (coe v9)
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v6))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                             (coe v0) (coe v8) (coe (0 :: Integer)))))))
              (coe
                 (\ v14 ->
                    coe
                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                      (coe
                         du_sumV_2814
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sumOf_1006
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                               (coe v0) (coe v8) (coe (0 :: Integer)))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                  (coe v0) (coe v8) (coe (0 :: Integer))))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v13))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v14))))
                      (coe
                         (\ v15 ->
                            coe
                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                              (coe
                                 du_got_2804
                                 (coe
                                    du_kidIdx_2288
                                    (coe
                                       du_kidAdds_2300
                                       (coe
                                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                                          (coe v0) (coe v8) (coe (0 :: Integer)))
                                       (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v14)))))
                              (coe
                                 (\ v16 ->
                                    coe
                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                      (coe
                                         du_eqL_2830
                                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v16))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                                            (coe v0) (coe v8) (coe (0 :: Integer))))
                                      (coe
                                         (\ v17 ->
                                            coe
                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                              (coe
                                                 du_got_2804
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2784
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                       (coe v8))))
                                              (coe
                                                 (\ v18 ->
                                                    coe
                                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                      (coe
                                                         du_eqL_2830
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe v18)))
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe v18))))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                                                            (coe v0) (coe v8) (coe (0 :: Integer))))
                                                      (coe
                                                         (\ v19 ->
                                                            coe
                                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                              (coe
                                                                 du_isT_2824
                                                                 (coe
                                                                    eqInt
                                                                    (coe
                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                                                          (coe v0) (coe v8)
                                                                          (coe (0 :: Integer))))
                                                                    (coe du_wCT_2306 (coe v8))))
                                                              (coe
                                                                 (\ v20 ->
                                                                    coe
                                                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                      (coe
                                                                         du_got_2804
                                                                         (coe
                                                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_terms_7328
                                                                            (coe v0) (coe v1)
                                                                            (coe v2) (coe v3)
                                                                            (coe v11) (coe v10)
                                                                            (coe
                                                                               du_wCT_2306 (coe v8))
                                                                            (coe
                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                               (coe
                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                  (coe v18)))
                                                                            (coe
                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                               (coe
                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                  (coe v18)))
                                                                            (coe
                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                               (coe v15))
                                                                            (coe
                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                               (coe
                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                  (coe v15)))
                                                                            (coe
                                                                               addInt
                                                                               (coe
                                                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
                                                                                  (coe v10))
                                                                               (coe
                                                                                  du_wCT_2306
                                                                                  (coe v8)))
                                                                            (coe
                                                                               (\ v21 ->
                                                                                  coe
                                                                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_7174
                                                                                    (coe v11)
                                                                                    (coe v10)
                                                                                    (coe
                                                                                       du_wCT_2306
                                                                                       (coe v8))
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                       (coe
                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                          (coe
                                                                                             v18)))
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                       (coe
                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                          (coe
                                                                                             v18)))
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                                                    (\ v22 v23 ->
                                                                                       coe
                                                                                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)))))
                                                                      (coe
                                                                         (\ v21 ->
                                                                            coe
                                                                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                              (coe
                                                                                 C_constructor_2612
                                                                                 v12
                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                    (coe v13))
                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                    (coe v14))
                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                    (coe v15))
                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                       (coe v15)))
                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                       (coe v18)))
                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                       (coe v18)))
                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                       (coe v21)))
                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                       (coe
                                                                                          v21))))))))))))))))))))))
-- Once.LinCore.VCode.Arm.TreeWalk.CoverSum._.Key
d_Key_18059 a0 a1 a2 a3 = ()
