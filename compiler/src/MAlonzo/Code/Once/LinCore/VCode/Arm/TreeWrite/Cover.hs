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

module MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Walked
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Defs
d_Defs_22 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.LF
d_LF_26 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Tm
d_Tm_30 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.TreeFold
d_TreeFold_142 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.fieldsOf
d_fieldsOf_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fieldsOf_144 ~v0 ~v1 ~v2 = du_fieldsOf_144
du_fieldsOf_144 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_fieldsOf_144
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_fieldsOf_1068
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.isNil
d_isNil_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isNil_146 ~v0 ~v1 ~v2 = du_isNil_146
du_isNil_146 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isNil_146
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isNil_1094
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.isVar
d_isVar_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isVar_148 ~v0 ~v1 ~v2 = du_isVar_148
du_isVar_148 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isVar_148
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_992
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.kidsOf
d_kidsOf_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_150 v0 ~v1 ~v2 = du_kidsOf_150 v0
du_kidsOf_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_150 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.layIn
d_layIn_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_152 v0 ~v1 ~v2 = du_layIn_152 v0
du_layIn_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layIn_152 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.sameL
d_sameL_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_sameL_154 ~v0 ~v1 ~v2 = du_sameL_154
du_sameL_154 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_sameL_154
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sameL_1044
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.treeFold?
d_treeFold'63'_158 ::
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
d_treeFold'63'_158 v0 ~v1 ~v2 = du_treeFold'63'_158 v0
du_treeFold'63'_158 ::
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
du_treeFold'63'_158 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_treeFold'63'_1160
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Node.nodeOf
d_nodeOf_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
d_nodeOf_168 v0 ~v1 ~v2 = du_nodeOf_168 v0
du_nodeOf_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_nodeOf_168 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_nodeOf_1142
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Node.placed
d_placed_170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
d_placed_170 v0 ~v1 ~v2 = du_placed_170 v0
du_placed_170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
du_placed_170 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_placed_1108
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.SV
d_SV_180 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.envOf
d_envOf_182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_envOf_182 ~v0 ~v1 ~v2 = du_envOf_182
du_envOf_182 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_envOf_182
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.normal
d_normal_184 ::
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
d_normal_184 v0 ~v1 ~v2 = du_normal_184 v0
du_normal_184 ::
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
du_normal_184 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ
d_Univ_228 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.cty
d_cty_232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_232 ~v0 ~v1 ~v2 = du_cty_232
du_cty_232 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_232
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.cts
d_cts_236 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_236 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.cts⊆
d_cts'8838'_238 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_238 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.keys
d_keys_240 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_240 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.lct
d_lct_242 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_242 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.nus
d_nus_244 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_244 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.obs
d_obs_246 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_246 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.ops
d_ops_248 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_248 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.tys
d_tys_250 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_250 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Univ.tys-cl
d_tys'45'cl_252 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_252 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.VIns
d_VIns_264 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.treeOf
d_treeOf_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_treeOf_336 ~v0 ~v1 ~v2 = du_treeOf_336
du_treeOf_336 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_treeOf_336
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2784
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Lowering.fieldAt
d_fieldAt_456 ::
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
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fieldAt_456 ~v0 ~v1 ~v2 = du_fieldAt_456
du_fieldAt_456 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fieldAt_456 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldAt_7380 v2 v3
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Lowering.treeFoldLoop
d_treeFoldLoop_694 ::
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
d_treeFoldLoop_694 v0 ~v1 v2 = du_treeFoldLoop_694 v0 v2
du_treeFoldLoop_694 ::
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
du_treeFoldLoop_694 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeFoldLoop_8238
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Lowering.TreeNames.flds
d_flds_1120 ::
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
d_flds_1120 ~v0 ~v1 ~v2 = du_flds_1120
du_flds_1120 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
du_flds_1120 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812 v2
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Lowering.TreeWrite.inPlace
d_inPlace_1566 ::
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
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inPlace_1566 v0 ~v1 v2 = du_inPlace_1566 v0 v2
du_inPlace_1566 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inPlace_1566 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_inPlace_7526
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Lowering.TreeWrite.mapFun
d_mapFun_1578 ::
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
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_mapFun_1578 ~v0 ~v1 ~v2 = du_mapFun_1578
du_mapFun_1578 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_mapFun_1578 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mapFun_7664 v2 v3
      v4 v5 v6 v7 v8 v9
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Lowering.TreeWrite.src
d_src_1602 ::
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
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_src_1602 ~v0 ~v1 ~v2 = du_src_1602
du_src_1602 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_src_1602 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 v6 v7
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.Flat
d_Flat_1936 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.wCT
d_wCT_1952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
d_wCT_1952 ~v0 ~v1 ~v2 = du_wCT_1952
du_wCT_1952 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_wCT_1952
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.tf-node
d_tf'45'node_1976 ::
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tf'45'node_1976 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.AT
d_AT_2008 ::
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
d_AT_2008 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13 ~v14
          ~v15 ~v16 ~v17
  = du_AT_2008 v0 v3 v4 v5 v6 v7 v8
du_AT_2008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_AT_2008 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v4)))
         (coe v5) (coe v6)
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
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v4)))
                 (coe v5) (coe v6)
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v4) (coe (0 :: Integer))))))
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_nodeOf_1142
                 (coe v0) (coe v4)
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                       (coe v0) (coe v4) (coe (0 :: Integer))))
                 (coe v7))))
-- Once.LinCore.VCode.Arm.TreeWrite.Cover._.READ
d_READ_2014 ::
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
d_READ_2014 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
            ~v14 ~v15 ~v16 ~v17 v18
  = du_READ_2014 v0 v3 v4 v5 v6 v7 v8 v18
du_READ_2014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_READ_2014 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sameL_1044
         (coe v7) (coe v4))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
            (coe v1) (coe v2) (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v4)))
            (coe v5) (coe v6)
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
         (coe
            (\ v8 ->
               coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                    (coe v1) (coe v2) (coe v3)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v4)))
                    (coe v5) (coe v6)
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                             (coe v0) (coe v7) (coe (0 :: Integer))))))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_nodeOf_1142
                    (coe v0) (coe v7)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                          (coe v0) (coe v7) (coe (0 :: Integer))))
                    (coe v8)))))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.node-at
d_node'45'at_2052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_node'45'at_2052 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._.treeFoldLoop
d_treeFoldLoop_2094 ::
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
d_treeFoldLoop_2094 v0 ~v1 v2 v3 v4
  = du_treeFoldLoop_2094 v0 v2 v3 v4
du_treeFoldLoop_2094 ::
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
du_treeFoldLoop_2094 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeFoldLoop_8238
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._.TreeNames.flds
d_flds_2102 ::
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
d_flds_2102 ~v0 ~v1 ~v2 ~v3 ~v4 = du_flds_2102
du_flds_2102 :: Integer -> Integer
du_flds_2102
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._.TreeWrite.inPlace
d_inPlace_2134 ::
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
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inPlace_2134 v0 ~v1 v2 v3 v4 = du_inPlace_2134 v0 v2 v3 v4
du_inPlace_2134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inPlace_2134 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_inPlace_7526
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._.TreeWrite.mapFun
d_mapFun_2146 ::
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
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_mapFun_2146 ~v0 ~v1 ~v2 ~v3 ~v4 = du_mapFun_2146
du_mapFun_2146 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_mapFun_2146
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mapFun_7664
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._.TreeWrite.src
d_src_2170 ::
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
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_src_2170 ~v0 ~v1 ~v2 ~v3 ~v4 = du_src_2170
du_src_2170 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_src_2170 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 v4 v5
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN
d_CovN_2440 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
data T_CovN_2440
  = C_constructor_2560 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 Integer
                       [Integer] [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
                       Integer
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.fG
d_fG_2508 ::
  T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2508 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.kids
d_kids_2510 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2510 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.z
d_z_2512 ::
  T_CovN_2440 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2512 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.c
d_c_2514 ::
  T_CovN_2440 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2514 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.nilS
d_nilS_2516 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2516 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.nodeT
d_nodeT_2518 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2518 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.sl
d_sl_2520 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2520 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.fs
d_fs_2522 ::
  T_CovN_2440 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2522 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.nodeE
d_nodeE_2524 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_2524 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.nz
d_nz_2526 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2526 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.ok
d_ok_2530 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2530 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.y
d_y_2532 ::
  T_CovN_2440 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2532 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.cE
d_cE_2534 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2534 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.fsE
d_fsE_2536 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2536 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.p
d_p_2538 :: T_CovN_2440 -> Integer
d_p_2538 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.qs
d_qs_2540 :: T_CovN_2440 -> [Integer]
d_qs_2540 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.tO
d_tO_2542 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2542 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.kE
d_kE_2544 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2544 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.wE
d_wE_2546 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2546 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.isP
d_isP_2548 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2548 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.kidV
d_kidV_2552 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2552 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.is
d_is_2554 ::
  T_CovN_2440 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2554 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v22
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.fr
d_fr_2556 :: T_CovN_2440 -> Integer
d_fr_2556 v0
  = case coe v0 of
      C_constructor_2560 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v23
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.CovN.isE
d_isE_2558 ::
  T_CovN_2440 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isE_2558 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.loop-map
d_loop'45'map_2582 ::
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
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_loop'45'map_2582 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.c
d_c_2608 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2608 v0 ~v1 ~v2 = du_c_2608 v0
du_c_2608 ::
  T_CovN_2440 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_c_2608 v0 = coe d_c_2514 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.cE
d_cE_2610 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2610 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.fG
d_fG_2612 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2612 v0 ~v1 ~v2 = du_fG_2612 v0
du_fG_2612 ::
  T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
du_fG_2612 v0 = coe d_fG_2508 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.fr
d_fr_2614 :: T_CovN_2440 -> Integer -> [Integer] -> Integer
d_fr_2614 v0 ~v1 ~v2 = du_fr_2614 v0
du_fr_2614 :: T_CovN_2440 -> Integer
du_fr_2614 v0 = coe d_fr_2556 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.fs
d_fs_2616 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2616 v0 ~v1 ~v2 = du_fs_2616 v0
du_fs_2616 ::
  T_CovN_2440 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_fs_2616 v0 = coe d_fs_2522 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.fsE
d_fsE_2618 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2618 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.is
d_is_2620 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2620 v0 ~v1 ~v2 = du_is_2620 v0
du_is_2620 ::
  T_CovN_2440 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_is_2620 v0 = coe d_is_2554 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.isE
d_isE_2622 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isE_2622 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.isP
d_isP_2624 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2624 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.kE
d_kE_2626 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2626 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.kidV
d_kidV_2628 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2628 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.kids
d_kids_2630 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2630 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.nilS
d_nilS_2632 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2632 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.nodeE
d_nodeE_2634 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_2634 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.nodeT
d_nodeT_2636 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2636 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.nz
d_nz_2638 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2638 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.ok
d_ok_2640 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2640 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.p
d_p_2642 :: T_CovN_2440 -> Integer -> [Integer] -> Integer
d_p_2642 v0 ~v1 ~v2 = du_p_2642 v0
du_p_2642 :: T_CovN_2440 -> Integer
du_p_2642 v0 = coe d_p_2538 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.qs
d_qs_2644 :: T_CovN_2440 -> Integer -> [Integer] -> [Integer]
d_qs_2644 v0 ~v1 ~v2 = du_qs_2644 v0
du_qs_2644 :: T_CovN_2440 -> [Integer]
du_qs_2644 v0 = coe d_qs_2540 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.sl
d_sl_2646 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2646 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.tO
d_tO_2648 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2648 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.wE
d_wE_2650 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2650 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.y
d_y_2652 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2652 v0 ~v1 ~v2 = du_y_2652 v0
du_y_2652 ::
  T_CovN_2440 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_y_2652 v0 = coe d_y_2532 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._._.z
d_z_2654 ::
  T_CovN_2440 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2654 v0 ~v1 ~v2 = du_z_2654 v0
du_z_2654 ::
  T_CovN_2440 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_z_2654 v0 = coe d_z_2512 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.got
d_got_2668 ::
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
d_got_2668 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_got_2668 v6
du_got_2668 ::
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_got_2668 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.isT
d_isT_2674 ::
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
d_isT_2674 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_isT_2674 v5
du_isT_2674 ::
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isT_2674 v0
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.eqL
d_eqL_2680 ::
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
d_eqL_2680 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_eqL_2680 v5 v6
du_eqL_2680 ::
  [Integer] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_eqL_2680 v0 v1
  = coe
      du_dec_2690
      (coe
         MAlonzo.Code.Data.List.Properties.du_'8801''45'dec_60
         (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796) (coe v0)
         (coe v1))
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN._.dec
d_dec_2690 ::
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
d_dec_2690 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_dec_2690 v7
du_dec_2690 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_dec_2690 v0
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
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.inR
d_inR_2698 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inR_2698 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_inR_2698 v5
du_inR_2698 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inR_2698 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v3
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.Cover.CN.covN?
d_covN'63'_2718 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe T_CovN_2440
d_covN'63'_2718 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 ~v13
  = du_covN'63'_2718 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
du_covN'63'_2718 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Maybe T_CovN_2440
du_covN'63'_2718 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_got_2668
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
            (coe v4) (coe v6) (coe v7)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8)))
            (coe v5) (coe v9)
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v6))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))))
      (coe
         (\ v12 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 du_got_2668
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                    (coe v4) (coe v6) (coe v7)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8)))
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
                 (\ v13 ->
                    coe
                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                      (coe
                         du_isT_2674
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sameL_1044
                            (coe v8) (coe v8)))
                      (coe
                         (\ v14 ->
                            coe
                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                              (coe
                                 du_inR_2698
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v13)))
                              (coe
                                 (\ v15 ->
                                    coe
                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                      (coe
                                         du_got_2668
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_fieldsOf_1068
                                            (coe v8)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v15))))
                                      (coe
                                         (\ v16 ->
                                            coe
                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                              (coe
                                                 du_isT_2674
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isNil_1094
                                                    (coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                       (coe v12))))
                                              (coe
                                                 (\ v17 ->
                                                    coe
                                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                      (coe
                                                         du_isT_2674
                                                         (coe
                                                            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_placed_1108
                                                               (coe v0) (coe v8)
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                                                     (coe v0) (coe v8)
                                                                     (coe (0 :: Integer))))
                                                               (coe (0 :: Integer))
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                  (coe v16)))
                                                            (coe
                                                               MAlonzo.Code.Data.Bool.ListAction.du_all_18
                                                               (coe
                                                                  (\ v18 ->
                                                                     eqInt
                                                                       (coe
                                                                          MAlonzo.Code.Data.List.Base.du_length_268
                                                                          (coe
                                                                             MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_992
                                                                                (coe v18))
                                                                             (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                (coe v16))))
                                                                       (coe (1 :: Integer))))
                                                               (coe
                                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                                                                  (coe v0) (coe v8)
                                                                  (coe (0 :: Integer))))))
                                                      (coe
                                                         (\ v18 ->
                                                            coe
                                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                              (coe
                                                                 du_got_2668
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2784
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                                       (coe v8))))
                                                              (coe
                                                                 (\ v19 ->
                                                                    coe
                                                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                      (coe
                                                                         du_eqL_2680
                                                                         (coe
                                                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                            (coe
                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                               (coe
                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                  (coe v19)))
                                                                            (coe
                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                               (coe
                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                  (coe v19))))
                                                                         (coe
                                                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                                                                            (coe v0) (coe v8)
                                                                            (coe (0 :: Integer))))
                                                                      (coe
                                                                         (\ v20 ->
                                                                            coe
                                                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                              (coe
                                                                                 du_isT_2674
                                                                                 (coe
                                                                                    eqInt
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                                                                          (coe v0)
                                                                                          (coe v8)
                                                                                          (coe
                                                                                             (0 ::
                                                                                                Integer))))
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
                                                                                       (coe v8))))
                                                                              (coe
                                                                                 (\ v21 ->
                                                                                    coe
                                                                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                                      (coe
                                                                                         du_isT_2674
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Walked.d_isPerm_686
                                                                                            (coe
                                                                                               MAlonzo.Code.Data.List.Base.du_map_22
                                                                                               (coe
                                                                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                     (coe
                                                                                                        v16)))
                                                                                               (coe
                                                                                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                        (coe
                                                                                                           v19)))
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                     (coe
                                                                                                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                        (coe
                                                                                                           v19)))))
                                                                                            (coe
                                                                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                               (coe
                                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                     (coe
                                                                                                        v19)))
                                                                                               (coe
                                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                  (coe
                                                                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                     (coe
                                                                                                        v19))))))
                                                                                      (coe
                                                                                         (\ v22 ->
                                                                                            coe
                                                                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                                              (coe
                                                                                                 du_isT_2674
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Data.Bool.ListAction.du_all_18
                                                                                                    (coe
                                                                                                       (\ v23 ->
                                                                                                          coe
                                                                                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_992
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                  (coe
                                                                                                                     v16))
                                                                                                               (coe
                                                                                                                  v23))
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldAt_7380
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                  (coe
                                                                                                                     v16))
                                                                                                               (coe
                                                                                                                  v23))))
                                                                                                    (coe
                                                                                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                             (coe
                                                                                                                v19)))
                                                                                                       (coe
                                                                                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                          (coe
                                                                                                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                             (coe
                                                                                                                v19))))))
                                                                                              (coe
                                                                                                 (\ v23 ->
                                                                                                    coe
                                                                                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                                                      (coe
                                                                                                         du_got_2668
                                                                                                         (coe
                                                                                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_inPlace_7526
                                                                                                            (coe
                                                                                                               v0)
                                                                                                            (coe
                                                                                                               v1)
                                                                                                            (coe
                                                                                                               v2)
                                                                                                            (coe
                                                                                                               v3)
                                                                                                            (coe
                                                                                                               v10)
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
                                                                                                               (coe
                                                                                                                  v8))
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                  (coe
                                                                                                                     v19)))
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                  (coe
                                                                                                                     v19)))
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                               (coe
                                                                                                                  v16))
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                                                                            (coe
                                                                                                               addInt
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
                                                                                                                  (coe
                                                                                                                     v10))
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
                                                                                                                  (coe
                                                                                                                     v8)))))
                                                                                                      (coe
                                                                                                         (\ v24 ->
                                                                                                            coe
                                                                                                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                                                              (coe
                                                                                                                 C_constructor_2560
                                                                                                                 v11
                                                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                    (coe
                                                                                                                       v12))
                                                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                    (coe
                                                                                                                       v13))
                                                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                    (coe
                                                                                                                       v16))
                                                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                    (coe
                                                                                                                       v15))
                                                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                       (coe
                                                                                                                          v19)))
                                                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                       (coe
                                                                                                                          v19)))
                                                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                       (coe
                                                                                                                          v24)))
                                                                                                                 (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                                                                                    (coe
                                                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                                                                                       (coe
                                                                                                                          v24))))))))))))))))))))))))))))))
