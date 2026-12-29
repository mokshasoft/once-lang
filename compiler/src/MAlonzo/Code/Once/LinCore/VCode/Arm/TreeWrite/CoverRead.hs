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

module MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverRead where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Defs
d_Defs_22 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.LF
d_LF_26 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Tm
d_Tm_28 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.fieldsOf
d_fieldsOf_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fieldsOf_140 ~v0 ~v1 ~v2 = du_fieldsOf_140
du_fieldsOf_140 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_fieldsOf_140
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_fieldsOf_1068
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.isNil
d_isNil_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isNil_142 ~v0 ~v1 ~v2 = du_isNil_142
du_isNil_142 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isNil_142
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isNil_1094
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.isVar
d_isVar_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isVar_144 ~v0 ~v1 ~v2 = du_isVar_144
du_isVar_144 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isVar_144
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_992
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.kidsOf
d_kidsOf_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_146 v0 ~v1 ~v2 = du_kidsOf_146 v0
du_kidsOf_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_146 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.layIn
d_layIn_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_148 v0 ~v1 ~v2 = du_layIn_148 v0
du_layIn_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layIn_148 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.sameL
d_sameL_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_sameL_150 ~v0 ~v1 ~v2 = du_sameL_150
du_sameL_150 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_sameL_150
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sameL_1044
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Node.nodeOf
d_nodeOf_162 ::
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
d_nodeOf_162 v0 ~v1 ~v2 = du_nodeOf_162 v0
du_nodeOf_162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_nodeOf_162 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_nodeOf_1142
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Node.placed
d_placed_164 ::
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
d_placed_164 v0 ~v1 ~v2 = du_placed_164 v0
du_placed_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
du_placed_164 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_placed_1108
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.SV
d_SV_168 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ
d_Univ_216 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.cty
d_cty_220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_220 ~v0 ~v1 ~v2 = du_cty_220
du_cty_220 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_220
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.cts
d_cts_224 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_224 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.cts⊆
d_cts'8838'_226 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_226 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.keys
d_keys_228 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_228 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.lct
d_lct_230 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_230 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.nus
d_nus_232 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_232 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.obs
d_obs_234 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_234 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.ops
d_ops_236 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_236 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.tys
d_tys_238 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_238 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Univ.tys-cl
d_tys'45'cl_240 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_240 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.treeOf
d_treeOf_244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_treeOf_244 ~v0 ~v1 ~v2 = du_treeOf_244
du_treeOf_244 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_treeOf_244
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2784
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Lowering.fieldAt
d_fieldAt_364 ::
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
d_fieldAt_364 ~v0 ~v1 ~v2 = du_fieldAt_364
du_fieldAt_364 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fieldAt_364 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldAt_7380 v2 v3
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.TreeFold
d_TreeFold_425 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Lowering.TreeNames.flds
d_flds_1028 ::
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
d_flds_1028 ~v0 ~v1 ~v2 = du_flds_1028
du_flds_1028 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
du_flds_1028 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812 v2
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Lowering.TreeWrite.intoCopy
d_intoCopy_1476 ::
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
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_intoCopy_1476 v0 ~v1 v2 = du_intoCopy_1476 v0 v2
du_intoCopy_1476 ::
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
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_intoCopy_1476 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
      (coe v0) (coe v1) v2 v3 v4 v5 v9 v10 v11
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Lowering.TreeWrite.src
d_src_1510 ::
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
d_src_1510 ~v0 ~v1 ~v2 = du_src_1510
du_src_1510 ::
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
du_src_1510 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 v6 v7
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Lowering.TreeWrite.words
d_words_1514 ::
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
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_words_1514 ~v0 ~v1 ~v2 = du_words_1514
du_words_1514 ::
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
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_words_1514 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464 v4 v5
      v6
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.Flat
d_Flat_1844 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.wCT
d_wCT_1858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
d_wCT_1858 ~v0 ~v1 ~v2 = du_wCT_1858
du_wCT_1858 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_wCT_1858
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN
d_CovN_1864 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.c
d_c_1874 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1874 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_c_2514
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.cE
d_cE_1876 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_1876 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.fG
d_fG_1878 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_1878 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fG_2508
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.fr
d_fr_1880 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  Integer
d_fr_1880 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fr_2556
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.fs
d_fs_1882 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_1882 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fs_2522
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.fsE
d_fsE_1884 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_1884 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.is
d_is_1886 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_1886 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_is_2554
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.isE
d_isE_1888 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isE_1888 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.isP
d_isP_1890 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_1890 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.kE
d_kE_1892 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_1892 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.kidV
d_kidV_1894 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_1894 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.kids
d_kids_1896 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_1896 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.nilS
d_nilS_1898 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1898 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.nodeE
d_nodeE_1900 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_1900 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.nodeT
d_nodeT_1902 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_1902 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.nz
d_nz_1904 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_1904 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.ok
d_ok_1906 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_1906 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.p
d_p_1908 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  Integer
d_p_1908 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_p_2538
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.qs
d_qs_1910 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  [Integer]
d_qs_1910 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_qs_2540
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.sl
d_sl_1912 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_1912 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.tO
d_tO_1914 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_1914 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.wE
d_wE_1916 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_1916 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.y
d_y_1918 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_1918 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_y_2532
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CN.CovN.z
d_z_1920 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_1920 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_z_2512
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB
d_CovNB_1926 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.c
d_c_1940 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1940 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_c_2618
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.cE
d_cE_1942 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_1942 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.cpE
d_cpE_1944 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cpE_1944 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.fG
d_fG_1946 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_1946 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fG_2612
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.fr
d_fr_1948 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Integer
d_fr_1948 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fr_2660
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.fs
d_fs_1950 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_1950 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.fsE
d_fsE_1952 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_1952 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.is
d_is_1954 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_1954 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_is_2658
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.isP
d_isP_1956 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_1956 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.kE
d_kE_1958 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_1958 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.kidV
d_kidV_1960 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_1960 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.kids
d_kids_1962 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_1962 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.nilS
d_nilS_1964 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1964 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.nodeE
d_nodeE_1966 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_1966 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.nodeT
d_nodeT_1968 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_1968 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.nz
d_nz_1970 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_1970 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.ok
d_ok_1972 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_1972 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.p
d_p_1974 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Integer
d_p_1974 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.qs
d_qs_1976 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [Integer]
d_qs_1976 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.sl
d_sl_1978 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_1978 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.tO
d_tO_1980 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_1980 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.wE
d_wE_1982 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_1982 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.y
d_y_1984 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_1984 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_y_2636
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.CNB.CovNB.z
d_z_1986 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_1986 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_z_2616
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead._.VIns
d_VIns_1990 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR._.TreeNames.flds
d_flds_2064 ::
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
d_flds_2064 ~v0 ~v1 ~v2 ~v3 ~v4 = du_flds_2064
du_flds_2064 :: Integer -> Integer
du_flds_2064
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR._.TreeWrite.intoCopy
d_intoCopy_2098 ::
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
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_intoCopy_2098 v0 ~v1 v2 v3 v4 = du_intoCopy_2098 v0 v2 v3 v4
du_intoCopy_2098 ::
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
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_intoCopy_2098 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
      (coe v0) (coe v1) (coe v2) (coe v3) v4 v5 v9 v10 v11
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR._.TreeWrite.src
d_src_2132 ::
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
d_src_2132 ~v0 ~v1 ~v2 ~v3 ~v4 = du_src_2132
du_src_2132 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_src_2132 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 v4 v5
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR._.TreeWrite.words
d_words_2136 ::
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
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_words_2136 ~v0 ~v1 ~v2 ~v3 ~v4 = du_words_2136
du_words_2136 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_words_2136 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464 v2 v3
      v4
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR
d_CovR_2392 a0 a1 a2 a3 a4 a5 a6 = ()
data T_CovR_2392
  = C_constructor_2482 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 Integer
                       [Integer]
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.fG
d_fG_2440 ::
  T_CovR_2392 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2440 v0
  = case coe v0 of
      C_constructor_2482 v1 v3 v4 v6 v10 v13 v14 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.kids
d_kids_2442 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2442 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.z
d_z_2444 ::
  T_CovR_2392 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2444 v0
  = case coe v0 of
      C_constructor_2482 v1 v3 v4 v6 v10 v13 v14 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.c
d_c_2446 ::
  T_CovR_2392 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2446 v0
  = case coe v0 of
      C_constructor_2482 v1 v3 v4 v6 v10 v13 v14 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.sl
d_sl_2448 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2448 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.fs
d_fs_2450 ::
  T_CovR_2392 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2450 v0
  = case coe v0 of
      C_constructor_2482 v1 v3 v4 v6 v10 v13 v14 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.nodeE
d_nodeE_2452 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_2452 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.nz
d_nz_2454 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2454 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.ok
d_ok_2458 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2458 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.y
d_y_2460 ::
  T_CovR_2392 -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2460 v0
  = case coe v0 of
      C_constructor_2482 v1 v3 v4 v6 v10 v13 v14 -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.cE
d_cE_2462 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2462 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.fsE
d_fsE_2464 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2464 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.p
d_p_2466 :: T_CovR_2392 -> Integer
d_p_2466 v0
  = case coe v0 of
      C_constructor_2482 v1 v3 v4 v6 v10 v13 v14 -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.qs
d_qs_2468 :: T_CovR_2392 -> [Integer]
d_qs_2468 v0
  = case coe v0 of
      C_constructor_2482 v1 v3 v4 v6 v10 v13 v14 -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.tO
d_tO_2470 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2470 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.kE
d_kE_2472 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2472 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.wE
d_wE_2474 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2474 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.isP
d_isP_2476 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2476 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.kidV
d_kidV_2480 ::
  T_CovR_2392 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2480 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.ofN
d_ofN_2498 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  T_CovR_2392
d_ofN_2498 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
  = du_ofN_2498 v12
du_ofN_2498 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  T_CovR_2392
du_ofN_2498 v0
  = coe
      C_constructor_2482
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fG_2508
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_z_2512
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_c_2514
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fs_2522
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_y_2532
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_p_2538
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_qs_2540
         (coe v0))
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.ofNB
d_ofNB_2516 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  T_CovR_2392
d_ofNB_2516 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
  = du_ofNB_2516 v12
du_ofNB_2516 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  T_CovR_2392
du_ofNB_2516 v0
  = coe
      C_constructor_2482
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fG_2612
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_z_2616
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_c_2618
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_y_2636
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
         (coe v0))
      (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
         (coe v0))
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CopyCode
d_CopyCode_2526 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_CopyCode_2526
  = C_constructor_2546 [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
                       Integer
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CopyCode.is
d_is_2540 ::
  T_CopyCode_2526 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2540 v0
  = case coe v0 of
      C_constructor_2546 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CopyCode.fr
d_fr_2542 :: T_CopyCode_2526 -> Integer
d_fr_2542 v0
  = case coe v0 of
      C_constructor_2546 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CopyCode.cpE
d_cpE_2544 ::
  T_CopyCode_2526 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cpE_2544 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovCp
d_CovCp_2552 a0 a1 a2 a3 a4 a5 a6 = ()
data T_CovCp_2552 = C_constructor_2566 T_CovR_2392 T_CopyCode_2526
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovCp.rd
d_rd_2562 :: T_CovCp_2552 -> T_CovR_2392
d_rd_2562 v0
  = case coe v0 of
      C_constructor_2566 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovCp.cc
d_cc_2564 :: T_CovCp_2552 -> T_CopyCode_2526
d_cc_2564 v0
  = case coe v0 of
      C_constructor_2566 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.ofNBc
d_ofNBc_2582 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  T_CovCp_2552
d_ofNBc_2582 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
  = du_ofNBc_2582 v12
du_ofNBc_2582 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  T_CovCp_2552
du_ofNBc_2582 v0
  = coe
      C_constructor_2566 (coe du_ofNB_2516 (coe v0))
      (coe
         C_constructor_2546
         (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_is_2658
            (coe v0))
         (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fr_2660
            (coe v0)))
