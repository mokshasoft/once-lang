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

module MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB where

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
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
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

-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Defs
d_Defs_24 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.LF
d_LF_28 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.LF∙
d_LF'8729'_30 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_30 ~v0 ~v1 ~v2 = du_LF'8729'_30
du_LF'8729'_30 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_30
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Tm
d_Tm_32 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.lentOn
d_lentOn_34 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Bool
d_lentOn_34 ~v0 ~v1 ~v2 = du_lentOn_34
du_lentOn_34 :: Bool
du_lentOn_34
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.shapeF
d_shapeF_36 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_36 ~v0 ~v1 ~v2 = du_shapeF_36
du_shapeF_36 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_36
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.TreeFold
d_TreeFold_148 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.fieldsOf
d_fieldsOf_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fieldsOf_150 ~v0 ~v1 ~v2 = du_fieldsOf_150
du_fieldsOf_150 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_fieldsOf_150
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_fieldsOf_1068
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.isNil
d_isNil_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isNil_152 ~v0 ~v1 ~v2 = du_isNil_152
du_isNil_152 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isNil_152
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isNil_1094
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.isVar
d_isVar_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isVar_154 ~v0 ~v1 ~v2 = du_isVar_154
du_isVar_154 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isVar_154
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_992
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.kidsOf
d_kidsOf_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_156 v0 ~v1 ~v2 = du_kidsOf_156 v0
du_kidsOf_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
du_kidsOf_156 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.layIn
d_layIn_158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_158 v0 ~v1 ~v2 = du_layIn_158 v0
du_layIn_158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layIn_158 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.sameL
d_sameL_160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_sameL_160 ~v0 ~v1 ~v2 = du_sameL_160
du_sameL_160 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_sameL_160
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sameL_1044
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.treeFold?
d_treeFold'63'_164 ::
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
d_treeFold'63'_164 v0 ~v1 ~v2 = du_treeFold'63'_164 v0
du_treeFold'63'_164 ::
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
du_treeFold'63'_164 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_treeFold'63'_1160
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Node.nodeOf
d_nodeOf_174 ::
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
d_nodeOf_174 v0 ~v1 ~v2 = du_nodeOf_174 v0
du_nodeOf_174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840
du_nodeOf_174 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_nodeOf_1142
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Node.placed
d_placed_176 ::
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
d_placed_176 v0 ~v1 ~v2 = du_placed_176 v0
du_placed_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
du_placed_176 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_placed_1108
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.SV
d_SV_186 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.envOf
d_envOf_188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_envOf_188 ~v0 ~v1 ~v2 = du_envOf_188
du_envOf_188 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_envOf_188
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.normal
d_normal_190 ::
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
d_normal_190 v0 ~v1 ~v2 = du_normal_190 v0
du_normal_190 ::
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
du_normal_190 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ
d_Univ_234 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.cty
d_cty_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_238 ~v0 ~v1 ~v2 = du_cty_238
du_cty_238 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_238
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.In.CIn
d_CIn_260 ::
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
d_CIn_260 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.cts
d_cts_412 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_412 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.cts⊆
d_cts'8838'_414 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_414 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.keys
d_keys_416 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_416 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.lct
d_lct_418 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_418 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.nus
d_nus_420 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_420 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.obs
d_obs_422 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_422 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.ops
d_ops_424 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_424 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.tys
d_tys_426 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_426 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Univ.tys-cl
d_tys'45'cl_428 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_428 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.wsz
d_wsz_432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_432 ~v0 ~v1 ~v2 = du_wsz_432
du_wsz_432 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_432 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.VFun
d_VFun_436 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.VIns
d_VIns_440 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.VFun.blocks
d_blocks_444 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_444 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.VFun.entry
d_entry_446 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_446 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.VFun.frame
d_frame_448 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_448 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.VFun.name
d_name_450 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_450 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.VFun.params
d_params_452 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_452 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.VFun.retw
d_retw_454 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_454 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.genOf
d_genOf_512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool
d_genOf_512 ~v0 ~v1 ~v2 = du_genOf_512
du_genOf_512 ::
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool
du_genOf_512
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_genOf_2628
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.recGate
d_recGate_514 ::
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
d_recGate_514 v0 ~v1 ~v2 = du_recGate_514 v0
du_recGate_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_recGate_514 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recGate_2620
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.treeOf
d_treeOf_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_treeOf_516 ~v0 ~v1 ~v2 = du_treeOf_516
du_treeOf_516 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_treeOf_516
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2784
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.verdictOf
d_verdictOf_518 ::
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
d_verdictOf_518 v0 ~v1 ~v2 = du_verdictOf_518 v0
du_verdictOf_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854
du_verdictOf_518 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2594
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.walkOn
d_walkOn_520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_walkOn_520 v0 ~v1 ~v2 = du_walkOn_520 v0
du_walkOn_520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_walkOn_520 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2712
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.blockFun
d_blockFun_594 ::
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
d_blockFun_594 v0 ~v1 v2 = du_blockFun_594 v0 v2
du_blockFun_594 ::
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
du_blockFun_594 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_11972
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.fieldAt
d_fieldAt_640 ::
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
d_fieldAt_640 ~v0 ~v1 ~v2 = du_fieldAt_640
du_fieldAt_640 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fieldAt_640 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldAt_7380 v2 v3
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.lentArmOr
d_lentArmOr_680 ::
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
d_lentArmOr_680 v0 ~v1 v2 = du_lentArmOr_680 v0 v2
du_lentArmOr_680 ::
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
du_lentArmOr_680 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lentArmOr_6628
      (coe v0) (coe v1) v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.lentWalkArm?
d_lentWalkArm'63'_696 ::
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
d_lentWalkArm'63'_696 v0 ~v1 v2 = du_lentWalkArm'63'_696 v0 v2
du_lentWalkArm'63'_696 ::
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
du_lentWalkArm'63'_696 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentWalkArm'63'_6532
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.named
d_named_744 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_named_744 ~v0 ~v1 ~v2 = du_named_744
du_named_744 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_named_744 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_named_6462 v2 v3
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.treeFoldLoop
d_treeFoldLoop_878 ::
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
d_treeFoldLoop_878 v0 ~v1 v2 = du_treeFoldLoop_878 v0 v2
du_treeFoldLoop_878 ::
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
du_treeFoldLoop_878 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeFoldLoop_8238
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.TreeNames.flds
d_flds_1304 ::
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
d_flds_1304 ~v0 ~v1 ~v2 = du_flds_1304
du_flds_1304 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
du_flds_1304 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812 v2
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.TreeWrite.copyFun
d_copyFun_1738 ::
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
d_copyFun_1738 ~v0 ~v1 ~v2 = du_copyFun_1738
du_copyFun_1738 ::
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
du_copyFun_1738 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_copyFun_8012 v2 v3
      v4 v5 v6 v7 v8
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.TreeWrite.intoCopy
d_intoCopy_1752 ::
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
d_intoCopy_1752 v0 ~v1 v2 = du_intoCopy_1752 v0 v2
du_intoCopy_1752 ::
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
du_intoCopy_1752 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
      (coe v0) (coe v1) v2 v3 v4 v5 v9 v10 v11
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.TreeWrite.src
d_src_1786 ::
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
d_src_1786 ~v0 ~v1 ~v2 = du_src_1786
du_src_1786 ::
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
du_src_1786 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 v6 v7
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Lowering.TreeWrite.words
d_words_1790 ::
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
d_words_1790 ~v0 ~v1 ~v2 = du_words_1790
du_words_1790 ::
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
du_words_1790 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464 v4 v5
      v6
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.blockᴵ
d_block'7477'_2136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_block'7477'_2136 v0 ~v1 v2 = du_block'7477'_2136 v0 v2
du_block'7477'_2136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du_block'7477'_2136 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.d_block'7477'_2920 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Flat
d_Flat_2142 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.wCT
d_wCT_2156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
d_wCT_2156 ~v0 ~v1 ~v2 = du_wCT_2156
du_wCT_2156 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_wCT_2156
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.blockFun
d_blockFun_2176 ::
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
d_blockFun_2176 v0 ~v1 v2 v3 v4 = du_blockFun_2176 v0 v2 v3 v4
du_blockFun_2176 ::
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
du_blockFun_2176 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_11972
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.lentArmOr
d_lentArmOr_2178 ::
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
d_lentArmOr_2178 v0 ~v1 v2 v3 v4 = du_lentArmOr_2178 v0 v2 v3 v4
du_lentArmOr_2178 ::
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
du_lentArmOr_2178 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lentArmOr_6628
      (coe v0) (coe v1) (coe v2) (coe v3) v4 v5 v6 v7 v8 v9 v10 v12 v13
      v14
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.lentWalkArm?
d_lentWalkArm'63'_2182 ::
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
d_lentWalkArm'63'_2182 v0 ~v1 v2 v3 v4
  = du_lentWalkArm'63'_2182 v0 v2 v3 v4
du_lentWalkArm'63'_2182 ::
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
du_lentWalkArm'63'_2182 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lentWalkArm'63'_6532
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.named
d_named_2188 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_named_2188 ~v0 ~v1 ~v2 ~v3 ~v4 = du_named_2188
du_named_2188 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_named_2188
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_named_6462
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.treeFoldLoop
d_treeFoldLoop_2194 ::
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
d_treeFoldLoop_2194 v0 ~v1 v2 v3 v4
  = du_treeFoldLoop_2194 v0 v2 v3 v4
du_treeFoldLoop_2194 ::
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
du_treeFoldLoop_2194 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_treeFoldLoop_8238
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.TreeNames.flds
d_flds_2202 ::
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
d_flds_2202 ~v0 ~v1 ~v2 ~v3 ~v4 = du_flds_2202
du_flds_2202 :: Integer -> Integer
du_flds_2202
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.TreeWrite.copyFun
d_copyFun_2222 ::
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
d_copyFun_2222 ~v0 ~v1 ~v2 ~v3 ~v4 = du_copyFun_2222
du_copyFun_2222 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_copyFun_2222
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_copyFun_8012
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.TreeWrite.intoCopy
d_intoCopy_2236 ::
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
d_intoCopy_2236 v0 ~v1 v2 v3 v4 = du_intoCopy_2236 v0 v2 v3 v4
du_intoCopy_2236 ::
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
du_intoCopy_2236 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
      (coe v0) (coe v1) (coe v2) (coe v3) v4 v5 v9 v10 v11
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.TreeWrite.src
d_src_2270 ::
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
d_src_2270 ~v0 ~v1 ~v2 ~v3 ~v4 = du_src_2270
du_src_2270 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_src_2270 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 v4 v5
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.TreeWrite.words
d_words_2274 ::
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
d_words_2274 ~v0 ~v1 ~v2 ~v3 ~v4 = du_words_2274
du_words_2274 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_words_2274 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464 v2 v3
      v4
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.CIn
d_CIn_2528 ::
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
d_CIn_2528 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB
d_CovNB_2544 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
data T_CovNB_2544
  = C_constructor_2664 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 Integer
                       [Integer] [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
                       Integer
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.fG
d_fG_2612 ::
  T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2612 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.kids
d_kids_2614 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2614 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.z
d_z_2616 ::
  T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2616 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.c
d_c_2618 ::
  T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2618 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.nilS
d_nilS_2620 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2620 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.nodeT
d_nodeT_2622 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2622 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.sl
d_sl_2624 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2624 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.fs
d_fs_2626 ::
  T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2626 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.nodeE
d_nodeE_2628 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_2628 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.nz
d_nz_2630 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2630 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.ok
d_ok_2634 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2634 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.y
d_y_2636 ::
  T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2636 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.cE
d_cE_2638 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2638 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.fsE
d_fsE_2640 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2640 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.p
d_p_2642 :: T_CovNB_2544 -> Integer
d_p_2642 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.qs
d_qs_2644 :: T_CovNB_2544 -> [Integer]
d_qs_2644 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.tO
d_tO_2646 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2646 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.kE
d_kE_2648 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2648 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.wE
d_wE_2650 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2650 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.isP
d_isP_2652 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2652 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.kidV
d_kidV_2656 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2656 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.is
d_is_2658 ::
  T_CovNB_2544 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2658 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v22
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.fr
d_fr_2660 :: T_CovNB_2544 -> Integer
d_fr_2660 v0
  = case coe v0 of
      C_constructor_2664 v1 v3 v4 v8 v12 v15 v16 v22 v23 -> coe v23
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.CovNB.cpE
d_cpE_2662 ::
  T_CovNB_2544 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cpE_2662 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.loop-mapB
d_loop'45'mapB_2686 ::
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
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_loop'45'mapB_2686 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.c
d_c_2712 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2712 v0 ~v1 ~v2 = du_c_2712 v0
du_c_2712 ::
  T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_c_2712 v0 = coe d_c_2618 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.cE
d_cE_2714 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2714 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.cpE
d_cpE_2716 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cpE_2716 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.fG
d_fG_2718 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2718 v0 ~v1 ~v2 = du_fG_2718 v0
du_fG_2718 ::
  T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
du_fG_2718 v0 = coe d_fG_2612 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.fr
d_fr_2720 :: T_CovNB_2544 -> Integer -> [Integer] -> Integer
d_fr_2720 v0 ~v1 ~v2 = du_fr_2720 v0
du_fr_2720 :: T_CovNB_2544 -> Integer
du_fr_2720 v0 = coe d_fr_2660 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.fs
d_fs_2722 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2722 v0 ~v1 ~v2 = du_fs_2722 v0
du_fs_2722 ::
  T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
du_fs_2722 v0 = coe d_fs_2626 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.fsE
d_fsE_2724 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2724 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.is
d_is_2726 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2726 v0 ~v1 ~v2 = du_is_2726 v0
du_is_2726 ::
  T_CovNB_2544 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_is_2726 v0 = coe d_is_2658 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.isP
d_isP_2728 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2728 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.kE
d_kE_2730 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2730 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.kidV
d_kidV_2732 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2732 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.kids
d_kids_2734 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2734 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.nilS
d_nilS_2736 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2736 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.nodeE
d_nodeE_2738 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_2738 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.nodeT
d_nodeT_2740 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2740 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.nz
d_nz_2742 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2742 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.ok
d_ok_2744 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2744 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.p
d_p_2746 :: T_CovNB_2544 -> Integer -> [Integer] -> Integer
d_p_2746 v0 ~v1 ~v2 = du_p_2746 v0
du_p_2746 :: T_CovNB_2544 -> Integer
du_p_2746 v0 = coe d_p_2642 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.qs
d_qs_2748 :: T_CovNB_2544 -> Integer -> [Integer] -> [Integer]
d_qs_2748 v0 ~v1 ~v2 = du_qs_2748 v0
du_qs_2748 :: T_CovNB_2544 -> [Integer]
du_qs_2748 v0 = coe d_qs_2644 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.sl
d_sl_2750 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2750 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.tO
d_tO_2752 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2752 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.wE
d_wE_2754 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2754 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.y
d_y_2756 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2756 v0 ~v1 ~v2 = du_y_2756 v0
du_y_2756 ::
  T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_y_2756 v0 = coe d_y_2636 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._._.z
d_z_2758 ::
  T_CovNB_2544 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2758 v0 ~v1 ~v2 = du_z_2758 v0
du_z_2758 ::
  T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_z_2758 v0 = coe d_z_2616 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.got
d_got_2772 ::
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
d_got_2772 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_got_2772 v6
du_got_2772 ::
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_got_2772 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.isT
d_isT_2778 ::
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
d_isT_2778 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_isT_2778 v5
du_isT_2778 ::
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isT_2778 v0
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.eqL
d_eqL_2784 ::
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
d_eqL_2784 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_eqL_2784 v5 v6
du_eqL_2784 ::
  [Integer] ->
  [Integer] -> Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_eqL_2784 v0 v1
  = coe
      du_dec_2794
      (coe
         MAlonzo.Code.Data.List.Properties.du_'8801''45'dec_60
         (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796) (coe v0)
         (coe v1))
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.dec
d_dec_2794 ::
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
d_dec_2794 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_dec_2794 v7
du_dec_2794 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_dec_2794 v0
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
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.inR
d_inR_2802 ::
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
d_inR_2802 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_inR_2802 v5
du_inR_2802 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inR_2802 v0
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
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.∧-l
d_'8743''45'l_2812 ::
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
d_'8743''45'l_2812 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.covNB?
d_covNB'63'_2828 ::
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
  Maybe T_CovNB_2544
d_covNB'63'_2828 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 ~v13
  = du_covNB'63'_2828 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
du_covNB'63'_2828 ::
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
  Maybe T_CovNB_2544
du_covNB'63'_2828 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_got_2772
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
                 du_got_2772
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
                         du_isT_2778
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_sameL_1044
                            (coe v8) (coe v8)))
                      (coe
                         (\ v14 ->
                            coe
                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                              (coe
                                 du_inR_2802
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v13)))
                              (coe
                                 (\ v15 ->
                                    coe
                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                      (coe
                                         du_got_2772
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
                                                 du_isT_2778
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
                                                         du_isT_2778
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
                                                                 du_got_2772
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
                                                                         du_eqL_2784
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
                                                                                 du_isT_2778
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
                                                                                         du_isT_2778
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
                                                                                                 du_isT_2778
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
                                                                                                         du_got_2772
                                                                                                         (coe
                                                                                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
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
                                                                                                               MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                                                                            (coe
                                                                                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464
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
                                                                                                                     v16)))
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
                                                                                                                 C_constructor_2664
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
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.block-lent
d_block'45'lent_2896 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_block'45'lent_2896 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.κ
d_κ_2928 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
d_κ_2928 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 ~v8 ~v9 v10 ~v11 v12 ~v13
         ~v14 ~v15 ~v16 ~v17 ~v18 ~v19
  = du_κ_2928 v6 v7 v10 v12
du_κ_2928 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
du_κ_2928 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v0 v2 v1 v3
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.ps
d_ps_2930 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> [Integer]
d_ps_2930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19
  = du_ps_2930 v8
du_ps_2930 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> [Integer]
du_ps_2930 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.d_upTo_402
         (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v0)))
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.shut
d_shut_2932 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shut_2932 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.WA
d_WA_2936 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_WA_2936 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB._.go
d_go_2942 ::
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.T_TreeFold_840 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_2942 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB.block-mapB
d_block'45'mapB_2982 ::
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
  T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_block'45'mapB_2982 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.CoverB._.Key
d_Key_17969 a0 a1 a2 a3 = ()
