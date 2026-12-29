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

module MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.OpsB where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.All.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Ops
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.LF
d_LF_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.LTy
d_LTy_13 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Defs
d_Defs_24 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.LF∙
d_LF'8729'_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_28 ~v0 ~v1 ~v2 = du_LF'8729'_28
du_LF'8729'_28 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_28
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Tm
d_Tm_32 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.lentOn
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
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.shapeF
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
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.SV
d_SV_132 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.layIn
d_layIn_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layIn_176 v0 ~v1 ~v2 = du_layIn_176 v0
du_layIn_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layIn_176 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.treeFold?
d_treeFold'63'_180 ::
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
d_treeFold'63'_180 v0 ~v1 ~v2 = du_treeFold'63'_180 v0
du_treeFold'63'_180 ::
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
du_treeFold'63'_180 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_treeFold'63'_1160
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Flat
d_Flat_184 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ
d_Univ_214 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.allK
d_allK_218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_allK_218 ~v0 ~v1 ~v2 = du_allK_218
du_allK_218 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_allK_218
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.cty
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
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.In.AIn
d_AIn_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_AIn_234 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.In.BIn
d_BIn_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_BIn_238 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.cts
d_cts_394 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_394 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.cts⊆
d_cts'8838'_396 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_396 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.keys
d_keys_398 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_398 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.lct
d_lct_400 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_400 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.nus
d_nus_402 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_402 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.obs
d_obs_404 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_404 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.ops
d_ops_406 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_406 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.tys
d_tys_408 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_408 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Univ.tys-cl
d_tys'45'cl_410 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_410 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.wsz
d_wsz_420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_420 ~v0 ~v1 ~v2 = du_wsz_420
du_wsz_420 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_420 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.recGate
d_recGate_426 ::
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
d_recGate_426 v0 ~v1 ~v2 = du_recGate_426 v0
du_recGate_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_recGate_426 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recGate_2620
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.recOn
d_recOn_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_recOn_428 v0 ~v1 ~v2 = du_recOn_428 v0
du_recOn_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_recOn_428 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2632
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.walkOn
d_walkOn_432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_walkOn_432 v0 ~v1 ~v2 = du_walkOn_432 v0
du_walkOn_432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_walkOn_432 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2712
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.blockFun
d_blockFun_506 ::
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
d_blockFun_506 v0 ~v1 v2 = du_blockFun_506 v0 v2
du_blockFun_506 ::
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
du_blockFun_506 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_11972
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.TreeFold
d_TreeFold_517 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.readsF
d_readsF_690 ::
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
  [Integer] -> [Integer]
d_readsF_690 ~v0 ~v1 ~v2 = du_readsF_690
du_readsF_690 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [Integer] -> [Integer]
du_readsF_690 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_6774 v2 v3
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.recFns
d_recFns_694 ::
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
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_recFns_694 v0 ~v1 v2 = du_recFns_694 v0 v2
du_recFns_694 ::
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
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_recFns_694 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_recFns_10882
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.recMore
d_recMore_702 ::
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
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_recMore_702 ~v0 ~v1 ~v2 = du_recMore_702
du_recMore_702 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_recMore_702 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recMore_11046 v2
      v3
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.seqI
d_seqI_714 ::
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
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_seqI_714 ~v0 ~v1 ~v2 = du_seqI_714
du_seqI_714 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_seqI_714 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_seqI_3372 v2 v3
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeNames.t
d_t_1222 ::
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
d_t_1222 ~v0 ~v1 ~v2 = du_t_1222
du_t_1222 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer -> Integer
du_t_1222 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 v2
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.copyFun
d_copyFun_1650 ::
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
d_copyFun_1650 ~v0 ~v1 ~v2 = du_copyFun_1650
du_copyFun_1650 ::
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
du_copyFun_1650 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_copyFun_8012 v2 v3
      v4 v5 v6 v7 v8
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.intoCopy
d_intoCopy_1664 ::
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
d_intoCopy_1664 v0 ~v1 v2 = du_intoCopy_1664 v0 v2
du_intoCopy_1664 ::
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
du_intoCopy_1664 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
      (coe v0) (coe v1) v2 v3 v4 v5 v9 v10 v11
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.loads
d_loads_1668 ::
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
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_loads_1668 ~v0 ~v1 ~v2 = du_loads_1668
du_loads_1668 ::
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
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_1668 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_7460 v2 v3
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.m
d_m_1670 ::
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
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_m_1670 ~v0 ~v1 ~v2 = du_m_1670
du_m_1670 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_m_1670 v0 v1 v2 v3 v4 v5 v6
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 v2
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.missing
d_missing_1680 ::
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
  [Integer] -> [Integer] -> [Integer]
d_missing_1680 ~v0 ~v1 ~v2 = du_missing_1680
du_missing_1680 ::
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
  [Integer] -> [Integer] -> [Integer]
du_missing_1680 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_missing_7452 v7
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.off
d_off_1684 ::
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
d_off_1684 ~v0 ~v1 ~v2 = du_off_1684
du_off_1684 ::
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
du_off_1684 v0 v1 v2 v3 v4 v5 v6
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v3
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.pushAddr
d_pushAddr_1690 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pushAddr_1690 ~v0 ~v1 ~v2 = du_pushAddr_1690
du_pushAddr_1690 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pushAddr_1690 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564 v2
      v3 v7 v8 v9
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.pushAt
d_pushAt_1692 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pushAt_1692 ~v0 ~v1 ~v2 = du_pushAt_1692
du_pushAt_1692 ::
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
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pushAt_1692 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAt_7552 v2 v7
      v8 v9
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.put
d_put_1694 ::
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
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_put_1694 ~v0 ~v1 ~v2 = du_put_1694
du_put_1694 ::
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
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_put_1694 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_put_7472 v3 v7 v8
      v9 v10
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.words
d_words_1702 ::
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
d_words_1702 ~v0 ~v1 ~v2 = du_words_1702
du_words_1702 ::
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
du_words_1702 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464 v4 v5
      v6
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.afterL
d_afterL_1708 ::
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
d_afterL_1708 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 v8 v9 v10
  = du_afterL_1708 v5 v6 v8 v9 v10
du_afterL_1708 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_afterL_1708 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_afterL_6926
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.blocks
d_blocks_1710 ::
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
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1710 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_blocks_1710 v5 v6 v7 v8 v9 v10
du_blocks_1710 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_1710 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6992
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
            (coe (0 :: Integer)) (coe v0)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.endL
d_endL_1712 ::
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
d_endL_1712 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 v8 v9 v10
  = du_endL_1712 v5 v6 v8 v9 v10
du_endL_1712 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_endL_1712 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_6924
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.headL
d_headL_1714 ::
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
d_headL_1714 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_headL_1714
du_headL_1714 :: Integer
du_headL_1714
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_headL_6912
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.inLines
d_inLines_1716 ::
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
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inLines_1716 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_inLines_1716 v5 v6 v7 v8 v9 v10
du_inLines_1716 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inLines_1716 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_inLines_6932
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.leafL
d_leafL_1718 ::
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
d_leafL_1718 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 v8 v9 v10
  = du_leafL_1718 v5 v6 v8 v9 v10
du_leafL_1718 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_leafL_1718 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_leafL_6918
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.leavesN
d_leavesN_1720 ::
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
d_leavesN_1720 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_leavesN_1720
du_leavesN_1720 :: Integer
du_leavesN_1720
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_leavesN_6906
      (\ v0 v1 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.nextC
d_nextC_1722 ::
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
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_nextC_1722 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_nextC_1722 v5 v6 v7 v8 v9 v10
du_nextC_1722 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_nextC_1722 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_6990
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.nodeL
d_nodeL_1724 ::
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
d_nodeL_1724 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_nodeL_1724 v10
du_nodeL_1724 :: Integer -> Integer
du_nodeL_1724 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_6914
      (coe (0 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.popC
d_popC_1726 ::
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
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_popC_1726 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 v8 v9 v10
  = du_popC_1726 v5 v6 v8 v9 v10
du_popC_1726 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_popC_1726 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popC_6930
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
            (coe (0 :: Integer)) (coe v0)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.popL
d_popL_1728 ::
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
d_popL_1728 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 v8 v9 v10
  = du_popL_1728 v5 v6 v8 v9 v10
du_popL_1728 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_popL_1728 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_6920
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.stepC
d_stepC_1730 ::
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
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_stepC_1730 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_stepC_1730 v5 v6 v7 v8 v9 v10
du_stepC_1730 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_stepC_1730 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_stepC_6928
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.takeL
d_takeL_1732 ::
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
d_takeL_1732 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 v8 v9 v10
  = du_takeL_1732 v5 v6 v8 v9 v10
du_takeL_1732 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_takeL_1732 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_6922
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.takeN
d_takeN_1734 ::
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
d_takeN_1734 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_takeN_1734 v5
du_takeN_1734 :: Integer -> Integer
du_takeN_1734 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeN_6908
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.waitBs
d_waitBs_1736 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_waitBs_1736 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_waitBs_1736 v5 v6 v7 v8 v9 v10
du_waitBs_1736 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_waitBs_1736 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitBs_6980
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.waitC
d_waitC_1738 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_waitC_1738 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_waitC_1738 v5 v6 v7 v8 v9 v10
du_waitC_1738 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_waitC_1738 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitC_6970
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.waitL
d_waitL_1740 ::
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
d_waitL_1740 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_waitL_1740 v10
du_waitL_1740 :: Integer -> Integer
du_waitL_1740 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitL_6916
      (coe (0 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.waitsN
d_waitsN_1742 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  Integer
d_waitsN_1742 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_waitsN_1742 v8
du_waitsN_1742 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  Integer
du_waitsN_1742 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitsN_6896
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.Apart.blocks
d_blocks_1746 ::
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
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_blocks_1746 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_blocks_1746 v5 v6 v7 v8 v9 v10
du_blocks_1746 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_blocks_1746 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6960
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Lowering.TreeWrite.CopyD.Apart.waits
d_waits_1748 ::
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
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_waits_1748 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_waits_1748 v5 v6 v7 v8 v9 v10
du_waits_1748 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_waits_1748 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waits_6950
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v11 v12 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v11))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v11)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v12))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v11 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v11))))
      (coe v3)
      (\ v11 v12 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
      v6 v7 v9 v10
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.VBlock
d_VBlock_2034 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.VCode
d_VCode_2038 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.VIns
d_VIns_2040 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.VBlock.body
d_body_2050 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_2050 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.VBlock.params
d_params_2052 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_2052 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.BSig
d_BSig_2073 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.Key
d_Key_2075 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB
d_CovNB_2132 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.c
d_c_2146 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2146 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_c_2618
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.cE
d_cE_2148 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2148 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.cpE
d_cpE_2150 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cpE_2150 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.fG
d_fG_2152 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2152 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fG_2612
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.fr
d_fr_2154 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Integer
d_fr_2154 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fr_2660
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.fs
d_fs_2156 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2156 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.fsE
d_fsE_2158 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2158 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.is
d_is_2160 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2160 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_is_2658
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.isP
d_isP_2162 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2162 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.kE
d_kE_2164 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2164 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.kidV
d_kidV_2166 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2166 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.kids
d_kids_2168 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2168 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.nilS
d_nilS_2170 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2170 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.nodeE
d_nodeE_2172 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_2172 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.nodeT
d_nodeT_2174 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2174 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.nz
d_nz_2176 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2176 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.ok
d_ok_2178 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2178 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.p
d_p_2180 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Integer
d_p_2180 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.qs
d_qs_2182 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [Integer]
d_qs_2182 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.sl
d_sl_2184 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2184 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.tO
d_tO_2186 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2186 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.wE
d_wE_2188 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2188 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.y
d_y_2190 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2190 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_y_2636
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.CNB.CovNB.z
d_z_2192 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2192 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_z_2616
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB._.TWO.OI
d_OI_2198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()
d_OI_2198 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.blockFun
d_blockFun_2248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_blockFun_2248 v0 ~v1 v2 ~v3 v4 v5 ~v6
  = du_blockFun_2248 v0 v2 v4 v5
du_blockFun_2248 ::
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
du_blockFun_2248 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_blockFun_11972
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.readsF
d_readsF_2252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [Integer] -> [Integer]
d_readsF_2252 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_readsF_2252
du_readsF_2252 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [Integer] -> [Integer]
du_readsF_2252
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_6774
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.recFns
d_recFns_2254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_recFns_2254 v0 ~v1 v2 ~v3 v4 v5 ~v6 = du_recFns_2254 v0 v2 v4 v5
du_recFns_2254 ::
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
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_recFns_2254 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_recFns_10882
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.recMore
d_recMore_2258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_recMore_2258 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_recMore_2258
du_recMore_2258 ::
  Integer ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_recMore_2258
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recMore_11046
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.seqI
d_seqI_2260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_seqI_2260 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_seqI_2260
du_seqI_2260 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_seqI_2260
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_seqI_3372
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeNames.t
d_t_2276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer -> Integer
d_t_2276 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_t_2276
du_t_2276 :: Integer -> Integer
du_t_2276
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.copyFun
d_copyFun_2290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_copyFun_2290 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_copyFun_2290
du_copyFun_2290 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_copyFun_2290
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_copyFun_8012
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.intoCopy
d_intoCopy_2304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_intoCopy_2304 v0 ~v1 v2 ~v3 v4 v5 ~v6
  = du_intoCopy_2304 v0 v2 v4 v5
du_intoCopy_2304 ::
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
du_intoCopy_2304 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
      (coe v0) (coe v1) (coe v2) (coe v3) v4 v5 v9 v10 v11
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.loads
d_loads_2308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_loads_2308 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_loads_2308
du_loads_2308 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_2308 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_7460 v0 v1
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.m
d_m_2310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_m_2310 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_m_2310
du_m_2310 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_m_2310 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 v0
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.missing
d_missing_2320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer] -> [Integer]
d_missing_2320 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_missing_2320
du_missing_2320 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer] -> [Integer]
du_missing_2320 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_missing_7452 v5
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.off
d_off_2324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_off_2324 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_off_2324
du_off_2324 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_off_2324 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.pushAddr
d_pushAddr_2330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pushAddr_2330 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_pushAddr_2330
du_pushAddr_2330 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pushAddr_2330 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564 v0
      v1 v5 v6 v7
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.pushAt
d_pushAt_2332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pushAt_2332 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_pushAt_2332
du_pushAt_2332 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pushAt_2332 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAt_7552 v0 v5
      v6 v7
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.put
d_put_2334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_put_2334 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_put_2334
du_put_2334 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_put_2334 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_put_7472 v1 v5 v6
      v7 v8
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.words
d_words_2342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_words_2342 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_words_2342
du_words_2342 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_words_2342 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464 v2 v3
      v4
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.afterL
d_afterL_2348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_afterL_2348 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 v12
  = du_afterL_2348 v7 v8 v10 v11 v12
du_afterL_2348 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_afterL_2348 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_afterL_6926
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.blocks
d_blocks_2350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_2350 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_blocks_2350 v7 v8 v9 v10 v11 v12
du_blocks_2350 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_2350 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6992
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
            (coe (0 :: Integer)) (coe v0)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.endL
d_endL_2352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_endL_2352 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 v12
  = du_endL_2352 v7 v8 v10 v11 v12
du_endL_2352 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_endL_2352 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_6924
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.headL
d_headL_2354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_headL_2354 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_headL_2354
du_headL_2354 :: Integer
du_headL_2354
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_headL_6912
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.inLines
d_inLines_2356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inLines_2356 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_inLines_2356 v7 v8 v9 v10 v11 v12
du_inLines_2356 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inLines_2356 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_inLines_6932
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.leafL
d_leafL_2358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_leafL_2358 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 v12
  = du_leafL_2358 v7 v8 v10 v11 v12
du_leafL_2358 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_leafL_2358 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_leafL_6918
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.leavesN
d_leavesN_2360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_leavesN_2360 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12
  = du_leavesN_2360
du_leavesN_2360 :: Integer
du_leavesN_2360
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_leavesN_6906
      (\ v0 v1 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.nextC
d_nextC_2362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_nextC_2362 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_nextC_2362 v7 v8 v9 v10 v11 v12
du_nextC_2362 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_nextC_2362 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_6990
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.nodeL
d_nodeL_2364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_nodeL_2364 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
  = du_nodeL_2364 v12
du_nodeL_2364 :: Integer -> Integer
du_nodeL_2364 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_6914
      (coe (0 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.popC
d_popC_2366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_popC_2366 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 v12
  = du_popC_2366 v7 v8 v10 v11 v12
du_popC_2366 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_popC_2366 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popC_6930
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
            (coe (0 :: Integer)) (coe v0)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.popL
d_popL_2368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_popL_2368 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 v12
  = du_popL_2368 v7 v8 v10 v11 v12
du_popL_2368 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_popL_2368 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_6920
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.stepC
d_stepC_2370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_stepC_2370 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_stepC_2370 v7 v8 v9 v10 v11 v12
du_stepC_2370 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_stepC_2370 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_stepC_6928
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.takeL
d_takeL_2372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_takeL_2372 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 v12
  = du_takeL_2372 v7 v8 v10 v11 v12
du_takeL_2372 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_takeL_2372 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_6922
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.takeN
d_takeN_2374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_takeN_2374 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_takeN_2374 v7
du_takeN_2374 :: Integer -> Integer
du_takeN_2374 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeN_6908
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.waitBs
d_waitBs_2376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_waitBs_2376 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_waitBs_2376 v7 v8 v9 v10 v11 v12
du_waitBs_2376 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_waitBs_2376 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitBs_6980
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.waitC
d_waitC_2378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_waitC_2378 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_waitC_2378 v7 v8 v9 v10 v11 v12
du_waitC_2378 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_waitC_2378 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitC_6970
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.waitL
d_waitL_2380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_waitL_2380 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
  = du_waitL_2380 v12
du_waitL_2380 :: Integer -> Integer
du_waitL_2380 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitL_6916
      (coe (0 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.waitsN
d_waitsN_2382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  Integer
d_waitsN_2382 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
  = du_waitsN_2382 v10
du_waitsN_2382 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  Integer
du_waitsN_2382 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitsN_6896
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.Apart.blocks
d_blocks_2386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_blocks_2386 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_blocks_2386 v7 v8 v9 v10 v11 v12
du_blocks_2386 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_blocks_2386 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6960
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TreeWrite.CopyD.Apart.waits
d_waits_2388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_waits_2388 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_waits_2388 v7 v8 v9 v10 v11 v12
du_waits_2388 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_waits_2388 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waits_6950
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v11 v12 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v11))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v11)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v12))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v11 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v11))))
      (coe v3)
      (\ v11 v12 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
      v6 v7 v9 v10
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.OkM
d_OkM_2596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_OkM_2596 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.OpsV
d_OpsV_2598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> ()
d_OpsV_2598 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.OkV
d_OkV_2604 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.RunOK
d_RunOK_2606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_RunOK_2606 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.OI
d_OI_2656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()
d_OI_2656 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB
d_CovNB_2686 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.c
d_c_2694 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2694 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_c_2618
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.cE
d_cE_2696 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2696 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.cpE
d_cpE_2698 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cpE_2698 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.fG
d_fG_2700 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2700 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fG_2612
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.fr
d_fr_2702 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Integer
d_fr_2702 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fr_2660
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.fs
d_fs_2704 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2704 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.fsE
d_fsE_2706 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2706 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.is
d_is_2708 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2708 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_is_2658
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.isP
d_isP_2710 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2710 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.kE
d_kE_2712 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2712 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.kidV
d_kidV_2714 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2714 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.kids
d_kids_2716 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2716 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.nilS
d_nilS_2718 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2718 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.nodeE
d_nodeE_2720 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_2720 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.nodeT
d_nodeT_2722 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2722 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.nz
d_nz_2724 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2724 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.ok
d_ok_2726 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2726 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.p
d_p_2728 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Integer
d_p_2728 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.qs
d_qs_2730 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [Integer]
d_qs_2730 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.sl
d_sl_2732 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2732 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.tO
d_tO_2734 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2734 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.wE
d_wE_2736 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2736 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.y
d_y_2738 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2738 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_y_2636
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.CovNB.z
d_z_2740 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2740 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_z_2616
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.AIn
d_AIn_2744 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d_AIn_2744 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.AllC
d_AllC_2748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_AllC_2748 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.AllF
d_AllF_2750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()
d_AllF_2750 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.∧-l
d_'8743''45'l_2756 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_2756 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.okv-of
d_okv'45'of_2766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512
d_okv'45'of_2766 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 ~v11
  = du_okv'45'of_2766 v8 v10
du_okv'45'of_2766 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512
du_okv'45'of_2766 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe seq (coe v2) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.lay-okS
d_lay'45'okS_2780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512
d_lay'45'okS_2780 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 ~v10
  = du_lay'45'okS_2780 v7 v9
du_lay'45'okS_2780 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512
du_lay'45'okS_2780 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.C_ok'45'var_1546
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.C_ok'45'unit_1514
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.C_ok'45'var_1546
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v6 v7
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.C_ok'45'pair_1524
                    (coe du_lay'45'okS_2780 (coe v6) (coe v4))
                    (coe du_lay'45'okS_2780 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.allC-seqI
d_allC'45'seqI_2800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny -> AgdaAny
d_allC'45'seqI_2800 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10
  = du_allC'45'seqI_2800 v7 v9 v10
du_allC'45'seqI_2800 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny -> AgdaAny
du_allC'45'seqI_2800 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                    (coe du_allC'45'seqI_2800 (coe v4) (coe v8) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.copyFun
d_copyFun_2836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_copyFun_2836 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_copyFun_2836 v7 v8 v9 v10 v11
du_copyFun_2836 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_copyFun_2836 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_copyFun_8012
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.intoCopy
d_intoCopy_2838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_intoCopy_2838 v0 ~v1 v2 ~v3 v4 v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12
  = du_intoCopy_2838 v0 v2 v4 v5 v7 v8
du_intoCopy_2838 ::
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
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_intoCopy_2838 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.loads
d_loads_2842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_loads_2842 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12
  = du_loads_2842 v7 v8
du_loads_2842 ::
  Integer ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_loads_2842 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_7460
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.m
d_m_2844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_m_2844 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_m_2844 v7
du_m_2844 :: Integer -> Integer
du_m_2844 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.missing
d_missing_2846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] -> [Integer] -> [Integer]
d_missing_2846 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12
  = du_missing_2846
du_missing_2846 :: [Integer] -> [Integer] -> [Integer]
du_missing_2846
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_missing_7452
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.off
d_off_2848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_off_2848 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
  = du_off_2848 v8
du_off_2848 :: Integer -> Integer -> Integer
du_off_2848 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.pushAddr
d_pushAddr_2850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pushAddr_2850 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11
                ~v12
  = du_pushAddr_2850 v7 v8
du_pushAddr_2850 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pushAddr_2850 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.pushAt
d_pushAt_2852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pushAt_2852 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_pushAt_2852 v7
du_pushAt_2852 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pushAt_2852 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAt_7552
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.put
d_put_2854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_put_2854 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
  = du_put_2854 v8
du_put_2854 ::
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_put_2854 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_put_7472 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.words
d_words_2858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_words_2858 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11 ~v12
  = du_words_2858 v9 v10 v11
du_words_2858 ::
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_words_2858 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.afterL
d_afterL_2862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_afterL_2862 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12
              v13
  = du_afterL_2862 v7 v8 v10 v11 v13
du_afterL_2862 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_afterL_2862 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_afterL_6926
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.blocks
d_blocks_2864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_2864 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12 v13
  = du_blocks_2864 v7 v8 v9 v10 v11 v13
du_blocks_2864 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_2864 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6992
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
            (coe (0 :: Integer)) (coe v0)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.endL
d_endL_2866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_endL_2866 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12 v13
  = du_endL_2866 v7 v8 v10 v11 v13
du_endL_2866 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_endL_2866 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_6924
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.headL
d_headL_2868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_headL_2868 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_headL_2868
du_headL_2868 :: Integer
du_headL_2868
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_headL_6912
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.inLines
d_inLines_2870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inLines_2870 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
               v13
  = du_inLines_2870 v7 v8 v9 v10 v11 v13
du_inLines_2870 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inLines_2870 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_inLines_6932
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.leafL
d_leafL_2872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_leafL_2872 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12 v13
  = du_leafL_2872 v7 v8 v10 v11 v13
du_leafL_2872 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_leafL_2872 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_leafL_6918
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.leavesN
d_leavesN_2874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_leavesN_2874 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12 ~v13
  = du_leavesN_2874
du_leavesN_2874 :: Integer
du_leavesN_2874
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_leavesN_6906
      (\ v0 v1 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.nextC
d_nextC_2876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_nextC_2876 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12 v13
  = du_nextC_2876 v7 v8 v9 v10 v11 v13
du_nextC_2876 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_nextC_2876 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_6990
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.nodeL
d_nodeL_2878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_nodeL_2878 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             v13
  = du_nodeL_2878 v13
du_nodeL_2878 :: Integer -> Integer
du_nodeL_2878 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_6914
      (coe (0 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.popC
d_popC_2880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_popC_2880 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12 v13
  = du_popC_2880 v7 v8 v10 v11 v13
du_popC_2880 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_popC_2880 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popC_6930
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
            (coe (0 :: Integer)) (coe v0)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.popL
d_popL_2882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_popL_2882 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12 v13
  = du_popL_2882 v7 v8 v10 v11 v13
du_popL_2882 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_popL_2882 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_6920
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.stepC
d_stepC_2884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_stepC_2884 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12 v13
  = du_stepC_2884 v7 v8 v9 v10 v11 v13
du_stepC_2884 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_stepC_2884 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_stepC_6928
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.takeL
d_takeL_2886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_takeL_2886 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12 v13
  = du_takeL_2886 v7 v8 v10 v11 v13
du_takeL_2886 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_takeL_2886 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_6922
      (coe (0 :: Integer)) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v5 v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                          (coe v5))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe v2)
      (\ v5 v6 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.takeN
d_takeN_2888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_takeN_2888 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_takeN_2888 v7
du_takeN_2888 :: Integer -> Integer
du_takeN_2888 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeN_6908
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.waitBs
d_waitBs_2890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_waitBs_2890 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12 v13
  = du_waitBs_2890 v7 v8 v9 v10 v11 v13
du_waitBs_2890 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_waitBs_2890 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitBs_6980
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.waitC
d_waitC_2892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_waitC_2892 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12 v13
  = du_waitC_2892 v7 v8 v9 v10 v11 v13
du_waitC_2892 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_waitC_2892 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitC_6970
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.waitL
d_waitL_2894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> Integer
d_waitL_2894 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             v13
  = du_waitL_2894 v13
du_waitL_2894 :: Integer -> Integer
du_waitL_2894 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitL_6916
      (coe (0 :: Integer)) (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.waitsN
d_waitsN_2896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  Integer
d_waitsN_2896 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
              ~v13
  = du_waitsN_2896 v10
du_waitsN_2896 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  Integer
du_waitsN_2896 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitsN_6896
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.Apart.blocks
d_blocks_2900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_blocks_2900 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12 v13
  = du_blocks_2900 v7 v8 v9 v10 v11 v13
du_blocks_2900 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_blocks_2900 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6960
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v6))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v6 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v6))))
      (coe v3)
      (\ v6 v7 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.CopyD.Apart.waits
d_waits_2902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_waits_2902 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12 v13
  = du_waits_2902 v7 v8 v9 v10 v11 v13
du_waits_2902 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_waits_2902 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waits_6950
      (coe v0) (coe (0 :: Integer)) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe
            (\ v11 v12 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v11))))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v11)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                    (coe v12))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
            (coe v0) (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
      (coe
         (\ v11 ->
            coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                          (coe v2))))
                 (coe v11))))
      (coe v3)
      (\ v11 v12 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
      v6 v7 v9 v10
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.t
d_t_2908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_t_2908 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_t_2908 v7
du_t_2908 :: Integer -> Integer
du_t_2908 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.ldW
d_ldW_2910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_ldW_2910 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 v11 ~v12 v13
           v14
  = du_ldW_2910 v7 v8 v11 v13 v14
du_ldW_2910 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_ldW_2910 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
         (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v2)
               (coe v3))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v3)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
         (coe v4))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.afterL
d_afterL_2918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_afterL_2918 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12
  = du_afterL_2918 v7 v8 v10 v11
du_afterL_2918 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_afterL_2918 v0 v1 v2 v3
  = let v4 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_afterL_6926
         (coe (0 :: Integer)) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v5 v6 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                             (coe v5))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v6))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                  (coe (0 :: Integer)))))
         (coe v2)
         (\ v5 v6 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.blocks
d_blocks_2920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_2920 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_blocks_2920 v7 v8 v9 v10 v11
du_blocks_2920 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  (Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_blocks_2920 v0 v1 v2 v3 v4
  = let v5 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6992
         (coe v0) (coe (0 :: Integer)) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v6 v7 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v6))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v7))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            (\ v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v2))))
                    (coe v6))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)) (coe v0)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                  (coe (0 :: Integer)))))
         (coe v3)
         (\ v6 v7 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.endL
d_endL_2922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_endL_2922 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12
  = du_endL_2922 v7 v8 v10 v11
du_endL_2922 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_endL_2922 v0 v1 v2 v3
  = let v4 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_endL_6924
         (coe (0 :: Integer)) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v5 v6 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                             (coe v5))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v6))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                  (coe (0 :: Integer)))))
         (coe v2)
         (\ v5 v6 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.headL
d_headL_2924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_headL_2924 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_headL_2924
du_headL_2924 :: Integer
du_headL_2924
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_headL_6912
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.inLines
d_inLines_2926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inLines_2926 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_inLines_2926 v7 v8 v9 v10 v11
du_inLines_2926 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inLines_2926 v0 v1 v2 v3 v4
  = let v5 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_inLines_6932
         (coe v0) (coe (0 :: Integer)) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v6 v7 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v6))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v7))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            (\ v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v2))))
                    (coe v6))))
         (coe v3)
         (\ v6 v7 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.leafL
d_leafL_2928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_leafL_2928 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12
  = du_leafL_2928 v7 v8 v10 v11
du_leafL_2928 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_leafL_2928 v0 v1 v2 v3
  = let v4 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_leafL_6918
         (coe (0 :: Integer)) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v5 v6 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                             (coe v5))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v6))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe v2))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.leavesN
d_leavesN_2930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_leavesN_2930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12
  = du_leavesN_2930
du_leavesN_2930 :: Integer
du_leavesN_2930
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_leavesN_6906
      (\ v0 v1 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.nextC
d_nextC_2932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_nextC_2932 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_nextC_2932 v7 v8 v9 v10 v11
du_nextC_2932 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_nextC_2932 v0 v1 v2 v3 v4
  = let v5 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_6990
         (coe v0) (coe (0 :: Integer)) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v6 v7 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v6))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v7))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            (\ v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v2))))
                    (coe v6))))
         (coe v3)
         (\ v6 v7 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.nodeL
d_nodeL_2934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_nodeL_2934 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_nodeL_2934
du_nodeL_2934 :: Integer
du_nodeL_2934
  = let v0 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_6914
         (coe (0 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.popC
d_popC_2936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_popC_2936 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12
  = du_popC_2936 v7 v8 v10 v11
du_popC_2936 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_popC_2936 v0 v1 v2 v3
  = let v4 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popC_6930
         (coe (0 :: Integer)) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v5 v6 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                             (coe v5))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v6))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)) (coe v0)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                  (coe (0 :: Integer)))))
         (coe v2)
         (\ v5 v6 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.popL
d_popL_2938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_popL_2938 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12
  = du_popL_2938 v7 v8 v10 v11
du_popL_2938 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_popL_2938 v0 v1 v2 v3
  = let v4 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popL_6920
         (coe (0 :: Integer)) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v5 v6 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                             (coe v5))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v6))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe v2)
         (\ v5 v6 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.stepC
d_stepC_2940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_stepC_2940 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_stepC_2940 v7 v8 v9 v10 v11
du_stepC_2940 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_stepC_2940 v0 v1 v2 v3 v4
  = let v5 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_stepC_6928
         (coe v0) (coe (0 :: Integer)) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v6 v7 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v6))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v7))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            (\ v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v2))))
                    (coe v6))))
         (coe v3)
         (\ v6 v7 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.takeL
d_takeL_2942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_takeL_2942 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 v10 v11 ~v12
  = du_takeL_2942 v7 v8 v10 v11
du_takeL_2942 ::
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_takeL_2942 v0 v1 v2 v3
  = let v4 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeL_6922
         (coe (0 :: Integer)) (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v5 v6 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v3)
                             (coe v5))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v6))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe v2)
         (\ v5 v6 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.takeN
d_takeN_2944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_takeN_2944 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_takeN_2944 v7
du_takeN_2944 :: Integer -> Integer
du_takeN_2944 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_takeN_6908
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
               (coe (0 :: Integer)))))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.waitBs
d_waitBs_2946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_waitBs_2946 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_waitBs_2946 v7 v8 v9 v10 v11
du_waitBs_2946 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_waitBs_2946 v0 v1 v2 v3 v4
  = let v5 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitBs_6980
         (coe v0) (coe (0 :: Integer)) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v6 v7 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v6))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v7))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            (\ v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v2))))
                    (coe v6))))
         (coe v3)
         (\ v6 v7 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.waitC
d_waitC_2948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_waitC_2948 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_waitC_2948 v7 v8 v9 v10 v11
du_waitC_2948 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_waitC_2948 v0 v1 v2 v3 v4
  = let v5 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitC_6970
         (coe v0) (coe (0 :: Integer)) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v6 v7 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v6))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v7))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            (\ v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v2))))
                    (coe v6))))
         (coe v3)
         (\ v6 v7 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.waitL
d_waitL_2950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> Integer
d_waitL_2950 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_waitL_2950
du_waitL_2950 :: Integer
du_waitL_2950
  = let v0 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitL_6916
         (coe (0 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.waitsN
d_waitsN_2952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  Integer
d_waitsN_2952 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
  = du_waitsN_2952 v10
du_waitsN_2952 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_Waiting_6856 ->
  Integer
du_waitsN_2952 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitsN_6896
      (coe v0)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.Apart.blocks
d_blocks_2956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_blocks_2956 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_blocks_2956 v7 v8 v9 v10 v11
du_blocks_2956 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_blocks_2956 v0 v1 v2 v3 v4
  = let v5 = 1 :: Integer in
    coe
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6960
         (coe v0) (coe (0 :: Integer)) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
            (coe
               (\ v6 v7 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v6))))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                       (coe v7))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
               (coe v0) (coe v1)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
         (coe
            (\ v6 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                             (coe v2))))
                    (coe v6))))
         (coe v3)
         (\ v6 v7 ->
            coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.W.Apart.waits
d_waits_2958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_waits_2958 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
  = du_waits_2958 v7 v8 v9 v10 v11
du_waits_2958 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_waits_2958 v0 v1 v2 v3 v4
  = let v5 = 1 :: Integer in
    coe
      (\ v6 v7 v8 v9 v10 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waits_6950
           (coe v0) (coe (0 :: Integer)) (coe v5)
           (coe
              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
              (coe
                 (\ v11 v12 ->
                    coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                         (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                               (coe v11))))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v11)
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0)))
                         (coe v12))))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
                 (coe v0) (coe v1)
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
           (coe
              (\ v11 ->
                 coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1 v2))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v0)
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v1
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438 (coe v4)
                               (coe v2))))
                      (coe v11))))
           (coe v3)
           (\ v11 v12 ->
              coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
           v6 v7 v9 v10)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.words-ok
d_words'45'ok_2962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_words'45'ok_2962 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11
                   v12
  = du_words'45'ok_2962 v9 v10 v11 v12
du_words'45'ok_2962 ::
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_words'45'ok_2962 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Ops.du_words'45'ok_3020
      (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v4 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_kid_7432 (coe v0)
                 (coe v1) (coe v4)))
         (coe
            MAlonzo.Code.Data.List.Base.d_upTo_402
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.lds
d_lds_2968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_lds_2968 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           v13
  = du_lds_2968 v13
du_lds_2968 ::
  [Integer] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_lds_2968 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe du_lds_2968 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.into-ok
d_into'45'ok_2986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_into'45'ok_2986 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                  v15 v16 ~v17 ~v18 ~v19
  = du_into'45'ok_2986
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
du_into'45'ok_2986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_into'45'ok_2986 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                   v14 v15 v16
  = case coe v14 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v17 v18
        -> case coe v17 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v19 v20
               -> case coe v16 of
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v23 v24
                      -> coe
                           du_at_3020 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                           (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                           (coe v13) (coe v20) (coe v18) (coe v24)
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_svCE_5868 (coe v0)
                              (coe v2) (coe v4) (coe v5) (coe v20)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envF_6768
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
                                    (coe v7)))
                              (coe v15))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Ops.d_svCE'45'ok_2500
                              (coe v0) (coe v2) (coe v3) (coe v4) (coe v5) (coe v20) (coe v23)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_envF_6768
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
                                    (coe v7)))
                              (coe v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._.at
d_at_3020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_at_3020 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ~v14 v15
          v16 ~v17 ~v18 v19 ~v20 ~v21 ~v22 v23 v24 ~v25
  = du_at_3020
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15 v16 v19 v23 v24
du_at_3020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_at_3020 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18
  = case coe v17 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v19
        -> case coe v19 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v20 v21
               -> case coe v21 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v22 v23
                      -> case coe v22 of
                           (:) v24 v25
                             -> coe
                                  seq (coe v25)
                                  (coe
                                     du_bm_3042 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v11) (coe v12) (coe v13) (coe v14) (coe v15) (coe v16)
                                     (coe v20) (coe v23) (coe v18)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_intoCopy_7534
                                        (coe v0) (coe v2) (coe v4) (coe v5) (coe v7) (coe v8)
                                        (coe
                                           MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v13)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_6774
                                              (coe v14)
                                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                        (coe v15) (coe v23)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB._._.bm
d_bm_3042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_bm_3042 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 ~v14 v15
          v16 ~v17 ~v18 v19 ~v20 ~v21 ~v22 v23 ~v24 v25 v26 ~v27 v28 ~v29
          ~v30
  = du_bm_3042
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15 v16 v19 v23 v25
      v26 v28
du_bm_3042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_bm_3042 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18 v19 v20
  = case coe v20 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v21
        -> case coe v21 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v22 v23
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_loads_7460 v7 v8
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_missing_7452 v13
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_6774
                             (coe v14) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                    (coe
                       du_lds_2968
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_missing_7452 v13
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_6774
                             (coe v14) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                    (coe
                       MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                       (coe v17) (coe v19)
                       (coe
                          MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                          (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                          (coe
                             du_into'45'ok_2986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                             (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                             (coe v12)
                             (coe
                                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v13)
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsF_6774
                                   (coe v14) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                             (coe v15) (coe v18) (coe v16))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.push-ok
d_push'45'ok_3070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  AgdaAny -> AgdaAny
d_push'45'ok_3070 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 ~v13 v14 ~v15 v16
  = du_push'45'ok_3070 v14 v16
du_push'45'ok_3070 :: Integer -> AgdaAny -> AgdaAny
du_push'45'ok_3070 v0 v1
  = case coe v0 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v1)
      _ -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v1))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.waits-ok
d_waits'45'ok_3090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> [Integer] -> AgdaAny
d_waits'45'ok_3090 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                   ~v11 ~v12 ~v13 v14
  = du_waits'45'ok_3090 v14
du_waits'45'ok_3090 :: [Integer] -> AgdaAny
du_waits'45'ok_3090 v0
  = coe
      seq (coe v0)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.wblocks-ok
d_wblocks'45'ok_3106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  [Integer] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_wblocks'45'ok_3106 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10
                     ~v11 ~v12 ~v13 v14
  = du_wblocks'45'ok_3106 v8 v14
du_wblocks'45'ok_3106 ::
  Integer ->
  [Integer] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_wblocks'45'ok_3106 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe
                du_push'45'ok_3070
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430 v0 v2)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                (coe du_waits'45'ok_3090 (coe v3))
                (coe du_wblocks'45'ok_3106 (coe v0) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.CodeB.fun-ok
d_fun'45'ok_3124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fun'45'ok_3124 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11 ~v12
                 ~v13 ~v14 v15 ~v16 v17
  = du_fun'45'ok_3124 v7 v8 v9 v10 v11 v15 v17
du_fun'45'ok_3124 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fun'45'ok_3124 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_copyStart_7940
                     (coe v0) (coe v1)
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_6914
                        (coe (0 :: Integer))
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                           (coe v1))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                              (coe (0 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0)))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_6914
                                 (coe (0 :: Integer))
                                 (coe
                                    addInt (coe (1 :: Integer))
                                    (coe
                                       MAlonzo.Code.Data.List.Base.du_length_268
                                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_seqI_3372 (coe v5)
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_6990
                              (coe v0) (coe (0 :: Integer))
                              (coe
                                 addInt (coe (1 :: Integer))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du_length_268
                                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                    (coe v0))
                                 (coe
                                    (\ v7 v8 ->
                                       coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                               (coe v0))
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                  (coe v4) (coe v7))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                                  v1 v7)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                                  (coe v0)))
                                            (coe v8))))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
                                    (coe v0) (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                       (coe v0))))
                              (coe
                                 (\ v7 ->
                                    coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                            v1 v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                  (coe v4) (coe v2))))
                                         (coe v7))))
                              (coe v3)
                              (\ v7 v8 ->
                                 coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))))
                     (coe
                        MAlonzo.Code.Data.List.Base.du_map_22
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                        (let v7 = 1 :: Integer in
                         coe
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6960
                              (coe v0) (coe (0 :: Integer)) (coe v7)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                    (coe v0))
                                 (coe
                                    (\ v8 v9 ->
                                       coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                               (coe v0))
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                  (coe v4) (coe v8))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                                  v1 v8)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                                  (coe v0)))
                                            (coe v9))))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
                                    (coe v0) (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                       (coe v0))))
                              (coe
                                 (\ v8 ->
                                    coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                            v1 v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                  (coe v4) (coe v2))))
                                         (coe v8))))
                              (coe v3)
                              (\ v8 v9 ->
                                 coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                              (coe du_ldW_2910 (coe v0) (coe v1) (coe v4))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
                                 (coe v0) (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                    (coe v0)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitL_6916
                                 (coe (0 :: Integer)) (coe (1 :: Integer)))
                              (coe v3)))))))
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32
               (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popC_6930
                        (coe (0 :: Integer))
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                           (coe
                              (\ v7 v8 ->
                                 coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                         (coe v0))
                                      (coe v0)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                         v1
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                            (coe v4) (coe v7))))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                            v1 v7)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                            (coe v0)))
                                      (coe v8))))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
                              (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                              (coe (0 :: Integer)) (coe v0)))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                        (coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428
                                    (coe v0))
                                 (coe (0 :: Integer)))))
                        (coe v3)
                        (\ v7 v8 ->
                           coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))
                     (coe
                        MAlonzo.Code.Data.List.Base.du__'43''43'__32
                        (coe
                           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                           (\ v7 ->
                              coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   v7
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_headL_6912
                                         (coe (0 :: Integer)))
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428
                                       (coe v0))
                                    (coe (0 :: Integer))))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                    (coe v0)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                          (coe v0))
                                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
         (coe
            MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_copyStart_7940
                     (coe v0) (coe v1)
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_6914
                        (coe (0 :: Integer))
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0))
                           (coe v1))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428 (coe v0))
                              (coe (0 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426 (coe v0)))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nodeL_6914
                                 (coe (0 :: Integer))
                                 (coe
                                    addInt (coe (1 :: Integer))
                                    (coe
                                       MAlonzo.Code.Data.List.Base.du_length_268
                                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_seqI_3372 (coe v5)
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextC_6990
                              (coe v0) (coe (0 :: Integer))
                              (coe
                                 addInt (coe (1 :: Integer))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du_length_268
                                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                    (coe v0))
                                 (coe
                                    (\ v7 v8 ->
                                       coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                               (coe v0))
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                  (coe v4) (coe v7))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                                  v1 v7)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                                  (coe v0)))
                                            (coe v8))))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
                                    (coe v0) (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                       (coe v0))))
                              (coe
                                 (\ v7 ->
                                    coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                            v1 v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                  (coe v4) (coe v2))))
                                         (coe v7))))
                              (coe v3)
                              (\ v7 v8 ->
                                 coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004))))
                     (coe
                        MAlonzo.Code.Data.List.Base.du_map_22
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                        (let v7 = 1 :: Integer in
                         coe
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_blocks_6960
                              (coe v0) (coe (0 :: Integer)) (coe v7)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.C_apart_6868
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                    (coe v0))
                                 (coe
                                    (\ v8 v9 ->
                                       coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                               (coe v0))
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                  (coe v4) (coe v8))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                                  v1 v8)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806
                                                  (coe v0)))
                                            (coe v9))))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
                                    (coe v0) (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                       (coe v0))))
                              (coe
                                 (\ v8 ->
                                    coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_7428
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                            v1 v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0)
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_off_7430
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                                  (coe v4) (coe v2))))
                                         (coe v8))))
                              (coe v3)
                              (\ v8 v9 ->
                                 coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_noLeaf_7004)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_t_6806 (coe v0))
                              (coe du_ldW_2910 (coe v0) (coe v1) (coe v4))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pushAddr_7564
                                 (coe v0) (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_m_7426
                                    (coe v0)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_waitL_6916
                                 (coe (0 :: Integer)) (coe (1 :: Integer)))
                              (coe v3)))))))
            (coe
               MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                        (coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))))
               (coe
                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                  (coe
                     MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                     (coe
                        du_allC'45'seqI_2800 (coe v5) (coe v6)
                        (coe du_waits'45'ok_3090 (coe v3)))
                     (coe du_wblocks'45'ok_3106 (coe v1) (coe v3)))))
            (coe
               MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
               (coe
                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                  (coe
                     MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                        (coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                     (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)))))
         (coe
            MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
            (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB.map-armB
d_map'45'armB_3156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_map'45'armB_3156 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 ~v12 v13
                   ~v14 v15 v16 ~v17 ~v18
  = du_map'45'armB_3156 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v13 v15 v16
du_map'45'armB_3156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_map'45'armB_3156 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_fun'45'ok_3124
         (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v9))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
            (coe v10))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
            (coe v12))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
            (coe v12))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
            (coe v12))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_is_2658
            (coe v12))
         (coe
            du_into'45'ok_2986 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v6)
            (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v9))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
               (coe v10))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
               (coe v12))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
               (coe v12))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
               (coe v12))
            (coe
               du_FO_3190 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
               (coe v13))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
            (let v14
                   = MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
                       (coe v12) in
             coe
               (let v15
                      = MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
                          (coe v12) in
                coe
                  (let v16
                         = MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
                             (coe v12) in
                   coe
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464
                        (coe v14) (coe v15) (coe v16)))))
            (coe
               addInt
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_flds_6812
                  (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v9)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
                  (coe v10)))
            (coe
               du_words'45'ok_2962
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
                  (coe v12))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
                  (coe v12))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
                  (coe v12))
               (coe
                  du_FO_3190 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                  (coe v13)))))
      (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.OC
d_OC_3184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512
d_OC_3184 v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8 v9 v10 ~v11 ~v12 v13 ~v14
          v15 v16 ~v17 ~v18
  = du_OC_3184 v0 v2 v4 v6 v7 v8 v9 v10 v13 v15 v16
du_OC_3184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512
du_OC_3184 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      du_okv'45'of_2766
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_step_1018 v0
         (4095 :: Integer) v4
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
            (coe v6))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7)))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7)))
         v5 v8
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
               (coe v6)))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                  (coe v0) (coe v7) (coe (0 :: Integer)))))
         (4095 :: Integer))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.d_nf'45'ops_2614
         (coe v0) (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)
         (coe v4) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
            (coe v6))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7)))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7)))
         (coe v8) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
                  (coe v6))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7)))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         (coe MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1694) (coe v10)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
               (coe v6)))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                  (coe v0) (coe v7) (coe (0 :: Integer)))))
         (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.du_envOf'45'ok_1672
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
               (coe v6)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.C_ok'45'inr_1540
            (coe
               du_lay'45'okS_2780 (coe v7)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fG_2612
                  (coe v9)))))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.oy
d_oy_3186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512
d_oy_3186 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 v19
  = du_oy_3186 v19
du_oy_3186 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.T_OkV_1512
du_oy_3186 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.C_ok'45'in_1648 v3
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.AddInUniverse.C_ok'45'inr_1540 v7
               -> coe v7
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.FO
d_FO_3190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_FO_3190 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 ~v12 v13 ~v14 v15
          v16 ~v17 ~v18
  = du_FO_3190 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v13 v15 v16
du_FO_3190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_FO_3190 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Ops.du_fields'45'ok_2796
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v10)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v10)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_y_2636
         (coe v12))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fG_2612
         (coe v12))
      (coe
         du_oy_3186
         (coe
            du_OC_3184 (coe v0) (coe v2) (coe v4) (coe v6) (coe v7) (coe v8)
            (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)))
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.TF
d_TF_3194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_TF_3194 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.shut
d_shut_3196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shut_3196 = erased
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB._.off
d_off_3200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_off_3200 = erased
