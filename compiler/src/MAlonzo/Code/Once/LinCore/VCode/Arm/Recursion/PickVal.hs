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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.PickVal where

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
import qualified MAlonzo.Code.Data.List.Membership.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Straight
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.Recursion.PickVal._.LF∙
d_LF'8729'_26 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_26 ~v0 ~v1 ~v2 = du_LF'8729'_26
du_LF'8729'_26 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_26
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.LTy
d_LTy_28 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.MV
d_MV_70 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.SV
d_SV_102 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.Mt
d_Mt_140 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.Flat
d_Flat_188 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.Syms
d_Syms_190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Syms_190 = erased
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.layerSyms
d_layerSyms_200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layerSyms_200 v0 ~v1 ~v2 = du_layerSyms_200 v0
du_layerSyms_200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layerSyms_200 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1560
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.σS
d_σS_204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
d_σS_204 ~v0 ~v1 ~v2 = du_σS_204
du_σS_204 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228
du_σS_204 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_σS_1520
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.Mts
d_Mts_218 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.Def
d_Def_228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48) ->
  ()
d_Def_228 = erased
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.infer
d_infer_230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (Integer ->
   Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_infer_230 ~v0 ~v1 ~v2 = du_infer_230
du_infer_230 ::
  (Integer ->
   Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_infer_230
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Straight.du_infer_258
-- Once.LinCore.VCode.Arm.Recursion.PickVal.orM
d_orM_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
d_orM_234 ~v0 ~v1 ~v2 v3 v4 = du_orM_234 v3 v4
du_orM_234 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
du_orM_234 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.PickVal.≡ᵇ-eq
d_'8801''7495''45'eq_244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'eq_244 = erased
-- Once.LinCore.VCode.Arm.Recursion.PickVal.τL
d_τL_254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
d_τL_254 v0 ~v1 ~v2 v3 v4 v5 v6 v7 = du_τL_254 v0 v3 v4 v5 v6 v7
du_τL_254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  Integer -> Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
du_τL_254 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v5) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1284
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v5) (coe v3))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v8 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v10 v11
               -> coe
                    du_orM_234
                    (coe
                       du_τL_254 (coe v0) (coe v10) (coe v8) (coe v3) (coe v4) (coe v5))
                    (coe
                       du_τL_254 (coe v0) (coe v11) (coe v9)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                (coe v0)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                   (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                (coe v10) (coe v3) (coe v4))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
                                (coe v0)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                   (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                (coe v10) (coe v3) (coe v4))))
                       (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.PickVal.layer-def
d_layer'45'def_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_layer'45'def_300 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10
  = du_layer'45'def_300 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
du_layer'45'def_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_layer'45'def_300 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1282
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v11
               -> coe du_byE_322 (coe v11) (coe eqInt (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1288
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v12
               -> coe du_byE_362 (coe v12) (coe eqInt (coe v8) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1294 v12 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v14 v15
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v18 v19
                      -> coe
                           du_byO_404 (coe v0) (coe v1) (coe v2) (coe v14) (coe v15) (coe v12)
                           (coe v13) (coe v5) (coe v6) (coe v18) (coe v19) (coe v8) (coe v9)
                           (coe
                              du_τL_254 (coe v0) (coe v14) (coe v12) (coe v5) (coe v6) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.byE
d_byE_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_byE_322 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11
  = du_byE_322 v5 v9
du_byE_322 ::
  Integer -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_byE_322 v0 v1
  = coe
      seq (coe v1)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
         (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased))
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.byE
d_byE_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Integer ->
  Integer ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_byE_362 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
  = du_byE_362 v6 v10
du_byE_362 ::
  AgdaAny -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_byE_362 v0 v1
  = coe
      seq (coe v1)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
         (coe MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 erased))
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.i′
d_i'8242'_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_i'8242'_396 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_i'8242'_396 v0 v3 v7 v8
du_i'8242'_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_i'8242'_396 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
            (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.a′
d_a'8242'_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_a'8242'_398 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_a'8242'_398 v0 v3 v7 v8
du_a'8242'_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_a'8242'_398 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_946
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
            (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.byO
d_byO_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_byO_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 ~v13 v14 ~v15
          ~v16
  = du_byO_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14
du_byO_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_byO_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v13 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   du_layer'45'def_300 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                   (coe v7) (coe v8) (coe v9) (coe v11) (coe v14)))
             (coe
                MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''737'_194
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1560
                   (coe v0)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                   (coe v3) (coe v5) (coe v7) (coe v8) (coe v9))
                (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_layer'45'def_300 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                      (coe v7) (coe v8) (coe v9) (coe v11) (coe v14))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   du_layer'45'def_300 (coe v0) (coe v1) (coe v2) (coe v4) (coe v6)
                   (coe du_i'8242'_396 (coe v0) (coe v3) (coe v7) (coe v8))
                   (coe du_a'8242'_398 (coe v0) (coe v3) (coe v7) (coe v8)) (coe v10)
                   (coe v11) (coe v12)))
             (coe
                MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''691'_200
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1560
                   (coe v0)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                   (coe v3) (coe v5) (coe v7) (coe v8) (coe v9))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1560
                   (coe v0)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176)
                   (coe v4) (coe v6)
                   (coe du_i'8242'_396 (coe v0) (coe v3) (coe v7) (coe v8))
                   (coe du_a'8242'_398 (coe v0) (coe v3) (coe v7) (coe v8)) (coe v10))
                (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_layer'45'def_300 (coe v0) (coe v1) (coe v2) (coe v4) (coe v6)
                      (coe du_i'8242'_396 (coe v0) (coe v3) (coe v7) (coe v8))
                      (coe du_a'8242'_398 (coe v0) (coe v3) (coe v7) (coe v8)) (coe v10)
                      (coe v11) (coe v12))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.PickVal.PickV
d_PickV_424 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_PickV_424
  = C_pv'45'l_446 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
                  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
                  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 |
    C_pv'45'r_458 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
                  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
                  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
-- Once.LinCore.VCode.Arm.Recursion.PickVal.pickV
d_pickV_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  T_PickV_424
d_pickV_476 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11 ~v12 ~v13 v14
  = du_pickV_476 v0 v1 v2 v3 v4 v5 v6 v7 v10 v11 v14
du_pickV_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (Integer ->
   Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  T_PickV_424
du_pickV_476 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'cond'737'_1496 v14 v15 v17 v19 v20
        -> coe
             C_pv'45'l_446 (coe v14) (coe v15)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                (coe v9))
             (coe v17)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Straight.du_straight'45'mt_304
                   (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v7)))
             (coe v19) (coe v20)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Straight.du_straight'45'mt_304
                   (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v7)))
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'cond'691'_1514 v14 v15 v17 v19 v20
        -> coe
             C_pv'45'r_458 (coe v14) (coe v15)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                (coe v8))
             (coe v17)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Straight.du_straight'45'mt_304
                   (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)))
             (coe v19)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Straight.du_straight'45'mt_304
                   (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)))
             (coe v20)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.PickVal._.Words
d_Words_477 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.PickVal.pick-mts
d_pick'45'mts_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  T_PickV_424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pick'45'mts_534 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_pick'45'mts_534 v7 v8
du_pick'45'mts_534 ::
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  T_PickV_424 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pick'45'mts_534 v0 v1
  = case coe v1 of
      C_pv'45'l_446 v2 v3 v4 v5 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                   (coe v0))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v6))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
                            (coe v3))
                         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v5))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut.C__'8759'__2322
                v8
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut.C__'8759'__2322
                   v9
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut.C__'8759'__2322
                      v7
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut.C_'91''93'_2310))))
      C_pv'45'r_458 v2 v3 v4 v5 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v6))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                         (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                      (coe v0))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
                            (coe v3))
                         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v5))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut.C__'8759'__2322
                v8
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut.C__'8759'__2322
                   v9
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut.C__'8759'__2322
                      v7
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Cut.C_'91''93'_2310))))
      _ -> MAlonzo.RTE.mazUnreachableError
