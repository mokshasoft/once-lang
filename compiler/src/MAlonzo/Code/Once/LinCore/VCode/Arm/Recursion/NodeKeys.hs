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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeKeys where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Membership.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.List.Relation.Unary.Unique.Propositional.Properties
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.LF
d_LF_28 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.LF∙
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
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.MV
d_MV_190 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.Flat
d_Flat_230 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.Syms
d_Syms_232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Syms_232 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.layerSyms
d_layerSyms_242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_layerSyms_242 v0 ~v1 ~v2 = du_layerSyms_242 v0
du_layerSyms_242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_layerSyms_242 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1558
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.Keyed
d_Keyed_260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> ()
d_Keyed_260 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.I′
d_I'8242'_262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
d_I'8242'_262 v0 ~v1 ~v2 v3 v4 v5 = du_I'8242'_262 v0 v3 v4 v5
du_I'8242'_262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_I'8242'_262 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
            (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.A′
d_A'8242'_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
d_A'8242'_270 v0 ~v1 ~v2 v3 v4 v5 = du_A'8242'_270 v0 v3 v4 v5
du_A'8242'_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_A'8242'_270 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_layer_920
            (coe v0)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
               (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
            (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.n≤1+n
d_n'8804'1'43'n_280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_n'8804'1'43'n_280 ~v0 ~v1 ~v2 = du_n'8804'1'43'n_280
du_n'8804'1'43'n_280 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_n'8804'1'43'n_280
  = coe MAlonzo.Code.Data.Nat.Properties.d_n'8804'1'43'n_2988
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.≤-t
d_'8804''45't_282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_'8804''45't_282 ~v0 ~v1 ~v2 = du_'8804''45't_282
du_'8804''45't_282 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_'8804''45't_282 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 v3 v4
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.mono
d_mono_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_mono_292 v0 ~v1 ~v2 v3 v4 v5 v6 = du_mono_292 v0 v3 v4 v5 v6
du_mono_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_mono_292 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1280
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_n'8804'1'43'n_280 v3) (coe du_n'8804'1'43'n_280 v4)
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1282
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v3))
             (coe
                MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1286
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_n'8804'1'43'n_280 v3)
             (coe
                MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1292 v7 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       du_'8804''45't_282 v3
                       (coe du_I'8242'_262 (coe v0) (coe v9) (coe v3) (coe v4))
                       (coe du_I'8242'_262 (coe v0) (coe v1) (coe v3) (coe v4))
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe du_mono_292 (coe v0) (coe v9) (coe v7) (coe v3) (coe v4)))
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             du_mono_292 (coe v0) (coe v10) (coe v8)
                             (coe du_I'8242'_262 (coe v0) (coe v9) (coe v3) (coe v4))
                             (coe du_A'8242'_270 (coe v0) (coe v9) (coe v3) (coe v4)))))
                    (coe
                       du_'8804''45't_282 v4
                       (coe du_A'8242'_270 (coe v0) (coe v9) (coe v3) (coe v4))
                       (coe du_A'8242'_270 (coe v0) (coe v1) (coe v3) (coe v4))
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe du_mono_292 (coe v0) (coe v9) (coe v7) (coe v3) (coe v4)))
                       (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe
                             du_mono_292 (coe v0) (coe v10) (coe v8)
                             (coe du_I'8242'_262 (coe v0) (coe v9) (coe v3) (coe v4))
                             (coe du_A'8242'_270 (coe v0) (coe v9) (coe v3) (coe v4)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.keys-in
d_keys'45'in_340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_keys'45'in_340 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1280
        -> coe
             seq (coe v7)
             (coe
                seq (coe v10)
                (coe
                   MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe
                         MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v6))
                      (coe
                         MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                         (coe addInt (coe (1 :: Integer)) (coe v6))))))
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1286
        -> coe
             seq (coe v7)
             (coe
                seq (coe v10)
                (coe
                   MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe
                         MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v5))
                      (coe
                         MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                         (coe addInt (coe (1 :: Integer)) (coe v5))))))
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1292 v13 v14
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v15 v16
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v19 v20
                      -> coe
                           du_by_404 (coe v0) (coe v1) (coe v2) (coe v15) (coe v16) (coe v13)
                           (coe v14) (coe v5) (coe v6) (coe v19) (coe v20) (coe v8) (coe v9)
                           (coe
                              MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8315'_206
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1558
                                 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1174)
                                 (coe v15) (coe v13) (coe v5) (coe v6) (coe v19))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1558
                                 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1174)
                                 (coe v16) (coe v14)
                                 (coe du_i'8321'_396 (coe v0) (coe v15) (coe v5) (coe v6))
                                 (coe du_a'8321'_398 (coe v0) (coe v15) (coe v5) (coe v6))
                                 (coe v20))
                              v10)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.i₁
d_i'8321'_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_i'8321'_396 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_i'8321'_396 v0 v3 v7 v8
du_i'8321'_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_i'8321'_396 v0 v1 v2 v3
  = coe du_I'8242'_262 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.a₁
d_a'8321'_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_a'8321'_398 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_a'8321'_398 v0 v3 v7 v8
du_a'8321'_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_a'8321'_398 v0 v1 v2 v3
  = coe du_A'8242'_270 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.hm
d_hm_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hm_400 v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_hm_400 v0 v3 v4 v6 v7 v8
du_hm_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hm_400 v0 v1 v2 v3 v4 v5
  = coe
      du_mono_292 (coe v0) (coe v2) (coe v3)
      (coe du_i'8321'_396 (coe v0) (coe v1) (coe v4) (coe v5))
      (coe du_a'8321'_398 (coe v0) (coe v1) (coe v4) (coe v5))
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.gm
d_gm_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_gm_402 v0 ~v1 ~v2 v3 ~v4 v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_gm_402 v0 v3 v5 v7 v8
du_gm_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_gm_402 v0 v1 v2 v3 v4
  = coe du_mono_292 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.by
d_by_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_by_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 ~v13 v14
  = du_by_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14
du_by_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_by_404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = case coe v13 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v14
        -> coe
             MAlonzo.Code.Data.Sum.Base.du_map_84
             (\ v15 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v15))
                  (coe
                     du_'8804''45't_282 (addInt (coe (1 :: Integer)) (coe v11))
                     (coe du_I'8242'_262 (coe v0) (coe v3) (coe v7) (coe v8))
                     (coe
                        du_I'8242'_262 (coe v0) (coe v4)
                        (coe du_i'8321'_396 (coe v0) (coe v3) (coe v7) (coe v8))
                        (coe du_a'8321'_398 (coe v0) (coe v3) (coe v7) (coe v8)))
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v15))
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_hm_400 (coe v0) (coe v3) (coe v4) (coe v6) (coe v7) (coe v8)))))
             (\ v15 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v15))
                  (coe
                     du_'8804''45't_282 (addInt (coe (1 :: Integer)) (coe v11))
                     (coe du_A'8242'_270 (coe v0) (coe v3) (coe v7) (coe v8))
                     (coe
                        du_A'8242'_270 (coe v0) (coe v4)
                        (coe du_i'8321'_396 (coe v0) (coe v3) (coe v7) (coe v8))
                        (coe du_a'8321'_398 (coe v0) (coe v3) (coe v7) (coe v8)))
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v15))
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_hm_400 (coe v0) (coe v3) (coe v4) (coe v6) (coe v7) (coe v8)))))
             (d_keys'45'in_340
                (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v7) (coe v8)
                (coe v9) (coe v11) (coe v12) (coe v14))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v14
        -> coe
             MAlonzo.Code.Data.Sum.Base.du_map_84
             (\ v15 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_'8804''45't_282 v7
                     (coe du_I'8242'_262 (coe v0) (coe v3) (coe v7) (coe v8)) v11
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe du_gm_402 (coe v0) (coe v3) (coe v5) (coe v7) (coe v8)))
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v15)))
                  (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v15)))
             (\ v15 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_'8804''45't_282 v8
                     (coe du_A'8242'_270 (coe v0) (coe v3) (coe v7) (coe v8)) v11
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe du_gm_402 (coe v0) (coe v3) (coe v5) (coe v7) (coe v8)))
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v15)))
                  (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v15)))
             (d_keys'45'in_340
                (coe v0) (coe v1) (coe v2) (coe v4) (coe v6)
                (coe du_i'8321'_396 (coe v0) (coe v3) (coe v7) (coe v8))
                (coe du_a'8321'_398 (coe v0) (coe v3) (coe v7) (coe v8)) (coe v10)
                (coe v11) (coe v12) (coe v14))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.key-of
d_key'45'of_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_key'45'of_440 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_key'45'of_440 v3 v5
du_key'45'of_440 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_key'45'of_440 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45'map'8315'_168
               v0 v1)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45'map'8315'_168
               v0 v1)))
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.apart
d_apart_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_apart_460 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys.keyed
d_keyed_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_keyed_478 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'id_1280
        -> coe
             seq (coe v7)
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C__'8759'__28
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
                (coe
                   MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C_'91''93'_22))
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'one_1282
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C_'91''93'_22
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'b_1286
        -> coe
             seq (coe v7)
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C__'8759'__28
                (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
                (coe
                   MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C_'91''93'_22))
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_f'45'pair_1292 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v13 v14
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v17 v18
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.Unique.Propositional.Properties.du_'43''43''8314'_70
                           (coe
                              MAlonzo.Code.Data.List.Base.du_map_22
                              (coe (\ v19 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v19)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1558
                                 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1174)
                                 (coe v13) (coe v11) (coe v5) (coe v6) (coe v17)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_map_22
                              (coe (\ v19 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v19)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_layerSyms_1558
                                 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                    (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1174)
                                 (coe v14) (coe v12)
                                 (coe du_i'8321'_526 (coe v0) (coe v13) (coe v5) (coe v6))
                                 (coe du_a'8321'_528 (coe v0) (coe v13) (coe v5) (coe v6))
                                 (coe v18)))
                           (coe
                              du_ux_534 (coe v0) (coe v1) (coe v2) (coe v13) (coe v14) (coe v11)
                              (coe v12) (coe v5) (coe v6) (coe v17) (coe v8))
                           (coe
                              du_uy_536 (coe v0) (coe v1) (coe v2) (coe v13) (coe v14) (coe v11)
                              (coe v12) (coe v5) (coe v6) (coe v18) (coe v8))
                           erased
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.i₁
d_i'8321'_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> Integer
d_i'8321'_526 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11
  = du_i'8321'_526 v0 v3 v7 v8
du_i'8321'_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_i'8321'_526 v0 v1 v2 v3
  = coe du_I'8242'_262 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.a₁
d_a'8321'_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> Integer
d_a'8321'_528 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11
  = du_a'8321'_528 v0 v3 v7 v8
du_a'8321'_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> Integer -> Integer
du_a'8321'_528 v0 v1 v2 v3
  = coe du_A'8242'_270 (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.hm
d_hm_530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hm_530 v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11
  = du_hm_530 v0 v3 v4 v6 v7 v8
du_hm_530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hm_530 v0 v1 v2 v3 v4 v5
  = coe
      du_mono_292 (coe v0) (coe v2) (coe v3)
      (coe du_i'8321'_526 (coe v0) (coe v1) (coe v4) (coe v5))
      (coe du_a'8321'_528 (coe v0) (coe v1) (coe v4) (coe v5))
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.i₁≤a
d_i'8321''8804'a_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_i'8321''8804'a_532 v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8 ~v9 ~v10 v11
  = du_i'8321''8804'a_532 v0 v3 v4 v6 v7 v8 v11
du_i'8321''8804'a_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_i'8321''8804'a_532 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_'8804''45't_282
      (coe du_i'8321'_526 (coe v0) (coe v1) (coe v4) (coe v5))
      (coe
         du_I'8242'_262 (coe v0) (coe v2)
         (coe du_i'8321'_526 (coe v0) (coe v1) (coe v4) (coe v5))
         (coe du_a'8321'_528 (coe v0) (coe v1) (coe v4) (coe v5)))
      v5
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_hm_530 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)))
      v6
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.ux
d_ux_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_ux_534 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11
  = du_ux_534 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11
du_ux_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
du_ux_534 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      d_keyed_478 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v7)
      (coe v8) (coe v9)
      (coe
         du_i'8321''8804'a_532 (coe v0) (coe v3) (coe v4) (coe v6) (coe v7)
         (coe v8) (coe v10))
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.uy
d_uy_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_uy_536 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11
  = du_uy_536 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11
du_uy_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
du_uy_536 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      d_keyed_478 (coe v0) (coe v1) (coe v2) (coe v4) (coe v6)
      (coe du_i'8321'_526 (coe v0) (coe v3) (coe v7) (coe v8))
      (coe du_a'8321'_528 (coe v0) (coe v3) (coe v7) (coe v8)) (coe v9)
      (coe
         du_'8804''45't_282
         (coe
            du_I'8242'_262 (coe v0) (coe v4)
            (coe du_i'8321'_526 (coe v0) (coe v3) (coe v7) (coe v8))
            (coe du_a'8321'_528 (coe v0) (coe v3) (coe v7) (coe v8)))
         v8 (coe du_a'8321'_528 (coe v0) (coe v3) (coe v7) (coe v8)) v10
         (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_mono_292 (coe v0) (coe v3) (coe v5) (coe v7) (coe v8))))
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.dj
d_dj_540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_dj_540 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._._.go
d_go_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_go_552 = erased
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._._.nodeSyms
d_nodeSyms_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nodeSyms_590 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_nodeSyms_590 v0 v4 v5 v6 v7
du_nodeSyms_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_nodeSyms_590 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.du_nodeSyms_668
      (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.d_ansF_1830
         (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.d_cntF_1832
         (coe v3))
      (coe v4)
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.keyed-node
d_keyed'45'node_596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_keyed'45'node_596 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9
  = du_keyed'45'node_596 v0 v1 v2 v4 v5 v6 v7 v8 v9
du_keyed'45'node_596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1278 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.T_FoldI_1796 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
du_keyed'45'node_596 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      d_keyed_478 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe (0 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
            (coe v0) (coe v3) (coe (0 :: Integer))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.du_mapY_618
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.d_ansF_1830
            (coe v5))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.d_cntF_1832
            (coe v5))
         (coe v6) (coe v3) (coe v4) (coe v7) (coe v8))
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45'reflexive_2896
         (coe
            du_I'8242'_262 (coe v0) (coe v3) (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
                  (coe v0) (coe v3) (coe (0 :: Integer))))))
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys._.Words
d_Words_661 a0 a1 a2 a3 = ()
