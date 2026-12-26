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

module MAlonzo.Code.Once.LinCore.VCode.Compile.AnaLoop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Compile.AnaLoop._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.AnaLoop._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.AnaLoop._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.AnaLoop._.VBlock.body
d_body_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop._.VBlock.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop._.Sig
d_Sig_342 a0 = ()
-- Once.LinCore.VCode.Compile.AnaLoop._.Sig.info
d_info_348 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_348 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop._.Sig.sA
d_sA_350 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_350 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop._.Sig.sB
d_sB_352 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_352 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop.usesK
d_usesK_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesK_364 ~v0 = du_usesK_364
du_usesK_364 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_usesK_364
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_usesK_364
-- Once.LinCore.VCode.Compile.AnaLoop.countN
d_countN_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countN_366 ~v0 = du_countN_366
du_countN_366 :: Integer -> [Integer] -> Integer
du_countN_366
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_countN_386
-- Once.LinCore.VCode.Compile.AnaLoop.pureT
d_pureT_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureT_368 ~v0 = du_pureT_368
du_pureT_368 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureT_368
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_pureT_784
-- Once.LinCore.VCode.Compile.AnaLoop.anyIn
d_anyIn_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_anyIn_370 ~v0 v1 v2 = du_anyIn_370 v1 v2
du_anyIn_370 :: [Integer] -> [Integer] -> Bool
du_anyIn_370 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v2 v1)))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop.preK
d_preK_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_preK_380 ~v0 v1 v2 = du_preK_380 v1 v2
du_preK_380 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_preK_380 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192)
      (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop.placeAt
d_placeAt_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_placeAt_386 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
           -> coe
                d_placeIn_388 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe v8)
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.AnaLoop.placeIn
d_placeIn_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_placeIn_388 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                 (coe
                    du_anyIn_370
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366 (coe v5))
                    (coe v3))
                 (coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v4
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_364
                          (coe v5)))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v4
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366
                          (coe v5)))))
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
              (coe
                 du_consM_390 (coe v5)
                 (coe
                    d_placeAt_386 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v6))) in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v8 v9
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v9) (coe v4))
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe
                      du_preK_380 (coe v1)
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2) (coe v3)
                            (coe
                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                         (coe v6))))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                      (coe
                         du_anyIn_370
                         (coe
                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                         (coe v3))
                      (coe eqInt (coe v8) (coe v4)))
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                   (coe
                      du_consM_390 (coe v5)
                      (coe
                         d_placeAt_386 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                         (coe v6))))
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.AnaLoop.consM
d_consM_390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_consM_390 ~v0 v1 v2 = du_consM_390 v1 v2
du_consM_390 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_consM_390 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.inPlaceK
d_inPlaceK_446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inPlaceK_446 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe d_inPlaceV_448 (coe v0) (coe v1) (coe v3) (coe v4)
      _ -> coe v2
-- Once.LinCore.VCode.Compile.AnaLoop.inPlaceV
d_inPlaceV_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inPlaceV_448 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
              (coe d_inPlaceK_446 (coe v0) (coe v1) (coe v3)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v5 v6 v7
           -> coe
                d_inPlaceL_452 (coe v0) (coe v5) (coe v1) (coe v6) (coe v7)
                (coe v3)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v5 v6 v7
           -> case coe v7 of
                (:) v8 v9
                  -> case coe v9 of
                       []
                         -> coe
                              d_opV_454 (coe v0) (coe v1) (coe v9) (coe v5) (coe v6) (coe v8)
                              (coe v3)
                       _ -> coe v4
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.AnaLoop.inPlaceL
d_inPlaceL_452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [Integer] ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inPlaceL_452 v0 v1 v2 v3 v4 v5
  = let v6
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 (coe v1) (coe v3)
                 (coe v4))
              (coe d_inPlaceK_446 (coe v0) (coe v2) (coe v5)) in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
           -> case coe v7 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v9 v10 v11
                  -> case coe v11 of
                       (:) v12 v13
                         -> case coe v13 of
                              []
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340
                                           v3 v10)
                                        (coe eqInt (coe du_countN_366 v3 v2) (coe (1 :: Integer))))
                                     (coe
                                        d_opV_454 (coe v0) (coe v2)
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76
                                              (coe v1) (coe v3) (coe v4))
                                           (coe v13))
                                        (coe v9) (coe v10) (coe v12) (coe v8))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 (coe v1)
                                           (coe v3) (coe v4))
                                        (coe
                                           d_opV_454 (coe v0) (coe v2) (coe v13) (coe v9) (coe v10)
                                           (coe v12) (coe v8)))
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.AnaLoop.opV
d_opV_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_opV_454 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_pureT_368
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v3) (coe v4)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
         (coe eqInt (coe du_countN_366 v5 v1) (coe (1 :: Integer))))
      (coe
         du_orK_456 (coe v2)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v3) (coe v4)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         (coe d_inPlaceK_446 (coe v0) (coe v1) (coe v6))
         (coe
            d_placeAt_386 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe d_inPlaceK_446 (coe v0) (coe v1) (coe v6))))
      (coe
         du_preK_380 (coe v2)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v3) (coe v4)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
            (coe d_inPlaceK_446 (coe v0) (coe v1) (coe v6))))
-- Once.LinCore.VCode.Compile.AnaLoop.orK
d_orK_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_orK_456 ~v0 v1 v2 v3 v4 = du_orK_456 v1 v2 v3 v4
du_orK_456 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_orK_456 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4 -> coe v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_preK_380 (coe v0)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.flipK
d_flipK_540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_flipK_540 ~v0 v1 v2 = du_flipK_540 v1 v2
du_flipK_540 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_flipK_540 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                     (coe du_flipK_540 (coe v0) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v5 v6
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
                         -> case coe v7 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v9 v10
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe eqInt (coe v5) (coe v10))
                                        (coe eqInt (coe du_countN_366 v5 v0) (coe (1 :: Integer))))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 (coe v9)
                                           (coe v6))
                                        (coe du_flipK_540 (coe v0) (coe v8)))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe v2) (coe du_flipK_540 (coe v0) (coe v3)))
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.AnaLoop.refsK
d_refsK_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_refsK_564 ~v0 = du_refsK_564
du_refsK_564 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_refsK_564
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_refsK_696
-- Once.LinCore.VCode.Compile.AnaLoop.bodyAt
d_bodyAt_566 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_bodyAt_566 ~v0 = du_bodyAt_566
du_bodyAt_566 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_bodyAt_566
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_718
-- Once.LinCore.VCode.Compile.AnaLoop.inR
d_inR_568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer -> Bool
d_inR_568 ~v0 v1 v2 v3 = du_inR_568 v1 v2 v3
du_inR_568 :: Integer -> Integer -> Integer -> Bool
du_inR_568 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0) (coe v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe eqInt (coe v2) (coe v1)))
-- Once.LinCore.VCode.Compile.AnaLoop.chR
d_chR_576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer -> Bool
d_chR_576 ~v0 v1 v2 v3 = du_chR_576 v1 v2 v3
du_chR_576 :: Integer -> Integer -> Integer -> Bool
du_chR_576 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe ltInt (coe v0) (coe v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe eqInt (coe v2) (coe v1)))
-- Once.LinCore.VCode.Compile.AnaLoop.mapRi
d_mapRi_584 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_mapRi_584 ~v0 v1 v2 v3 v4 v5 = du_mapRi_584 v1 v2 v3 v4 v5
du_mapRi_584 ::
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_mapRi_584 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_chR_576 (coe v1) (coe v2) (coe v3)) (coe v0 v3 v5)
                (coe v5))
             (coe
                du_mapRi_584 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.bodiesRi
d_bodiesRi_606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_bodiesRi_606 ~v0 v1 v2 v3 v4 = du_bodiesRi_606 v1 v2 v3 v4
du_bodiesRi_606 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_bodiesRi_606 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inR_568 (coe v0) (coe v1) (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                du_bodiesRi_606 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.usesR
d_usesR_624 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_usesR_624 ~v0 v1 v2 v3 = du_usesR_624 v1 v2 v3
du_usesR_624 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
du_usesR_624 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_usesK_364)
      (coe
         du_bodiesRi_606 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2))
-- Once.LinCore.VCode.Compile.AnaLoop.refsR
d_refsR_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_refsR_632 ~v0 v1 v2 v3 = du_refsR_632 v1 v2 v3
du_refsR_632 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
du_refsR_632 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_refsK_564)
         (coe
            du_bodiesRi_606 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2)))
-- Once.LinCore.VCode.Compile.AnaLoop.onBody
d_onBody_640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_onBody_640 ~v0 v1 v2 = du_onBody_640 v1 v2
du_onBody_640 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_onBody_640 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1))
      (coe
         v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))
-- Once.LinCore.VCode.Compile.AnaLoop.litR
d_litR_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_litR_646 ~v0 v1 v2 v3 = du_litR_646 v1 v2 v3
du_litR_646 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_litR_646 v0 v1 v2
  = coe
      du_mapRi_584
      (coe
         (\ v3 ->
            coe
              du_onBody_640
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_litK_626
                 (coe du_usesR_624 (coe v0) (coe v1) (coe v2)))))
      (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2)
-- Once.LinCore.VCode.Compile.AnaLoop.pickL
d_pickL_656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer -> Integer
d_pickL_656 ~v0 v1 v2 v3 = du_pickL_656 v1 v2 v3
du_pickL_656 :: Integer -> Integer -> Integer -> Integer
du_pickL_656 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v0) (coe (0 :: Integer))) (coe v1) (coe v2)
-- Once.LinCore.VCode.Compile.AnaLoop.pickA
d_pickA_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> [Integer]
d_pickA_664 ~v0 v1 v2 v3 = du_pickA_664 v1 v2 v3
du_pickA_664 :: Integer -> [Integer] -> [Integer] -> [Integer]
du_pickA_664 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v0) (coe (0 :: Integer))) (coe v1) (coe v2)
-- Once.LinCore.VCode.Compile.AnaLoop.tagJ
d_tagJ_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_tagJ_672 ~v0 v1 v2 v3 v4 v5 v6 = du_tagJ_672 v1 v2 v3 v4 v5 v6
du_tagJ_672 ::
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_tagJ_672 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v1 v4))
         (coe
            eqInt (coe du_countN_366 v1 v0)
            (coe addInt (coe (1 :: Integer)) (coe du_countN_366 v1 v5))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3) (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 (coe v1) (coe v2))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3)
            (coe v4)))
-- Once.LinCore.VCode.Compile.AnaLoop.pickK
d_pickK_686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pickK_686 ~v0 v1 v2 = du_pickK_686 v1 v2
du_pickK_686 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pickK_686 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                     (coe du_pickK_686 (coe v0) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v5 v6
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v7 v8 v9 v10 v11
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe eqInt (coe v5) (coe v7))
                              (coe
                                 du_tagJ_672 (coe v0) (coe v5) (coe v6)
                                 (coe du_pickL_656 (coe v6) (coe v8) (coe v10))
                                 (coe du_pickA_664 (coe v6) (coe v9) (coe v11))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v9)
                                    (coe v11)))
                              (coe v1)
                       _ -> coe v4
                _ -> coe v4)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.AnaLoop.pickR
d_pickR_714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_pickR_714 ~v0 v1 v2 v3 = du_pickR_714 v1 v2 v3
du_pickR_714 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_pickR_714 v0 v1 v2
  = coe
      du_mapRi_584
      (coe
         (\ v3 ->
            coe
              du_onBody_640
              (coe du_pickK_686 (coe du_usesR_624 (coe v0) (coe v1) (coe v2)))))
      (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2)
-- Once.LinCore.VCode.Compile.AnaLoop.reachR
d_reachR_724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_reachR_724 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_reachN_750
      (coe v0)
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
      (coe v2)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.AnaLoop.deadR
d_deadR_730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_deadR_730 v0 v1 v2 v3
  = coe
      du_mapRi_584
      (coe
         (\ v4 v5 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v4
                 (d_reachR_724 (coe v0) (coe v1) (coe v3)))
              (coe v5)
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208))))
      (coe v1) (coe v2) (coe (0 :: Integer)) (coe v3)
-- Once.LinCore.VCode.Compile.AnaLoop.disjN
d_disjN_744 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_disjN_744 ~v0 = du_disjN_744
du_disjN_744 :: [Integer] -> [Integer] -> Bool
du_disjN_744
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_disjN_918
-- Once.LinCore.VCode.Compile.AnaLoop.movesP
d_movesP_746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_movesP_746 ~v0 = du_movesP_746
du_movesP_746 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_movesP_746
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_movesP_896
-- Once.LinCore.VCode.Compile.AnaLoop.inlJ
d_inlJ_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlJ_748 ~v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_inlJ_748 v1 v2 v4 v5 v6 v7 v8
du_inlJ_748 ::
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inlJ_748 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_inR_568 (coe v0) (coe v1) (coe v4))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe eqInt (coe v4) (coe v0)))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe eqInt (coe v4) (coe v3)))
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                         (coe eqInt (coe du_countN_366 v4 v2) (coe (1 :: Integer)))
                         (coe
                            du_disjN_744
                            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                            v5)))))
             (coe
                du_movesP_746
                (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7)) v5
                (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v7)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.inlK
d_inlK_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlK_780 ~v0 v1 v2 v3 v4 v5 v6 = du_inlK_780 v1 v2 v3 v4 v5 v6
du_inlK_780 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inlK_780 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v6)
             (coe
                du_inlK_780 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v6 v7
        -> coe
             du_inlJ_748 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6) (coe v7)
             (coe du_bodyAt_566 v2 v6)
      _ -> coe v5
-- Once.LinCore.VCode.Compile.AnaLoop.targetsR
d_targetsR_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]]
d_targetsR_822 ~v0 v1 v2 v3 = du_targetsR_822 v1 v2 v3
du_targetsR_822 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]]
du_targetsR_822 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22 (coe du_refsK_564)
      (coe
         du_bodiesRi_606 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2))
-- Once.LinCore.VCode.Compile.AnaLoop.inlRound
d_inlRound_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlRound_830 ~v0 v1 v2 v3 = du_inlRound_830 v1 v2 v3
du_inlRound_830 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_inlRound_830 v0 v1 v2
  = coe
      du_mapRi_584
      (coe
         (\ v3 ->
            coe
              du_onBody_640
              (coe
                 du_inlK_780 (coe v0) (coe v1) (coe v2)
                 (coe du_refsR_632 (coe v0) (coe v1) (coe v2)) (coe v3))))
      (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2)
-- Once.LinCore.VCode.Compile.AnaLoop.inlR
d_inlR_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlR_840 v0 v1 v2 v3 v4
  = case coe v1 of
      0 -> coe v4
      _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_inlNext_842 (coe v0) (coe v5) (coe v2) (coe v3) (coe v4)
                (coe
                   du_inlRound_830 (coe v2) (coe v3)
                   (coe d_deadR_730 (coe v0) (coe v2) (coe v3) (coe v4))))
-- Once.LinCore.VCode.Compile.AnaLoop.inlNext
d_inlNext_842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlNext_842 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_eqL_766
         (coe du_targetsR_822 (coe v2) (coe v3) (coe v4))
         (coe du_targetsR_822 (coe v2) (coe v3) (coe v5)))
      (coe v5)
      (coe d_inlR_840 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
-- Once.LinCore.VCode.Compile.AnaLoop.defsK
d_defsK_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_defsK_868 ~v0 = du_defsK_868
du_defsK_868 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_defsK_868
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_defsK_854
-- Once.LinCore.VCode.Compile.AnaLoop.testK
d_testK_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_testK_870 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_testK_810
      (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop.nd
d_nd_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_nd_872 ~v0 v1 = du_nd_872 v1
du_nd_872 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_nd_872 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_length_268 (coe du_defsK_868 v0)
-- Once.LinCore.VCode.Compile.AnaLoop.freshL
d_freshL_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer]
d_freshL_876 ~v0 v1 v2 = du_freshL_876 v1 v2
du_freshL_876 :: Integer -> [Integer] -> [Integer]
du_freshL_876 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
             (coe
                du_freshL_876 (coe addInt (coe (1 :: Integer)) (coe v0)) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.renDefs
d_renDefs_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_renDefs_886 ~v0 v1 v2 = du_renDefs_886 v1 v2
du_renDefs_886 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_renDefs_886 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renK_560
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_zipσ_592
         (coe du_defsK_868 v1)
         (coe du_freshL_876 (coe v0) (coe du_defsK_868 v1)))
      (coe v1)
-- Once.LinCore.VCode.Compile.AnaLoop.ownR
d_ownR_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_ownR_892 ~v0 v1 v2 = du_ownR_892 v1 v2
du_ownR_892 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_ownR_892 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 eqInt (coe du_countN_366 v2 v0)
                 (coe du_countN_366 v2 (coe du_usesK_364 v1)))))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe du_defsK_868 v1)
-- Once.LinCore.VCode.Compile.AnaLoop.backK
d_backK_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_backK_902 ~v0 v1 v2 v3 v4 = du_backK_902 v1 v2 v3 v4
du_backK_902 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_backK_902 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v4)
             (coe du_backK_902 (coe v0) (coe v1) (coe v2) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe eqInt (coe v4) (coe v0)) (coe du_disjN_744 v1 v5))
             (coe du_movesP_746 v1 v5 v2) (coe v3)
      _ -> coe v3
-- Once.LinCore.VCode.Compile.AnaLoop.rotR
d_rotR_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_rotR_932 v0 v1 v2 v3 v4
  = coe
      d_rotH_934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_bodyAt_566 v4 v2)
-- Once.LinCore.VCode.Compile.AnaLoop.rotH
d_rotH_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_rotH_934 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   d_testK_870 v0 (4 :: Integer)
                   (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6)))
                (coe
                   du_ownR_892 (coe du_usesR_624 (coe v2) (coe v3) (coe v4))
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6))))
             (coe
                du_mapRi_584
                (coe
                   (\ v7 ->
                      coe
                        du_onBody_640
                        (coe
                           du_backK_902 (coe v2)
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v6))
                           (coe
                              du_renDefs_886
                              (coe
                                 addInt
                                 (coe
                                    mulInt (coe v7)
                                    (coe
                                       du_nd_872
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                          (coe v6))))
                                 (coe v1))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6))))))
                (coe v2) (coe v3) (coe (0 :: Integer)) (coe v4))
             (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.defsM
d_defsM_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [Integer]
d_defsM_964 ~v0 v1 = du_defsM_964 v1
du_defsM_964 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [Integer]
du_defsM_964 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             du_defsK_868
             (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.unsafeI
d_unsafeI_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_unsafeI_968 ~v0 v1 = du_unsafeI_968 v1
du_unsafeI_968 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_unsafeI_968 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.AnaLoop.insK
d_insK_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_insK_970 ~v0 v1 = du_insK_970 v1
du_insK_970 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_insK_970 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe du_insK_970 (coe v3))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.AnaLoop.allocsI
d_allocsI_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_allocsI_978 ~v0 v1 = du_allocsI_978 v1
du_allocsI_978 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_allocsI_978 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.AnaLoop.bumpK
d_bumpK_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_bumpK_982 ~v0 v1 = du_bumpK_982 v1
du_bumpK_982 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_bumpK_982 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                     (coe du_bumpK_982 (coe v2)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v4 v5
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v4)
                          (coe v5))
                       (coe du_bumpK_982 (coe v2))
                _ -> coe v3)
      _ -> coe v0
-- Once.LinCore.VCode.Compile.AnaLoop.splitK
d_splitK_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_splitK_996 ~v0 v1 v2 = du_splitK_996 v1 v2
du_splitK_996 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_splitK_996 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                     (coe du_splitK_996 (coe v0) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                  -> coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 (coe v5)
                          (coe v6))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v5) (coe v0)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe addInt (coe (1 :: Integer)) (coe v0))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                _ -> coe v4)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.AnaLoop.afterK
d_afterK_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_afterK_1016 ~v0 v1 = du_afterK_1016 v1
du_afterK_1016 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_afterK_1016 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_afterK_1016 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v5 v6
                     -> coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v3)))
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.AnaLoop.orA
d_orA_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_orA_1030 ~v0 v1 v2 v3 = du_orA_1030 v1 v2 v3
du_orA_1030 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_orA_1030 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    seq (coe v5)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.findA
d_findA_1046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_findA_1046 ~v0 v1 v2 v3 v4 = du_findA_1046 v1 v2 v3 v4
du_findA_1046 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_findA_1046 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v4 v5
        -> coe
             du_orA_1030
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_chR_576 (coe v0) (coe v1) (coe v2))
                (coe
                   du_afterK_1016
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
             (coe v2)
             (coe
                du_findA_1046 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.idxN
d_idxN_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Maybe Integer
d_idxN_1064 ~v0 v1 v2 = du_idxN_1064 v1 v2
du_idxN_1064 :: Integer -> [Integer] -> Maybe Integer
du_idxN_1064 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
             (coe
                MAlonzo.Code.Data.Maybe.Base.du_map_64
                (\ v4 -> addInt (coe (1 :: Integer)) (coe v4))
                (coe du_idxN_1064 (coe v0) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.relabel
d_relabel_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer -> Integer
d_relabel_1074 ~v0 v1 v2 v3 = du_relabel_1074 v1 v2 v3
du_relabel_1074 :: Integer -> [Integer] -> Integer -> Integer
du_relabel_1074 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe_32 (coe addInt (coe v0))
      (coe v2) (coe du_idxN_1064 (coe v2) (coe v1))
-- Once.LinCore.VCode.Compile.AnaLoop.relK
d_relK_1084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_relK_1084 ~v0 = du_relK_1084
du_relK_1084 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_relK_1084
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_relK_2022
-- Once.LinCore.VCode.Compile.AnaLoop.keepT
d_keepT_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [Integer] -> [Integer]
d_keepT_1086 ~v0 v1 v2 v3 = du_keepT_1086 v1 v2 v3
du_keepT_1086 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [Integer] -> [Integer]
du_keepT_1086 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      eqInt (coe du_countN_366 v3 (coe du_defsK_868 v1))
                      (coe (1 :: Integer)))
                   (coe
                      eqInt (coe du_countN_366 v3 v0)
                      (coe du_countN_366 v3 (coe du_usesK_364 v1))))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe du_keepT_1086 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.tempsB
d_tempsB_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_tempsB_1100 ~v0 v1 v2 = du_tempsB_1100 v1 v2
du_tempsB_1100 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_tempsB_1100 v0 v1
  = coe du_keepT_1086 (coe v0) (coe v1) (coe du_defsK_868 v1)
-- Once.LinCore.VCode.Compile.AnaLoop.renT
d_renT_1106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_renT_1106 ~v0 v1 v2 v3 = du_renT_1106 v1 v2 v3
du_renT_1106 ::
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_renT_1106 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renK_560
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_zipσ_592
         (coe v0) (coe du_freshL_876 (coe v1) (coe v0)))
      (coe v2)
-- Once.LinCore.VCode.Compile.AnaLoop.copyB
d_copyB_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_copyB_1114 ~v0 v1 v2 v3 ~v4 v5 v6 = du_copyB_1114 v1 v2 v3 v5 v6
du_copyB_1114 ::
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_copyB_1114 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v5))
             (coe
                du_relK_1084 (coe du_relabel_1074 (coe v2) (coe v3))
                (coe
                   du_renT_1106
                   (coe
                      du_tempsB_1100 (coe v0)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v5)))
                   (coe v1)
                   (coe
                      du_bumpK_982
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v5)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.copies
d_copies_1138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_copies_1138 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_copies_1138 v1 v2 v3 v4 v5 v6 v7
du_copies_1138 ::
  [Integer] ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_copies_1138 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      [] -> coe v5
      (:) v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                du_copyB_1114 (coe v0) (coe v2) (coe v3) (coe v4)
                (coe du_bodyAt_566 v6 v7))
             (coe
                du_copies_1138 (coe v0) (coe v1) (coe addInt (coe v1) (coe v2))
                (coe v3) (coe v4) (coe v8) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.twoAt
d_twoAt_1168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_twoAt_1168 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_twoAt_1168 v1 v2 v3 v4 v5 v6 v7
du_twoAt_1168 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_twoAt_1168 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> case coe v11 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe
                                     addInt
                                     (coe
                                        addInt (coe (1 :: Integer))
                                        (coe
                                           mulInt
                                           (coe
                                              addInt (coe (1 :: Integer))
                                              (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                                           (coe
                                              MAlonzo.Code.Data.List.Base.du_length_268
                                              (coe
                                                 MAlonzo.Code.Data.List.Base.du_concatMap_246
                                                 (coe du_defsK_868)
                                                 (coe
                                                    du_bodiesRi_606 (coe v1) (coe v2)
                                                    (coe (0 :: Integer)) (coe v6))))))
                                     (coe v0))
                                  (coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                     (coe
                                        du_mapRi_584
                                        (coe
                                           (\ v14 v15 ->
                                              coe
                                                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                (coe eqInt (coe v14) (coe v8))
                                                (coe
                                                   du_onBody_640
                                                   (coe
                                                      du_splitK_996
                                                      (coe
                                                         addInt
                                                         (coe
                                                            MAlonzo.Code.Data.List.Base.du_length_268
                                                            v4)
                                                         (coe v3)))
                                                   (coe v15))
                                                (coe v15)))
                                        (coe v1) (coe v2) (coe (0 :: Integer)) (coe v6))
                                     (coe
                                        MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                        (coe
                                           du_copies_1138
                                           (coe du_usesR_624 (coe v1) (coe v2) (coe v6))
                                           (coe
                                              MAlonzo.Code.Data.List.Base.du_length_268
                                              (coe
                                                 MAlonzo.Code.Data.List.Base.du_concatMap_246
                                                 (coe du_defsK_868)
                                                 (coe
                                                    du_bodiesRi_606 (coe v1) (coe v2)
                                                    (coe (0 :: Integer)) (coe v6))))
                                           (coe
                                              addInt
                                              (coe
                                                 addInt (coe (1 :: Integer))
                                                 (coe
                                                    MAlonzo.Code.Data.List.Base.du_length_268
                                                    (coe
                                                       MAlonzo.Code.Data.List.Base.du_concatMap_246
                                                       (coe du_defsK_868)
                                                       (coe
                                                          du_bodiesRi_606 (coe v1) (coe v2)
                                                          (coe (0 :: Integer)) (coe v6)))))
                                              (coe v0))
                                           (coe v3) (coe v4) (coe v4) (coe v6))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                           (coe
                                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                              (coe
                                                 du_renT_1106
                                                 (coe
                                                    du_tempsB_1100
                                                    (coe du_usesR_624 (coe v1) (coe v2) (coe v6))
                                                    (coe
                                                       du_preK_380
                                                       (coe
                                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64
                                                             (coe v10) (coe v12))
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                                       (coe v13)))
                                                 (coe addInt (coe (1 :: Integer)) (coe v0))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162
                                                       (coe v10) (coe v12))
                                                    (coe
                                                       du_relK_1084
                                                       (coe du_relabel_1074 (coe v3) (coe v4))
                                                       v13))))
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                                                       (coe v0) (coe v10)
                                                       (coe
                                                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3788))
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156
                                                          (coe v0) (coe v12))
                                                       (coe v13))))
                                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.keepR
d_keepR_1216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> [Integer] -> [Integer]
d_keepR_1216 ~v0 v1 v2 v3 = du_keepR_1216 v1 v2 v3
du_keepR_1216 :: Integer -> Integer -> [Integer] -> [Integer]
du_keepR_1216 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inR_568 (coe v0) (coe v1) (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe du_keepR_1216 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.reachFrom
d_reachFrom_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_reachFrom_1230 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_reachN_750
      (coe v0)
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
      (coe v2)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.AnaLoop.keepC
d_keepC_1236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_keepC_1236 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v1
                   (d_reachFrom_1230 (coe v0) (coe v4) (coe v2)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe d_keepC_1236 (coe v0) (coe v1) (coe v2) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.bodyM
d_bodyM_1250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_bodyM_1250 ~v0 v1 = du_bodyM_1250 v1
du_bodyM_1250 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_bodyM_1250 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.bodiesL
d_bodiesL_1254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_bodiesL_1254 ~v0 v1 v2 = du_bodiesL_1254 v1 v2
du_bodiesL_1254 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_bodiesL_1254 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_bodyM_1250 (coe du_bodyAt_566 v0 v2))
             (coe du_bodiesL_1254 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.twoCyc
d_twoCyc_1264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_twoCyc_1264 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d_not_22
                          (coe
                             MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe du_unsafeI_968)
                             (coe
                                MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_insK_970)
                                (coe
                                   du_bodiesL_1254 (coe v4)
                                   (coe
                                      d_keepC_1236 (coe v0) (coe v7) (coe v4)
                                      (coe
                                         du_keepR_1216 (coe v2) (coe v3)
                                         (coe d_reachFrom_1230 (coe v0) (coe v7) (coe v4))))))))
                       (coe
                          eqInt
                          (coe
                             MAlonzo.Code.Data.List.Base.du_length_268
                             (coe
                                MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_allocsI_978)
                                (coe
                                   MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_insK_970)
                                   (coe
                                      du_bodiesL_1254 (coe v4)
                                      (coe
                                         d_keepC_1236 (coe v0) (coe v7) (coe v4)
                                         (coe
                                            du_keepR_1216 (coe v2) (coe v3)
                                            (coe d_reachFrom_1230 (coe v0) (coe v7) (coe v4))))))))
                          (coe (1 :: Integer))))
                    (coe
                       du_twoAt_1168 (coe v1) (coe v2) (coe v3)
                       (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
                       (coe
                          d_keepC_1236 (coe v0) (coe v7) (coe v4)
                          (coe
                             du_keepR_1216 (coe v2) (coe v3)
                             (coe d_reachFrom_1230 (coe v0) (coe v7) (coe v4))))
                       (coe v5) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.twoLoops
d_twoLoops_1290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_twoLoops_1290 v0 v1 v2 v3 v4
  = coe
      d_twoCyc_1264 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_findA_1046 (coe v2) (coe v3) (coe (0 :: Integer)) (coe v4))
-- Once.LinCore.VCode.Compile.AnaLoop.anaBlocks
d_anaBlocks_1300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_anaBlocks_1300 v0 v1 v2 v3 v4
  = coe
      d_twoLoops_1290 (coe v0)
      (coe
         addInt
         (coe
            mulInt
            (coe
               addInt (coe (1 :: Integer))
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (coe du_defsM_964 (coe du_bodyAt_566 v4 v2))))
         (coe v1))
      (coe v2) (coe v3)
      (coe
         d_deadR_730 (coe v0) (coe v2) (coe v3)
         (coe
            du_mapRi_584
            (coe
               (\ v5 ->
                  coe
                    du_onBody_640
                    (coe
                       (\ v6 ->
                          coe
                            du_flipK_540
                            (coe
                               du_usesR_624 (coe v2) (coe v3)
                               (coe
                                  du_pickR_714 (coe v2) (coe v3)
                                  (coe
                                     d_inlR_840 (coe v0)
                                     (coe
                                        addInt (coe (1 :: Integer))
                                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                                     (coe v2) (coe v3)
                                     (coe
                                        du_litR_646 (coe v2) (coe v3)
                                        (coe
                                           d_rotR_932 (coe v0) (coe v1) (coe v2) (coe v3)
                                           (coe
                                              d_inlR_840 (coe v0)
                                              (coe
                                                 addInt (coe (1 :: Integer))
                                                 (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                                              (coe v2) (coe v3)
                                              (coe du_litR_646 (coe v2) (coe v3) (coe v4))))))))
                            (coe
                               d_inPlaceK_446 (coe v0)
                               (coe
                                  du_usesR_624 (coe v2) (coe v3)
                                  (coe
                                     du_pickR_714 (coe v2) (coe v3)
                                     (coe
                                        d_inlR_840 (coe v0)
                                        (coe
                                           addInt (coe (1 :: Integer))
                                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                                        (coe v2) (coe v3)
                                        (coe
                                           du_litR_646 (coe v2) (coe v3)
                                           (coe
                                              d_rotR_932 (coe v0) (coe v1) (coe v2) (coe v3)
                                              (coe
                                                 d_inlR_840 (coe v0)
                                                 (coe
                                                    addInt (coe (1 :: Integer))
                                                    (coe
                                                       MAlonzo.Code.Data.List.Base.du_length_268
                                                       v4))
                                                 (coe v2) (coe v3)
                                                 (coe du_litR_646 (coe v2) (coe v3) (coe v4))))))))
                               (coe v6))))))
            (coe v2) (coe v3) (coe (0 :: Integer))
            (coe
               du_pickR_714 (coe v2) (coe v3)
               (coe
                  d_inlR_840 (coe v0)
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                  (coe v2) (coe v3)
                  (coe
                     du_litR_646 (coe v2) (coe v3)
                     (coe
                        d_rotR_932 (coe v0) (coe v1) (coe v2) (coe v3)
                        (coe
                           d_inlR_840 (coe v0)
                           (coe
                              addInt (coe (1 :: Integer))
                              (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                           (coe v2) (coe v3)
                           (coe du_litR_646 (coe v2) (coe v3) (coe v4)))))))))
